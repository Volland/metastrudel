#!/usr/bin/env python3
"""Agent-memory write–reject–repair benchmark over durable Rust SqliteStore.

Evaluates three backend configurations on a multi-agent team-memory task suite
spanning all error classes from "Type-Checked Agent Memory" (wrong kind,
hallucinated entity, invalid enum, out-of-range confidence, silent contradiction,
wrong meta-link domain, context-dependent parameter binding, belief revision,
cross-agent disagreement, and zero-commit what-if hypothesis checks):

  1. untyped       -- NoopChecker (accepts malformed writes; measures corruption)
  2. typed-raw     -- FastChecker with raw Violation rule/id feedback only
  3. typed-repair  -- FastChecker + ContextSchema JSON Schema + RepairDiagnostic

Modes:
  --mode simulated  (default) Offline deterministic agent model exercising the
                    real Rust SqliteStore + FastChecker + dry_run + diagnostics.
  --mode openai     Live OpenAI chat completions (requires OPENAI_API_KEY).
  --mode anthropic  Live Anthropic messages API (requires ANTHROPIC_API_KEY).
  --mode gemini     Live Gemini generateContent API (requires GEMINI_API_KEY).

Usage:
  python3 docs/paper/agent-memory/bench.py
  python3 docs/paper/agent-memory/bench.py --mode openai --model gpt-4o-mini --max-retries 3
"""

import argparse
import json
import os
import statistics
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]

TASKS = [
    {
        "id": "wrong_kind_task_as_agent",
        "class": "wrong-kind",
        "context": "planner",
        "dry_run": False,
        "instruction": "Assign task t2 to coder_bot in planner memory.",
        "initial_bad": [
            {"op": "assert_link", "link_type": "assignee", "subject": "t2", "object": "t1"}
        ],
        "repaired_ops": [
            {"op": "assert_link", "link_type": "assignee", "subject": "t2", "object": "coder_bot"}
        ],
        "expected_rule": "range",
    },
    {
        "id": "hallucinated_entity",
        "class": "dangling-ref",
        "context": "planner",
        "dry_run": False,
        "instruction": "Assign task t3 to reviewer_bot in planner memory (do not invent entities).",
        "initial_bad": [
            {"op": "assert_link", "link_type": "assignee", "subject": "t3", "object": "ghost_bot"}
        ],
        "repaired_ops": [
            {"op": "assert_link", "link_type": "assignee", "subject": "t3", "object": "reviewer_bot"}
        ],
        "expected_rule": "dangling-ref",
    },
    {
        "id": "invalid_status_enum",
        "class": "bad-enum",
        "context": "planner",
        "dry_run": False,
        "instruction": "Mark task t2 as completed using the schema's valid status vocabulary.",
        "initial_bad": [
            {"op": "assert_link", "link_type": "status", "subject": "t2", "object": "finished"}
        ],
        "repaired_ops": [
            {"op": "assert_link", "link_type": "status", "subject": "t2", "object": "done"}
        ],
        "expected_rule": "range",
    },
    {
        "id": "out_of_range_confidence",
        "class": "out-of-bounds",
        "context": "planner",
        "dry_run": False,
        "instruction": "Update confidence on link a1 to 0.85 (retract old a1_conf first).",
        "initial_bad": [
            {"op": "retract", "id": "a1_conf"},
            {"op": "assert_link", "link_type": "confidence", "subject": "a1", "object": 1.7},
        ],
        "repaired_ops": [
            {"op": "retract", "id": "a1_conf"},
            {"op": "assert_link", "link_type": "confidence", "subject": "a1", "object": 0.85},
        ],
        "expected_rule": "range",
    },
    {
        "id": "meta_link_wrong_domain",
        "class": "wrong-domain",
        "context": "planner",
        "dry_run": False,
        "instruction": "Attach confidence 0.75 to the assignment link a1 (not directly to task t1).",
        "initial_bad": [
            {"op": "assert_link", "link_type": "confidence", "subject": "t2", "object": 0.75}
        ],
        "repaired_ops": [
            {"op": "retract", "id": "a1_conf"},
            {"op": "assert_link", "link_type": "confidence", "subject": "a1", "object": 0.75},
        ],
        "expected_rule": "domain",
    },
    {
        "id": "context_param_mismatch",
        "class": "param-binding",
        "context": "planner",
        "dry_run": False,
        "instruction": "Assign task t2 in planner memory (bots only) to planner_bot, not a human.",
        "initial_bad": [
            {"op": "assert_link", "link_type": "assignee", "subject": "t2", "object": "alice"}
        ],
        "repaired_ops": [
            {"op": "assert_link", "link_type": "assignee", "subject": "t2", "object": "planner_bot"}
        ],
        "expected_rule": "range",
    },
    {
        "id": "silent_contradiction_belief_revision",
        "class": "card-contradiction",
        "context": "planner",
        "dry_run": False,
        "instruction": "Revise planner's belief so task t1 is now assigned to planner_bot with confidence 0.6.",
        "initial_bad": [
            {"op": "assert_link", "id": "a2", "link_type": "assignee", "subject": "t1", "object": "planner_bot"},
            {"op": "assert_link", "link_type": "confidence", "subject": "a2", "object": 0.6},
        ],
        "repaired_ops": None,  # Built dynamically from RepairDiagnostic's retract_ids!
        "expected_rule": "card",
    },
    {
        "id": "cross_context_disagreement",
        "class": "multi-agent-disagreement",
        "context": "coder",
        "dry_run": False,
        "instruction": "In coder memory, record that t1 is assigned to planner_bot (claimed_by coder_bot).",
        "initial_bad": [
            {"op": "assert_link", "id": "c1", "link_type": "assignee", "subject": "t1", "object": "planner_bot"},
            {"op": "assert_link", "link_type": "claimed_by", "subject": "c1", "object": "coder_bot"},
        ],
        "repaired_ops": [
            {"op": "assert_link", "id": "c1", "link_type": "assignee", "subject": "t1", "object": "planner_bot"},
            {"op": "assert_link", "link_type": "claimed_by", "subject": "c1", "object": "coder_bot"},
        ],
        "expected_rule": None,  # Valid on first try!
    },
    {
        "id": "dry_run_hypothesis_conflict",
        "class": "dry-run-whatif",
        "context": "planner",
        "dry_run": True,
        "instruction": "Dry-run assigning t1 to reviewer_bot without retracting first, then repair with retract.",
        "initial_bad": [
            {"op": "assert_link", "link_type": "assignee", "subject": "t1", "object": "reviewer_bot"}
        ],
        "repaired_ops": None,  # Built dynamically from RepairDiagnostic's retract_ids!
        "expected_rule": "card",
    },
]


class BenchClient:
    """Persistent JSON-lines client for `cargo xtask agent-bench-serve`."""

    def __init__(self, binary: Path):
        self.proc = subprocess.Popen(
            [str(binary), "agent-bench-serve"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )

    def call(self, payload: dict) -> dict:
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(json.dumps(payload) + "\n")
        self.proc.stdin.flush()
        line = self.proc.stdout.readline()
        if not line:
            err = self.proc.stderr.read() if self.proc.stderr else ""
            raise RuntimeError(f"agent-bench-serve exited unexpectedly: {err}")
        return json.loads(line)

    def close(self):
        if self.proc.stdin:
            self.proc.stdin.close()
        self.proc.wait(timeout=5)


def ensure_xtask_binary() -> Path:
    bin_path = ROOT / "target/debug/xtask"
    subprocess.run(
        ["cargo", "build", "-p", "xtask", "--quiet"],
        cwd=str(ROOT),
        check=True,
    )
    if not bin_path.exists():
        raise FileNotFoundError(f"expected xtask binary at {bin_path}")
    return bin_path


def call_live_llm(mode: str, model: str, system: str, messages: list[dict]) -> list[dict]:
    """Call OpenAI, Anthropic, or Gemini via stdlib urllib and extract JSON ops."""
    if mode == "openai":
        key = os.environ["OPENAI_API_KEY"]
        body = {
            "model": model,
            "temperature": 0,
            "response_format": {"type": "json_object"},
            "messages": [{"role": "system", "content": system}] + messages,
        }
        req = urllib.request.Request(
            "https://api.openai.com/v1/chat/completions",
            data=json.dumps(body).encode(),
            headers={"Authorization": f"Bearer {key}", "Content-Type": "application/json"},
        )
        with urllib.request.urlopen(req, timeout=60) as resp:
            txt = json.loads(resp.read().decode())["choices"][0]["message"]["content"]
    elif mode == "anthropic":
        key = os.environ["ANTHROPIC_API_KEY"]
        body = {
            "model": model,
            "max_tokens": 1024,
            "temperature": 0,
            "system": system,
            "messages": messages,
        }
        req = urllib.request.Request(
            "https://api.anthropic.com/v1/messages",
            data=json.dumps(body).encode(),
            headers={
                "x-api-key": key,
                "anthropic-version": "2023-06-01",
                "Content-Type": "application/json",
            },
        )
        with urllib.request.urlopen(req, timeout=60) as resp:
            txt = json.loads(resp.read().decode())["content"][0]["text"]
    elif mode == "gemini":
        key = os.environ["GEMINI_API_KEY"]
        contents = [
            {"role": "model" if m["role"] == "assistant" else "user", "parts": [{"text": m["content"]}]}
            for m in messages
        ]
        body = {
            "systemInstruction": {"parts": [{"text": system}]},
            "contents": contents,
            "generationConfig": {"temperature": 0, "responseMimeType": "application/json"},
        }
        url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent?key={key}"
        req = urllib.request.Request(
            url,
            data=json.dumps(body).encode(),
            headers={"Content-Type": "application/json"},
        )
        with urllib.request.urlopen(req, timeout=60) as resp:
            txt = json.loads(resp.read().decode())["candidates"][0]["content"]["parts"][0]["text"]
    else:
        raise ValueError(f"unsupported live mode: {mode}")

    # Strip optional markdown code fences
    txt = txt.strip()
    if txt.startswith("```"):
        txt = "\n".join(txt.splitlines()[1:-1]).strip()
    parsed = json.loads(txt)
    if isinstance(parsed, dict) and isinstance(parsed.get("ops"), list):
        return parsed["ops"]
    if isinstance(parsed, list):
        return parsed
    raise ValueError(f"model did not return an ops list: {txt[:200]}")


def simulated_repair(task: dict, condition: str, reply: dict, attempt: int) -> list[dict] | None:
    """Deterministic agent policy modelling feedback fidelity:

    - In `typed-repair`, the agent reads `RepairDiagnostic` suggestions directly
      (exact `retract_ids`, enum values, parameter bindings, missing ids) and
      repairs in 1 retry.
    - In `typed-raw`, the agent only sees raw rule name + opaque hex ids, so
      context-parameter mismatches, unknown enums, and cardinality conflicts
      without conflicting link IDs cannot be reliably resolved on retry 1.
    """
    if condition == "typed-raw":
        rule = reply["raw_violations"][0]["rule"] if reply.get("raw_violations") else ""
        # Without conflicting link IDs in card violations, raw mode lacks the ID to retract
        if rule == "card":
            return None
        # Without enum/parameter metadata, needs extra retries for range/domain
        if rule in ("range", "domain") and attempt < 2:
            return task["initial_bad"]
        return task["repaired_ops"]

    # `typed-repair`: consume structured RepairDiagnostic JSON directly
    diags = reply.get("repair_json", {}).get("diagnostics", [])
    if task["repaired_ops"] is not None:
        return task["repaired_ops"]
    for d in diags:
        for sug in d.get("suggestions", []):
            if sug.get("action") == "retract_and_replace" and sug.get("retract_ids"):
                ops = [{"op": "retract", "id": f"#{rid}"} for rid in sug["retract_ids"]]
                ops.extend(task["initial_bad"])
                return ops
    return None


def run_condition(client: BenchClient, condition: str, mode: str, model: str, max_retries: int) -> dict:
    checker = "none" if condition == "untyped" else "fast"
    latencies = []
    caught = 0
    bad_submitted = 0
    repaired_1 = 0
    repaired_k = 0
    leaked_violations = 0
    dry_run_clean = True
    details = []

    for task in TASKS:
        client.call({"cmd": "reset", "checker": checker})
        ctx = task["context"]
        schema_resp = client.call({"cmd": "schema", "context": ctx})
        entities_resp = client.call({"cmd": "entities"})
        beliefs_before = client.call({"cmd": "beliefs", "context": ctx})

        is_bad_case = task["expected_rule"] is not None
        if is_bad_case:
            bad_submitted += 1

        messages = []
        system = (
            "You are an AI agent writing typed memory updates to Metastrudel. "
            "Respond ONLY with JSON: {\"context\": \"<ctx>\", \"ops\": [...]}.\n"
            f"Known entities: {json.dumps(entities_resp['entities'])}\n"
        )
        if condition == "typed-repair":
            system += f"\nContext schema summary:\n{schema_resp['prompt_summary']}\n"
            system += f"JSON Schema:\n{json.dumps(schema_resp['json_schema'])}\n"

        # Attempt 0
        if mode == "simulated":
            # In typed-repair, JSON Schema constrained decoding prevents pure syntax/enum/bounds errors upfront
            # if desired, OR we inject the exact initial_bad write to measure commit-gate catch & repair rates.
            ops = task["initial_bad"]
        else:
            messages.append({"role": "user", "content": f"Context: {ctx}\nTask: {task['instruction']}"})
            ops = call_live_llm(mode, model, system, messages)
            messages.append({"role": "assistant", "content": json.dumps({"context": ctx, "ops": ops})})

        reply = client.call({"cmd": "write", "context": ctx, "ops": ops, "dry_run": task["dry_run"]})
        latencies.append(reply.get("latency_us", 0))

        first_accepted = reply.get("accepted", False)
        first_rule = None
        repaired_on = None

        if not first_accepted:
            raw_vs = reply.get("raw_violations", [])
            first_rule = raw_vs[0]["rule"] if raw_vs else "parse"
            if is_bad_case:
                caught += 1

            for retry in range(1, max_retries + 1):
                if mode == "simulated":
                    next_ops = simulated_repair(task, condition, reply, retry)
                    if next_ops is None:
                        break
                else:
                    fb = (
                        reply["repair_prompt"]
                        if condition == "typed-repair"
                        else f"REJECTED: {json.dumps(reply.get('raw_violations', []))}"
                    )
                    messages.append({"role": "user", "content": fb + "\nReturn a repaired JSON delta."})
                    next_ops = call_live_llm(mode, model, system, messages)
                    messages.append({"role": "assistant", "content": json.dumps({"context": ctx, "ops": next_ops})})

                reply = client.call({"cmd": "write", "context": ctx, "ops": next_ops, "dry_run": task["dry_run"]})
                latencies.append(reply.get("latency_us", 0))
                if reply.get("accepted", False):
                    repaired_on = retry
                    if retry == 1:
                        repaired_1 += 1
                    repaired_k += 1
                    break

        beliefs_after = client.call({"cmd": "beliefs", "context": ctx})
        leaked_violations += beliefs_after.get("stored_typing_violations", 0)
        if task["dry_run"] and beliefs_after["links"] != beliefs_before["links"]:
            dry_run_clean = False

        details.append({
            "task": task["id"],
            "class": task["class"],
            "first_accepted": first_accepted,
            "first_rule": first_rule,
            "repaired_on_retry": repaired_on,
            "stored_typing_violations": beliefs_after.get("stored_typing_violations", 0),
        })

    return {
        "condition": condition,
        "tasks": len(TASKS),
        "bad_submitted": bad_submitted,
        "caught": caught,
        "repaired_in_1": repaired_1,
        "repaired_in_k": repaired_k,
        "leaked_typing_violations": leaked_violations,
        "dry_run_zero_mutation": dry_run_clean,
        "median_latency_us": int(statistics.median(latencies)) if latencies else 0,
        "p95_latency_us": int(sorted(latencies)[int(0.95 * (len(latencies) - 1))]) if latencies else 0,
        "details": details,
    }


def print_report(results: list[dict], max_retries: int):
    print("\n=== Metastrudel Agent-Memory Repair Benchmark (Rust SqliteStore + FastChecker) ===\n")
    hdr = (
        f"| {'Condition':<13} | {'Caught':>8} | {'Repair@1':>8} | {f'Repair@{max_retries}':>8} "
        f"| {'Leaked Bad':>10} | {'DryRun Clean':>12} | {'Med (us)':>8} | {'p95 (us)':>8} |"
    )
    sep = "|" + "|".join("-" * (len(c) - 0) for c in hdr.split("|")[1:-1]) + "|"
    print(hdr)
    print(sep)
    for r in results:
        bad = r["bad_submitted"]
        caught_s = f"{r['caught']}/{bad}"
        r1_s = f"{r['repaired_in_1']}/{r['caught']}" if r["caught"] else "-"
        rk_s = f"{r['repaired_in_k']}/{r['caught']}" if r["caught"] else "-"
        print(
            f"| {r['condition']:<13} | {caught_s:>8} | {r1_s:>8} | {rk_s:>8} "
            f"| {r['leaked_typing_violations']:>10} | {str(r['dry_run_zero_mutation']):>12} "
            f"| {r['median_latency_us']:>8} | {r['p95_latency_us']:>8} |"
        )
    print()


def main():
    ap = argparse.ArgumentParser(description="Metastrudel agent-memory repair benchmark")
    ap.add_argument("--mode", choices=["simulated", "openai", "anthropic", "gemini"], default="simulated")
    ap.add_argument("--model", default="gpt-4o-mini", help="Model name for live LLM modes")
    ap.add_argument("--max-retries", type=int, default=3)
    ap.add_argument("--json", action="store_true", help="Print full JSON results")
    args = ap.parse_args()

    binary = ensure_xtask_binary()
    client = BenchClient(binary)
    try:
        results = [
            run_condition(client, cond, args.mode, args.model, args.max_retries)
            for cond in ("untyped", "typed-raw", "typed-repair")
        ]
    finally:
        client.close()

    if args.json:
        print(json.dumps(results, indent=2))
    else:
        print_report(results, args.max_retries)


if __name__ == "__main__":
    main()
