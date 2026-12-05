# Your agent's memory accepts anything. Type-check it.

*Volodymyr Pavlyshyn · December 2026*

Most long-term memory for AI agents works the same way: the model decides what to remember, and the store writes it down. The store may be a vector index, a list of extracted facts or a knowledge graph. In every case the writer is a language model, and nothing checks what it writes.

That is a strange way to run a database. No one would give an intern direct write access to production with no constraints, and the intern does not invent customers.

This article shows a different approach: treat the agent as an untrusted database client, and reject malformed memories at commit time with a type system. The examples run on [Metastrudel](https://github.com/Volland/metastrudel), a typed metagraph database whose type checker is specified and proved in Lean 4. Every verdict below is copied from a real run.

## Four mistakes agents make when they write

Anyone who has read an agent's memory after a long session has seen these.

1. **Reference to nothing.** A fact mentions an entity that was never created. The name sounded right.
2. **Wrong kind.** A task is recorded as the assignee of another task. A confidence is 1.7. A status is `"finished"` when the vocabulary says `"done"`.
3. **Silent contradiction.** A new fact is stored next to the old one it should have replaced. Later, both are retrieved.
4. **Lost attribution.** Facts from several agents land in one graph, and you can no longer say who believed what, or when.

Each mistake is small. The damage comes from repetition: memory is read back into prompts, so one bad write is retrieved many times.

## Why a normal schema does not fix this

The obvious answer is a schema. Two things get in the way.

**Agents talk about statements, not only about things.** "The planner claimed this assignment, with confidence 0.9" is a statement about a statement. In a property graph an edge cannot point at another edge. In RDF you need reification or RDF-star quoting. Either way the schema language has nothing to hang a rule on.

**A multi-agent memory is not one consistent set of facts.** Two agents can disagree, and both memories have to stay usable. A global rule "one assignee per task" breaks the moment two agents hold different views. What you want is "one assignee per task *in each agent's view*".

A typed metagraph handles both. Every link is an element, so links can point at links. And typing is judged inside a **context**: the question is never "is x a T?" but "is x a T *in context M*?"

## The setup: a team with three memories

The example is a small team: one person (`alice`), two bots (`planner_bot`, `coder_bot`) and three tasks. The schema is one signature with one type parameter:

```
signature TeamMemory [
  param Agent,                              % who can be assigned work
  type Person, type Bot, type Task,

  type Status     refines Str  (one_of "open" "doing" "done"),
  type Confidence refines Dec  (min_value 0, max_value 1),

  link assignee   : Task     -> Agent       (card 0..1),
  link status     : Task     -> Status      (card 0..1),

  % statements about statements: the subject is an assignee link
  link confidence : assignee -> Confidence  (card 0..1),
  link claimed_by : assignee -> Agent
].
```

(The notation is for reading. In the store, this is 29 ordinary elements: the schema is data in the same graph.)

Each memory is a context that conforms to the signature and says what `Agent` means there:

```
conforms humans  TeamMemory [Agent := Person].
conforms planner TeamMemory [Agent := Bot].
conforms coder   TeamMemory [Agent := Bot].
```

A fact an agent remembers is a link that lives in that agent's context.

## Bad writes are rejected, with a reason

After one valid belief is stored (the planner remembers that `t1` is assigned to `coder_bot`, confidence 0.9), the planner tries eight malformed writes. All eight are rejected and leave the store unchanged.

| What the agent tried | Rule that rejected it |
|---|---|
| Assign a task to another task | `range` |
| Assign a task to `ghost`, which does not exist | `dangling-ref` |
| Set status to `"finished"` | `range` |
| Set confidence to 1.7 | `range` |
| Add a second assignee for `t1` | `card` |
| Attach a confidence to a task instead of an assignment | `domain` |
| Assign a task to `alice` in the planner's memory | `range` |
| Propose a plan that contradicts what it already believes | `card` |

The error is specific. It names the rule, the context and the elements, including the schema rule that was broken:

```
[tx 400] REJECT wrong kind: assignee t2 -> t1 (a task is not an agent)
  rejected:
    range (checker fast) in planner: bad: assignee t2 t1; assignee range Agent

[tx 800] REJECT contradiction: a second assignee for t1 in the same memory
  rejected:
    card (checker fast) in planner: t1; assignee card 0..1
```

That is what an agent needs to retry: what was wrong, where, and which rule to satisfy. The "silent contradiction" from the list above is now an error message. To change its mind, the agent has to retract the old fact.

## The same sentence can be right in one memory and wrong in another

The seventh row is the interesting one. The planner's memory says agents are bots, so assigning a task to Alice is a type error there. The same statement is accepted in the humans' memory:

```
humans  |- alice : Agent      =>  true
planner |- alice : Agent      =>  false

[tx 1000] REJECT in planner (Agent := Bot): assignee t2 -> alice
[tx 1100] ACCEPT the same statement in humans (Agent := Person)
```

One schema, written once, with a different meaning per context. This is the small and decidable sense in which Metastrudel is dependently typed.

## Agents can disagree without breaking the store

Now the coder records its own belief: `t1` is assigned to `planner_bot`. That contradicts the planner. The commit is accepted, because "one assignee per task" is counted inside each memory.

```
?- planner |- assignee t1 X   =>  {coder_bot}
?- coder   |- assignee t1 X   =>  {planner_bot}
?- All: assignee t1 X, said in context H
                              =>  {coder_bot, planner | planner_bot, coder}
```

Ask one agent and you get its view. Ask without a scope and you get both beliefs, each with the context that holds it. That last column is not a field the agent filled in. Every element has a permanent home, the context that asserted it, so "who said this?" always has an answer.

Confidence and claims are ordinary links on the assignment link, so they join like anything else:

```
?- planner |- assignee t1 X with confidence C claimed by B
                              =>  {coder_bot, 0.9, planner_bot}
```

## Changing your mind keeps the history

Elements are immutable. To revise a belief, the planner retracts the old assignment and asserts a new one in one transaction.

```
[tx 1300] planner revises its belief about t1 (retract, then assert)
  accepted: 2 asserted, 3 retracted
  ?- planner |- assignee t1 X (now)            =>  {planner_bot}
  ?- planner |- assignee t1 X (as of tx 300)   =>  {coder_bot}
```

The planner retracted one thing and the store reports three. The old confidence and the old claim went with the assignment they described, so no statement outlives the thing it was about. And the past is still there: "what did the planner believe at step 300?" is a query.

## "What if" is just another context

Before acting, the planner wants to know whether a plan fits what it already believes. It creates a new context, adopts its current belief by a membership link, and adds the hypothetical fact. The commit is the consistency check.

```
[tx 1400] REJECT inconsistent plan: whatif = planner's belief + "t1 goes to coder_bot"
  rejected:
    card (checker fast) in whatif: t1; assignee card 0..1

[tx 1500] ACCEPT consistent plan: whatif = planner's belief + "t3 goes to coder_bot"
  ?- tasks with no assignee in whatif    =>  {t2}
  ?- tasks with no assignee in planner   =>  {t2 | t3}
```

The first plan conflicts with a belief the planner holds, and is refused as a whole. The second is accepted, and can be compared with the real memory, which did not change.

## What the check promises, and what it does not

The checker is not a heuristic. In the Lean specification each rule is a proposition, a function that decides it, and a theorem that the two agree. Three properties matter for an agent:

- **It always terminates.** There is no search and no type-level computation, so generated input cannot make it loop.
- **It is local.** A write to one memory re-checks the contexts that write can affect, not the whole store.
- **Every reachable memory is well typed.** If commits go through the checker, an agent reading a closed context can rely on its rules: every assignee is an agent of that context, every confidence is between 0 and 1, no task has two assignees.

What it does not promise is truth. "`t1` is assigned to `coder_bot`" is accepted whether or not anyone assigned it. Types remove the errors that are malformed and attach to each remaining fact the context that asserted it. Checking whether a well-formed fact is true is a different job, and it is much easier when you know who said it and when.

## What is missing

Two honest limits.

There is no language model in this experiment. The eight bad writes were written by hand, one per error class. The run shows each class is rejected. It does not show how often real models produce each class, or how well they repair a write after seeing the error. That measurement is the next step.

The run uses the executable Lean reference, which is built to be correct and readable, not fast. There are no performance numbers yet.

## Try it

The whole scenario is one script:

```sh
git clone https://github.com/Volland/metastrudel.git
cd metastrudel/lean && lake build metastrudel-ref && cd ..
python3 docs/paper/agent-memory/case_study.py
```

It prints the transcript quoted above. The longer version of this argument, with related work and the theorems, is the working paper *Type-Checked Agent Memory* in `docs/paper/`. The data model behind it is described in [*Metastrudel: A Dependently Typed Metagraph Database*](https://doi.org/10.5281/zenodo.24754241) and in the book [*Metagraphs for AI Agents*](https://leanpub.com/metagraphforaiagents).
