# Publishing

How Metastrudel reaches crates.io, and what is ready for Python and Node.js bindings.

## Crates

Seventeen crates share the workspace version. `metastrudel-store-conformance`,
`metastrudel-query-conformance`, `metastrudel-ref-bridge` and `xtask` have `publish = false`:
they serve this repository's tests and read its test vectors.

- A dependency on a workspace crate is inherited (`metastrudel-core.workspace = true`) and so
  carries a version. A **dev**-dependency is written `{ path = "../x" }` with no version, so
  cargo leaves it out of the published crate. Otherwise the crates would depend on each other
  in a circle.
- Files from outside a crate are linked into it, and cargo packages what a link points to:
  `metastrudel-core/data/` (three vocabulary tables) and `metastrudel-lean-sys/lean/` (the Lean
  sources) with `testvectors/` (the corpora its `include_str` tests read). A new top-level file of `lean/` that the build needs is linked there too, with `git add -f`: the links are in `.gitignore` so
  that tools which read it do not see the Lean sources twice. The `include`
  list of that crate names the kinds of file to ship, so local tool state under `lean/` stays out.
- Users of any crate that depends on `metastrudel-lean-sys` need `elan`, a C compiler and
  network access: the build script copies the Lean sources to `OUT_DIR` and runs Lake there.
  `metastrudel-core`, `-id`, `-types`, `-query`, `-reason-datalog` and the stores (with `-store-kv`, which the durable ones share) need
  only Rust.

### A release

1. Change `version` in `[workspace.package]` and the versions in `[workspace.dependencies]`
   of `Cargo.toml`, and date the section of `CHANGELOG.md`.
2. `cargo publish --workspace --dry-run` builds every crate from its package.
3. Commit, tag `vX.Y.Z`, and push both.
4. `cargo publish --workspace` from the tagged commit, logged in with `cargo login`.

crates.io limits how fast new crate names may be created. If it answers 429, wait and publish
the rest one by one with `cargo publish -p <crate>`, dependencies first. A published version
can be yanked (`cargo yank`), never replaced.

## Bindings

There are none yet. The plan follows lean-elpi, whose `bindings/` and `release.yml` ship one
native library to three registries.

1. **A C library.** A `cdylib` crate over `metastrudel-engine` and a store, with a small
   C interface: open a store, run a SPARQL or Cypher query to JSON, commit, free. It links the
   Lean runtime statically.
2. **Python**, with `ctypes` and one wheel per platform. **Node.js**, with `koffi`, a loader
   package and one package per platform.
3. **A release workflow** that builds and tests on macOS and Linux (arm64 and x64) and
   publishes on a version tag.

### Registry setup, once

- **PyPI:** sign in, turn on two-factor authentication, and open
  <https://pypi.org/manage/account/publishing/>. Add a pending publisher: project
  `metastrudel`, owner `Volland`, repository `metastrudel`, workflow `release.yml`,
  environment `pypi`. No token is stored. A pending publisher does not reserve the name; the
  first upload does.
- **npm:** choose a scope, for example an organisation `metastrudel` made at
  <https://www.npmjs.com/org/create>. Create a granular access token with read and write
  access to it, and store it with
  `gh secret set NPM_TOKEN --env npm --repo Volland/metastrudel`.
- **GitHub:** create the environments `pypi` and `npm`, each with your approval required and
  limited to tags `v*`.
