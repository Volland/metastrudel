/-!
# Trusted assumptions

This file is intentionally empty, and must stay so.

The content hash is not assumed to be injective: a 128-bit function of
unbounded input is not, so an injectivity assumption would contradict the
concrete BLAKE3 definition and make every theorem resting on it vacuous.
Collisions are detected instead (`id-collision`), and `NoCollision` is a
decidable part of well-formedness ([[tg.md/adr/0020-identifier-space]]).

Any new assumption needs its own ADR. The guard script in `scripts/` fails if an
assumption is declared anywhere under `lean/Metastrudel`.
-/
