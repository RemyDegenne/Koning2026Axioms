# Comparator setup

Machine-checkable verification, with comparator (Lean's `lake comparator`, formerly
[leanprover/comparator](https://github.com/leanprover/comparator)),
that this repository proves the headline results claimed in [`formalization.yaml`](../formalization.yaml)
without having to read or trust the Lean development in `Koning2026Axioms/`.

**Status.** Phase 1 (2026-12-12): every challenge is generated and compiles; none is proved yet,
and `scripts/comparator-verify.sh` has not been run. The challenges of Theorem 4, Corollary 3 and
Propositions 7 and 8, whose first statements were false, and of Theorem 2, which shares their
definitions, were regenerated on the same day: see `notes/statement-corrections.md`.

Each challenge is one file that imports modules of LMLExplore, LML, Tau Ceti and Mathlib only (those
the project uses), no project modules and no sibling helpers.

## The trust story

For each headline theorem `Koning2026Axioms.<name>` there is a challenge file `Challenge_<name>.lean` and a
config `<name>.json`; the list is `targets.txt`:

| paper result | challenge(s) |
|---|---|
| Theorem1 | `theorem_1` |
| Corollary1 | `corollary_1` |
| Theorem2 | `theorem_2` |
| Theorem3 | `theorem_3` |
| Proposition1 | `proposition_1` |
| Theorem4 | `theorem_4` |
| Theorem5 | `theorem_5` |
| Corollary2 | `corollary_2` |
| Corollary3 | `corollary_3` |
| Proposition7 | `proposition_7` |
| Proposition8 | `proposition_8` |
| Proposition2 | `proposition_2` |
| Proposition3 | `proposition_3` |
| Proposition4 | `proposition_4` |
| Proposition5 | `proposition_5` |
| Corollary4 | `corollary_4` |
| Corollary5 | `corollary_5` |
| Proposition6 | `proposition_6` |
| Theorem6 | `theorem_6` |
| Proposition9 | `proposition_9` |

Each challenge states the theorem with `sorry`, with every definition of the project that the
statement rests on copied verbatim from its source by
[challenge-gen](https://github.com/LeanTrustBuilders/challenge-gen); the definitions of
LMLExplore, LML, Tau Ceti and Mathlib that it uses are imported. A reader checks the *statement*
(the challenge file) by hand and lets comparator check that the project proves exactly it, with
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, the proofs replayed through the
kernel. The config also lists the lemmas the definitions use, left `sorry` in the challenge and
proved by the project, and the theorems Lean makes of the proofs inside definitions.

## Regenerating and running

`scripts/make-challenges.py` regenerates every challenge and config from `targets.txt`;
`lake build Comparator` checks that they compile; `scripts/comparator-verify.sh [--insecure]`
runs comparator on every config (see the script header for the sandbox requirements).
