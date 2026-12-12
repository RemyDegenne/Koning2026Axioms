# Blueprint outline

Written 2026-12-12, on LMLExplore `93b50b7`.

## Source and scope

- **[Kon26b]** N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7, in `source/` (key `Kon26b`: LMLRoadmaps uses `Kon26` for Koning's
  Neyman–Pearson paper). Separate counters per environment: Theorems 1–6, Corollaries 1–5,
  Propositions 1–9 (Proposition 9 in Appendix B), Definitions 1–4, axiom families 1–3, E1–E7, E2',
  N1–N3, C1; Lemma 1 in Appendix D.
- **Scope**: every numbered result of the main text, and Proposition 9 (the main text states that
  law invariance is equivalent to conditionality). Examples, remarks and the proof lemma
  [Kon26b, Lemma 1] are not headline results.

## Modelling

- **A notion of validity under a fixed `P`** is the set `V` of the laws of the valid decision
  variables: this is law invariance [Kon26b, Axioms 1, E1], built in. Independent selection
  [Kon26b, Axioms 3, E3] is closure under mixtures `κ ∘ₘ ρ` of a Markov kernel over an index with
  law `ρ`, the index type in the universe of the decision space. Stability of invalidity
  [Kon26b, Axiom E6] uses `maxValidMix`. The measurability of the set of valid indices, a standing
  assumption of the paper (footnote 3 of [Kon26b]), is an explicit axiom, `MeasurableValidity`, in
  Theorem 4 and Proposition 7. Corollary 3 does without it, on a countable decision space.
  All in `Kon2026b/Defs.lean`.
- **Evidence space of tests** [Kon26b, §2, §4]: a decision is represented by its e-value, `r_α` by
  `1 / α` and `n` by `0`; the decisions are `evidenceValues = {0} ∪ (1, ∞)` in `[0, ∞]`, the order
  of evidence is that of `[0, ∞]`, and the loss of e-validity is the identity.
- **Distinct non-rejections** [Kon26b, §8]: the decision space `Bool × Ioo 0 1`.
- **Pointwise axioms** (monotonicity, comonotone aggregation, continuity from below, post-hoc
  selections, conditionality) are stated with variables on a probability space; Theorem 6 uses
  law invariance across spaces and quantifies over all probability spaces in `Type`.
- Where the paper derives a loss from the axioms and then uses it (Corollary 2, Proposition 8),
  the statement assumes the loss directly, so that no hypothesis goes unused.
- **Randomization** [Kon26b, §2]: the evidence variables of Proposition 8 are Markov kernels from
  the data to the decisions, because the paper enlarges the probability space when it needs to
  randomize.
- The last two choices, and the universe of the index types, were made after phase 1: see
  `notes/statement-corrections.md`.

## Chapters and areas

| Chapter | Area | Results |
|---|---|---|
| `tests.tex` | A | Theorem 1, Corollary 1 |
| `evalues.tex` | A | Theorems 2–3, Proposition 1 |
| `losses.tex` | B | Theorem 4, Corollaries 2–3, Theorem 5, Propositions 7–8 |
| `supported.tex` | C | Propositions 2–6, Corollaries 4–5 |
| `numerical.tex` | D | Theorem 6, Proposition 9 |
| `library.tex` | E | the representation of a law on the evidence space as a mixture of binary tests ([Kon26b, Lemma 1]), for area A |
| `mixtures.tex` | B | the finite-dimensional separation ([Kon26b, Lemma 2]) and the decomposition of a law into laws on two points ([Kon26b, Lemma 3]), behind Theorem 4 |

Routes: Theorems 1–2 by the representation lemma and calibration; Theorem 3 by the binary tests
`e_α`; Theorem 4 by separation on finite supports, which gives a score, then independent selection,
through the decomposition into laws on two points (`Kon2026b/Score.lean`); Theorem 6 by the
quantile representation on `[0, 1)` and shift averaging, under law invariance across spaces;
Proposition 9 forward by conditional laws given the index, converse with an independent index.

## Dependencies

A needs E's representation lemma; B has its own prerequisites (Proposition 7 after Theorem 4); C and D
are independent. Areas A (with E), B, C and D can run in parallel.
