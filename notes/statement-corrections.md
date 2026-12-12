# Corrections of the headline statements

Errors found in the project's own headline statements after phase 1, where the paper is right. Each
entry gives the frozen statement, the problem, the evidence, when it was found and the user's
decision. The results are `blocked` in `formalization.yaml` until `/lml:formalize-paper decide`.

The Lean checks are in `Koning2026Axioms/Kon2026b/Counterexamples.lean`. Each lemma there negates the
frozen statement at one instance, and gives `False` from the frozen declaration (checked in a scratch
file); they use no `sorry` and only the standard axioms.

## Theorem 4: measurability of the valid indices

- **Statement:** `Koning2026Axioms.theorem_4`, as frozen at the end of phase 1.
- **Problem:** the paper assumes, in the first footnote of its Section 5, that for every jointly
  measurable family `(e_t)` of decision variables the set of the `t` such that `e_t` is valid is
  measurable. The Lean axioms do not, and they do not imply that the loss can be chosen measurable.
  The first part of the statement is false.
- **Evidence:** `Koning2026Axioms.not_forall_exists_measurable_loss`. Let `s` be an analytic subset of
  `ℕ → ℕ` that is not a Borel set, and `L` be `0` on `s` and `∞` outside. As `L` is measurable up to
  null sets for every probability measure, `V = {μ | ∫⁻ L ∂μ ≤ 1}` satisfies `SelectsValid`,
  `SelectsInvalid` and `StableInvalidity`. A measurable loss `L'` for `V` would give
  `s = {d | L' d ≤ 1}`, which is not measurable.
- **Suggested correction:** add to the axioms, on the left of the equivalence and in the hypotheses of
  the uniqueness part, that `{t | κ t ∈ V}` is measurable for every Markov kernel `κ : Kernel T D`.
  A measurable loss satisfies it. Another point to settle at the same time, not checked in Lean:
  `SelectsValid` and `SelectsInvalid` take the index `T` in `Type` while `D` is in any universe, and
  the paper's proof takes indices in `D` and `D × D`; `T` and `D` should be in the same universe.
- **Found:** round of 2026-12-12, on commit 2ffa174.
- **Decision:** pending.

## Corollary 3: measurability of the valid indices

- **Statement:** `Koning2026Axioms.corollary_3`, as frozen at the end of phase 1.
- **Problem:** the same as for Theorem 4, under every hypothesis.
- **Evidence:** `Koning2026Axioms.not_forall_exists_measurable_loss_family`, the counterexample of
  Theorem 4 with one hypothesis.
- **Suggested correction:** that of Theorem 4, for every `V P`.
- **Found:** round of 2026-12-12, on commit 2ffa174.
- **Decision:** pending.

## Proposition 7: measurability of the valid indices

- **Statement:** `Koning2026Axioms.proposition_7`, as frozen at the end of phase 1.
- **Problem:** the same as for Theorem 4. Calibration to classical testing does not help: it leaves
  the losses of the non-rejections free in `[0, 1)`, so they can be a non-measurable function of the
  level.
- **Evidence:** `Koning2026Axioms.not_forall_exists_measurable_distinct_loss`. Let `s ⊆ (0, 1)` be
  null-measurable for every finite measure and not measurable, `L(n_a)` be `1 / 2` on `s` and `0`
  outside, and `L(r_a) = (1 - (1 - a) L(n_a)) / a`. For `b ∉ s`, the mixture
  `b δ_{r_b} + (1 - b) δ_{n_a}` is valid exactly when `a ∉ s`, so a measurable loss would make `s`
  measurable.
- **Suggested correction:** that of Theorem 4. Here the decision space is in `Type`, so the
  universes agree.
- **Found:** round of 2026-12-12, on commit 2ffa174.
- **Decision:** pending.

## Proposition 8: auxiliary randomization

- **Statement:** `Koning2026Axioms.proposition_8`, as frozen at the end of phase 1.
- **Problem:** the paper enlarges the probability space silently by random variables that are
  independent of the data whenever randomization is needed (Section 2), and the proof of
  Proposition 8 uses it: it rejects more often with an independent Bernoulli variable. The Lean
  statement compares `e` with the evidence variables on `Ω` only, and is false when `Ω` has too
  little randomness.
- **Evidence:** `Koning2026Axioms.not_forall_existsUnique_loss_eq_zero`. On a space with one point,
  with `L(n_a) = a / 2`, evidence variables are constant and `r_α` is invalid. Every valid one has
  `Q(e = r_α) = 0`, hence is optimal, while no non-rejection has loss `0`.
- **Suggested correction:** let `e` be optimal among randomized evidence variables: in `hmax`, replace
  `e' : Ω → Bool × Ioo 0 1` by the Markov kernels `κ : Kernel Ω (Bool × Ioo 0 1)`, with expected loss
  `∫⁻ x, ∫⁻ d, L d ∂κ x ∂P ≤ 1` and power `∫⁻ x, κ x {(true, α)} ∂Q`. It needs no assumption on `Ω`.
- **Found:** round of 2026-12-12, on commit 2ffa174.
- **Decision:** pending.
