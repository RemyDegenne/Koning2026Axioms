/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Proposition 7: distinct non-rejections

On the evidence space of non-rejections `n_α = (false, α)` and rejections `r_α = (true, α)` at the
levels `α ∈ (0, 1)`, a notion of validity calibrated to classical `{n_α, r_α}`-valued tests and
satisfying the axioms of Theorem 4 is exactly an expected-loss bound with a finite loss `L` such
that `inf_α L(n_α) = 0`, `L(n_α) < 1` and `(1 - α) L(n_α) + α L(r_α) = 1`
[Kon26b, Proposition 7]. As in Theorem 4, the axioms include the measurability of the valid indices,
`MeasurableValidity`, which the paper assumes as a convention. The calibration does not imply it
(`not_forall_exists_measurable_distinct_loss`).

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **Distinct non-rejections** [Kon26b, Proposition 7]. The measurability of the valid indices, a
convention of the paper, is one of the axioms. -/
theorem proposition_7 (V : Set (Measure (Bool × Ioo (0 : ℝ) 1))) :
    ((∀ a : Ioo (0 : ℝ) 1, ∀ μ : Measure (Bool × Ioo (0 : ℝ) 1), IsProbabilityMeasure μ →
        μ {(false, a), (true, a)}ᶜ = 0 → (μ ∈ V ↔ μ {(true, a)} ≤ ENNReal.ofReal a)) ∧
      SelectsValid V ∧ SelectsInvalid V ∧ StableInvalidity V ∧ MeasurableValidity V) ↔
    ∃ L : Bool × Ioo (0 : ℝ) 1 → ℝ≥0∞, Measurable L ∧ (∀ d, L d ≠ ⊤) ∧
      (∀ μ : Measure (Bool × Ioo (0 : ℝ) 1), IsProbabilityMeasure μ →
        (μ ∈ V ↔ ∫⁻ d, L d ∂μ ≤ 1)) ∧
      ⨅ a, L (false, a) = 0 ∧
      ∀ a : Ioo (0 : ℝ) 1, L (false, a) < 1 ∧
        ENNReal.ofReal (1 - a) * L (false, a) + ENNReal.ofReal a * L (true, a) = 1 := by
  sorry

end Koning2026Axioms
