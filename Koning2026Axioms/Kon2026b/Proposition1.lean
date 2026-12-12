/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.BinaryRepresentation

/-!
# Proposition 1: the gap between p-validity and e-validity

Every law on the evidence space that is p-valid but not e-valid is a mixture, over an
independently drawn level, of the laws of classically invalid level `a` tests
[Kon26b, Proposition 1]. The proof does not use p-validity: every law that is not e-valid is such a
mixture, see `Koning2026Axioms.exists_comp_real_eq_of_one_lt_lintegral`. P-validity makes the
statement a comparison of the two notions.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **P-valid but e-invalid laws are mixtures of invalid tests** [Kon26b, Proposition 1]. -/
theorem proposition_1 {μ : Measure ℝ≥0∞} [IsProbabilityMeasure μ] (hμ : μ evidenceValuesᶜ = 0)
    (hp : ∀ a ∈ Ioo (0 : ℝ) 1, μ {x | ENNReal.ofReal a⁻¹ ≤ x} ≤ ENNReal.ofReal a)
    (he : 1 < ∫⁻ x, x ∂μ) :
    ∃ (ρ : Measure ℝ) (κ : Kernel ℝ ℝ≥0∞), IsProbabilityMeasure ρ ∧ IsMarkovKernel κ ∧
      ρ (Ioo 0 1)ᶜ = 0 ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, IsBinaryTestLaw (κ a) a ∧ ENNReal.ofReal a < κ a {ENNReal.ofReal a⁻¹}) ∧
      μ = κ ∘ₘ ρ := by
  obtain ⟨ρ, κ, hρ, hκ, hρ0, hκa, rfl⟩ := exists_comp_real_eq_of_one_lt_lintegral hμ he
  exact ⟨ρ, κ, hρ, hκ, hρ0, hκa, rfl⟩

end Koning2026Axioms
