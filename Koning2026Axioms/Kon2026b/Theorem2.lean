/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.BinaryRepresentation

/-!
# Theorem 2: e-validity

A notion of validity of evidence variables that extends classical testing and is stable under
independent selection [Kon26b, Axioms E1–E3] is e-validity: a law `μ` on the evidence space is
valid exactly when `E[L(e)] = ∫ x dμ ≤ 1`, with the decisions represented by their e-values
[Kon26b, Theorem 2].

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **E-validity** [Kon26b, Theorem 2]. -/
theorem theorem_2 {V : Set (Measure ℝ≥0∞)} (hcal : ExtendsClassicalTesting V)
    (hvalid : SelectsValid V) (hinvalid : SelectsInvalid V) {μ : Measure ℝ≥0∞}
    [IsProbabilityMeasure μ] (hμ : μ evidenceValuesᶜ = 0) :
    μ ∈ V ↔ ∫⁻ x, x ∂μ ≤ 1 := by
  refine ⟨fun hμV ↦ ?_, fun h ↦ ?_⟩
  · by_contra h
    obtain ⟨ν, κ, hν, hκ, hbin, hκa, rfl⟩ := exists_comp_eq_of_one_lt_lintegral hμ (not_le.1 h)
    exact hinvalid _ ν κ hν hκ
      (fun a ↦ fun ha ↦ ((hcal a a.property _ inferInstance (hbin a)).1 ha).not_gt (hκa a)) hμV
  · obtain ⟨ν, κ, hν, hκ, hbin, hκa, rfl⟩ := exists_comp_eq_of_lintegral_le_one hμ h
    exact hvalid _ ν κ hν hκ fun a ↦ (hcal a a.property _ inferInstance (hbin a)).2 (hκa a)

end Koning2026Axioms
