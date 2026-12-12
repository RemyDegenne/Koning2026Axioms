/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.BinaryRepresentation

/-!
# Theorem 1: validity at data-dependent levels

Testing at a random level `α̃` gives a decision whose law is a law on the evidence space. Validity
at data-dependent levels that satisfies law invariance, extends classical testing and is stable
under independent selection of the level [Kon26b, Axioms 1–3] is exactly the expected size
distortion `E[P(φ(α̃) = r_α̃ | α̃) / α̃] ≤ 1`, which is the expected e-value `∫ x dμ ≤ 1` of the
law `μ` of the decision; and this criterion satisfies the axioms [Kon26b, Theorem 1].

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- E-validity extends classical testing: one half of the last claim of [Kon26b, Theorem 1]. -/
lemma extendsClassicalTesting_lintegral_le_one :
    ExtendsClassicalTesting {μ | ∫⁻ x, x ∂μ ≤ 1} :=
  fun _ ha _ _ hμ ↦ lintegral_le_one_iff_of_isBinaryTestLaw ha hμ

/-- E-validity is stable under independent selection of the level: the other half of the last claim
of [Kon26b, Theorem 1]. It holds for every mixture, of tests or not. -/
lemma selectsLevel_lintegral_le_one : SelectsLevel {μ | ∫⁻ x, x ∂μ ≤ 1} := by
  intro ρ κ _ _ _ _
  have h_comp : ∫⁻ x, x ∂(κ ∘ₘ ρ) = ∫⁻ a, ∫⁻ x, x ∂κ a ∂ρ :=
    Measure.lintegral_bind κ.aemeasurable aemeasurable_id
  have h_one : ∫⁻ _, 1 ∂ρ = 1 := by simp
  simp only [mem_ofPred_eq, not_le, h_comp]
  refine ⟨fun h ↦ (lintegral_mono_ae h).trans_eq h_one, fun h ↦ h_one.symm.trans_lt ?_⟩
  exact lintegral_strict_mono (NeZero.ne ρ) measurable_id.lintegral_kernel.aemeasurable
    (by simp) h

/-- **Validity at data-dependent levels** [Kon26b, Theorem 1]: the expected size distortion is the
unique notion of validity that satisfies the axioms. -/
theorem theorem_1 :
    (ExtendsClassicalTesting {μ | ∫⁻ x, x ∂μ ≤ 1} ∧ SelectsLevel {μ | ∫⁻ x, x ∂μ ≤ 1}) ∧
      ∀ V : Set (Measure ℝ≥0∞), ExtendsClassicalTesting V → SelectsLevel V →
        ∀ μ : Measure ℝ≥0∞, IsProbabilityMeasure μ → μ evidenceValuesᶜ = 0 →
          (μ ∈ V ↔ ∫⁻ x, x ∂μ ≤ 1) := by
  refine ⟨⟨extendsClassicalTesting_lintegral_le_one, selectsLevel_lintegral_le_one⟩,
    fun V hcal hsel μ _ hμ ↦ ⟨fun hμV ↦ ?_, fun h ↦ ?_⟩⟩
  · by_contra h
    obtain ⟨ρ, κ, hρ, hκ, hρ0, hκa, rfl⟩ := exists_comp_real_eq_of_one_lt_lintegral hμ (not_le.1 h)
    refine (hsel ρ κ hρ hκ hρ0 fun a ha ↦ (hκa a ha).1).2 ?_ hμV
    filter_upwards [hρ0] with a ha haV
    exact ((hcal a ha _ inferInstance (hκa a ha).1).1 haV).not_gt (hκa a ha).2
  · obtain ⟨ρ, κ, hρ, hκ, hρ0, hκa, rfl⟩ := exists_comp_real_eq_of_lintegral_le_one hμ h
    refine (hsel ρ κ hρ hκ hρ0 fun a ha ↦ (hκa a ha).1).1 ?_
    filter_upwards [hρ0] with a ha using (hcal a ha _ inferInstance (hκa a ha).1).2 (hκa a ha).2

end Koning2026Axioms
