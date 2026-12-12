/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Expected-loss bounds satisfy the axioms

For a loss `L : D → [0, ∞]`, the notion of validity `{μ | ∫⁻ L ∂μ ≤ 1}` satisfies independent
selection (`SelectsValid`, `SelectsInvalid`) and stability of invalidity (`StableInvalidity`): the
expected loss of a mixture is the mean of the expected losses, and an invalid law `μ` enters a
valid mixture with probability at most `(∫⁻ L ∂μ)⁻¹ < 1`. This is the converse part of Theorem 4 of
[Kon26b]. It does not need `L` to be measurable: measurability up to null sets, for every
probability measure, is enough. For a measurable `L`, the sets of valid indices are also measurable
(`MeasurableValidity`).

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Koning2026Axioms

variable {D : Type*} [MeasurableSpace D] {L : D → ℝ≥0∞}

/-- A mixture of laws with expected loss at most `1` has expected loss at most `1`. -/
lemma selectsValid_lintegral_le_one
    (hL : ∀ μ : Measure D, IsProbabilityMeasure μ → AEMeasurable L μ) :
    SelectsValid {μ | ∫⁻ d, L d ∂μ ≤ 1} := by
  intro T _ ρ κ _ _ h
  rw [mem_ofPred_eq, Measure.lintegral_bind κ.aemeasurable (hL _ inferInstance)]
  exact (lintegral_mono fun t ↦ h t).trans (by simp)

/-- A mixture of laws with expected loss more than `1` has expected loss more than `1`. -/
lemma selectsInvalid_lintegral_le_one
    (hL : ∀ μ : Measure D, IsProbabilityMeasure μ → AEMeasurable L μ) :
    SelectsInvalid {μ | ∫⁻ d, L d ∂μ ≤ 1} := by
  intro T _ ρ κ _ _ h hle
  have hL' : AEMeasurable L (κ ∘ₘ ρ) := hL _ inferInstance
  rw [mem_ofPred_eq, Measure.lintegral_bind κ.aemeasurable hL'] at hle
  have hlt (t : T) : 1 < ∫⁻ d, L d ∂κ t := not_le.1 (h t)
  -- The expected losses of the components are at least `1` with mean at most `1`, hence `1`.
  have hae : (fun _ ↦ 1) =ᵐ[ρ] fun t ↦ ∫⁻ d, L d ∂κ t := by
    refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun t ↦ (hlt t).le) (by simp) ?_
      (by simpa using hle)
    exact (Measure.aemeasurable_lintegral (m := ρ.map κ) hL').comp_aemeasurable κ.aemeasurable
  obtain ⟨t, ht⟩ := hae.exists
  exact (hlt t).ne ht

/-- A law with expected loss more than `1` enters a mixture with expected loss at most `1` with
probability at most the inverse of its expected loss. -/
lemma stableInvalidity_lintegral_le_one (L : D → ℝ≥0∞) :
    StableInvalidity {μ | ∫⁻ d, L d ∂μ ≤ 1} := by
  intro μ _ hμ
  refine lt_of_le_of_lt (iSup_le fun q ↦ iSup_le fun _ ↦ iSup_le ?_)
    (ENNReal.inv_lt_one.2 (not_le.1 hμ))
  rintro ⟨ν, -, h⟩
  rw [mem_ofPred_eq, lintegral_add_measure, lintegral_smul_measure] at h
  exact ENNReal.le_inv_iff_mul_le.2 (le_self_add.trans h)

/-- The indices whose law has expected loss at most `1` form a measurable set. -/
lemma measurableValidity_lintegral_le_one (hL : Measurable L) :
    MeasurableValidity {μ | ∫⁻ d, L d ∂μ ≤ 1} :=
  fun _ _ _ _ ↦ measurableSet_le hL.lintegral_kernel measurable_const

/-- **Expected-loss bounds satisfy the axioms**: a notion of validity that is given on the laws by
`∫⁻ L ∂μ ≤ 1`, for a measurable loss `L`, satisfies independent selection, stability of invalidity
and the measurability of the valid indices. One direction of the first part of
[Kon26b, Theorem 4]. -/
lemma axioms_of_forall_mem_iff_lintegral_le_one {V : Set (Measure D)} (hL : Measurable L)
    (hV : ∀ μ : Measure D, IsProbabilityMeasure μ → (μ ∈ V ↔ ∫⁻ d, L d ∂μ ≤ 1)) :
    SelectsValid V ∧ SelectsInvalid V ∧ StableInvalidity V ∧ MeasurableValidity V := by
  have hL' (μ : Measure D) (_ : IsProbabilityMeasure μ) : AEMeasurable L μ := hL.aemeasurable
  refine ⟨fun T _ ρ κ _ _ h ↦ ?_, fun T _ ρ κ _ _ h ↦ ?_, fun μ _ hμ ↦ ?_, fun T _ κ _ ↦ ?_⟩
  · exact (hV _ inferInstance).2 (selectsValid_lintegral_le_one hL' T ρ κ inferInstance
      inferInstance fun t ↦ (hV _ inferInstance).1 (h t))
  · exact fun hmem ↦ selectsInvalid_lintegral_le_one hL' T ρ κ inferInstance inferInstance
      (fun t ht ↦ h t ((hV _ inferInstance).2 ht)) ((hV _ inferInstance).1 hmem)
  · refine lt_of_le_of_lt ?_ (stableInvalidity_lintegral_le_one L μ inferInstance
      fun h ↦ hμ ((hV _ inferInstance).2 h))
    refine iSup₂_mono fun q hq ↦ iSup_mono' fun ⟨ν, hν, h⟩ ↦ ⟨⟨ν, hν, ?_⟩, le_rfl⟩
    have hprob : IsProbabilityMeasure (q • μ + (1 - q) • ν) := ⟨by simp [hq]⟩
    exact (hV _ hprob).1 h
  · convert measurableValidity_lintegral_le_one hL T κ inferInstance using 1
    ext t
    exact hV _ inferInstance

/-- **Calibration on matched pairs**: for a loss on distinct non-rejections with
`(1 - a) L(n_a) + a L(r_a) = 1` and `L(n_a) < 1`, a level `a` test has expected loss at most `1`
exactly when it rejects with probability at most `a`. -/
lemma lintegral_le_one_iff_measure_le {L : Bool × Ioo (0 : ℝ) 1 → ℝ≥0∞} {a : Ioo (0 : ℝ) 1}
    (hfin : L (true, a) ≠ ⊤) (hlt : L (false, a) < 1)
    (hcal : ENNReal.ofReal (1 - a) * L (false, a) + ENNReal.ofReal a * L (true, a) = 1)
    {μ : Measure (Bool × Ioo (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : μ {(false, a), (true, a)}ᶜ = 0) :
    ∫⁻ d, L d ∂μ ≤ 1 ↔ μ {(true, a)} ≤ ENNReal.ofReal a := by
  obtain ⟨ha0, ha1⟩ := a.property
  have hne : ((false, a) : Bool × Ioo (0 : ℝ) 1) ∉ ({(true, a)} : Set _) := by simp
  have hsum : μ {(false, a)} + μ {(true, a)} = 1 := by
    rw [← measure_union (disjoint_singleton_left.2 hne) (measurableSet_singleton _),
      singleton_union]
    exact (prob_compl_eq_zero_iff (by measurability)).1 hμ
  have hint : ∫⁻ d, L d ∂μ = L (false, a) * μ {(false, a)} + L (true, a) * μ {(true, a)} := by
    have h := Measure.restrict_eq_self_of_ae_mem (μ := μ) (s := {(false, a), (true, a)}) hμ
    conv_lhs => rw [← h]
    rw [lintegral_insert hne, lintegral_singleton]
  -- Everything is finite: compute in `ℝ`.
  obtain ⟨x, hx⟩ : ∃ x : ℝ≥0, (x : ℝ≥0∞) = L (false, a) := ⟨_, ENNReal.coe_toNNReal hlt.ne_top⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ≥0, (y : ℝ≥0∞) = L (true, a) := ⟨_, ENNReal.coe_toNNReal hfin⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ≥0, (p : ℝ≥0∞) = μ {(true, a)} :=
    ⟨_, ENNReal.coe_toNNReal (measure_ne_top μ _)⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0, (q : ℝ≥0∞) = μ {(false, a)} :=
    ⟨_, ENNReal.coe_toNNReal (measure_ne_top μ _)⟩
  rw [hint, ← hx, ← hy, ← hp, ← hq, ENNReal.ofReal]
  rw [← hx, ← hy, ENNReal.ofReal, ENNReal.ofReal] at hcal
  rw [← hp, ← hq] at hsum
  rw [← hx] at hlt
  norm_cast at hcal hsum hlt ⊢
  simp only [← NNReal.coe_inj, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, NNReal.coe_add,
    NNReal.coe_mul, NNReal.coe_one, Real.coe_toNNReal _ ha0.le,
    Real.coe_toNNReal _ (sub_nonneg.2 ha1.le)] at hcal hsum hlt ⊢
  have key : (a : ℝ) * (x * q + y * p - 1) = (1 - x) * (p - a) := by
    linear_combination (p : ℝ) * hcal + (a : ℝ) * x * hsum
  constructor <;> intro h <;> nlinarith

end Koning2026Axioms
