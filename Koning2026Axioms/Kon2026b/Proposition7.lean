/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs
import Koning2026Axioms.Kon2026b.ExpectedLoss
import Koning2026Axioms.Kon2026b.Score
import Koning2026Axioms.Kon2026b.Theorem4
import Statlib.ForMathlib.Probability.Distributions.Bernoulli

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
open scoped ENNReal NNReal

namespace Koning2026Axioms

/-- If the mixture of weight `p` of the losses `y` of a rejection and `x` of a non-rejection is at
most `1` exactly when `p ≤ a`, then it is equal to `1` at `p = a`. -/
private lemma calibration_of_forall_iff {x y : ℝ≥0∞} {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (h : ∀ p : unitInterval,
      ENNReal.ofReal p * y + ENNReal.ofReal (1 - p) * x ≤ 1 ↔ (p : ℝ) ≤ a) :
    y ≠ ⊤ ∧ 1 < y ∧ x < 1 ∧ ENNReal.ofReal (1 - a) * x + ENNReal.ofReal a * y = 1 := by
  obtain ⟨ha0, ha1⟩ := ha
  have hx : x ≤ 1 := by simpa using (h 0).2 (by simpa using ha0.le)
  have hy : 1 < y := by
    by_contra! hy
    exact ha1.not_ge (by simpa using (h 1).1 (by simpa using hy))
  have hytop : y ≠ ⊤ := by
    rintro rfl
    have := (h ⟨a, ha0.le, ha1.le⟩).2 le_rfl
    simp [ENNReal.mul_top (ENNReal.ofReal_pos.2 ha0).ne'] at this
  lift y to ℝ≥0 using hytop
  lift x to ℝ≥0 using (hx.trans_lt ENNReal.one_lt_top).ne
  have hx' : (x : ℝ) ≤ 1 := by exact_mod_cast hx
  have hy' : (1 : ℝ) < y := by exact_mod_cast hy
  -- The same equivalence between real numbers.
  have hreal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
      ENNReal.ofReal p * y + ENNReal.ofReal (1 - p) * x = ENNReal.ofReal (p * y + (1 - p) * x) := by
    have hp1' := sub_nonneg.2 hp1
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hp0,
      ENNReal.ofReal_mul hp1', ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  have hiff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : p * y + (1 - p) * x ≤ 1 ↔ p ≤ a := by
    rw [← ENNReal.ofReal_le_one, ← hreal hp0 hp1]
    exact h ⟨p, hp0, hp1⟩
  -- The mixture of weight `p₀ = (1 - x) / (y - x)` is equal to `1`, hence `p₀ = a`.
  have hxy : 0 < (y : ℝ) - x := by linarith
  have hle := (hiff ha0.le ha1.le).2 le_rfl
  have hp0 : 0 ≤ (1 - (x : ℝ)) / (y - x) := div_nonneg (by linarith) hxy.le
  have hp1 : (1 - (x : ℝ)) / (y - x) ≤ 1 := (div_le_one hxy).2 (by linarith)
  have hp : (1 - (x : ℝ)) / (y - x) * (y - x) = 1 - x := div_mul_cancel₀ _ hxy.ne'
  have hpa := (hiff hp0 hp1).1 (by linarith)
  have heq : a * y + (1 - a) * (x : ℝ) = 1 := by nlinarith
  refine ⟨ENNReal.coe_ne_top, hy, ?_, ?_⟩
  · have : (x : ℝ) < 1 := by nlinarith
    exact_mod_cast this
  · rw [add_comm, hreal ha0.le ha1.le, heq, ENNReal.ofReal_one]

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
  constructor
  · rintro ⟨hcal, hvalid, hinvalid, hstab, hmeas⟩
    -- The laws of the level `a` tests, by probability of rejection.
    have hber (a : Ioo (0 : ℝ) 1) (p : unitInterval) : Ber((true, a), (false, a), p) ∈ V ↔
        (p : ℝ) ≤ a := by
      rw [hcal a _ inferInstance, bernoulliMeasure_apply_singleton_left (by simp),
        ENNReal.ofReal_le_ofReal_iff a.property.1.le]
      rw [bernoulliMeasure_def]
      simp
    -- The rejection at level `1 / 2` enters a valid mixture, and is invalid.
    let a₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    have hlt : maxValidMix V (Measure.dirac (true, a₀)) < 1 := by
      refine hstab _ inferInstance fun h ↦ ?_
      rw [← bernoulliMeasure_one _ (false, a₀), hber] at h
      norm_num [a₀] at h
    have hpos : 0 < maxValidMix V (Measure.dirac (true, a₀)) := by
      have h := (hber a₀ ⟨1 / 2, by norm_num, by norm_num⟩).2 le_rfl
      rw [bernoulliMeasure_def, ENNReal.smul_def, ENNReal.smul_def,
        unitInterval.coe_toNNReal_eq_ofReal, unitInterval.coe_toNNReal_symm_eq_ofReal,
        ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one] at h
      refine lt_of_lt_of_le ?_ (le_maxValidMix (ENNReal.ofReal_le_one.2 (by norm_num)) h)
      simp
    obtain ⟨L, ⟨hL, hinf, hV⟩, -⟩ :=
      (theorem_4 V).2 hvalid hinvalid hstab hmeas ⟨_, inferInstance, hpos, hlt⟩
    have hLa (a : Ioo (0 : ℝ) 1) := calibration_of_forall_iff a.property fun p ↦ by
      rw [← hber, hV _ inferInstance, lintegral_bernoulliMeasure' _ _ _ hL]
    refine ⟨L, hL, ?_, hV, ?_, fun a ↦ (hLa a).2.2⟩
    · rintro ⟨_ | _, a⟩
      exacts [(hLa a).2.2.1.ne_top, (hLa a).1]
    · -- The losses of the rejections are more than `1`, hence do not count in the infimum.
      refine le_antisymm (le_of_forall_gt fun ε hε ↦ ?_) bot_le
      obtain ⟨⟨_ | _, a⟩, ha⟩ := iInf_lt_iff.1 (hinf ▸ lt_min hε zero_lt_one)
      · exact (iInf_le _ a).trans_lt (ha.trans_le (min_le_left _ _))
      · exact absurd (ha.trans_le (min_le_right _ _)) (hLa a).2.1.not_gt
  · rintro ⟨L, hL, hfin, hV, -, hcal⟩
    refine ⟨fun a μ _ hμ ↦ ?_, axioms_of_forall_mem_iff_lintegral_le_one hL hV⟩
    rw [hV μ inferInstance, lintegral_le_one_iff_measure_le (hfin _) (hcal a).1 (hcal a).2 hμ]

end Koning2026Axioms
