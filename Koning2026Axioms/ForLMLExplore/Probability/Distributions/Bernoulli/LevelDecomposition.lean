/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Statlib.ForMathlib.Probability.Distributions.Bernoulli

import LMLExplore.MeasureTheory.Measure.WithDensity

/-!
# Sub-probability measures as mixtures of laws on two points, with a level

Let `μ` be a measure with mass at most `1` on `𝓧`, and `a : 𝓧 → [0, 1]` a level at each point. The
measure is the part of a probability measure `ν` that is kept with probability `q x` at each `x`,
`μ = ν.withDensity q`, in many ways. This file shows that `∫⁻ x, (a x)⁻¹ ∂μ` decides how `q`
compares with the level: one can choose `q ≤ a` everywhere if the integral is at most `1`, and
`a < q` everywhere if it is more than `1`, and only then.

As a consequence, the law of a variable that is sent to a fixed point `y` with the missing mass of
`μ` is a mixture of laws on two points `Ber(f x, y, q x)`, all with `q x ≤ a x` or all with
`a x < q x`. For the law of an e-value, with `y = 0` and `a x = (f x)⁻¹`, these are laws of tests
that reject with probability at most their level, or all with more than their level.

## Main statements

* `MeasureTheory.lintegral_inv_le_one_iff_exists_withDensity_eq`: `∫⁻ x, (a x)⁻¹ ∂μ ≤ 1` exactly
  when `μ = ν.withDensity q` for a probability measure `ν` and some `q ≤ a`.
* `MeasureTheory.one_lt_lintegral_inv_iff_exists_withDensity_eq`: for `a < 1` and `μ` with mass at
  most `1`, `1 < ∫⁻ x, (a x)⁻¹ ∂μ` exactly when `μ = ν.withDensity q` for a probability measure `ν`
  and some `q` with `a < q ≤ 1`.
* `MeasureTheory.exists_lintegral_eq_one_of_one_lt_lintegral`: for `g > 1` with
  `1 < ∫⁻ x, g x ∂μ`, a density `r` with `1 ≤ r < g` and integral `1`.
* `ProbabilityTheory.bind_bernoulliMeasure`: the mixture of the laws `Ber(f x, y, q x)` over
  `x ∼ ν` is the image by `f` of `ν.withDensity q`, with the missing mass at `y`.
* `ProbabilityTheory.exists_bind_bernoulliMeasure_eq_of_lintegral_inv_le_one`,
  `ProbabilityTheory.exists_bind_bernoulliMeasure_eq_of_one_lt_lintegral_inv`: the representation
  by laws on two points.

## Implementation notes

For the factorization above the level, [Kon26b] takes `q = a + t (1 - a)`, with `t` given by the
intermediate value theorem. Here the inverse density `q⁻¹` is a convex combination of `1` and of a
truncation of `a⁻¹`: its integral is affine in the weight, so that the weight is explicit.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7: Lemma 1.
-/

public section

open MeasureTheory unitInterval
open scoped ENNReal

namespace MeasureTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {μ : Measure 𝓧} {a : 𝓧 → ℝ≥0∞}

/-- **Factorization of a measure below a level** [Kon26b, Lemma 1]: `∫⁻ x, (a x)⁻¹ ∂μ ≤ 1` exactly
when `μ` has a density `q ≤ a` with respect to a probability measure. -/
lemma lintegral_inv_le_one_iff_exists_withDensity_eq [Nonempty 𝓧] (ha : Measurable a)
    (ha_top : ∀ᵐ x ∂μ, a x ≠ ∞) :
    ∫⁻ x, (a x)⁻¹ ∂μ ≤ 1 ↔ ∃ (ν : Measure 𝓧) (q : 𝓧 → ℝ≥0∞), IsProbabilityMeasure ν ∧
      Measurable q ∧ (∀ x, q x ≤ a x) ∧ ν.withDensity q = μ := by
  constructor
  · intro h
    set m := ∫⁻ x, (a x)⁻¹ ∂μ with hm
    rcases eq_or_ne m 0 with hm0 | hm0
    · -- The level is infinite almost everywhere, hence `μ = 0`.
      have hμ : μ = 0 := by
        rw [hm, lintegral_eq_zero_iff ha.fun_inv] at hm0
        rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
        filter_upwards [hm0, ha_top] with x hx hx' using hx' (ENNReal.inv_eq_zero.1 hx)
      exact ⟨.dirac (Classical.arbitrary 𝓧), 0, inferInstance, measurable_zero, by simp,
        by simp [hμ]⟩
    · have hm_top : m ≠ ∞ := (h.trans_lt ENNReal.one_lt_top).ne
      refine ⟨μ.withDensity fun x ↦ m⁻¹ * (a x)⁻¹, fun x ↦ (m⁻¹ * (a x)⁻¹)⁻¹, ⟨?_⟩, by fun_prop,
        fun x ↦ ENNReal.inv_le_iff_inv_le.1 (le_mul_of_one_le_left' (ENNReal.one_le_inv.2 h)),
        withDensity_inv_same (by fun_prop) ?_ ?_⟩
      · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          lintegral_const_mul _ ha.fun_inv, ENNReal.inv_mul_cancel hm0 hm_top]
      · filter_upwards [ha_top] with x hx
        exact mul_ne_zero (ENNReal.inv_ne_zero.2 hm_top) (ENNReal.inv_ne_zero.2 hx)
      · filter_upwards [ae_lt_top ha.fun_inv hm_top] with x hx
        exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hm0) hx.ne
  · rintro ⟨ν, q, _, hq, hqa, rfl⟩
    rw [lintegral_withDensity_eq_lintegral_mul _ hq ha.fun_inv]
    calc ∫⁻ x, q x * (a x)⁻¹ ∂ν ≤ ∫⁻ _, 1 ∂ν :=
          lintegral_mono fun x ↦ ENNReal.div_le_of_le_mul (by simpa using hqa x)
      _ = 1 := by simp

/-- For a measure `μ` with mass at most `1` and a function `g > 1` with `1 < ∫⁻ x, g x ∂μ`, there is
a density `r` with `1 ≤ r < g` and integral `1`: a convex combination of `1` and of a truncation of
`g`. The integral of `g` may be infinite. -/
lemma exists_lintegral_eq_one_of_one_lt_lintegral {g : 𝓧 → ℝ≥0∞} (hg : Measurable g)
    (hg_one : ∀ x, 1 < g x) (hμ : μ Set.univ ≤ 1) (h : 1 < ∫⁻ x, g x ∂μ) :
    ∃ r : 𝓧 → ℝ≥0∞, Measurable r ∧ (∀ x, 1 ≤ r x) ∧ (∀ x, r x < g x) ∧ ∫⁻ x, r x ∂μ = 1 := by
  -- A truncation `b` of `g` with `1 < ∫⁻ x, b x ∂μ < ∞`.
  obtain ⟨b, hb, hb_one, hbg, hb_fin, hb_top, hb_lt⟩ : ∃ b : 𝓧 → ℝ≥0∞, Measurable b ∧
      (∀ x, 1 ≤ b x) ∧ (∀ x, b x ≤ g x) ∧ (∀ x, b x ≠ ∞) ∧ ∫⁻ x, b x ∂μ ≠ ∞ ∧
        1 < ∫⁻ x, b x ∂μ := by
    have h_sup : ∫⁻ x, g x ∂μ = ⨆ n : ℕ, ∫⁻ x, g x ⊓ n ∂μ := by
      rw [← lintegral_iSup (fun n ↦ hg.min measurable_const)
        fun n k hnk x ↦ inf_le_inf_left _ (Nat.cast_le.2 hnk)]
      simp_rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 (h_sup ▸ h)
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    refine ⟨fun x ↦ g x ⊓ n, hg.min measurable_const,
      fun x ↦ le_inf (hg_one x).le (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn0)),
      fun x ↦ inf_le_left, fun x ↦ ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) inf_le_right,
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) ?_, hn⟩
    calc ∫⁻ x, g x ⊓ n ∂μ ≤ ∫⁻ _, n ∂μ := lintegral_mono fun x ↦ inf_le_right
      _ = n * μ Set.univ := lintegral_const _
      _ ≤ n := mul_le_of_le_one_right' hμ
  -- The weights of the convex combination are proportional to `u` and `v`.
  obtain ⟨u, hu⟩ : ∃ u, ∫⁻ x, b x ∂μ = 1 + u := exists_add_of_le hb_lt.le
  obtain ⟨v, hv⟩ : ∃ v, 1 = μ Set.univ + v := exists_add_of_le hμ
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [hu] at hb_lt
  have hu_top : u ≠ ∞ := (ENNReal.add_ne_top.1 (hu ▸ hb_top)).2
  have hv_top : v ≠ ∞ := (ENNReal.add_ne_top.1 (hv ▸ ENNReal.one_ne_top)).2
  have huv0 : u + v ≠ 0 := by simp [hu0]
  have huv_top : u + v ≠ ∞ := ENNReal.add_ne_top.2 ⟨hu_top, hv_top⟩
  refine ⟨fun x ↦ (u + v * b x) / (u + v), by fun_prop, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · rw [ENNReal.le_div_iff_mul_le (.inl huv0) (.inl huv_top), one_mul]
    gcongr
    exact le_mul_of_one_le_right' (hb_one x)
  · rw [ENNReal.div_lt_iff (.inl huv0) (.inl huv_top), mul_add, mul_comm (g x) u,
      mul_comm (g x) v]
    refine ENNReal.add_lt_add_of_lt_of_le (ENNReal.mul_ne_top hv_top (hb_fin x)) ?_ ?_
    · simpa using ENNReal.mul_lt_mul_right hu0 hu_top (hg_one x)
    · gcongr
      exact hbg x
  · have h_num : ∫⁻ x, (u + v * b x) ∂μ = u + v := by
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ hb, hu]
      calc u * μ Set.univ + v * (1 + u) = u * (μ Set.univ + v) + v := by ring
        _ = u + v := by rw [← hv, mul_one]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ (by fun_prop), h_num, ENNReal.mul_inv_cancel huv0 huv_top]

/-- **Factorization of a measure above a level** [Kon26b, Lemma 1]: for a measure `μ` with mass at
most `1` and a level `a < 1`, `1 < ∫⁻ x, (a x)⁻¹ ∂μ` exactly when `μ` has a density `q` with
`a < q ≤ 1` with respect to a probability measure. The integral may be infinite. -/
lemma one_lt_lintegral_inv_iff_exists_withDensity_eq (ha : Measurable a) (ha_one : ∀ x, a x < 1)
    (hμ : μ Set.univ ≤ 1) :
    1 < ∫⁻ x, (a x)⁻¹ ∂μ ↔ ∃ (ν : Measure 𝓧) (q : 𝓧 → ℝ≥0∞), IsProbabilityMeasure ν ∧
      Measurable q ∧ (∀ x, a x < q x) ∧ (∀ x, q x ≤ 1) ∧ ν.withDensity q = μ := by
  constructor
  · intro h
    obtain ⟨r, hr, hr_one, hr_lt, hr_int⟩ := exists_lintegral_eq_one_of_one_lt_lintegral ha.fun_inv
      (fun x ↦ ENNReal.one_lt_inv.2 (ha_one x)) hμ h
    refine ⟨μ.withDensity r, fun x ↦ (r x)⁻¹, ⟨by simpa using hr_int⟩, hr.fun_inv,
      fun x ↦ ENNReal.lt_inv_iff_lt_inv.1 (hr_lt x), fun x ↦ ENNReal.inv_le_one.2 (hr_one x),
      withDensity_inv_same hr (ae_of_all _ fun x ↦ (zero_lt_one.trans_le (hr_one x)).ne')
        (ae_of_all _ fun x ↦ (hr_lt x).ne_top)⟩
  · rintro ⟨ν, q, _, hq, hqa, -, rfl⟩
    rw [lintegral_withDensity_eq_lintegral_mul _ hq ha.fun_inv]
    have h : ∫⁻ _, 1 ∂ν < ∫⁻ x, q x * (a x)⁻¹ ∂ν := by
      refine lintegral_strict_mono (NeZero.ne ν) (hq.mul ha.fun_inv).aemeasurable (by simp)
        (ae_of_all _ fun x ↦ ?_)
      rw [← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (.inr ENNReal.one_ne_top)
        (.inr one_ne_zero), one_mul]
      exact hqa x
    simpa using h

end MeasureTheory

namespace ProbabilityTheory

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨} {f g : 𝓧 → 𝓨} {q : 𝓧 → I}

/-- The law on two points `Ber(f x, g x, q x)` depends measurably on `x`. -/
@[fun_prop]
lemma measurable_bernoulliMeasure (hf : Measurable f) (hg : Measurable g) (hq : Measurable q) :
    Measurable fun x ↦ Ber(f x, g x, q x) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [bernoulliMeasure_apply _ hs]
  refine .ite (hf hs) (.ite (hg hs) ?_ ?_) (.ite (hg hs) ?_ ?_) <;> fun_prop

/-- **A mixture of laws on two points with one fixed point**: for a probability measure `ν`, the
mixture of the laws `Ber(f x, y, q x)` over `x ∼ ν` is the image by `f` of the measure with density
`q` with respect to `ν`, with the missing mass at `y`. -/
lemma bind_bernoulliMeasure (ν : Measure 𝓧) [IsProbabilityMeasure ν] (hf : Measurable f) (y : 𝓨)
    (hq : Measurable q) :
    (ν.bind fun x ↦ Ber(f x, y, q x)) = (ν.withDensity fun x ↦ ENNReal.ofReal (q x)).map f +
      (1 - ν.withDensity (fun x ↦ ENNReal.ofReal (q x)) Set.univ) • Measure.dirac y := by
  have h_univ : ∫⁻ x, ENNReal.ofReal (q x) ∂ν + ∫⁻ x, ENNReal.ofReal (1 - q x) ∂ν = 1 := by
    rw [← lintegral_add_left (by fun_prop)]
    have h (x : 𝓧) : ENNReal.ofReal (q x) + ENNReal.ofReal (1 - q x) = 1 := by
      rw [← ENNReal.ofReal_add (q x).property.1 (sub_nonneg.2 (q x).property.2),
        add_sub_cancel, ENNReal.ofReal_one]
    simp [h]
  have h_top : ∫⁻ x, ENNReal.ofReal (q x) ∂ν ≠ ∞ :=
    (ENNReal.add_ne_top.1 (h_univ ▸ ENNReal.one_ne_top)).1
  have h_meas : Measurable fun x ↦ Ber(f x, y, q x) := by fun_prop
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hφf : Measurable fun x ↦ φ (f x) := hφ.comp hf
  have h_left : ∫⁻ z, φ z ∂(ν.bind fun x ↦ Ber(f x, y, q x)) =
      ∫⁻ x, ENNReal.ofReal (q x) * φ (f x) ∂ν + (∫⁻ x, ENNReal.ofReal (1 - q x) ∂ν) * φ y := by
    rw [Measure.lintegral_bind h_meas.aemeasurable hφ.aemeasurable]
    simp_rw [lintegral_bernoulliMeasure' _ _ _ hφ]
    rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ (by fun_prop)]
  rw [h_left, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hφ,
    lintegral_map hφ hf, withDensity_apply_univ, ← h_univ, ENNReal.add_sub_cancel_left h_top,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hφf]
  simp only [Pi.mul_apply, smul_eq_mul]

/-- A measurable function with values in `[0, 1] ⊆ [0, ∞]` is a measurable function to the unit
interval. -/
lemma exists_measurable_ofReal_unitInterval_eq {q : 𝓧 → ℝ≥0∞} (hq : Measurable q)
    (hq_one : ∀ x, q x ≤ 1) :
    ∃ p : 𝓧 → I, Measurable p ∧ ∀ x, ENNReal.ofReal (p x) = q x :=
  ⟨fun x ↦ ⟨(q x).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq_one x)⟩, by fun_prop,
    fun x ↦ ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hq_one x))⟩

/-- **Representation of a law by laws on two points below a level** [Kon26b, Lemma 1]: if
`∫⁻ x, (a x)⁻¹ ∂μ ≤ 1` for a level `a ≤ 1`, then the image of `μ` by `f`, with the missing mass at
`y`, is a mixture of laws `Ber(f x, y, q x)` with `q x ≤ a x`. -/
lemma exists_bind_bernoulliMeasure_eq_of_lintegral_inv_le_one [Nonempty 𝓧] {μ : Measure 𝓧}
    {a : 𝓧 → ℝ≥0∞} (ha : Measurable a) (ha_one : ∀ x, a x ≤ 1) (h : ∫⁻ x, (a x)⁻¹ ∂μ ≤ 1)
    (hf : Measurable f) (y : 𝓨) :
    ∃ (ν : Measure 𝓧) (q : 𝓧 → I), IsProbabilityMeasure ν ∧ Measurable q ∧
      (∀ x, ENNReal.ofReal (q x) ≤ a x) ∧
        (ν.bind fun x ↦ Ber(f x, y, q x)) = μ.map f + (1 - μ Set.univ) • Measure.dirac y := by
  obtain ⟨ν, q, hν, hq, hqa, rfl⟩ := (lintegral_inv_le_one_iff_exists_withDensity_eq ha
    (ae_of_all _ fun x ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (ha_one x))).1 h
  obtain ⟨p, hp, hpq⟩ := exists_measurable_ofReal_unitInterval_eq hq
    fun x ↦ (hqa x).trans (ha_one x)
  refine ⟨ν, p, hν, hp, fun x ↦ (hpq x).trans_le (hqa x), ?_⟩
  simp_rw [bind_bernoulliMeasure ν hf y hp, hpq]

/-- **Representation of a law by laws on two points above a level** [Kon26b, Lemma 1]: if
`1 < ∫⁻ x, (a x)⁻¹ ∂μ` for a level `a < 1` and a measure `μ` with mass at most `1`, then the image
of `μ` by `f`, with the missing mass at `y`, is a mixture of laws `Ber(f x, y, q x)` with
`a x < q x`. -/
lemma exists_bind_bernoulliMeasure_eq_of_one_lt_lintegral_inv {μ : Measure 𝓧}
    {a : 𝓧 → ℝ≥0∞} (ha : Measurable a) (ha_one : ∀ x, a x < 1) (hμ : μ Set.univ ≤ 1)
    (h : 1 < ∫⁻ x, (a x)⁻¹ ∂μ) (hf : Measurable f) (y : 𝓨) :
    ∃ (ν : Measure 𝓧) (q : 𝓧 → I), IsProbabilityMeasure ν ∧ Measurable q ∧
      (∀ x, a x < ENNReal.ofReal (q x)) ∧
        (ν.bind fun x ↦ Ber(f x, y, q x)) = μ.map f + (1 - μ Set.univ) • Measure.dirac y := by
  obtain ⟨ν, q, hν, hq, hqa, hq_one, rfl⟩ :=
    (one_lt_lintegral_inv_iff_exists_withDensity_eq ha ha_one hμ).1 h
  obtain ⟨p, hp, hpq⟩ := exists_measurable_ofReal_unitInterval_eq hq hq_one
  refine ⟨ν, p, hν, hp, fun x ↦ (hqa x).trans_eq (hpq x).symm, ?_⟩
  simp_rw [bind_bernoulliMeasure ν hf y hp, hpq]

end ProbabilityTheory
