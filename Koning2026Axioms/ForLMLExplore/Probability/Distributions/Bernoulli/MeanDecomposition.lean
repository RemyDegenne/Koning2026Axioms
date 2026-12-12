/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Measure.Prod
import Statlib.ForMathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Distributions.Bernoulli.Measurability

/-!
# Decomposition of a law into laws on two points with the same mean

Let `μ` be a probability measure on a measurable space `𝓧`, with no other assumption on the space,
and `f : 𝓧 → ℝ≥0∞` a measurable function with a finite mean `m` under `μ`. Then `μ` is a mixture of
Bernoulli laws `Ber(x, y, q)`, which are laws on two points, under which `f` has mean `m`. For `f`
the identity of the half-line, these are laws on two points with the mean of `μ`, as in Skorokhod's
embedding.

If the mean of `f` is infinite, then for every finite `c` the law `μ` is a mixture of laws on two
points under which `f` has mean at least `c`. In both cases, a bound `∫⁻ x, f x ∂μ ≤ c` thus holds
for all the laws of the mixture or for none of them, as it holds for `μ` or not: a family of laws
stable under mixtures, and with a complement stable under mixtures, is determined by its laws on two
points when it is given on these by such a bound.

## Main statements

* `ProbabilityTheory.exists_bind_bernoulliMeasure_eq`: the decomposition into laws on two points
  with the same finite mean of `f`.
* `ProbabilityTheory.exists_bind_bernoulliMeasure_eq_of_lintegral_eq_top`: the case of an infinite
  mean.
* `ProbabilityTheory.exists_bind_bernoulliMeasure_eq_lintegral_le_iff`: the decomposition into laws
  on two points that satisfy `∫⁻ x, f x ∂ν ≤ c` exactly when `μ` does [Kon26b, Lemma 3].

## Implementation notes

The mixture draws a pair `(x, y)`, with `f x < m < f y`, from the density `(f y - f x) / K` with
respect to `μ ⊗ μ`, for `K` the mean excess of `f` over `m`, or a pair `(x, x)` with `f x = m` from
`μ`. The laws on two points have mean `m` for almost every pair only.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7: Lemma 3 of Appendix E.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {f : 𝓧 → ℝ≥0∞} {μ : Measure 𝓧}

/-- The probability of `z.1` under the law on `{z.1, z.2}` for which `f` has mean `m`, when `m` lies
between `f z.1` and `f z.2`. -/
private noncomputable def meanWeight (f : 𝓧 → ℝ≥0∞) (m : ℝ≥0∞) (z : 𝓧 × 𝓧) : I :=
  projIcc 0 1 zero_le_one ((f z.2 - m).toReal / (f z.2 - f z.1).toReal)

private lemma measurable_meanWeight (hf : Measurable f) (m : ℝ≥0∞) :
    Measurable (meanWeight f m) :=
  continuous_projIcc.measurable.comp (by fun_prop)

private lemma mul_ofReal_meanWeight {m : ℝ≥0∞} {z : 𝓧 × 𝓧} (h1 : f z.1 < m) (h2 : m < f z.2)
    (h3 : f z.2 < ⊤) :
    (f z.2 - f z.1) * ENNReal.ofReal (meanWeight f m z) = f z.2 - m ∧
      (f z.2 - f z.1) * ENNReal.ofReal (1 - meanWeight f m z) = m - f z.1 := by
  rw [meanWeight]
  generalize f z.1 = x at *
  generalize f z.2 = y at *
  lift y to ℝ≥0 using h3.ne
  lift m to ℝ≥0 using h2.ne_top
  lift x to ℝ≥0 using h1.ne_top
  norm_cast at h1 h2
  have hxy : 0 < (y : ℝ) - x := sub_pos.2 (NNReal.coe_lt_coe.2 (h1.trans h2))
  have h1' : (x : ℝ) < m := h1
  have h2' : (m : ℝ) < y := h2
  have hmem : ((y : ℝ) - m) / (y - x) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hxy.le, (div_le_one hxy).2 (by linarith)⟩
  simp only [← ENNReal.coe_sub, ENNReal.coe_toReal, NNReal.coe_sub h2.le,
    NNReal.coe_sub (h1.trans h2).le, projIcc_of_mem _ hmem]
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_sub h2.le, NNReal.coe_sub (h1.trans h2).le, NNReal.coe_sub h1.le,
    ← ENNReal.ofReal_mul hxy.le, ← ENNReal.ofReal_mul hxy.le]
  constructor
  · congr 1
    field_simp
  · congr 1
    field_simp
    ring

private lemma lintegral_meanWeight {m : ℝ≥0∞} (hf : Measurable f) {z : 𝓧 × 𝓧} (h1 : f z.1 < m)
    (h2 : m < f z.2) (h3 : f z.2 < ⊤) : ∫⁻ x, f x ∂Ber(z.1, z.2, meanWeight f m z) = m := by
  obtain ⟨hq, hq'⟩ := mul_ofReal_meanWeight h1 h2 h3
  have hne : f z.2 - f z.1 ≠ 0 := (tsub_pos_of_lt (h1.trans h2)).ne'
  have hne' : f z.2 - f z.1 ≠ ⊤ := (tsub_le_self.trans_lt h3).ne
  rw [lintegral_bernoulliMeasure' _ _ _ hf, ← ENNReal.mul_right_inj hne hne', mul_add, ← mul_assoc,
    ← mul_assoc, hq, hq']
  generalize f z.1 = x at *
  generalize f z.2 = y at *
  lift y to ℝ≥0 using h3.ne
  lift m to ℝ≥0 using h2.ne_top
  lift x to ℝ≥0 using h1.ne_top
  norm_cast at *
  rw [← NNReal.coe_inj]
  push_cast [NNReal.coe_sub h2.le, NNReal.coe_sub (h1.trans h2).le, NNReal.coe_sub h1.le]
  ring

/-- The mean excess of `f` over its mean `m` is equal to the mean deficit of `f` under `m`. -/
private lemma lintegral_sub_lintegral_eq [IsProbabilityMeasure μ] (hf : Measurable f)
    (hfμ : ∫⁻ x, f x ∂μ ≠ ⊤) :
    ∫⁻ x, (f x - ∫⁻ y, f y ∂μ) ∂μ = ∫⁻ x, ((∫⁻ y, f y ∂μ) - f x) ∂μ := by
  set m := ∫⁻ y, f y ∂μ with hm
  have h : m + ∫⁻ x, (f x - m) ∂μ = m + ∫⁻ x, (m - f x) ∂μ := by
    calc m + ∫⁻ x, (f x - m) ∂μ
      _ = ∫⁻ x, (m + (f x - m)) ∂μ := by
        rw [lintegral_add_left measurable_const]
        simp
      _ = ∫⁻ x, (f x + (m - f x)) ∂μ := by simp_rw [add_tsub_eq_max, max_comm]
      _ = m + ∫⁻ x, (m - f x) ∂μ := lintegral_add_left hf _
  exact (ENNReal.add_right_inj hfμ).1 h

/-- Pairing two measures `α` and `β`, carried by the points where `f` is below and above `m`, with
the same mean distance `K` of `f` to `m`: the mixture of the laws on two points under which `f` has
mean `m`, for the density `(f y - f x) / K` with respect to `α ⊗ β`, is `α + β`. -/
private lemma lintegral_prod_withDensity_meanWeight {α β : Measure 𝓧} [SFinite β]
    {m K : ℝ≥0∞} (hf : Measurable f) (hα : ∀ᵐ z ∂α.prod β, f z.1 < m)
    (hβ : ∀ᵐ z ∂α.prod β, m < f z.2 ∧ f z.2 < ⊤) (hK0 : K ≠ 0) (hK : K ≠ ⊤)
    (hKα : ∫⁻ x, (m - f x) ∂α = K) (hKβ : ∫⁻ x, (f x - m) ∂β = K) {g : 𝓧 → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z, ∫⁻ x, g x ∂Ber(z.1, z.2, meanWeight f m z)
      ∂(α.prod β).withDensity (fun z ↦ (f z.2 - f z.1) * K⁻¹) =
      ∫⁻ x, g x ∂α + ∫⁻ x, g x ∂β := by
  have hq := measurable_meanWeight hf m
  simp_rw [lintegral_bernoulliMeasure' _ _ _ hg]
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have hae : ((fun z : 𝓧 × 𝓧 ↦ (f z.2 - f z.1) * K⁻¹) * fun z ↦
      ENNReal.ofReal (meanWeight f m z) * g z.1 + ENNReal.ofReal (1 - meanWeight f m z) * g z.2)
      =ᵐ[α.prod β] fun z ↦ K⁻¹ * (g z.1 * (f z.2 - m)) + K⁻¹ * ((m - f z.1) * g z.2) := by
    filter_upwards [hα, hβ] with z h1 h2
    obtain ⟨h3, h4⟩ := mul_ofReal_meanWeight h1 h2.1 h2.2
    simp only [Pi.mul_apply]
    rw [← h3, ← h4]
    ring
  rw [lintegral_congr_ae hae, lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_prod_mul (f := g) (g := fun y ↦ f y - m) (by fun_prop) (by fun_prop),
    lintegral_prod_mul (f := fun x ↦ m - f x) (g := g) (by fun_prop) (by fun_prop), hKα, hKβ,
    mul_comm (∫⁻ x, g x ∂α), ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hK0 hK, one_mul,
    one_mul]

/-- The mean deficit of `f` under `m` is carried by the points where `f` is below `m`. -/
private lemma setLIntegral_tsub_eq (hf : Measurable f) (m : ℝ≥0∞) :
    ∫⁻ x in f ⁻¹' Iio m, (m - f x) ∂μ = ∫⁻ x, (m - f x) ∂μ := by
  rw [← lintegral_indicator (hf measurableSet_Iio)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : f x < m
  · simp [hx]
  · simpa [hx] using (tsub_eq_zero_of_le (not_lt.1 hx)).symm

/-- The mean excess of `f` over `m` is carried by the points where `f` is above `m`, and finite. -/
private lemma setLIntegral_sub_eq (hf : Measurable f) (hfin : ∀ᵐ x ∂μ, f x < ⊤) (m : ℝ≥0∞) :
    ∫⁻ x in f ⁻¹' Ioo m ⊤, (f x - m) ∂μ = ∫⁻ x, (f x - m) ∂μ := by
  rw [← lintegral_indicator (hf measurableSet_Ioo)]
  refine lintegral_congr_ae ?_
  filter_upwards [hfin] with x hxt
  by_cases hx : m < f x
  · simp [hx, hxt]
  · simpa [hx] using (tsub_eq_zero_of_le (not_lt.1 hx)).symm

/-- The integral with respect to `μ`, on the points where the finite function `f` is below, at and
above `m`. -/
private lemma setLIntegral_add_setLIntegral_add_setLIntegral (hf : Measurable f)
    (hfin : ∀ᵐ x ∂μ, f x < ⊤) (m : ℝ≥0∞) {g : 𝓧 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in f ⁻¹' {m}, g x ∂μ + (∫⁻ x in f ⁻¹' Iio m, g x ∂μ + ∫⁻ x in f ⁻¹' Ioo m ⊤, g x ∂μ) =
      ∫⁻ x, g x ∂μ := by
  have hA : MeasurableSet (f ⁻¹' Iio m) := hf measurableSet_Iio
  have hZ : MeasurableSet (f ⁻¹' {m}) := hf (measurableSet_singleton m)
  have hB : MeasurableSet (f ⁻¹' Ioo m ⊤) := hf measurableSet_Ioo
  rw [← lintegral_indicator hZ, ← lintegral_indicator hA, ← lintegral_indicator hB,
    ← lintegral_add_left (hg.indicator hA), ← lintegral_add_left (hg.indicator hZ)]
  refine lintegral_congr_ae ?_
  filter_upwards [hfin] with x hx
  rcases lt_trichotomy (f x) m with h | h | h
  · simp [indicator, h, h.ne, h.not_gt]
  · simp [indicator, h]
  · simp [indicator, h, h.ne', h.not_gt, hx]

/-- **Decomposition of a law into laws on two points with the same mean**: if `f` has a finite mean
under `μ`, then `μ` is a mixture of laws on two points under which `f` has the same mean. -/
theorem exists_bind_bernoulliMeasure_eq (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hfμ : ∫⁻ x, f x ∂μ ≠ ⊤) :
    ∃ (ρ : Measure (𝓧 × 𝓧)) (q : 𝓧 × 𝓧 → I), IsProbabilityMeasure ρ ∧ Measurable q ∧
      (∀ᵐ z ∂ρ, ∫⁻ x, f x ∂Ber(z.1, z.2, q z) = ∫⁻ x, f x ∂μ) ∧
      ρ.bind (fun z ↦ Ber(z.1, z.2, q z)) = μ := by
  set m := ∫⁻ y, f y ∂μ with hm
  set K := ∫⁻ x, (f x - m) ∂μ with hK
  have hK' : K = ∫⁻ x, (m - f x) ∂μ := lintegral_sub_lintegral_eq hf hfμ
  have hKm : K ≠ ⊤ := (lt_of_le_of_lt (lintegral_mono fun x ↦ tsub_le_self) hfμ.lt_top).ne
  have hfin : ∀ᵐ x ∂μ, f x < ⊤ := ae_lt_top hf hfμ
  have hdiag : Measurable fun x : 𝓧 ↦ (x, x) := measurable_id.prodMk measurable_id
  have hq := measurable_meanWeight hf m
  have hber : Measurable fun z : 𝓧 × 𝓧 ↦ Ber(z.1, z.2, meanWeight f m z) := by fun_prop
  have hmean : MeasurableSet {z : 𝓧 × 𝓧 | ∫⁻ x, f x ∂Ber(z.1, z.2, meanWeight f m z) = m} :=
    measurableSet_eq_fun ((Measure.measurable_lintegral hf).comp hber) measurable_const
  -- The part of the mixture on the diagonal.
  have hdiag_lintegral (ν : Measure 𝓧) {g : 𝓧 → ℝ≥0∞} (hg : Measurable g) :
      ∫⁻ z, ∫⁻ x, g x ∂Ber(z.1, z.2, meanWeight f m z) ∂ν.map (fun x ↦ (x, x)) = ∫⁻ x, g x ∂ν := by
    have hG : Measurable fun z : 𝓧 × 𝓧 ↦ ∫⁻ x, g x ∂Ber(z.1, z.2, meanWeight f m z) :=
      (Measure.measurable_lintegral hg).comp hber
    rw [lintegral_map hG hdiag]
    simp [bernoulliMeasure_self_eq_dirac, lintegral_dirac' _ hg]
  have hdiag_mean {ν : Measure 𝓧} (hν : ∀ᵐ x ∂ν, f x = m) : ∀ᵐ z ∂ν.map (fun x ↦ (x, x)),
      ∫⁻ x, f x ∂Ber(z.1, z.2, meanWeight f m z) = m := by
    rw [ae_map_iff hdiag.aemeasurable hmean]
    filter_upwards [hν] with x hx
    rw [bernoulliMeasure_self_eq_dirac, lintegral_dirac' _ hf, hx]
  rcases eq_or_ne K 0 with hK0 | hK0
  · -- `f` is almost surely equal to its mean: `μ` is a mixture of point masses.
    refine ⟨μ.map fun x ↦ (x, x), meanWeight f m,
      (Measure.isProbabilityMeasure_map_iff hdiag.aemeasurable).2 inferInstance, hq,
      hdiag_mean ?_, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
    · filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).1 (hK.symm.trans hK0),
        (lintegral_eq_zero_iff (by fun_prop)).1 (hK'.symm.trans hK0)] with x h1 h2
      exact le_antisymm (tsub_eq_zero_iff_le.1 h1) (tsub_eq_zero_iff_le.1 h2)
    · rw [Measure.lintegral_bind hber.aemeasurable hg.aemeasurable, hdiag_lintegral μ hg]
  -- Otherwise, pair the points where `f` is below its mean with those where it is above.
  set A : Set 𝓧 := f ⁻¹' Iio m
  set Z : Set 𝓧 := f ⁻¹' {m}
  set B : Set 𝓧 := f ⁻¹' Ioo m ⊤
  have hAB : ∀ᵐ z ∂(μ.restrict A).prod (μ.restrict B), z ∈ A ×ˢ B := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem ((hf measurableSet_Iio).prod (hf measurableSet_Ioo))
  set ρ : Measure (𝓧 × 𝓧) := (μ.restrict Z).map (fun x ↦ (x, x)) +
    ((μ.restrict A).prod (μ.restrict B)).withDensity (fun z ↦ (f z.2 - f z.1) * K⁻¹) with hρ
  have hbind : ρ.bind (fun z ↦ Ber(z.1, z.2, meanWeight f m z)) = μ := by
    refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
    rw [Measure.lintegral_bind hber.aemeasurable hg.aemeasurable, hρ, lintegral_add_measure,
      hdiag_lintegral _ hg, lintegral_prod_withDensity_meanWeight hf (hAB.mono fun z hz ↦ hz.1)
        (hAB.mono fun z hz ↦ hz.2) hK0 hKm ((setLIntegral_tsub_eq hf m).trans hK'.symm)
        (setLIntegral_sub_eq hf hfin m) hg]
    exact setLIntegral_add_setLIntegral_add_setLIntegral hf hfin m hg
  refine ⟨ρ, meanWeight f m, ?_, hq, ?_, hbind⟩
  · have h := congrArg (fun ν ↦ ν univ) hbind
    simp only [Measure.bind_apply MeasurableSet.univ hber.aemeasurable, measure_univ,
      lintegral_const, one_mul] at h
    exact ⟨h⟩
  · rw [hρ, ae_add_measure_iff]
    refine ⟨hdiag_mean (ae_restrict_mem (hf (measurableSet_singleton m))),
      (withDensity_absolutelyContinuous _ _).ae_le ?_⟩
    filter_upwards [hAB] with z hz
    exact lintegral_meanWeight hf hz.1 hz.2.1 hz.2.2

/-- A law under which `f` has an infinite mean is a mixture of laws on two points under which `f`
has mean at least `c`, for every finite `c`. -/
lemma exists_bind_bernoulliMeasure_eq_of_lintegral_eq_top (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hfμ : ∫⁻ x, f x ∂μ = ⊤) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    ∃ (ρ : Measure (𝓧 × 𝓧)) (q : 𝓧 × 𝓧 → I), IsProbabilityMeasure ρ ∧ Measurable q ∧
      (∀ᵐ z ∂ρ, c ≤ ∫⁻ x, f x ∂Ber(z.1, z.2, q z)) ∧
      ρ.bind (fun z ↦ Ber(z.1, z.2, q z)) = μ := by
  -- Truncate `f` at a level `n` such that the truncation has mean at least `c`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, c < ∫⁻ x, min (f x) n ∂μ := by
    have h : ⨆ n : ℕ, ∫⁻ x, min (f x) n ∂μ = ⊤ := by
      rw [← lintegral_iSup (f := fun (n : ℕ) x ↦ min (f x) n) (fun n ↦ by fun_prop)
        fun i j hij x ↦ min_le_min_left _ (by simpa using hij), ← hfμ]
      refine lintegral_congr fun x ↦ ?_
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    exact lt_iSup_iff.1 (h ▸ hc.lt_top)
  have hfin : ∫⁻ x, min (f x) n ∂μ ≠ ⊤ := by
    refine ((lintegral_mono fun x ↦ min_le_right (f x) n).trans_lt ?_).ne
    simp
  obtain ⟨ρ, q, hρ, hq, hmean, hbind⟩ :=
    exists_bind_bernoulliMeasure_eq μ (f := fun x ↦ min (f x) n) (by fun_prop) hfin
  refine ⟨ρ, q, hρ, hq, ?_, hbind⟩
  filter_upwards [hmean] with z hz
  exact hn.le.trans (hz ▸ lintegral_mono fun x ↦ min_le_left (f x) n)

/-- For every finite `c`, every law is a mixture of laws on two points under which `f` has mean at
most `c` exactly when it has mean at most `c` under the law [Kon26b, Lemma 3]. -/
lemma exists_bind_bernoulliMeasure_eq_lintegral_le_iff (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (hf : Measurable f) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    ∃ (ρ : Measure (𝓧 × 𝓧)) (q : 𝓧 × 𝓧 → I), IsProbabilityMeasure ρ ∧ Measurable q ∧
      (∀ᵐ z ∂ρ, ∫⁻ x, f x ∂Ber(z.1, z.2, q z) ≤ c ↔ ∫⁻ x, f x ∂μ ≤ c) ∧
      ρ.bind (fun z ↦ Ber(z.1, z.2, q z)) = μ := by
  rcases eq_or_ne (∫⁻ x, f x ∂μ) ⊤ with hfμ | hfμ
  · obtain ⟨ρ, q, hρ, hq, hmean, hbind⟩ :=
      exists_bind_bernoulliMeasure_eq_of_lintegral_eq_top μ hf hfμ (c := c + 1) (by simp [hc])
    refine ⟨ρ, q, hρ, hq, ?_, hbind⟩
    filter_upwards [hmean] with z hz
    simp only [hfμ, top_le_iff, hc, iff_false, not_le]
    exact (ENNReal.lt_add_right hc one_ne_zero).trans_le hz
  · obtain ⟨ρ, q, hρ, hq, hmean, hbind⟩ := exists_bind_bernoulliMeasure_eq μ hf hfμ
    refine ⟨ρ, q, hρ, hq, ?_, hbind⟩
    filter_upwards [hmean] with z hz
    rw [hz]

end ProbabilityTheory
