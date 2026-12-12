/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Probability.Independence.Basic

/-!
# Selection of a variable by an independent index

Let `X i`, `i : ι`, be a countable family of random variables and `I` a random index that is
independent of the family. The selected variable `ω ↦ X (I ω) ω` is a mixture: given `I = i`, it has
the law of `X i`. The variables `X i` may depend on each other.

## Main statements

* `ProbabilityTheory.IndepFun.measure_preimage_inter_select`: the joint law of the index and the
  selected variable, `P(I ∈ t, X_I ∈ s) = ∫ i in t, P(X i ∈ s) d(P.map I)`.
* `ProbabilityTheory.IndepFun.map_eq_of_select_ae_eq`: if two families select almost surely the same
  variable, then their variables have the same law at every index of positive probability.
* `ProbabilityTheory.IndepFun.indepFun_select`: if the variables of the family have the same law,
  then the selected variable is independent of the index.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι 𝓧 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace ι] [MeasurableSpace 𝓧]
  [Countable ι] [MeasurableSingletonClass ι] {P : Measure Ω} {I : Ω → ι} {X Y : ι → Ω → 𝓧}

/-- The variable selected in a countable family by a measurable index is measurable. -/
lemma measurable_select (hI : Measurable I) (hX : ∀ i, Measurable (X i)) :
    Measurable fun ω ↦ X (I ω) ω :=
  (measurable_from_prod_countable_right (f := fun p : ι × Ω ↦ X p.1 p.2) hX).comp
    (hI.prodMk measurable_id)

/-- **Joint law of an independent index and of the variable that it selects**: given `I = i`, the
selected variable has the law of `X i`. -/
lemma IndepFun.measure_preimage_inter_select [IsFiniteMeasure P]
    (h : IndepFun I (fun ω i ↦ X i ω) P) (hI : Measurable I) (hX : ∀ i, Measurable (X i))
    {t : Set ι} {s : Set 𝓧} (ht : MeasurableSet t) (hs : MeasurableSet s) :
    P (I ⁻¹' t ∩ (fun ω ↦ X (I ω) ω) ⁻¹' s) = ∫⁻ i in t, P (X i ⁻¹' s) ∂P.map I := by
  have hXm : Measurable fun ω i ↦ X i ω := .of_eval hX
  have heval : Measurable fun p : ι × (ι → 𝓧) ↦ p.2 p.1 :=
    measurable_from_prod_countable_right fun i ↦ measurable_pi_apply i
  have hA : MeasurableSet {p : ι × (ι → 𝓧) | p.1 ∈ t ∧ p.2 p.1 ∈ s} :=
    (measurable_fst ht).inter (heval hs)
  have hpre : I ⁻¹' t ∩ (fun ω ↦ X (I ω) ω) ⁻¹' s =
      (fun ω ↦ (I ω, fun i ↦ X i ω)) ⁻¹' {p : ι × (ι → 𝓧) | p.1 ∈ t ∧ p.2 p.1 ∈ s} := rfl
  rw [hpre, ← Measure.map_apply (hI.prodMk hXm) hA,
    h.map_prod_eq_prod_map_map hI.aemeasurable hXm.aemeasurable, Measure.prod_apply hA,
    ← lintegral_indicator ht]
  refine lintegral_congr fun i ↦ ?_
  by_cases hi : i ∈ t
  · rw [indicator_of_mem hi, Measure.map_apply hXm (measurable_prodMk_left hA)]
    congr 1
    ext ω
    simp [hi]
  · simp [hi]

/-- If two families, each independent of an index `I`, select almost surely the same variable, then
their variables have the same law at every value of the index of positive probability. -/
lemma IndepFun.map_eq_of_select_ae_eq [IsFiniteMeasure P] (hX : IndepFun I (fun ω i ↦ X i ω) P)
    (hY : IndepFun I (fun ω i ↦ Y i ω) P) (hI : Measurable I) (hXm : ∀ i, Measurable (X i))
    (hYm : ∀ i, Measurable (Y i)) (heq : ∀ᵐ ω ∂P, X (I ω) ω = Y (I ω) ω) {i : ι}
    (hi : P (I ⁻¹' {i}) ≠ 0) : P.map (X i) = P.map (Y i) := by
  ext s hs
  rw [Measure.map_apply (hXm i) hs, Measure.map_apply (hYm i) hs]
  have hselect : P (I ⁻¹' {i} ∩ (fun ω ↦ X (I ω) ω) ⁻¹' s) =
      P (I ⁻¹' {i} ∩ (fun ω ↦ Y (I ω) ω) ⁻¹' s) := by
    refine measure_congr ?_
    filter_upwards [heq] with ω hω
    exact and_congr_right fun _ ↦ by simp [hω]
  rw [hX.measure_preimage_inter_select hI hXm (measurableSet_singleton i) hs,
    hY.measure_preimage_inter_select hI hYm (measurableSet_singleton i) hs, lintegral_singleton,
    lintegral_singleton, Measure.map_apply hI (measurableSet_singleton i)] at hselect
  exact (ENNReal.mul_left_inj hi (measure_ne_top P _)).1 hselect

/-- If the variables of a family that is independent of an index `I` have the same law, then the
variable that `I` selects is independent of `I`. -/
lemma IndepFun.indepFun_select [IsProbabilityMeasure P] (h : IndepFun I (fun ω i ↦ X i ω) P)
    (hI : Measurable I) (hX : ∀ i, Measurable (X i)) {μ : Measure 𝓧}
    (hμ : ∀ i, P.map (X i) = μ) : IndepFun I (fun ω ↦ X (I ω) ω) P := by
  have key {t : Set ι} {s : Set 𝓧} (ht : MeasurableSet t) (hs : MeasurableSet s) :
      P (I ⁻¹' t ∩ (fun ω ↦ X (I ω) ω) ⁻¹' s) = P (I ⁻¹' t) * μ s := by
    have hconst (i : ι) : P (X i ⁻¹' s) = μ s := by rw [← hμ i, Measure.map_apply (hX i) hs]
    rw [h.measure_preimage_inter_select hI hX ht hs]
    simp [hconst, Measure.map_apply hI ht, mul_comm]
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun t s ht hs ↦ ?_
  have huniv := key MeasurableSet.univ hs
  rw [preimage_univ, univ_inter, measure_univ, one_mul] at huniv
  rw [key ht hs, huniv]

end ProbabilityTheory
