/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Kernel.Representation

/-!
# Laws as images of the uniform law on the circle

Every law on a nonempty standard Borel space is the law of a measurable function of a uniform
variable on the circle `UnitAddCircle = ℝ / ℤ`. Mathlib has the same result for the unit interval,
`MeasureTheory.Measure.exists_measurable_map_eq`. On the circle the uniform law is also invariant
under translations, so that all the shifts `x ↦ f (t + x)` of the function have the same law.

## Main statements

* `UnitAddCircle.exists_measurePreserving_unitInterval`: there is a measure-preserving map from the
  circle to the unit interval.
* `UnitAddCircle.exists_measurable_map_eq`: every law on a nonempty standard Borel space is the
  image of the uniform law on the circle by a measurable function.
* `UnitAddCircle.map_comp_add_left`: the shifts of a measurable function on the circle have the same
  law.
-/

public section

open MeasureTheory Set
open scoped unitInterval

namespace UnitAddCircle

/-- There is a measure-preserving map from the circle to the unit interval: it sends the class of
`x ∈ (0, 1]` to `x`. -/
lemma exists_measurePreserving_unitInterval :
    ∃ φ : UnitAddCircle → I, MeasurePreserving φ volume volume := by
  let π : ℝ → I := projIcc 0 1 zero_le_one
  have hπ : MeasurePreserving π (volume.restrict (Ioc (0 : ℝ) (0 + 1))) volume := by
    refine ⟨continuous_projIcc.measurable, ?_⟩
    rw [zero_add, restrict_Ioc_eq_restrict_Icc,
      ← unitInterval.measurePreserving_subtypeVal.map_eq,
      Measure.map_map continuous_projIcc.measurable measurable_subtypeVal]
    have h : π ∘ ((↑) : I → ℝ) = id := funext fun x ↦ projIcc_val zero_le_one x
    rw [h, Measure.map_id]
  let ψ : UnitAddCircle → ℝ := fun x ↦ (AddCircle.measurableEquivIoc 1 0 x : ℝ)
  have hψ : MeasurePreserving ψ volume (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by
    have hψm : Measurable ψ :=
      measurable_subtypeVal.comp (AddCircle.measurableEquivIoc 1 0).measurable
    refine ⟨hψm, ?_⟩
    rw [← (UnitAddCircle.measurePreserving_mk 0).map_eq,
      Measure.map_map hψm AddCircle.measurable_mk']
    conv_rhs => rw [← Measure.map_id (μ := volume.restrict (Ioc (0 : ℝ) (0 + 1)))]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact AddCircle.equivIoc_coe_of_mem hx
  exact ⟨π ∘ ψ, hπ.comp hψ⟩

/-- Every law on a nonempty standard Borel space is the law of a measurable function of a uniform
variable on the circle. -/
lemma exists_measurable_map_eq {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] (μ : Measure Y) [IsProbabilityMeasure μ] :
    ∃ f : UnitAddCircle → Y, Measurable f ∧ Measure.map f volume = μ := by
  obtain ⟨f, hf, hfμ⟩ := μ.exists_measurable_map_eq
  obtain ⟨φ, hφ⟩ := exists_measurePreserving_unitInterval
  exact ⟨f ∘ φ, hf.comp hφ.measurable, by rw [← Measure.map_map hf hφ.measurable, hφ.map_eq, hfμ]⟩

/-- All the shifts of a measurable function on the circle have the same law under the uniform
law. -/
lemma map_comp_add_left {Y : Type*} [MeasurableSpace Y] {f : UnitAddCircle → Y}
    (hf : Measurable f) (t : UnitAddCircle) :
    Measure.map (fun x ↦ f (t + x)) volume = Measure.map f volume := by
  conv_rhs => rw [← (measurePreserving_add_left (volume : Measure UnitAddCircle) t).map_eq]
  rw [Measure.map_map hf (measurable_const_add t)]
  rfl

end UnitAddCircle
