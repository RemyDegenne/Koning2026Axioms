/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs
import Koning2026Axioms.ForLMLExplore.MeasureTheory.Group.AddCircle
import Mathlib.Probability.IdentDistrib

/-!
# Theorem 6: e-validity is the largest averaging notion

On the numerical evidence space `[0, ∞]`, consider notions of validity of evidence variables on all
probability spaces in `Type`. E-validity `E_P[e] ≤ 1` is law invariant [Kon26b, Axiom N1], stable
under averages of jointly measurable families of valid evidence variables [Kon26b, Axiom N2] and
normalized, a valid constant being at most `1` [Kon26b, Axiom N3]; and every notion of validity
with these three properties is contained in it [Kon26b, Theorem 6].

The proof represents the law of a valid `e` by a measurable function `g` on the circle `ℝ / ℤ` with
its uniform law. The shifts `u ↦ g (t + u)` have the law of `e`, hence are valid, and their average
over `t` is the constant `E_P[e]`, which is valid, hence at most `1`. The paper takes for `g` the
quantile function of the law of `e`; any representation will do.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

-- The statement names the space `Ω` of `eValid`, which only the types use.
set_option linter.unusedVariables false in
/-- **E-validity is the largest averaging notion of validity** [Kon26b, Theorem 6]. -/
theorem theorem_6 :
    let N1 : (∀ (Ω : Type) [MeasurableSpace Ω], Measure Ω → (Ω → ℝ≥0∞) → Prop) → Prop :=
      fun V ↦ ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
        (P' : Measure Ω') (e : Ω → ℝ≥0∞) (e' : Ω' → ℝ≥0∞), IsProbabilityMeasure P →
        IsProbabilityMeasure P' → Measurable e → Measurable e' → P.map e = P'.map e' →
        V Ω P e → V Ω' P' e'
    let N2 : (∀ (Ω : Type) [MeasurableSpace Ω], Measure Ω → (Ω → ℝ≥0∞) → Prop) → Prop :=
      fun V ↦ ∀ (Ω T : Type) [MeasurableSpace Ω] [MeasurableSpace T] (P : Measure Ω)
        (ρ : Measure T) (e : T → Ω → ℝ≥0∞), IsProbabilityMeasure P → IsProbabilityMeasure ρ →
        Measurable (Function.uncurry e) → (∀ t, V Ω P (e t)) → V Ω P fun ω ↦ ∫⁻ t, e t ω ∂ρ
    let N3 : (∀ (Ω : Type) [MeasurableSpace Ω], Measure Ω → (Ω → ℝ≥0∞) → Prop) → Prop :=
      fun V ↦ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (c : ℝ≥0∞),
        IsProbabilityMeasure P → V Ω P (fun _ ↦ c) → c ≤ 1
    let eValid : ∀ (Ω : Type) [MeasurableSpace Ω], Measure Ω → (Ω → ℝ≥0∞) → Prop :=
      fun Ω _ P e ↦ Measurable e ∧ ∫⁻ ω, e ω ∂P ≤ 1
    (N1 eValid ∧ N2 eValid ∧ N3 eValid) ∧
      ∀ V, N1 V → N2 V → N3 V → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
        (e : Ω → ℝ≥0∞), IsProbabilityMeasure P → Measurable e → V Ω P e → ∫⁻ ω, e ω ∂P ≤ 1 := by
  intro N1 N2 N3 eValid
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro Ω Ω' _ _ P P' e e' _ _ he he' hmap ⟨-, hV⟩
    have hid : IdentDistrib e e' P P' := ⟨he.aemeasurable, he'.aemeasurable, hmap⟩
    exact ⟨he', hid.lintegral_eq.symm.trans_le hV⟩
  · intro Ω T _ _ P ρ e _ _ he hV
    refine ⟨he.lintegral_prod_left', ?_⟩
    rw [lintegral_lintegral_swap (f := fun ω t ↦ e t ω) (he.comp measurable_swap).aemeasurable]
    calc ∫⁻ t, ∫⁻ ω, e t ω ∂P ∂ρ ≤ ∫⁻ _, 1 ∂ρ := lintegral_mono fun t ↦ (hV t).2
      _ = 1 := by simp
  · rintro Ω _ P c _ ⟨-, hc⟩
    simpa using hc
  · intro V h1 h2 h3 Ω _ P e hP he hV
    have hvol : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
      ⟨UnitAddCircle.measure_univ⟩
    obtain ⟨g, hg, hgP⟩ := UnitAddCircle.exists_measurable_map_eq (P.map e)
    have hid : IdentDistrib g e volume P := ⟨hg.aemeasurable, he.aemeasurable, hgP⟩
    have hgt : Measurable (Function.uncurry fun t u : UnitAddCircle ↦ g (t + u)) :=
      hg.comp measurable_add
    -- Every shift of `g` has the law of `e`, hence is valid.
    have hshift (t : UnitAddCircle) : V UnitAddCircle volume fun u ↦ g (t + u) :=
      h1 Ω UnitAddCircle P volume e _ hP hvol he (hg.comp (measurable_const_add t))
        (by rw [UnitAddCircle.map_comp_add_left hg, hgP]) hV
    -- The average of the shifts is the constant `E[e]`.
    have hconst (u : UnitAddCircle) : ∫⁻ t, g (t + u) = ∫⁻ ω, e ω ∂P := by
      rw [lintegral_add_right_eq_self g u, hid.lintegral_eq]
    have havg := h2 UnitAddCircle UnitAddCircle volume volume _ hvol hvol hgt hshift
    simp only [hconst] at havg
    exact h3 _ _ _ hvol havg

end Koning2026Axioms
