/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Theorem 6: e-validity is the largest averaging notion

On the numerical evidence space `[0, ∞]`, consider notions of validity of evidence variables on all
probability spaces in `Type`. E-validity `E_P[e] ≤ 1` is law invariant [Kon26b, Axiom N1], stable
under averages of jointly measurable families of valid evidence variables [Kon26b, Axiom N2] and
normalized, a valid constant being at most `1` [Kon26b, Axiom N3]; and every notion of validity
with these three properties is contained in it [Kon26b, Theorem 6].

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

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
  sorry

end Koning2026Axioms
