/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Proposition 9: conditionality and law invariance

On a probability space, let `V` be the validity of measurable decision variables. Conditionality
[Kon26b, Axiom C1]: if two families `δ`, `δ'` indexed by a finite set, each independent of an index
`I`, select the same decision `δ_I = δ'_I` almost surely, then `δ i` and `δ' i` have the same
validity for every index `i` of positive probability. Law invariance implies conditionality, and
conversely when the space carries, for every pair of decision variables, an independent binary
index with both values of positive probability [Kon26b, Proposition 9]; the paper enlarges the
space silently for such indices.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **Conditionality and law invariance** [Kon26b, Proposition 9]. -/
theorem proposition_9 {Ω 𝓓 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓓]
    {P : Measure Ω} [IsProbabilityMeasure P] (V : (Ω → 𝓓) → Prop) :
    let LawInvariant : Prop := ∀ δ δ' : Ω → 𝓓, Measurable δ → Measurable δ' →
      P.map δ = P.map δ' → (V δ ↔ V δ')
    let Conditionality : Prop := ∀ (ι : Type) [Fintype ι] [MeasurableSpace ι]
      [MeasurableSingletonClass ι] (I : Ω → ι) (δ δ' : ι → Ω → 𝓓), Measurable I →
      (∀ i, Measurable (δ i)) → (∀ i, Measurable (δ' i)) →
      IndepFun I (fun ω i ↦ δ i ω) P → IndepFun I (fun ω i ↦ δ' i ω) P →
      (∀ᵐ ω ∂P, δ (I ω) ω = δ' (I ω) ω) → ∀ i, P (I ⁻¹' {i}) ≠ 0 → (V (δ i) ↔ V (δ' i))
    (LawInvariant → Conditionality) ∧
      ((∀ Z : Ω → 𝓓 × 𝓓, Measurable Z → ∃ I : Ω → Bool, Measurable I ∧ IndepFun I Z P ∧
          P (I ⁻¹' {true}) ≠ 0 ∧ P (I ⁻¹' {false}) ≠ 0) →
        Conditionality → LawInvariant) := by
  sorry

end Koning2026Axioms
