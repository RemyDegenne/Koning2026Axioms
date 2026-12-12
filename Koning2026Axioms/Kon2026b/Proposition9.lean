/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs
import Koning2026Axioms.ForLMLExplore.Probability.Independence.RandomIndex

/-!
# Proposition 9: conditionality and law invariance

On a probability space, let `V` be the validity of measurable decision variables. Conditionality
[Kon26b, Axiom C1]: if two families `δ`, `δ'` indexed by a finite set, each independent of an index
`I`, select the same decision `δ_I = δ'_I` almost surely, then `δ i` and `δ' i` have the same
validity for every index `i` of positive probability. Law invariance implies conditionality, and
conversely when the space carries, for every pair of decision variables, an independent binary
index with both values of positive probability [Kon26b, Proposition 9]; the paper enlarges the
space silently for such indices.

For the first implication, the laws of `δ i` and `δ' i` are the law of the common selected variable
given `I = i`. For the second one, if `δ` and `δ'` have the same law and `I` is an index independent
of the pair, the variable that `I` selects is independent of `I`: the constant family equal to it
satisfies the hypotheses of conditionality with the family `(δ, δ')`, so that `δ` and `δ'` both have
its validity.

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
  intro LawInvariant Conditionality
  constructor
  · intro hlaw ι _ _ _ I δ δ' hI hδ hδ' h h' heq i hi
    exact hlaw _ _ (hδ i) (hδ' i) (h.map_eq_of_select_ae_eq h' hI hδ hδ' heq hi)
  · intro hindex hcond δ δ' hδ hδ' hmap
    obtain ⟨I, hI, hIZ, htrue, hfalse⟩ := hindex (fun ω ↦ (δ ω, δ' ω)) (hδ.prodMk hδ')
    let d : Bool → Ω → 𝓓 := fun b ↦ cond b δ δ'
    have hd (b : Bool) : Measurable (d b) := by cases b <;> assumption
    have hdI : IndepFun I (fun ω b ↦ d b ω) P := by
      have hφ : Measurable fun (z : 𝓓 × 𝓓) (b : Bool) ↦ cond b z.1 z.2 :=
        .of_eval fun b ↦ by cases b <;> [exact measurable_snd; exact measurable_fst]
      have h := hIZ.comp measurable_id hφ
      have heq : (fun ω b ↦ d b ω) =
          (fun (z : 𝓓 × 𝓓) (b : Bool) ↦ cond b z.1 z.2) ∘ fun ω ↦ (δ ω, δ' ω) := by
        ext ω b
        cases b <;> rfl
      rwa [heq]
    have hsel : IndepFun I (fun ω ↦ d (I ω) ω) P :=
      hdI.indepFun_select hI hd (μ := P.map δ) fun b ↦ by cases b <;> simp [d, hmap]
    have hsel' : IndepFun I (fun ω (_ : Bool) ↦ d (I ω) ω) P :=
      hsel.comp measurable_id (ψ := fun x (_ : Bool) ↦ x) (.of_eval fun _ ↦ measurable_id)
    have hV (b : Bool) (hb : P (I ⁻¹' {b}) ≠ 0) : V (d b) ↔ V fun ω ↦ d (I ω) ω :=
      hcond Bool I d (fun _ ω ↦ d (I ω) ω) hI hd (fun _ ↦ measurable_select hI hd) hdI hsel'
        (ae_of_all _ fun _ ↦ rfl) b hb
    exact (hV true htrue).trans (hV false hfalse).symm

end Koning2026Axioms
