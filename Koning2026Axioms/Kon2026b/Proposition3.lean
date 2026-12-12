/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Proposition 3: the least supporting evidence

Let validity `VE` of evidence variables, with values in a complete lattice, be monotone
[Kon26b, Axiom E4] and continuous from below [Kon26b, Axiom E7]. If the least supporting evidence
`e_C x = sup {π d | d ∈ C x}` of a decision set `C` is the increasing limit of the evidence of
measurable selections of `C`, then `C` is post-hoc valid exactly when `e_C` is valid
[Kon26b, Proposition 3]. The paper also asks `e_C` to be measurable, which the proof does not
use.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **The least supporting evidence** [Kon26b, Proposition 3]. -/
theorem proposition_3 {Ω 𝓓 𝓔 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓓]
    [MeasurableSpace 𝓔] [CompleteLattice 𝓔] {π : 𝓓 → 𝓔} (hπ : Measurable π)
    {VE : (Ω → 𝓔) → Prop} (hmono : ∀ e e' : Ω → 𝓔, Measurable e' → VE e → e' ≤ e → VE e')
    (hcont : ∀ e : ℕ → Ω → 𝓔, (∀ k, VE (e k)) → Monotone e → VE (⨆ k, e k))
    {C : Ω → Set 𝓓}
    (hsel : ∃ δ : ℕ → Ω → 𝓓, (∀ k, Measurable (δ k)) ∧ (∀ k x, δ k x ∈ C x) ∧
      Monotone (fun k x ↦ π (δ k x)) ∧ ∀ x, ⨆ k, π (δ k x) = ⨆ d ∈ C x, π d) :
    IsPostHocValid VE π C ↔ VE fun x ↦ ⨆ d ∈ C x, π d := by
  refine ⟨fun hC ↦ ?_, fun he δ hδ hδC ↦
    hmono _ (π ∘ δ) (hπ.comp hδ) he fun x ↦ le_iSup₂_of_le (δ x) (hδC x) le_rfl⟩
  obtain ⟨δ, hδ, hδC, hδmono, hδsup⟩ := hsel
  have hsup : (fun x ↦ ⨆ d ∈ C x, π d) = ⨆ k, π ∘ δ k := by
    ext1 x
    rw [iSup_apply, ← hδsup x]
    rfl
  rw [hsup]
  exact hcont _ (fun k ↦ hC (δ k) (hδ k) (hδC k)) hδmono

end Koning2026Axioms
