/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Proposition 4: optimal decisions from optimal evidence

Let validity `VE` of evidence variables be monotone, decisions be preordered pointwise, and `⊴` be
a preorder on decision variables compatible with the pointwise preorder. It induces a preorder on
evidence variables: `e ⊴ e'` when every decision variable supported by `e` is `⊴` some decision
variable supported by `e'`. If a valid `e*` is preferred to every valid evidence variable, and
`δ*` selects at every `x` a greatest decision supported by `e*`, then `δ*` is valid and preferred
to every valid decision variable [Kon26b, Proposition 4].

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **Optimal decisions from optimal evidence** [Kon26b, Proposition 4]. -/
theorem proposition_4 {Ω 𝓓 𝓔 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓓]
    [MeasurableSpace 𝓔] [Preorder 𝓓] [Preorder 𝓔] {π : 𝓓 → 𝓔} (hπ : Measurable π)
    {VE : (Ω → 𝓔) → Prop} (hmono : ∀ e e' : Ω → 𝓔, Measurable e' → VE e → e' ≤ e → VE e')
    {r : (Ω → 𝓓) → (Ω → 𝓓) → Prop} [IsTrans (Ω → 𝓓) r]
    (hr : ∀ δ δ' : Ω → 𝓓, δ ≤ δ' → r δ δ')
    {e : Ω → 𝓔} (he : VE e)
    (hpref : ∀ e' : Ω → 𝓔, Measurable e' → VE e' → ∀ δ : Ω → 𝓓, Measurable δ →
      (∀ x, π (δ x) ≤ e' x) → ∃ δ' : Ω → 𝓓, Measurable δ' ∧ (∀ x, π (δ' x) ≤ e x) ∧ r δ δ')
    {δ : Ω → 𝓓} (hδ : Measurable δ) (hδe : ∀ x, π (δ x) ≤ e x)
    (hδmax : ∀ x d, π d ≤ e x → d ≤ δ x) :
    VE (π ∘ δ) ∧ ∀ δ' : Ω → 𝓓, Measurable δ' → VE (π ∘ δ') → r δ' δ := by
  refine ⟨hmono e _ (hπ.comp hδ) he hδe, fun δ' hδ' hVE ↦ ?_⟩
  -- The evidence `π ∘ δ'` supports `δ'`, so `e` supports some `δ''` preferred to `δ'`.
  obtain ⟨δ'', -, hδ''e, hr'⟩ := hpref (π ∘ δ') (hπ.comp hδ') hVE δ' hδ' fun _ ↦ le_rfl
  exact _root_.trans hr' (hr δ'' δ fun x ↦ hδmax x (δ'' x) (hδ''e x))

end Koning2026Axioms
