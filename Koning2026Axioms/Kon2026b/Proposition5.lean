/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Proposition 5: the closure operator

Let validity `VE` of evidence variables be monotone, and `close δ` be a measurable best supported
improvement of `δ`: at every `x` a greatest decision among those whose evidence is at most that
of `δ`. Then `close` preserves validity, is extensive and idempotent up to indifference; if `π` is
monotone, `close` is monotone and preserves the evidence up to indifference
[Kon26b, Proposition 5].

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **The closure operator** [Kon26b, Proposition 5]. -/
theorem proposition_5 {Ω 𝓓 𝓔 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓓]
    [MeasurableSpace 𝓔] [Preorder 𝓓] [Preorder 𝓔] {π : 𝓓 → 𝓔} (hπ : Measurable π)
    {VE : (Ω → 𝓔) → Prop} (hmono : ∀ e e' : Ω → 𝓔, Measurable e' → VE e → e' ≤ e → VE e')
    {close : (Ω → 𝓓) → (Ω → 𝓓)} (hmeas : ∀ δ, Measurable δ → Measurable (close δ))
    (hsupp : ∀ δ x, π (close δ x) ≤ π (δ x))
    (hgreatest : ∀ δ x d, π d ≤ π (δ x) → d ≤ close δ x) :
    (∀ δ, Measurable δ → VE (π ∘ δ) → VE (π ∘ close δ)) ∧ (∀ δ, δ ≤ close δ) ∧
      (∀ δ, close (close δ) ≤ close δ ∧ close δ ≤ close (close δ)) ∧
      (Monotone π → Monotone close ∧ ∀ δ x, π (close δ x) ≤ π (δ x) ∧ π (δ x) ≤ π (close δ x)) := by
  have hext (δ : Ω → 𝓓) : δ ≤ close δ := fun x ↦ hgreatest δ x (δ x) le_rfl
  refine ⟨fun δ hδ hVE ↦ hmono _ _ (hπ.comp (hmeas δ hδ)) hVE (hsupp δ), hext,
    fun δ ↦ ⟨fun x ↦ hgreatest δ x _ ((hsupp (close δ) x).trans (hsupp δ x)), hext _⟩,
    fun hπmono ↦ ⟨fun δ δ' hδ x ↦ hgreatest δ' x _ ((hsupp δ x).trans (hπmono (hδ x))),
      fun δ x ↦ ⟨hsupp δ x, hπmono (hext δ x)⟩⟩⟩

end Koning2026Axioms
