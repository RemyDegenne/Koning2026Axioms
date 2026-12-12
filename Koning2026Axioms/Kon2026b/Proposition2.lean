/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Proposition 2: supported decisions are post-hoc valid

Let validity `VE` of evidence variables be monotone [Kon26b, Axiom E4], and let decisions be
valid when their evidence `π ∘ δ` is. If an evidence variable `e` is valid, the decisions
supported by `e`, `{d | π d ≼ e x}`, form a post-hoc valid decision set
[Kon26b, Proposition 2].

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **Supported decisions are post-hoc valid** [Kon26b, Proposition 2]. -/
theorem proposition_2 {Ω 𝓓 𝓔 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓓]
    [MeasurableSpace 𝓔] [Preorder 𝓔] {π : 𝓓 → 𝓔} (hπ : Measurable π) {VE : (Ω → 𝓔) → Prop}
    (hmono : ∀ e e' : Ω → 𝓔, Measurable e' → VE e → e' ≤ e → VE e') {e : Ω → 𝓔} (he : VE e) :
    IsPostHocValid VE π (fun x ↦ supported π (e x)) :=
  fun δ hδ hδe ↦ hmono e (π ∘ δ) (hπ.comp hδ) he hδe

end Koning2026Axioms
