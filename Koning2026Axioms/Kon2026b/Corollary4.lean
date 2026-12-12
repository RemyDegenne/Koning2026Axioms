/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Corollary 4: the e-closure principle

For finitely many hypotheses indexed by `ι`, a composite family `Hyp` of measures, and
losses `L P R` of the rejection sets `R`, a nonempty decision set `C` of rejection sets is
post-hoc valid under every `P ∈ Hyp` (every selection `R` of `C` has `E_P[L P R] ≤ 1`) exactly when
it is supported by a family `(e P)` of e-variables valid under each `P`:
`L P R ≤ e P x` for every `R ∈ C x` [Kon26b, Corollary 4], which recovers the e-closure principle of
Xu et al. Selections are measurable as maps to the finite set of rejection sets.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **The e-closure principle** [Kon26b, Corollary 4]. -/
theorem corollary_4 {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Finite ι] {Hyp : Set (Measure Ω)}
    (L : Measure Ω → Finset ι → ℝ≥0∞)
    {C : Ω → Set (Finset ι)} (hC : ∀ R, MeasurableSet {x | R ∈ C x}) (hne : ∀ x, (C x).Nonempty) :
    (∀ P ∈ Hyp, ∀ R : Ω → Finset ι, (∀ R₀, MeasurableSet {x | R x = R₀}) → (∀ x, R x ∈ C x) →
        ∫⁻ x, L P (R x) ∂P ≤ 1) ↔
      ∃ e : Measure Ω → Ω → ℝ≥0∞, (∀ P ∈ Hyp, Measurable (e P) ∧ ∫⁻ x, e P x ∂P ≤ 1) ∧
        ∀ x, ∀ R ∈ C x, ∀ P ∈ Hyp, L P R ≤ e P x := by
  sorry

end Koning2026Axioms
