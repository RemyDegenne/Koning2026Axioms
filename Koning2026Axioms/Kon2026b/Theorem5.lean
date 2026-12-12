/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Theorem 5: optimal decisions from optimal e-variables

Let validity of decisions be the expected-loss bound `E_P[L(δ)] ≤ 1` of Theorem 4, `u` a utility
on decisions and `U(t) = sup {u d | L d ≤ t}` the induced utility on e-values. If `e*` maximizes
`E_Q[U(e)]` over the e-variables `e` with `E_P[e] ≤ 1`, and `δ*(x)` maximizes `u` subject to
`L(d) ≤ e*(x)` at every `x`, then `δ*` is valid and attains `sup_{δ valid} E_Q[u(δ)] =
E_Q[U(e*)]` [Kon26b, Theorem 5]. The paper's utilities take values in `[-∞, ∞]`; here they are
nonnegative, so that every expectation is defined.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **Optimal decisions from optimal e-variables** [Kon26b, Theorem 5], for nonnegative
utilities. -/
theorem theorem_5 {Ω D : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace D] {P Q : Measure Ω}
    {L : D → ℝ≥0∞} (hL : Measurable L) {u : D → ℝ≥0∞} (hu : Measurable u)
    {e : Ω → ℝ≥0∞} (he : Measurable e) (heP : ∫⁻ x, e x ∂P ≤ 1)
    (hopt : ∀ e' : Ω → ℝ≥0∞, Measurable e' → ∫⁻ x, e' x ∂P ≤ 1 →
      ∫⁻ x, (⨆ (d : D) (_ : L d ≤ e' x), u d) ∂Q ≤ ∫⁻ x, (⨆ (d : D) (_ : L d ≤ e x), u d) ∂Q)
    {δ : Ω → D} (hδ : Measurable δ) (hδL : ∀ x, L (δ x) ≤ e x)
    (hδu : ∀ x d, L d ≤ e x → u d ≤ u (δ x)) :
    ∫⁻ x, L (δ x) ∂P ≤ 1 ∧
      ∫⁻ x, u (δ x) ∂Q = ⨆ (δ' : Ω → D) (_ : Measurable δ') (_ : ∫⁻ x, L (δ' x) ∂P ≤ 1),
        ∫⁻ x, u (δ' x) ∂Q ∧
      ∫⁻ x, u (δ x) ∂Q = ∫⁻ x, (⨆ (d : D) (_ : L d ≤ e x), u d) ∂Q := by
  sorry

end Koning2026Axioms
