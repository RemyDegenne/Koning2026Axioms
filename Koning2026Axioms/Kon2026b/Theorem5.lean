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
nonnegative, so that every expectation is defined. The measurability of `u` and of `e*` is not
needed.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **Optimal decisions from optimal e-variables** [Kon26b, Theorem 5], for nonnegative
utilities. The measurability of `u` and of `e` is not needed. -/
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
  -- The measurability of `u` and of `e` is not needed.
  have _ := And.intro hu he
  -- At every `x`, the decision `δ x` attains the utility induced by the e-value `e x`.
  have hδU (x : Ω) : u (δ x) = ⨆ (d : D) (_ : L d ≤ e x), u d :=
    le_antisymm (le_iSup₂_of_le (δ x) (hδL x) le_rfl) (iSup₂_le (hδu x))
  have hvalid : ∫⁻ x, L (δ x) ∂P ≤ 1 := (lintegral_mono hδL).trans heP
  refine ⟨hvalid, le_antisymm (le_iSup₂_of_le δ hδ (le_iSup_of_le hvalid le_rfl)) ?_,
    lintegral_congr hδU⟩
  -- A valid decision variable `δ'` gives the e-variable `L ∘ δ'`.
  refine iSup₂_le fun δ' hδ' ↦ iSup_le fun hδ'P ↦ ?_
  calc ∫⁻ x, u (δ' x) ∂Q
    _ ≤ ∫⁻ x, (⨆ (d : D) (_ : L d ≤ L (δ' x)), u d) ∂Q :=
      lintegral_mono fun x ↦ le_iSup₂_of_le (δ' x) le_rfl le_rfl
    _ ≤ ∫⁻ x, (⨆ (d : D) (_ : L d ≤ e x), u d) ∂Q := hopt _ (hL.comp hδ') hδ'P
    _ = ∫⁻ x, u (δ x) ∂Q := (lintegral_congr hδU).symm

end Koning2026Axioms
