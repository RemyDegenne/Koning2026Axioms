/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Proposition 8: power and non-rejections

With the loss `L` of Proposition 7, distinct on the non-rejections, if a valid evidence variable
`e` maximizes the probability `Q(e = r_α)` of rejecting at level `α` under an alternative `Q` among
valid evidence variables, with `Q(e = r_α) < 1`, then exactly one non-rejection `n` has
`L(n) = 0`, and every maximizing evidence variable takes values in `{n, r_α}`, `P`- and
`Q`-almost surely [Kon26b, Proposition 8]. The paper takes `L` from Proposition 7; the statement
assumes its properties.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **Power and non-rejections** [Kon26b, Proposition 8]. -/
theorem proposition_8 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {L : Bool × Ioo (0 : ℝ) 1 → ℝ≥0∞}
    (hL : Measurable L) (hfin : ∀ d, L d ≠ ⊤) (hinf : ⨅ a, L (false, a) = 0)
    (hcal : ∀ a : Ioo (0 : ℝ) 1, L (false, a) < 1 ∧
      ENNReal.ofReal (1 - a) * L (false, a) + ENNReal.ofReal a * L (true, a) = 1)
    (hdist : ∀ b c : Ioo (0 : ℝ) 1, b ≠ c → L (false, b) ≠ L (false, c)) (α : Ioo (0 : ℝ) 1)
    {e : Ω → Bool × Ioo (0 : ℝ) 1} (he : Measurable e) (heP : ∫⁻ x, L (e x) ∂P ≤ 1)
    (hmax : ∀ e' : Ω → Bool × Ioo (0 : ℝ) 1, Measurable e' → ∫⁻ x, L (e' x) ∂P ≤ 1 →
      Q {x | e' x = (true, α)} ≤ Q {x | e x = (true, α)})
    (hlt : Q {x | e x = (true, α)} < 1) :
    (∃! b : Ioo (0 : ℝ) 1, L (false, b) = 0) ∧
      ∀ e' : Ω → Bool × Ioo (0 : ℝ) 1, Measurable e' → ∫⁻ x, L (e' x) ∂P ≤ 1 →
        Q {x | e' x = (true, α)} = Q {x | e x = (true, α)} →
        ∃ b : Ioo (0 : ℝ) 1, L (false, b) = 0 ∧
          (∀ᵐ x ∂P, e' x = (false, b) ∨ e' x = (true, α)) ∧
          ∀ᵐ x ∂Q, e' x = (false, b) ∨ e' x = (true, α) := by
  sorry

end Koning2026Axioms
