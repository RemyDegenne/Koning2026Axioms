/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Theorem 3: p-validity

On a probability space, a notion of validity of evidence variables that extends classical testing
[Kon26b, Axiom E2], is monotone [Kon26b, Axiom E4] and is stable under countable suprema of
comonotone valid evidence variables [Kon26b, Axiom E5] is p-validity: an evidence variable `e` is
valid exactly when `P(e ≽ r_α) ≤ α` for every `α ∈ (0, 1)`, that is `P(e ≥ 1 / α) ≤ α`
[Kon26b, Theorem 3]. Validity of `e` is membership of its law in `V`.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **P-validity** [Kon26b, Theorem 3]. -/
theorem theorem_3 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Set (Measure ℝ≥0∞)} (hcal : ExtendsClassicalTesting V)
    (hmono : ∀ e e' : Ω → ℝ≥0∞, Measurable e → Measurable e' → (∀ ω, e' ω ∈ evidenceValues) →
      P.map e ∈ V → e' ≤ e → P.map e' ∈ V)
    (hcomon : ∀ e : ℕ → Ω → ℝ≥0∞, (∀ i, Measurable (e i)) →
      (∀ i ω, e i ω ∈ evidenceValues) → IsComonotone e → (∀ i, P.map (e i) ∈ V) →
        (∀ ω, ⨆ i, e i ω ∈ evidenceValues) → P.map (fun ω ↦ ⨆ i, e i ω) ∈ V)
    {e : Ω → ℝ≥0∞} (he : Measurable e) (heE : ∀ ω, e ω ∈ evidenceValues) :
    P.map e ∈ V ↔ ∀ a ∈ Ioo (0 : ℝ) 1, P {ω | ENNReal.ofReal a⁻¹ ≤ e ω} ≤ ENNReal.ofReal a := by
  sorry

end Koning2026Axioms
