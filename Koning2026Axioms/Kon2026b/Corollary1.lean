/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Corollary 1: composite hypotheses

For a composite hypothesis `Hyp` and notions of validity `V P`, `P ∈ Hyp`, each satisfying the
axioms of Theorem 1, a decision `δ` with values in the evidence space is valid under every
`P ∈ Hyp` exactly when its expected e-value is at most `1` under every `P ∈ Hyp`
[Kon26b, Corollary 1].

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **Composite hypotheses** [Kon26b, Corollary 1]. -/
theorem corollary_1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {Hyp : Set (Measure Ω)}
    (hHyp : ∀ P ∈ Hyp, IsProbabilityMeasure P) {V : Measure Ω → Set (Measure ℝ≥0∞)}
    (hV : ∀ P ∈ Hyp, ExtendsClassicalTesting (V P) ∧ SelectsLevel (V P)) {δ : Ω → ℝ≥0∞}
    (hδ : Measurable δ) (hδE : ∀ ω, δ ω ∈ evidenceValues) :
    (∀ P ∈ Hyp, P.map δ ∈ V P) ↔ ∀ P ∈ Hyp, ∫⁻ ω, δ ω ∂P ≤ 1 := by
  sorry

end Koning2026Axioms
