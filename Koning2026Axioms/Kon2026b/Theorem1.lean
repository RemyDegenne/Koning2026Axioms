/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Theorem 1: validity at data-dependent levels

Testing at a random level `α̃` gives a decision whose law is a law on the evidence space. Validity
at data-dependent levels that satisfies law invariance, extends classical testing and is stable
under independent selection of the level [Kon26b, Axioms 1–3] is exactly the expected size
distortion `E[P(φ(α̃) = r_α̃ | α̃) / α̃] ≤ 1`, which is the expected e-value `∫ x dμ ≤ 1` of the
law `μ` of the decision; and this criterion satisfies the axioms [Kon26b, Theorem 1].

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **Validity at data-dependent levels** [Kon26b, Theorem 1]: the expected size distortion is the
unique notion of validity that satisfies the axioms. -/
theorem theorem_1 :
    (ExtendsClassicalTesting {μ | ∫⁻ x, x ∂μ ≤ 1} ∧ SelectsLevel {μ | ∫⁻ x, x ∂μ ≤ 1}) ∧
      ∀ V : Set (Measure ℝ≥0∞), ExtendsClassicalTesting V → SelectsLevel V →
        ∀ μ : Measure ℝ≥0∞, IsProbabilityMeasure μ → μ evidenceValuesᶜ = 0 →
          (μ ∈ V ↔ ∫⁻ x, x ∂μ ≤ 1) := by
  sorry

end Koning2026Axioms
