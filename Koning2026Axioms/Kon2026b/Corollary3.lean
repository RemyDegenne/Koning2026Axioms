/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Corollary 3: expected-loss guarantees for every member of a hypothesis

A family of notions of validity `V P`, indexed by the members `P` of a hypothesis, satisfies the
axioms of Theorem 4 for every `P` exactly when there are measurable losses `L P` such that a law is
valid under `P` exactly when its expected loss `L P` is at most `1` [Kon26b, Corollary 3]. The
paper states it for rejection sets of finitely many hypotheses; the statement holds for every
measurable decision space.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **Expected-loss guarantees** [Kon26b, Corollary 3]. -/
theorem corollary_3 {D Hyp : Type*} [MeasurableSpace D] (V : Hyp → Set (Measure D)) :
    (∀ P, SelectsValid (V P) ∧ SelectsInvalid (V P) ∧ StableInvalidity (V P)) ↔
      ∃ L : Hyp → D → ℝ≥0∞, (∀ P, Measurable (L P)) ∧
        ∀ P (μ : Measure D), IsProbabilityMeasure μ → (μ ∈ V P ↔ ∫⁻ d, L P d ∂μ ≤ 1) := by
  sorry

end Koning2026Axioms
