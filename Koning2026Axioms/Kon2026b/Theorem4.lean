/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Theorem 4: the expected-loss representation

A notion of validity on a measurable decision space `D`, represented by its set of valid laws, is
stable under independent selection [Kon26b, Axiom E3] and under invalidity [Kon26b, Axiom E6], with
measurable sets of valid indices, exactly when there is a measurable loss `L : D → [0, ∞]` such that
a law is valid exactly when its expected loss is at most `1`; if some law has `0 < q < 1`, the loss
with infimum `0` is unique [Kon26b, Theorem 4].

The paper assumes the measurability of the valid indices in a footnote, as a convention. It is an
axiom here, `MeasurableValidity`: without it the loss may be non-measurable
(`not_forall_exists_measurable_loss`).

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **The expected-loss representation** [Kon26b, Theorem 4]. The measurability of the valid
indices, a convention of the paper, is one of the axioms. -/
theorem theorem_4 {D : Type*} [MeasurableSpace D] (V : Set (Measure D)) :
    (SelectsValid V ∧ SelectsInvalid V ∧ StableInvalidity V ∧ MeasurableValidity V ↔
      ∃ L : D → ℝ≥0∞, Measurable L ∧
        ∀ μ : Measure D, IsProbabilityMeasure μ → (μ ∈ V ↔ ∫⁻ d, L d ∂μ ≤ 1)) ∧
    (SelectsValid V → SelectsInvalid V → StableInvalidity V → MeasurableValidity V →
      (∃ μ₀ : Measure D, IsProbabilityMeasure μ₀ ∧ 0 < maxValidMix V μ₀ ∧
        maxValidMix V μ₀ < 1) →
      ∃! L : D → ℝ≥0∞, Measurable L ∧ ⨅ d, L d = 0 ∧
        ∀ μ : Measure D, IsProbabilityMeasure μ → (μ ∈ V ↔ ∫⁻ d, L d ∂μ ≤ 1)) := by
  sorry

end Koning2026Axioms
