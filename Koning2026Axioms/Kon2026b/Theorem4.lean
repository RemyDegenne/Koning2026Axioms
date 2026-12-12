/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs
import Koning2026Axioms.Kon2026b.ExpectedLoss
import Koning2026Axioms.Kon2026b.Score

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
  -- The normalized loss given by the axioms.
  have hex (hvalid : SelectsValid V) (hinvalid : SelectsInvalid V) (hstab : StableInvalidity V)
      (hmeas : MeasurableValidity V) : ∃ L : D → ℝ≥0∞, Measurable L ∧
        ((∃ d, L d ≠ ⊤) → ⨅ d, L d = 0) ∧
        ∀ μ : Measure D, IsProbabilityMeasure μ → (μ ∈ V ↔ ∫⁻ d, L d ∂μ ≤ 1) := by
    obtain ⟨L, hL, hinf, h⟩ := hvalid.exists_loss_bernoulliMeasure hinvalid hstab
    exact ⟨L, hL hmeas, hinf, fun μ _ ↦ hvalid.mem_iff_lintegral_le_one hinvalid (hL hmeas) h μ⟩
  refine ⟨⟨fun ⟨hvalid, hinvalid, hstab, hmeas⟩ ↦ ?_,
    fun ⟨L, hL, hV⟩ ↦ axioms_of_forall_mem_iff_lintegral_le_one hL hV⟩,
    fun hvalid hinvalid hstab hmeas ⟨μ₀, _, h0, h1⟩ ↦ ?_⟩
  · obtain ⟨L, hL, -, hV⟩ := hex hvalid hinvalid hstab hmeas
    exact ⟨L, hL, hV⟩
  · obtain ⟨L, hL, hinf, hV⟩ := hex hvalid hinvalid hstab hmeas
    obtain ⟨b, -, hb⟩ := exists_one_lt_lt_top hL hV h0 h1
    have hinf0 := hinf ⟨b, hb.ne⟩
    exact ⟨L, ⟨hL, hinf0, hV⟩, fun L' ⟨hL', hinf', hV'⟩ ↦
      eq_of_forall_mem_iff_lintegral_le_one hL' hL hV' hV hinf' hinf0 h0 h1⟩

end Koning2026Axioms
