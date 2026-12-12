/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs
import Koning2026Axioms.Kon2026b.Score

/-!
# Corollary 2: recovering calibration to classical testing

Let validity of the laws on `D` be the expected-loss bound for a measurable loss `L` whose
minimum `0` is attained at a decision `n`. For a decision `d` whose recovered level
`α(d) = q_{δ_d}` (`maxValidMix` of the point mass at `d`) lies in `(0, 1)`, a `{n, d}`-valued
decision variable is valid exactly when it selects `d` with probability at most `α(d)`
[Kon26b, Corollary 2]. The paper assumes the axioms of Theorem 4 and takes `L` from it; the
statement assumes the representation directly. The hypotheses `0 < α(d) < 1` are not needed.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **Recovering calibration to classical testing** [Kon26b, Corollary 2]. The hypotheses
`0 < α(d) < 1` of the paper are not needed. -/
theorem corollary_2 {D : Type*} [MeasurableSpace D] {L : D → ℝ≥0∞} (hL : Measurable L) {n : D}
    (hn : L n = 0) {d : D}
    (hd₀ : 0 < maxValidMix {μ | ∫⁻ x, L x ∂μ ≤ 1} (Measure.dirac d))
    (hd₁ : maxValidMix {μ | ∫⁻ x, L x ∂μ ≤ 1} (Measure.dirac d) < 1) {p : ℝ≥0∞} (hp : p ≤ 1) :
    ∫⁻ x, L x ∂(p • Measure.dirac d + (1 - p) • Measure.dirac n) ≤ 1 ↔
      p ≤ maxValidMix {μ | ∫⁻ x, L x ∂μ ≤ 1} (Measure.dirac d) := by
  -- The hypotheses `0 < α(d) < 1` are not needed.
  have _ := And.intro hd₀ hd₁
  have hmix : ∫⁻ x, L x ∂(p • Measure.dirac d + (1 - p) • Measure.dirac n) = p * L d := by
    simp [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hL, hn]
  refine ⟨fun h ↦ le_maxValidMix hp h, fun h ↦ ?_⟩
  -- A mixture that selects `d` with probability `q` has expected loss at least `q L d`.
  have hle : maxValidMix {μ | ∫⁻ x, L x ∂μ ≤ 1} (Measure.dirac d) ≤ (L d)⁻¹ := by
    refine iSup_le fun q ↦ iSup_le fun _ ↦ iSup_le ?_
    rintro ⟨ν, -, h⟩
    rw [mem_ofPred_eq, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hL] at h
    exact ENNReal.le_inv_iff_mul_le.2 (le_self_add.trans h)
  rw [hmix]
  exact ENNReal.le_inv_iff_mul_le.1 (h.trans hle)

end Koning2026Axioms
