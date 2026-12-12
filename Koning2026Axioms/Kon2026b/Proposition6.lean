/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Proposition 6: antitone e-functions

Let `e H x` be an e-function, antitone in the hypothesis on a class `ℋ`, and assume that every
member `P` of `Hyp` has a smallest true hypothesis in `ℋ`. Then the e-function is uniformly valid,
`E_P[sup {e H X | H ∈ ℋ, P ∈ H}] ≤ 1` for every `P ∈ Hyp`, exactly when `E_P[e H_P X] ≤ 1` for every
`P ∈ Hyp`, with `H_P` its smallest true hypothesis [Kon26b, Proposition 6].

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **Uniform validity of antitone e-functions** [Kon26b, Proposition 6]. -/
theorem proposition_6 {Ω : Type*} {mΩ : MeasurableSpace Ω} {Hyp : Set (Measure Ω)}
    {ℋ : Set (Set (Measure Ω))} {e : Set (Measure Ω) → Ω → ℝ≥0∞}
    (hanti : ∀ H ∈ ℋ, ∀ H' ∈ ℋ, H ⊆ H' → ∀ x, e H' x ≤ e H x)
    (hsmall : ∀ P ∈ Hyp, ∃ H ∈ ℋ, P ∈ H ∧ ∀ G ∈ ℋ, P ∈ G → H ⊆ G) :
    (∀ P ∈ Hyp, ∫⁻ x, (⨆ H ∈ ℋ, ⨆ (_ : P ∈ H), e H x) ∂P ≤ 1) ↔
      ∀ P ∈ Hyp, ∀ H ∈ ℋ, P ∈ H → (∀ G ∈ ℋ, P ∈ G → H ⊆ G) → ∫⁻ x, e H x ∂P ≤ 1 := by
  -- The supremum over the true hypotheses is attained at a smallest one.
  have hsup {P : Measure Ω} {H : Set (Measure Ω)} (hH : H ∈ ℋ) (hPH : P ∈ H)
      (hmin : ∀ G ∈ ℋ, P ∈ G → H ⊆ G) (x : Ω) : ⨆ G ∈ ℋ, ⨆ (_ : P ∈ G), e G x = e H x :=
    le_antisymm (iSup₂_le fun G hG ↦ iSup_le fun hPG ↦ hanti H hH G hG (hmin G hG hPG) x)
      (le_iSup₂_of_le H hH (le_iSup_of_le hPH le_rfl))
  refine ⟨fun h P hP H hH hPH hmin ↦ ?_, fun h P hP ↦ ?_⟩
  · simpa only [hsup hH hPH hmin] using h P hP
  · obtain ⟨H, hH, hPH, hmin⟩ := hsmall P hP
    simpa only [hsup hH hPH hmin] using h P hP H hH hPH hmin

end Koning2026Axioms
