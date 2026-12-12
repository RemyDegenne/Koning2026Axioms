/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs

/-!
# Corollary 5: closure into an e-measure

For a class `ℋ` of hypotheses (sets of distributions `M`) and an e-function `e` on `ℋ`, let
`L P e = sup {e H | H ∈ ℋ, P ∈ H}` and `ē H = inf {L P e | P ∈ H}`. Then `ē` is the greatest
e-function supported by `e` under every `P` (`L P e' ≤ L P e` for every `P`), it is an e-measure
(`ē (⋃ 𝒮) = inf {ē H | H ∈ 𝒮}` whenever the union is in `ℋ`), and `e ↦ ē` is extensive, preserves
`L P`, and is idempotent and monotone on `ℋ` [Kon26b, Corollary 5].

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **Closure into an e-measure** [Kon26b, Corollary 5]. -/
theorem corollary_5 {M : Type*} (ℋ : Set (Set M)) :
    let Lf : M → (Set M → ℝ≥0∞) → ℝ≥0∞ := fun P e ↦ ⨆ H ∈ ℋ, ⨆ (_ : P ∈ H), e H
    let cl : (Set M → ℝ≥0∞) → Set M → ℝ≥0∞ := fun e H ↦ ⨅ P ∈ H, Lf P e
    (∀ e e' : Set M → ℝ≥0∞, (∀ P, Lf P e' ≤ Lf P e) ↔ ∀ H ∈ ℋ, e' H ≤ cl e H) ∧
    (∀ (e : Set M → ℝ≥0∞) (𝒮 : Set (Set M)), 𝒮 ⊆ ℋ → ⋃₀ 𝒮 ∈ ℋ →
      cl e (⋃₀ 𝒮) = ⨅ H ∈ 𝒮, cl e H) ∧
    (∀ e : Set M → ℝ≥0∞, ∀ H ∈ ℋ, e H ≤ cl e H) ∧
    (∀ (e : Set M → ℝ≥0∞) (P : M), Lf P (cl e) = Lf P e) ∧
    (∀ e : Set M → ℝ≥0∞, ∀ H ∈ ℋ, cl (cl e) H = cl e H) ∧
    (∀ e e' : Set M → ℝ≥0∞, (∀ H ∈ ℋ, e H ≤ e' H) → ∀ H ∈ ℋ, cl e H ≤ cl e' H) := by
  intro Lf cl
  have hle_Lf (e : Set M → ℝ≥0∞) {H : Set M} (hH : H ∈ ℋ) {P : M} (hP : P ∈ H) : e H ≤ Lf P e :=
    le_iSup₂_of_le H hH (le_iSup_of_le hP le_rfl)
  -- An e-function has smaller losses than `e` exactly when it is below the closure of `e`.
  have hgc (e e' : Set M → ℝ≥0∞) : (∀ P, Lf P e' ≤ Lf P e) ↔ ∀ H ∈ ℋ, e' H ≤ cl e H :=
    ⟨fun h H hH ↦ le_iInf₂ fun P hP ↦ (hle_Lf e' hH hP).trans (h P),
      fun h P ↦ iSup₂_le fun H hH ↦ iSup_le fun hP ↦ (h H hH).trans (iInf₂_le P hP)⟩
  have hext (e : Set M → ℝ≥0∞) : ∀ H ∈ ℋ, e H ≤ cl e H := (hgc e e).1 fun _ ↦ le_rfl
  have hLf (e : Set M → ℝ≥0∞) (P : M) : Lf P (cl e) = Lf P e :=
    le_antisymm ((hgc e (cl e)).2 (fun _ _ ↦ le_rfl) P)
      (iSup₂_mono fun H hH ↦ iSup_mono fun _ ↦ hext e H hH)
  refine ⟨hgc, fun e 𝒮 _ _ ↦ iInf_sUnion 𝒮 fun P ↦ Lf P e, hext, hLf, fun e H _ ↦ ?_,
    fun e e' h ↦ (hgc e' (cl e)).1 fun P ↦ ?_⟩
  · simp only [cl, hLf]
  · rw [hLf]
    exact iSup₂_mono fun H hH ↦ iSup_mono fun _ ↦ h H hH

end Koning2026Axioms
