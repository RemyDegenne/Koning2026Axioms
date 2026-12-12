/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# An analytic set that is not a Borel set

The Baire space `ℕ → ℕ` has an analytic subset that is not a Borel set (Suslin's theorem). With the
universal measurability of analytic sets (Tau Ceti's `MeasureTheory.AnalyticSet.nullMeasurableSet`),
it is a set that is null-measurable for every finite measure and not measurable: a property of all
the probability measures of a standard Borel space does not give a Borel set or function without a
measurability assumption.

## Main statements

* `MeasureTheory.exists_analyticSet_not_measurableSet`: there is an analytic subset of `ℕ → ℕ`
  that is not measurable.

## References

* [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995: Theorem 14.2.
-/

public section

open Set TopologicalSpace

namespace MeasureTheory

/-- **Suslin's theorem** [Kec95, Theorem 14.2]: the Baire space has an analytic subset that is not a
Borel set. It is the set of the `x` such that the section at `x` of a closed set that is universal
for the closed subsets of `(ℕ → ℕ) × (ℕ → ℕ)` has a point above `x`. -/
theorem exists_analyticSet_not_measurableSet :
    ∃ s : Set (ℕ → ℕ), AnalyticSet s ∧ ¬MeasurableSet s := by
  classical
  -- A countable basis of `(ℕ → ℕ) × (ℕ → ℕ)`, enumerated together with the empty set.
  obtain ⟨b, hb_count, -, hb⟩ := exists_countable_basis ((ℕ → ℕ) × (ℕ → ℕ))
  obtain ⟨B, hB⟩ := (hb_count.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hB_open (k : ℕ) : IsOpen (B k) := by
    rcases (hB ▸ mem_range_self k : B k ∈ insert ∅ b) with h | h
    · rw [h]
      exact isOpen_empty
    · exact hb.isOpen h
  -- The diagonal of the universal closed set `{(x, p) | ∀ n, p ∉ B (x n)}`.
  set W : Set ((ℕ → ℕ) × (ℕ → ℕ)) := {p | ∀ n, p ∉ B (p.1 n)}
  have hW : IsClosed W := by
    have h : Wᶜ = ⋃ n, ⋃ k, (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ p.1 n) ⁻¹' {k} ∩ B k := by
      ext p
      simp [W]
    rw [← isOpen_compl_iff, h]
    exact isOpen_iUnion fun n ↦ isOpen_iUnion fun k ↦
      ((isOpen_discrete _).preimage (by fun_prop)).inter (hB_open k)
  refine ⟨Prod.fst '' W, hW.analyticSet.image_of_continuous continuous_fst, fun hA ↦ ?_⟩
  -- If it were a Borel set, its complement would be the projection of a closed set `F`.
  obtain ⟨F, hF, hFA⟩ : ∃ F : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed F ∧
      ∀ x, x ∉ Prod.fst '' W ↔ ∃ y, (x, y) ∈ F := by
    obtain ⟨β, _, _, f, hf, h⟩ := analyticSet_iff_exists_polishSpace_range.1 hA.compl.analyticSet
    rcases isEmpty_or_nonempty β with _ | _
    · refine ⟨∅, isClosed_empty, fun x ↦ ?_⟩
      rw [← mem_compl_iff, ← h]
      simp
    · obtain ⟨g, hg, hg_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
      refine ⟨{p | f (g p.2) = p.1}, isClosed_eq (by fun_prop) (by fun_prop), fun x ↦ ?_⟩
      rw [← mem_compl_iff, ← h, mem_range, hg_surj.exists]
      rfl
  -- `F` is the section of the universal closed set at some `x₀`.
  have hne : {k | B k ⊆ Fᶜ}.Nonempty := by
    obtain ⟨k, hk⟩ : ∅ ∈ range B := hB ▸ mem_insert _ _
    exact ⟨k, by simp [hk]⟩
  obtain ⟨x₀, hx₀⟩ := ({k | B k ⊆ Fᶜ}.to_countable).exists_eq_range hne
  have hsec (p : (ℕ → ℕ) × (ℕ → ℕ)) : p ∈ F ↔ ∀ n, p ∉ B (x₀ n) := by
    refine ⟨fun hp n hn ↦ ?_, fun h ↦ by_contra fun hp ↦ ?_⟩
    · have : x₀ n ∈ {k | B k ⊆ Fᶜ} := hx₀ ▸ mem_range_self n
      exact this hn hp
    · obtain ⟨u, hu, hpu, huF⟩ := hb.exists_subset_of_mem_open (show p ∈ Fᶜ from hp)
        hF.isOpen_compl
      obtain ⟨k, rfl⟩ : u ∈ range B := hB ▸ mem_insert_of_mem _ hu
      obtain ⟨n, rfl⟩ : k ∈ range x₀ := hx₀ ▸ huF
      exact h n hpu
  -- At `x₀`, the diagonal set and its complement coincide.
  have h := hFA x₀
  simp only [hsec] at h
  have h' : x₀ ∈ Prod.fst '' W ↔ ∃ y, ∀ n, (x₀, y) ∉ B (x₀ n) := by
    constructor
    · rintro ⟨⟨x, y⟩, hp, rfl⟩
      exact ⟨y, hp⟩
    · rintro ⟨y, hy⟩
      exact ⟨(x₀, y), hy, rfl⟩
  rw [← h'] at h
  exact iff_not_self h.symm

end MeasureTheory
