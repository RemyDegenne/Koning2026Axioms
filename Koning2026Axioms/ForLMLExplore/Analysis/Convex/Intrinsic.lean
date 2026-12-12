/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.Analysis.Convex.Intrinsic

/-!
# Proper separation of two convex sets in finite dimension

Two disjoint nonempty convex sets of a finite-dimensional real normed space, with no assumption
that they are closed or have interior points, are *properly* separated: a linear functional is at
most `c` on the first and at least `c` on the second, and is not constant on their union. This
extends `Convex.notMem_intrinsicInterior_iff`, which separates a point from a convex set.

## Main statements

* `Convex.exists_forall_le_forall_ge_exists_lt`: proper separation [Roc70, Theorem 11.3].

## References

* [Roc70] R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970.
-/

public section

open Set
open scoped Pointwise

namespace Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Set E}

/-- **Proper separation** of two disjoint nonempty convex sets in finite dimension, the case of
disjoint sets in [Roc70, Theorem 11.3]. -/
theorem exists_forall_le_forall_ge_exists_lt (hs : Convex ℝ s) (ht : Convex ℝ t)
    (hsn : s.Nonempty) (htn : t.Nonempty) (hst : Disjoint s t) :
    ∃ (f : StrongDual ℝ E) (c : ℝ), (∀ x ∈ s, f x ≤ c) ∧ (∀ y ∈ t, c ≤ f y) ∧
      ∃ x ∈ s, ∃ y ∈ t, f x < f y := by
  -- Separate `0` from the convex set `s - t`.
  have h0 : (0 : E) ∉ intrinsicInterior ℝ (s - t) := by
    intro h
    obtain ⟨x, hx, y, hy, hxy⟩ := intrinsicInterior_subset h
    exact hst.ne_of_mem hx hy (sub_eq_zero.1 hxy)
  obtain ⟨f, hf, _, ⟨x₀, hx₀, y₀, hy₀, rfl⟩, hlt⟩ :=
    ((hs.sub ht).notMem_intrinsicInterior_iff (hsn.sub htn)).1 h0
  have hle (x : E) (hx : x ∈ s) (y : E) (hy : y ∈ t) : f x ≤ f y := by
    simpa using hf _ (sub_mem_sub hx hy)
  have hbdd : BddAbove (f '' s) := ⟨f y₀, forall_mem_image.2 fun x hx ↦ hle x hx y₀ hy₀⟩
  exact ⟨f, sSup (f '' s), fun x hx ↦ le_csSup hbdd (mem_image_of_mem f hx),
    fun y hy ↦ csSup_le (hsn.image f) (forall_mem_image.2 fun x hx ↦ hle x hx y hy),
    x₀, hx₀, y₀, hy₀, by simpa using hlt⟩

end Convex
