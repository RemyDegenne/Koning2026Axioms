/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.Analysis.Convex.Face
public import LMLExplore.Analysis.Convex.Simplex
public import Mathlib.Analysis.Convex.Intrinsic
import Koning2026Axioms.ForLMLExplore.Analysis.Convex.Intrinsic

/-!
# Complementary convex subsets of a convex set

Let `s` be a convex set in a finite-dimensional real normed space and `t` a nonempty convex subset
of `s` with a convex complement in `s`. If `t` is moreover closed in `s`, it is cut out by an affine
function `l` on a face of `s`: `t = {x ∈ F | l x ≤ 0}`, for `F` the smallest face of `s` that
contains `t`. The face is needed: for `s` a triangle, `t` may be one of its vertices, or half of one
of its sides.

Closedness is used along segments only: it is enough that `t` contains every point `x` of `s` from
which an open segment to a point of `t` lies in `t`. Such an `x` lies in `closure t`.

For the simplex `LMLExplore.simplex ι` of a finite type, `t` is the set of the weights with a
nonpositive mean score, for a score of the vertices that is real on a set `J` of vertices and `+∞`
outside `J`. This is the finite-dimensional step of the representation of a notion of validity by an
expected loss, Theorem 4 of [Kon26b].

## Main statements

* `Convex.exists_affineMap_eq_setOf_nonpos`: the case in which `t` meets the intrinsic interior of
  `s`, where the face is `s`.
* `Convex.exists_isLeast_isExtreme_eq_setOf_nonpos`: the general case.
* `LMLExplore.sub_mem_faceDirection_simplex_iff`: the smallest face of the simplex through a point
  `p` is made of the points with support in that of `p`.
* `LMLExplore.exists_mem_iff_sum_mul_nonpos`: the case of the simplex [Kon26b, Lemma 2].

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7: Lemma 2 of Appendix E.
-/

public section

open Set Filter
open scoped Topology

namespace Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Set E}

/-- Let `t` be a convex subset of a convex set `s`, with convex complement in `s`, that contains
every point `x` of `s` from which an open segment to a point of `t` lies in `t`. If `t` meets the
intrinsic interior of `s`, it is the part of `s` on which some affine function is nonpositive. -/
lemma exists_affineMap_eq_setOf_nonpos (hs : Convex ℝ s) (ht : Convex ℝ t) (hts : t ⊆ s)
    (hst : Convex ℝ (s \ t)) (hne : (t ∩ intrinsicInterior ℝ s).Nonempty)
    (hcl : ∀ x ∈ s, ∀ y ∈ t, openSegment ℝ x y ⊆ t → x ∈ t) :
    ∃ l : E →ᵃ[ℝ] ℝ, t = {x ∈ s | l x ≤ 0} := by
  obtain ⟨u, hut, hus⟩ := hne
  rcases (s \ t).eq_empty_or_nonempty with h | h
  · exact ⟨0, by simpa using hts.antisymm (sdiff_eq_empty.1 h)⟩
  obtain ⟨f, c, hfs, hft, x₀, hx₀, y₀, hy₀, hlt⟩ :=
    ht.exists_forall_le_forall_ge_exists_lt hst ⟨u, hut⟩ h disjoint_sdiff_right
  let l : E →ᵃ[ℝ] ℝ := (f : E →ₗ[ℝ] ℝ).toAffineMap - AffineMap.const ℝ E c
  have hl (x : E) : l x = f x - c := rfl
  -- `l` is negative at a point `v` of `s`: otherwise it is minimal at `u`, hence constant on `s`.
  obtain ⟨v, hvs, hv⟩ : ∃ v ∈ s, l v < 0 := by
    by_contra! hpos
    have hu : l u = 0 := le_antisymm (by simpa [hl] using hfs u hut) (hpos u (hts hut))
    have hconst (x : E) (hx : x ∈ s) : (-l) x = (-l) u :=
      LMLExplore.eq_of_forall_le_of_mem_intrinsicInterior (g := -l)
        (fun z hz ↦ by simpa [hu] using hpos z hz) hus (subset_affineSpan ℝ s hx)
    have h1 := hconst x₀ (hts hx₀)
    have h2 := hconst y₀ hy₀.1
    simp only [FunLike.coe_neg, Pi.neg_apply, hl] at h1 h2
    linarith
  have hneg (x : E) (hx : x ∈ s) (hx' : l x < 0) : x ∈ t := by
    by_contra hxt
    have := hft x ⟨hx, hxt⟩
    rw [hl] at hx'
    linarith
  refine ⟨l, Subset.antisymm (fun x hx ↦ ⟨hts hx, by simpa [hl] using hfs x hx⟩) ?_⟩
  rintro x ⟨hx, hlx⟩
  refine hcl x hx v (hneg v hvs hv) ?_
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  refine hneg _ (hs hx hvs ha.le hb.le hab) ?_
  rw [Convex.combo_affine_apply hab]
  simp only [smul_eq_mul]
  nlinarith

/-- Let `t` be a nonempty convex subset of a convex set `s`, with convex complement in `s`, that
contains every point `x` of `s` from which an open segment to a point of `t` lies in `t`. On the
smallest face of `s` that contains `t`, it is the part where some affine function is
nonpositive. -/
theorem exists_isLeast_isExtreme_eq_setOf_nonpos (hs : Convex ℝ s) (ht : Convex ℝ t) (hts : t ⊆ s)
    (hst : Convex ℝ (s \ t)) (hne : t.Nonempty)
    (hcl : ∀ x ∈ s, ∀ y ∈ t, openSegment ℝ x y ⊆ t → x ∈ t) :
    ∃ u, ∃ hu : u ∈ t, IsLeast {F | IsExtreme ℝ s F ∧ t ⊆ F}
        {y ∈ s | y - u ∈ hs.faceDirection (hts hu)} ∧
      ∃ l : E →ᵃ[ℝ] ℝ, t = {y ∈ s | y - u ∈ hs.faceDirection (hts hu) ∧ l y ≤ 0} := by
  obtain ⟨u, hu, hut⟩ := hs.exists_forall_sub_mem_faceDirection ht hts hne
  set F : Set E := {y ∈ s | y - u ∈ hs.faceDirection (hts hu)} with hF
  have hFs : F ⊆ s := sep_subset _ _
  have htF : t ⊆ F := fun y hy ↦ ⟨hts hy, hut y hy⟩
  obtain ⟨⟨hFe, huF⟩, hFl⟩ := hs.isLeast_setOf_sub_mem_faceDirection (hts hu)
  refine ⟨u, hu, ⟨⟨hFe, htF⟩, fun G hG ↦ hFl ⟨hG.1, hG.2 hu⟩⟩, ?_⟩
  have hFc : Convex ℝ F := by
    intro x hx y hy a b ha hb hab
    refine ⟨hs hx.1 hy.1 ha hb hab, ?_⟩
    have h : a • x + b • y - u = a • (x - u) + b • (y - u) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ hx.2) (Submodule.smul_mem _ _ hy.2)
  have hFt : Convex ℝ (F \ t) := by
    rw [← inter_eq_self_of_subset_left hFs, inter_sdiff_assoc]
    exact hFc.inter hst
  have huF' : u ∈ intrinsicInterior ℝ F := by
    refine hFc.mem_intrinsicInterior_iff.2 ⟨huF, fun y hy ↦ ?_⟩
    obtain ⟨z, hz, huz⟩ := (hs.sub_mem_faceDirection_iff (hts hu) hy.1).1 hy.2
    exact ⟨z, hFe.right_mem_of_mem_openSegment hy.1 hz huF huz, huz⟩
  obtain ⟨l, hl⟩ := hFc.exists_affineMap_eq_setOf_nonpos ht htF hFt ⟨u, hu, huF'⟩
    fun x hx ↦ hcl x hx.1
  exact ⟨l, hl.trans (by ext; simp [hF, and_assoc])⟩

end Convex

namespace LMLExplore

variable {ι : Type*} [Fintype ι]

/-- The face directions of a point `p` of the simplex: the smallest face through `p` is made of the
points `q` whose support is in that of `p`. -/
lemma sub_mem_faceDirection_simplex_iff {p q : ι → ℝ} (hp : p ∈ simplex ι)
    (hq : q ∈ simplex ι) :
    q - p ∈ (convex_simplex ι).faceDirection hp ↔ ∀ i, p i = 0 → q i = 0 := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 hq
  constructor
  · intro h i hi
    obtain ⟨r, hr, a, b, ha, hb, -, rfl⟩ :=
      ((convex_simplex ι).sub_mem_faceDirection_iff hp hq).1 h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have := hq0 i
    have := mul_nonneg hb.le ((mem_simplex_iff.1 hr).1 i)
    exact le_antisymm (by by_contra! hqi; nlinarith [mul_pos ha hqi]) (hq0 i)
  · intro h
    have hev (i : ι) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ p i - ε * (q i - p i) := by
      rcases (hp0 i).eq_or_lt with hi | hi
      · simp [← hi, h i hi.symm]
      · have hlim : Tendsto (fun ε : ℝ ↦ p i - ε * (q i - p i)) (𝓝 0) (𝓝 (p i)) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp)
        exact ((hlim.eventually_const_lt hi).filter_mono nhdsWithin_le_nhds).mono fun _ ↦ le_of_lt
    obtain ⟨ε, hε, hε0, hε1⟩ := ((eventually_all.2 hev).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    refine ((convex_simplex ι).mem_faceDirection hp).2 ⟨ε, hε0, ?_, mem_simplex_iff.2 ⟨hε, ?_⟩⟩
    · exact (convex_simplex ι).add_smul_sub_mem hp hq ⟨hε0.le, hε1.le⟩
    · simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, hq1]

/-- **Complementary convex subsets of the simplex.** Let `t` be a convex subset of the
simplex, with convex complement in the simplex, that contains every point `p` from which an open
segment to a point of `t` lies in `t`. There are a set `J` of vertices and a real score `g` of the
vertices such that `t` is the set of the points supported in `J` with nonpositive mean score: the
finite-dimensional representation of [Kon26b, Lemma 2], without its normalization of the score. -/
lemma exists_mem_iff_sum_mul_nonpos {t : Set (ι → ℝ)} (ht : Convex ℝ t)
    (hts : t ⊆ simplex ι) (hst : Convex ℝ (simplex ι \ t))
    (hcl : ∀ p ∈ simplex ι, ∀ q ∈ t, openSegment ℝ p q ⊆ t → p ∈ t) :
    ∃ (J : Set ι) (g : ι → ℝ), ∀ p ∈ simplex ι,
      p ∈ t ↔ (∀ i, i ∉ J → p i = 0) ∧ ∑ i, p i * g i ≤ 0 := by
  classical
  rcases t.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, 0, fun p hp ↦ ?_⟩
    have h := (mem_simplex_iff.1 hp).2
    simp only [mem_empty_iff_false, not_false_eq_true, forall_true_left, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, le_refl, and_true, false_iff]
    intro h0
    simp [h0] at h
  obtain ⟨u, hu, -, l, hl⟩ :=
    (convex_simplex ι).exists_isLeast_isExtreme_eq_setOf_nonpos ht hts hst hne hcl
  refine ⟨{i | u i ≠ 0}, fun i ↦ l (Pi.single i 1), fun p hp ↦ ?_⟩
  have hp1 := (mem_simplex_iff.1 hp).2
  have hlp : l p = ∑ i, p i * l (Pi.single i 1) := by
    have hcomb : Finset.univ.affineCombination ℝ (fun i : ι ↦ (Pi.single i 1 : ι → ℝ)) p = p := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hp1]
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← hcomb]
    rw [Finset.map_affineCombination _ _ _ hp1,
      Finset.affineCombination_eq_linear_combination _ _ _ hp1]
    simp
  conv_lhs => rw [hl]
  simp only [mem_ofPred_eq, hp, sub_mem_faceDirection_simplex_iff (hts hu) hp, hlp, true_and,
    ne_eq, not_not]

end LMLExplore
