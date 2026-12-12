/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs
public import Mathlib.Probability.Distributions.Bernoulli
import Koning2026Axioms.ForLMLExplore.Analysis.Convex.ComplementaryConvex
import Koning2026Axioms.ForLMLExplore.Probability.Distributions.Bernoulli.MeanDecomposition
import Statlib.ForMathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Distributions.Bernoulli.Measurability

/-!
# The loss of a notion of validity

The construction behind the expected-loss representation, Theorem 4 of [Kon26b], for a notion of
validity `V` that satisfies independent selection (`SelectsValid`, `SelectsInvalid`) and stability
of invalidity (`StableInvalidity`). It follows Appendix E of [Kon26b].

* On a finite set of decisions, the weights of the valid mixtures form a convex subset of the
  simplex, with a convex complement, and stability of invalidity makes it closed along segments.
  Hence validity is given by a score `g` of the decisions, real on a set `J` and infinite outside:
  a law is valid exactly when it is carried by `J` with a nonpositive mean score
  (`IsScore`, `SelectsValid.exists_isScore`). The score here is the one of [Kon26b] minus `1`.
* Let `a`, `b` be decisions with `b` invalid and a valid mixture in which `b` has a positive
  probability (`IsReferencePair`). The score is unique once normalized by `g a = -1`
  (`IsScore.eq_of_mem`), so that the scores of the finite sets that contain `a` and `b` define one
  score on all the decisions (`SelectsValid.exists_isScore_univ`).
* Stability of invalidity bounds the score below (`StableInvalidity.exists_forall_le_score`), and
  `L = 1 + g / c`, for `-c` the infimum of `g`, is a nonnegative loss with infimum `0` such that a
  law on two points is valid exactly when its expected loss is at most `1`
  (`SelectsValid.exists_loss_bernoulliMeasure`). If there is no reference pair, the loss is `0` on
  the valid decisions and `∞` on the others.
* The sublevel sets of the score are sets of valid indices, so that the loss is measurable under
  `MeasurableValidity` (`IsScore.measurableSet_le`).
* Every law is a mixture of laws on two points that all satisfy the expected-loss bound, or all
  violate it. Independent selection thus extends the representation to all laws, for a measurable
  loss (`SelectsValid.mem_iff_lintegral_le_one`).
* The normalized loss is unique (`eq_of_forall_mem_iff_lintegral_le_one`).

The measurability of the loss is a separate conclusion, as Corollary 3 of [Kon26b] does not assume
the measurability of the valid indices.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval LMLExplore
open scoped ENNReal NNReal

namespace Koning2026Axioms

universe u

variable {D : Type u} [MeasurableSpace D] {V : Set (Measure D)}

/-! ### Mixtures of two laws -/

/-- Independent selection of invalid laws is independent selection for the complement. -/
lemma selectsInvalid_iff_selectsValid_compl : SelectsInvalid V ↔ SelectsValid Vᶜ := Iff.rfl

/-- The mixture of two valid laws is valid. -/
lemma SelectsValid.smul_add_smul_mem (hV : SelectsValid V) {μ ν : Measure D}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ ∈ V) (hν : ν ∈ V) (p : I) :
    toNNReal p • μ + toNNReal (σ p) • ν ∈ V := by
  let κ : Kernel (ULift.{u} Bool) D := (Kernel.boolKernel ν μ).comap ULift.down measurable_down
  have hκ : κ ∘ₘ Ber(ULift.up true, ULift.up false, p) =
      toNNReal p • μ + toNNReal (σ p) • ν := by
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable,
      lintegral_bernoulliMeasure' _ _ _ (κ.measurable_coe hs)]
    simp [κ, Kernel.comap_apply, ENNReal.smul_def, coe_toNNReal_eq_ofReal]
  rw [← hκ]
  refine hV _ _ κ inferInstance inferInstance fun t ↦ ?_
  rcases t with ⟨_ | _⟩ <;> simpa [κ, Kernel.comap_apply]

/-- A probability with which a law can be selected in a valid mixture is at most `maxValidMix`. -/
lemma le_maxValidMix {μ ν : Measure D} [IsProbabilityMeasure ν] {q : ℝ≥0∞} (hq : q ≤ 1)
    (h : q • μ + (1 - q) • ν ∈ V) : q ≤ maxValidMix V μ :=
  le_iSup₂_of_le q hq (le_iSup_of_le ⟨ν, inferInstance, h⟩ le_rfl)

/-! ### Laws with finite support -/

section FiniteFamily

variable {ι : Type*} [Fintype ι]

/-- The law that draws `f i` with probability `p i`. -/
private noncomputable def familyLaw (f : ι → D) (p : ι → ℝ) : Measure D :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac (f i)

private lemma isProbabilityMeasure_familyLaw (f : ι → D) {p : ι → ℝ} (hp : p ∈ simplex ι) :
    IsProbabilityMeasure (familyLaw f p) := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  constructor
  simp [familyLaw, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hp0 i, hp1]

private lemma familyLaw_smul_add_smul (f : ι → D) {p q : ι → ℝ} (hp : p ∈ simplex ι)
    (hq : q ∈ simplex ι) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    familyLaw f (a • p + b • q) =
      ENNReal.ofReal a • familyLaw f p + ENNReal.ofReal b • familyLaw f q := by
  simp only [familyLaw, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi := (mem_simplex_iff.1 hp).1 i
  have hqi := (mem_simplex_iff.1 hq).1 i
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  simp

private lemma familyLaw_single [DecidableEq ι] (f : ι → D) (i : ι) :
    familyLaw f (Pi.single i 1) = Measure.dirac (f i) := by
  rw [familyLaw, Finset.sum_eq_single i] <;> simp +contextual

private lemma familyLaw_smul_single_add_smul_single [DecidableEq ι] (f : ι → D) (i j : ι)
    (p : I) : familyLaw f ((p : ℝ) • Pi.single i 1 + (1 - p : ℝ) • Pi.single j 1) =
      Ber(f i, f j, p) := by
  rw [familyLaw_smul_add_smul f (single_mem_simplex i) (single_mem_simplex j) p.property.1
    (sub_nonneg.2 p.property.2), familyLaw_single, familyLaw_single, bernoulliMeasure_def]
  simp [ENNReal.smul_def, coe_toNNReal_eq_ofReal]

/-- The weights of a finite family of decisions with a valid mixture form a convex set. -/
private lemma SelectsValid.convex_setOf_familyLaw_mem (hV : SelectsValid V) (f : ι → D) :
    Convex ℝ {p ∈ simplex ι | familyLaw f p ∈ V} := by
  rintro p ⟨hp, hpV⟩ q ⟨hq, hqV⟩ a b ha hb hab
  have := isProbabilityMeasure_familyLaw f hp
  have := isProbabilityMeasure_familyLaw f hq
  obtain rfl : b = 1 - a := by linarith
  have h := hV.smul_add_smul_mem hpV hqV ⟨a, ha, by linarith⟩
  simp only [ENNReal.smul_def, coe_toNNReal_eq_ofReal, coe_symm_eq] at h
  exact ⟨convex_simplex ι hp hq ha hb hab, familyLaw_smul_add_smul f hp hq ha hb ▸ h⟩

/-- An invalid weight vector is not the limit of valid ones along a segment that ends at a valid
one. -/
private lemma StableInvalidity.mem_of_openSegment_subset (hV : StableInvalidity V) (f : ι → D)
    {p q : ι → ℝ} (hp : p ∈ simplex ι) (hq : q ∈ simplex ι)
    (h : openSegment ℝ p q ⊆ {p ∈ simplex ι | familyLaw f p ∈ V}) : familyLaw f p ∈ V := by
  by_contra hpV
  have hpp := isProbabilityMeasure_familyLaw f hp
  have hqp := isProbabilityMeasure_familyLaw f hq
  obtain ⟨a, ha0, ha, ha1⟩ := ENNReal.lt_iff_exists_real_btwn.1 (hV _ hpp hpV)
  have ha0' : 0 < a := ENNReal.ofReal_pos.1 (bot_le.trans_lt ha)
  have ha1' : a < 1 := ENNReal.ofReal_lt_one.1 ha1
  have hmem := (h ⟨a, 1 - a, ha0', sub_pos.2 ha1', by ring, rfl⟩).2
  rw [familyLaw_smul_add_smul f hp hq ha0 (sub_nonneg.2 ha1'.le), ENNReal.ofReal_sub _ ha0,
    ENNReal.ofReal_one] at hmem
  exact ha.not_ge (le_maxValidMix ha1.le hmem)

end FiniteFamily

/-! ### Scores -/

/-- The notion of validity `V` is given on the laws on two points of `S` by the score `g`, which is
infinite outside `J`: such a law is valid exactly when it is carried by `J` with a nonpositive mean
score. -/
def IsScore (V : Set (Measure D)) (S J : Set D) (g : D → ℝ) : Prop :=
  ∀ d ∈ S, ∀ d' ∈ S, ∀ p : I, Ber(d, d', p) ∈ V ↔
    (p ≠ 0 → d ∈ J) ∧ (p ≠ 1 → d' ∈ J) ∧ p * g d + (1 - p) * g d' ≤ 0

namespace IsScore

variable {S T J J' : Set D} {g g' : D → ℝ} {a b d : D}

lemma mono (h : IsScore V S J g) (hTS : T ⊆ S) : IsScore V T J g :=
  fun d hd d' hd' p ↦ h d (hTS hd) d' (hTS hd') p

/-- A score can be multiplied by a positive number. -/
lemma const_mul (h : IsScore V S J g) {c : ℝ} (hc : 0 < c) : IsScore V S J fun d ↦ c * g d := by
  intro d hd d' hd' p
  have h1 : (p : ℝ) * (c * g d) + (1 - p) * (c * g d') = c * (p * g d + (1 - p) * g d') := by ring
  rw [h d hd d' hd' p, h1]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨mul_nonpos_of_nonneg_of_nonpos hc.le, fun h ↦ nonpos_of_mul_nonpos_right h hc⟩

/-- A point mass is valid exactly when its score is finite and nonpositive. -/
lemma dirac_mem_iff (h : IsScore V S J g) (hd : d ∈ S) :
    Measure.dirac d ∈ V ↔ d ∈ J ∧ g d ≤ 0 := by
  simpa using h d hd d hd 1

/-- A decision of finite score for `g` has a finite score for `g'`, at most that for `g`, if the two
scores are equal at a decision `a` of negative score and at a decision `b` of positive score. -/
private lemma mem_and_le (h : IsScore V S J g) (h' : IsScore V S J' g') (ha : a ∈ S) (haJ : a ∈ J)
    (hga : g a = -1) (hga' : g' a = -1) (hd : d ∈ S) (hdJ : d ∈ J)
    (hb : g d < 0 → ∃ b ∈ S, b ∈ J ∧ 0 < g b ∧ g' b = g b) : d ∈ J' ∧ g' d ≤ g d := by
  rcases lt_or_ge (g d) 0 with hgd | hgd
  · -- Mix `d` with `b` so that the mean score `g` is `0`.
    obtain ⟨b, hbS, hbJ, hgb, hgb'⟩ := hb hgd
    have hpos : 0 < g b - g d := by linarith
    let p : I := ⟨g b / (g b - g d), by positivity, (div_le_one hpos).2 (by linarith)⟩
    have hp : (p : ℝ) * (g b - g d) = g b := div_mul_cancel₀ _ hpos.ne'
    have hp0 : 0 < (p : ℝ) := div_pos hgb hpos
    obtain ⟨h1, -, h2⟩ := (h' d hd b hbS p).1 ((h d hd b hbS p).2
      ⟨fun _ ↦ hdJ, fun _ ↦ hbJ, by linarith⟩)
    refine ⟨h1 (coe_ne_zero.1 hp0.ne'), ?_⟩
    rw [hgb'] at h2
    nlinarith
  · -- Mix `d` with `a` so that the mean score `g` is `0`.
    have hpos : 0 < 1 + g d := by linarith
    let p : I := ⟨1 / (1 + g d), by positivity, (div_le_one hpos).2 (by linarith)⟩
    have hp : (p : ℝ) * (1 + g d) = 1 := div_mul_cancel₀ _ hpos.ne'
    have hp0 : 0 < (p : ℝ) := div_pos one_pos hpos
    obtain ⟨h1, -, h2⟩ := (h' d hd a ha p).1 ((h d hd a ha p).2
      ⟨fun _ ↦ hdJ, fun _ ↦ haJ, by rw [hga]; linarith⟩)
    refine ⟨h1 (coe_ne_zero.1 hp0.ne'), ?_⟩
    rw [hga'] at h2
    nlinarith

/-- **Uniqueness of the score**: two scores of the same notion of validity with value `-1` at a
decision `a` are equal, if one of them is finite and positive at some decision `b`. The uniqueness
in [Kon26b, Lemma 2]. -/
lemma eq_of_mem (h : IsScore V S J g) (h' : IsScore V S J' g') (ha : a ∈ S) (haJ : a ∈ J)
    (haJ' : a ∈ J') (hga : g a = -1) (hga' : g' a = -1) (hb : b ∈ S) (hbJ : b ∈ J) (hgb : 0 < g b)
    (hd : d ∈ S) : (d ∈ J ↔ d ∈ J') ∧ (d ∈ J → g d = g' d) := by
  obtain ⟨hbJ', hgb1⟩ := h.mem_and_le h' ha haJ hga hga' hb hbJ fun hlt ↦ absurd hlt hgb.not_gt
  have hgb' : 0 < g' b := by
    by_contra! hle
    exact hgb.not_ge ((h.dirac_mem_iff hb).1 ((h'.dirac_mem_iff hb).2 ⟨hbJ', hle⟩)).2
  have hgb2 := (h'.mem_and_le h ha haJ' hga' hga hb hbJ' fun hlt ↦ absurd hlt hgb'.not_gt).2
  have heq : g' b = g b := hgb1.antisymm hgb2
  have h1 (hdJ : d ∈ J) := h.mem_and_le h' ha haJ hga hga' hd hdJ
    fun _ ↦ ⟨b, hb, hbJ, hgb, heq⟩
  have h2 (hdJ : d ∈ J') := h'.mem_and_le h ha haJ' hga' hga hd hdJ
    fun _ ↦ ⟨b, hb, hbJ', hgb', heq.symm⟩
  exact ⟨⟨fun hdJ ↦ (h1 hdJ).1, fun hdJ ↦ (h2 hdJ).1⟩,
    fun hdJ ↦ le_antisymm (h2 (h1 hdJ).1).2 (h1 hdJ).2⟩

end IsScore

/-- A pair of decisions `a`, `b` with `b` invalid and a valid mixture that gives a positive weight
to `b`: the validity of the mixtures with `a` and `b` determines the score. -/
def IsReferencePair (V : Set (Measure D)) (a b : D) : Prop :=
  Measure.dirac b ∉ V ∧ ∃ p : I, p ≠ 1 ∧ Ber(a, b, p) ∈ V

/-- The scores of a reference pair. -/
lemma IsScore.of_isReferencePair {S J : Set D} {g : D → ℝ} {a b : D} (h : IsScore V S J g)
    (hab : IsReferencePair V a b) (ha : a ∈ S) (hb : b ∈ S) :
    a ∈ J ∧ g a < 0 ∧ b ∈ J ∧ 0 < g b := by
  obtain ⟨hbV, p, hp, hpV⟩ := hab
  obtain ⟨haJ, hbJ, hle⟩ := (h a ha b hb p).1 hpV
  have hgb : 0 < g b := by
    by_contra! hgb
    exact hbV ((h.dirac_mem_iff hb).2 ⟨hbJ hp, hgb⟩)
  have hp1 : (p : ℝ) < 1 := p.property.2.lt_of_ne (coe_ne_one.2 hp)
  have hp0 := p.property.1
  have hlt : (p : ℝ) * g a < 0 := by nlinarith
  have hp0' : p ≠ 0 := by
    rintro rfl
    simp at hlt
  exact ⟨haJ hp0', by by_contra! hga; nlinarith, hbJ hp, hgb⟩

/-- **The score of a finite set of decisions**, from the separation of the valid and the invalid
mixtures in the simplex [Kon26b, proof of Theorem 4]. -/
lemma SelectsValid.exists_isScore (hvalid : SelectsValid V) (hinvalid : SelectsInvalid V)
    (hstab : StableInvalidity V) {S : Set D} (hS : S.Finite) :
    ∃ (J : Set D) (g : D → ℝ), IsScore V S J g := by
  classical
  have := hS.fintype
  set f : S → D := Subtype.val
  obtain ⟨J, g, hJg⟩ := exists_mem_iff_sum_mul_nonpos (hvalid.convex_setOf_familyLaw_mem f)
    (sep_subset _ _)
    (by
      convert (selectsInvalid_iff_selectsValid_compl.1 hinvalid).convex_setOf_familyLaw_mem f
        using 1
      ext p
      simp +contextual)
    fun p hp q hq h ↦ ⟨hp, hstab.mem_of_openSegment_subset f hp hq.1 h⟩
  refine ⟨Subtype.val '' J, Function.extend Subtype.val g 0, fun d hd d' hd' p ↦ ?_⟩
  set i : S := ⟨d, hd⟩
  set j : S := ⟨d', hd'⟩
  have hw : (p : ℝ) • Pi.single i 1 + (1 - p : ℝ) • Pi.single j 1 ∈ simplex S :=
    convex_simplex S (single_mem_simplex i) (single_mem_simplex j) p.property.1
      (sub_nonneg.2 p.property.2) (by ring)
  have h := hJg _ hw
  simp only [mem_ofPred_eq, familyLaw_smul_single_add_smul_single, hw, true_and] at h
  have hsum : ∑ k, ((p : ℝ) • Pi.single i 1 + (1 - p : ℝ) • Pi.single j 1 : S → ℝ) k * g k =
      p * g i + (1 - p) * g j := by
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]
  have hsupp : (∀ k, k ∉ J → ((p : ℝ) • Pi.single i 1 + (1 - p : ℝ) • Pi.single j 1 : S → ℝ) k = 0)
      ↔ (p ≠ 0 → i ∈ J) ∧ (p ≠ 1 → j ∈ J) := by
    have hp0 := p.property.1
    have hp1 := sub_nonneg.2 p.property.2
    constructor
    · refine fun hk ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · by_contra hi
        have h1 := hk i hi
        have h2 : 0 < (p : ℝ) := hp0.lt_of_ne' (coe_ne_zero.2 hp)
        have h3 := mul_nonneg hp1 ((mem_simplex_iff.1 (single_mem_simplex j)).1 i)
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
        linarith
      · by_contra hj
        have h1 := hk j hj
        have h2 : 0 < 1 - (p : ℝ) := sub_pos.2 (p.property.2.lt_of_ne (coe_ne_one.2 hp))
        have h3 := mul_nonneg hp0 ((mem_simplex_iff.1 (single_mem_simplex i)).1 j)
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
        linarith
    · rintro ⟨hi, hj⟩ k hk
      have h1 : (p : ℝ) * (Pi.single i 1 : S → ℝ) k = 0 := by
        by_cases hp : p = 0
        · simp [hp]
        · simp [Pi.single_eq_of_ne (fun h ↦ hk (h ▸ hi hp) : k ≠ i)]
      have h2 : (1 - p : ℝ) * (Pi.single j 1 : S → ℝ) k = 0 := by
        by_cases hp : p = 1
        · simp [hp]
        · simp [Pi.single_eq_of_ne (fun h ↦ hk (h ▸ hj hp) : k ≠ j)]
      simp [h1, h2]
  have hgi : Function.extend Subtype.val g 0 d = g i := Subtype.val_injective.extend_apply g 0 i
  have hgj : Function.extend Subtype.val g 0 d' = g j := Subtype.val_injective.extend_apply g 0 j
  have hi : d ∈ Subtype.val '' J ↔ i ∈ J := Subtype.val_injective.mem_set_image (a := i)
  have hj : d' ∈ Subtype.val '' J ↔ j ∈ J := Subtype.val_injective.mem_set_image (a := j)
  rw [hi, hj, hgi, hgj, ← hsum, ← and_assoc, ← hsupp, ← h]

/-- **The score of all the decisions**, normalized to `-1` at `a`, for a reference pair `a`, `b`
[Kon26b, proof of Theorem 4]. -/
lemma SelectsValid.exists_isScore_univ (hvalid : SelectsValid V) (hinvalid : SelectsInvalid V)
    (hstab : StableInvalidity V) {a b : D} (hab : IsReferencePair V a b) :
    ∃ (J : Set D) (g : D → ℝ), IsScore V univ J g ∧ g a = -1 := by
  -- On every finite set that contains `a` and `b`, there is a score with value `-1` at `a`.
  have hex (S : Set D) (hS : S.Finite) (ha : a ∈ S) (hb : b ∈ S) :
      ∃ (J : Set D) (g : D → ℝ), IsScore V S J g ∧ g a = -1 := by
    obtain ⟨J, g, h⟩ := hvalid.exists_isScore hinvalid hstab hS
    have hga := (h.of_isReferencePair hab ha hb).2.1
    exact ⟨J, _, h.const_mul (c := (-g a)⁻¹) (by simpa using hga), by
      rw [← neg_eq_iff_eq_neg, ← mul_neg, inv_mul_cancel₀ (neg_ne_zero.2 hga.ne)]⟩
  choose J g hJg hga using fun d ↦ hex {a, b, d} (by simp) (by simp) (by simp)
  refine ⟨{d | d ∈ J d}, fun d ↦ g d d, fun d _ d' _ p ↦ ?_, hga a⟩
  -- The scores on `{a, b, d}` and `{a, b, d'}` are the restrictions of a score on `{a, b, d, d'}`.
  obtain ⟨J', g', hJg', hga'⟩ := hex {a, b, d, d'} (by simp) (by simp) (by simp)
  obtain ⟨haJ', -, hbJ', hgb'⟩ := hJg'.of_isReferencePair hab (by simp) (by simp)
  have hrestr (c : D) (hc : c ∈ ({a, b, d, d'} : Set D)) :
      (c ∈ J' ↔ c ∈ J c) ∧ (c ∈ J' → g' c = g c c) := by
    have hsub : ({a, b, c} : Set D) ⊆ {a, b, d, d'} := by
      rintro x (rfl | rfl | rfl)
      exacts [by simp, by simp, hc]
    exact (hJg'.mono hsub).eq_of_mem (hJg c) (by simp) haJ'
      ((hJg c).of_isReferencePair hab (by simp) (by simp)).1 hga' (hga c) (b := b) (by simp) hbJ'
      hgb' (by simp)
  obtain ⟨hd1, hd2⟩ := hrestr d (by simp)
  obtain ⟨hd1', hd2'⟩ := hrestr d' (by simp)
  simp only [mem_ofPred_eq, ← hd1, ← hd1']
  rw [hJg' d (by simp) d' (by simp) p]
  refine and_congr_right fun h1 ↦ and_congr_right fun h2 ↦ ?_
  have e1 : (p : ℝ) * g' d = p * g d d := by
    by_cases hp : p = 0
    · simp [hp]
    · rw [hd2 (h1 hp)]
  have e2 : (1 - p : ℝ) * g' d' = (1 - p) * g d' d' := by
    by_cases hp : p = 1
    · simp [hp]
    · rw [hd2' (h2 hp)]
  rw [e1, e2]

/-- **Stability of invalidity bounds the score below**: otherwise the invalid decision `b` would
enter valid mixtures with probability arbitrarily close to `1` [Kon26b, proof of Theorem 4]. -/
lemma StableInvalidity.exists_forall_le_score (hstab : StableInvalidity V) {J : Set D} {g : D → ℝ}
    (h : IsScore V univ J g) {b : D} (hb : Measure.dirac b ∉ V) (hbJ : b ∈ J) :
    ∃ m : ℝ, ∀ d ∈ J, m ≤ g d := by
  obtain ⟨p, hp0, hp, hp1⟩ := ENNReal.lt_iff_exists_real_btwn.1 (hstab _ inferInstance hb)
  have hp1' : p < 1 := ENNReal.ofReal_lt_one.1 hp1
  refine ⟨-(p * g b) / (1 - p), fun d hd ↦ ?_⟩
  have hnot : Ber(b, d, (⟨p, hp0, hp1'.le⟩ : I)) ∉ V := by
    intro hmem
    refine hp.not_ge (le_maxValidMix (ν := Measure.dirac d) hp1.le ?_)
    simpa only [bernoulliMeasure_def, ENNReal.smul_def, coe_toNNReal_eq_ofReal, coe_symm_eq,
      ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one] using hmem
  rw [h b (mem_univ b) d (mem_univ d)] at hnot
  simp only [hbJ, hd, implies_true, true_and, not_le] at hnot
  rw [div_le_iff₀ (sub_pos.2 hp1')]
  linarith

/-! ### The loss of a score -/

open Classical in
/-- The loss `1 + g / c` of a score `g`, infinite outside the set `J` of the decisions of finite
score. -/
noncomputable def scoreLoss (J : Set D) (g : D → ℝ) (c : ℝ) (d : D) : ℝ≥0∞ :=
  if d ∈ J then ENNReal.ofReal (1 + g d / c) else ⊤

section ScoreLoss

variable {J : Set D} {g : D → ℝ} {c : ℝ} {d d' : D}

omit [MeasurableSpace D] in
lemma scoreLoss_of_mem (hd : d ∈ J) : scoreLoss J g c d = ENNReal.ofReal (1 + g d / c) := by
  simp [scoreLoss, hd]

omit [MeasurableSpace D] in
lemma scoreLoss_of_notMem (hd : d ∉ J) : scoreLoss J g c d = ⊤ := by
  simp [scoreLoss, hd]

omit [MeasurableSpace D] in
/-- If `-c` is a lower bound of the score, a law on two points has a mean loss at most `1` exactly
when it is carried by `J` with a nonpositive mean score. -/
lemma mul_scoreLoss_add_mul_scoreLoss_le_one_iff (hc : 0 < c) (hg : ∀ d ∈ J, -c ≤ g d) (p : I) :
    ENNReal.ofReal p * scoreLoss J g c d + ENNReal.ofReal (1 - p) * scoreLoss J g c d' ≤ 1 ↔
      (p ≠ 0 → d ∈ J) ∧ (p ≠ 1 → d' ∈ J) ∧ p * g d + (1 - p) * g d' ≤ 0 := by
  have hnonneg (x : D) (hx : x ∈ J) : 0 ≤ 1 + g x / c := by
    have := (div_le_div_iff_of_pos_right hc).2 (hg x hx)
    rw [neg_div, div_self hc.ne'] at this
    linarith
  have hone (x : D) : scoreLoss J g c x ≤ 1 ↔ x ∈ J ∧ g x ≤ 0 := by
    by_cases hx : x ∈ J
    · simp [scoreLoss_of_mem, hx, ENNReal.ofReal_le_one, div_nonpos_iff, hc.le, hc.not_ge]
    · simp [scoreLoss_of_notMem, hx]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [hone]
  rcases eq_or_ne p 1 with rfl | hp1
  · simp [hone]
  have hp0' : 0 < (p : ℝ) := p.property.1.lt_of_ne' (coe_ne_zero.2 hp0)
  have hp1' : 0 < 1 - (p : ℝ) := sub_pos.2 (p.property.2.lt_of_ne (coe_ne_one.2 hp1))
  by_cases hd : d ∈ J
  swap
  · simp [scoreLoss_of_notMem, hd, hp0, hp0']
  by_cases hd' : d' ∈ J
  swap
  · simp [scoreLoss_of_notMem, hd', hp1, ENNReal.mul_top (ENNReal.ofReal_pos.2 hp1').ne']
  rw [scoreLoss_of_mem hd, scoreLoss_of_mem hd', ← ENNReal.ofReal_mul hp0'.le,
    ← ENNReal.ofReal_mul hp1'.le, ← ENNReal.ofReal_add (mul_nonneg hp0'.le (hnonneg d hd))
      (mul_nonneg hp1'.le (hnonneg d' hd')), ENNReal.ofReal_le_one]
  have h1 : (p : ℝ) * (1 + g d / c) + (1 - p) * (1 + g d' / c) =
      1 + (p * g d + (1 - p) * g d') / c := by ring
  simp [h1, hd, hd', div_nonpos_iff, hc.le, hc.not_ge]

/-- The loss is measurable if the sets of the decisions with a finite score at most `z` are. -/
lemma measurable_scoreLoss (hc : 0 < c) (h : ∀ z : ℝ, MeasurableSet {d | d ∈ J ∧ g d ≤ z}) :
    Measurable (scoreLoss J g c) := by
  refine measurable_of_Iic fun x ↦ ?_
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  convert h (c * (x.toReal - 1)) using 1
  ext d
  by_cases hd : d ∈ J
  · rw [mem_preimage, mem_Iic, scoreLoss_of_mem hd, ENNReal.ofReal_le_iff_le_toReal hx,
      mem_ofPred_eq, ← le_sub_iff_add_le', div_le_iff₀' hc]
    simp [hd]
  · simp [scoreLoss_of_notMem, hd, hx]

end ScoreLoss

/-- The decisions with a finite score at most `z` are the decisions `d` with a valid mixture with
`a` or with `b`, of weights that depend on `z` only: they form a measurable set. -/
lemma IsScore.measurableSet_le (hmeas : MeasurableValidity V) {J : Set D} {g : D → ℝ}
    (h : IsScore V univ J g) {a b : D} (haJ : a ∈ J) (hga : g a = -1) (hbJ : b ∈ J) (hgb : 0 < g b)
    (z : ℝ) : MeasurableSet {d | d ∈ J ∧ g d ≤ z} := by
  -- Mixtures with a fixed decision `c` and a fixed weight `p` of the other one.
  have hmix (c : D) (p : I) : MeasurableSet {d | Ber(d, c, p) ∈ V} :=
    hmeas D ⟨fun d ↦ Ber(d, c, p), by fun_prop⟩ ⟨fun d ↦ by
      change IsProbabilityMeasure Ber(d, c, p)
      infer_instance⟩
  rcases lt_or_ge z 0 with hz | hz
  · have hpos : 0 < g b - z := by linarith
    let p : I := ⟨g b / (g b - z), by positivity, (div_le_one hpos).2 (by linarith)⟩
    have hp : (p : ℝ) * (g b - z) = g b := div_mul_cancel₀ _ hpos.ne'
    have hp0 : 0 < (p : ℝ) := div_pos hgb hpos
    convert hmix b p using 1
    ext d
    simp only [mem_ofPred_eq, h d (mem_univ d) b (mem_univ b) p, hbJ, implies_true, true_and,
      forall_true_left, coe_ne_zero.1 hp0.ne', ne_eq, not_false_eq_true]
    refine and_congr_right fun _ ↦ ⟨fun hle ↦ by nlinarith, fun hle ↦ ?_⟩
    by_contra! hlt
    nlinarith
  · have hpos : 0 < 1 + z := by linarith
    let p : I := ⟨1 / (1 + z), by positivity, (div_le_one hpos).2 (by linarith)⟩
    have hp : (p : ℝ) * (1 + z) = 1 := div_mul_cancel₀ _ hpos.ne'
    have hp0 : 0 < (p : ℝ) := div_pos one_pos hpos
    convert hmix a p using 1
    ext d
    simp only [mem_ofPred_eq, h d (mem_univ d) a (mem_univ a) p, haJ, implies_true, true_and,
      forall_true_left, coe_ne_zero.1 hp0.ne', ne_eq, not_false_eq_true, hga]
    refine and_congr_right fun _ ↦ ⟨fun hle ↦ by nlinarith, fun hle ↦ ?_⟩
    by_contra! hlt
    nlinarith

/-! ### The loss of a notion of validity -/

/-- **The expected-loss representation on two points**: independent selection and stability of
invalidity give a loss `L` such that a law on two points is valid exactly when its mean loss is at
most `1`. The infimum of `L` is `0`, unless `L` is infinite everywhere, and `L` is measurable if the
sets of valid indices are [Kon26b, proof of Theorem 4]. -/
lemma SelectsValid.exists_loss_bernoulliMeasure (hvalid : SelectsValid V)
    (hinvalid : SelectsInvalid V) (hstab : StableInvalidity V) :
    ∃ L : D → ℝ≥0∞, (MeasurableValidity V → Measurable L) ∧ ((∃ d, L d ≠ ⊤) → ⨅ d, L d = 0) ∧
      ∀ (d d' : D) (p : I),
        Ber(d, d', p) ∈ V ↔ ENNReal.ofReal p * L d + ENNReal.ofReal (1 - p) * L d' ≤ 1 := by
  classical
  by_cases hab : ∃ a b, IsReferencePair V a b
  · obtain ⟨a, b, hab⟩ := hab
    obtain ⟨J, g, h, hga⟩ := hvalid.exists_isScore_univ hinvalid hstab hab
    obtain ⟨haJ, -, hbJ, hgb⟩ := h.of_isReferencePair hab (mem_univ a) (mem_univ b)
    obtain ⟨m, hm⟩ := hstab.exists_forall_le_score h hab.1 hbJ
    have hbdd : BddBelow (g '' J) := ⟨m, forall_mem_image.2 hm⟩
    have hne : (g '' J).Nonempty := ⟨_, mem_image_of_mem g haJ⟩
    set c := -sInf (g '' J) with hc_def
    have hc1 : 1 ≤ c := by
      have := csInf_le hbdd (mem_image_of_mem g haJ)
      rw [hga] at this
      linarith
    have hc : 0 < c := by linarith
    have hgc (d : D) (hd : d ∈ J) : -c ≤ g d := by
      simpa [hc_def] using csInf_le hbdd (mem_image_of_mem g hd)
    refine ⟨scoreLoss J g c, fun hmeas ↦ measurable_scoreLoss hc
      (h.measurableSet_le hmeas haJ hga hbJ hgb), fun _ ↦ ?_, fun d d' p ↦ ?_⟩
    · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
      obtain ⟨_, ⟨d, hd, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
        (lt_add_of_pos_right (sInf (g '' J)) (mul_pos hc (NNReal.coe_pos.2 hε)))
      refine (iInf_le _ d).trans ?_
      rw [scoreLoss_of_mem hd, zero_add, ENNReal.ofReal_le_coe]
      have : sInf (g '' J) = -c := by simp [hc_def]
      rw [this] at hlt
      rw [← le_sub_iff_add_le', div_le_iff₀' hc]
      linarith
    · rw [h d (mem_univ d) d' (mem_univ d') p, mul_scoreLoss_add_mul_scoreLoss_le_one_iff hc hgc]
  · -- No invalid decision enters a valid mixture.
    have hmix (d d' : D) (p : I) (hp : p ≠ 1) (hd' : Measure.dirac d' ∉ V) : Ber(d, d', p) ∉ V :=
      fun hV ↦ hab ⟨d, d', hd', p, hp, hV⟩
    refine ⟨fun d ↦ if Measure.dirac d ∈ V then 0 else ⊤, fun hmeas ↦ ?_, fun ⟨d, hd⟩ ↦ ?_,
      fun d d' p ↦ ?_⟩
    · exact Measurable.ite (hmeas D Kernel.id inferInstance) measurable_const measurable_const
    · refine le_antisymm ((iInf_le _ d).trans ?_) bot_le
      by_contra h
      simp_all
    · rcases eq_or_ne p 0 with rfl | hp0
      · by_cases hd' : Measure.dirac d' ∈ V <;> simp [hd']
      rcases eq_or_ne p 1 with rfl | hp1
      · by_cases hd : Measure.dirac d ∈ V <;> simp [hd]
      have hp0' : 0 < (p : ℝ) := p.property.1.lt_of_ne' (coe_ne_zero.2 hp0)
      have hp1' : 0 < 1 - (p : ℝ) := sub_pos.2 (p.property.2.lt_of_ne (coe_ne_one.2 hp1))
      by_cases hd' : Measure.dirac d' ∈ V
      swap
      · simp [hmix d d' p hp1 hd', hd', ENNReal.mul_top (ENNReal.ofReal_pos.2 hp1').ne']
      by_cases hd : Measure.dirac d ∈ V
      swap
      · have := hmix d' d (σ p) (by simpa using hp0) hd
        rw [bernoulliMeasure_swap] at this
        simp [this, hd, ENNReal.mul_top (ENNReal.ofReal_pos.2 hp0').ne']
      simpa [hd, hd', bernoulliMeasure_def] using hvalid.smul_add_smul_mem hd hd' p

/-- A mixture of laws that are valid for almost every index is valid. -/
lemma SelectsValid.comp_mem_of_ae (hvalid : SelectsValid V) {T : Type u} [MeasurableSpace T]
    (ρ : Measure T) [IsProbabilityMeasure ρ] (κ : Kernel T D) [IsMarkovKernel κ]
    (h : ∀ᵐ t ∂ρ, κ t ∈ V) : κ ∘ₘ ρ ∈ V := by
  classical
  obtain ⟨t₀, ht₀⟩ := h.exists
  -- Replace the invalid laws by a valid one.
  set s := toMeasurable ρ {t | κ t ∉ V}
  have hs : MeasurableSet s := measurableSet_toMeasurable _ _
  have hs0 : ρ s = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  have heq : κ ∘ₘ ρ = (Kernel.piecewise hs (Kernel.const T (κ t₀)) κ) ∘ₘ ρ := by
    refine Measure.bind_congr_right ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hs0] with t ht
    simp [Kernel.piecewise_apply, ht]
  rw [heq]
  refine hvalid T ρ _ inferInstance inferInstance fun t ↦ ?_
  by_cases ht : t ∈ s
  · simpa [Kernel.piecewise_apply, ht] using ht₀
  · simpa [Kernel.piecewise_apply, ht] using not_not.1 fun h ↦ ht (subset_toMeasurable _ _ h)

/-- **From laws on two points to all laws**: if a measurable loss represents validity on the laws on
two points, it represents validity on all laws, by independent selection
[Kon26b, proof of Theorem 4]. -/
lemma SelectsValid.mem_iff_lintegral_le_one (hvalid : SelectsValid V) (hinvalid : SelectsInvalid V)
    {L : D → ℝ≥0∞} (hL : Measurable L)
    (h : ∀ (d d' : D) (p : I),
      Ber(d, d', p) ∈ V ↔ ENNReal.ofReal p * L d + ENNReal.ofReal (1 - p) * L d' ≤ 1)
    (μ : Measure D) [IsProbabilityMeasure μ] : μ ∈ V ↔ ∫⁻ d, L d ∂μ ≤ 1 := by
  obtain ⟨ρ, q, hρ, hq, hmean, hbind⟩ :=
    exists_bind_bernoulliMeasure_eq_lintegral_le_iff μ hL ENNReal.one_ne_top
  let κ : Kernel (D × D) D := ⟨fun z ↦ Ber(z.1, z.2, q z), by fun_prop⟩
  have hκ : IsMarkovKernel κ := ⟨fun z ↦ by
    change IsProbabilityMeasure Ber(z.1, z.2, q z)
    infer_instance⟩
  have hκV (z : D × D) : κ z ∈ V ↔ ∫⁻ x, L x ∂Ber(z.1, z.2, q z) ≤ 1 := by
    rw [lintegral_bernoulliMeasure' _ _ _ hL, ← h]
    rfl
  have hcomp : κ ∘ₘ ρ = μ := hbind
  constructor
  · intro hμ
    by_contra hL1
    refine (selectsInvalid_iff_selectsValid_compl.1 hinvalid).comp_mem_of_ae ρ κ ?_ (hcomp ▸ hμ)
    filter_upwards [hmean] with z hz
    rwa [mem_compl_iff, hκV, hz]
  · intro hL1
    rw [← hcomp]
    refine hvalid.comp_mem_of_ae ρ κ ?_
    filter_upwards [hmean] with z hz
    rwa [hκV, hz]

/-! ### Uniqueness of the normalized loss -/

/-- A measurable loss that represents validity gives the score `L - 1`. -/
lemma isScore_toReal_sub_one {L : D → ℝ≥0∞} (hL : Measurable L)
    (hV : ∀ μ : Measure D, IsProbabilityMeasure μ → (μ ∈ V ↔ ∫⁻ d, L d ∂μ ≤ 1)) :
    IsScore V univ {d | L d ≠ ⊤} fun d ↦ (L d).toReal - 1 := by
  have hloss (d : D) : scoreLoss {d | L d ≠ ⊤} (fun d ↦ (L d).toReal - 1) 1 d = L d := by
    by_cases hd : L d = ⊤
    · rw [scoreLoss_of_notMem (by simpa using hd), hd]
    · rw [scoreLoss_of_mem (by simpa using hd)]
      simp [ENNReal.ofReal_toReal hd]
  intro d _ d' _ p
  rw [hV _ inferInstance, lintegral_bernoulliMeasure' _ _ _ hL, ← hloss d, ← hloss d']
  exact mul_scoreLoss_add_mul_scoreLoss_le_one_iff one_pos (fun d _ ↦ by simp) p

/-- If some law enters a valid mixture with a supremal probability in `(0, 1)`, a loss that
represents validity takes a value in `(1, ∞)`. -/
lemma exists_one_lt_lt_top {L : D → ℝ≥0∞} (hL : Measurable L)
    (hV : ∀ μ : Measure D, IsProbabilityMeasure μ → (μ ∈ V ↔ ∫⁻ d, L d ∂μ ≤ 1)) {μ : Measure D}
    [IsProbabilityMeasure μ] (h0 : 0 < maxValidMix V μ) (h1 : maxValidMix V μ < 1) :
    ∃ b, 1 < L b ∧ L b < ⊤ := by
  -- The expected loss of `μ` is finite, since `μ` enters a valid mixture, and more than `1`.
  simp only [maxValidMix, lt_iSup_iff] at h0
  obtain ⟨q, hq, ⟨ν, hν, hmem⟩, hq0⟩ := h0
  have hprob : IsProbabilityMeasure (q • μ + (1 - q) • ν) := ⟨by simp [hq]⟩
  rw [hV _ hprob, lintegral_add_measure, lintegral_smul_measure] at hmem
  have hfin : ∫⁻ d, L d ∂μ ≠ ⊤ := by
    intro htop
    simp [htop, hq0.ne'] at hmem
  have hone : 1 < ∫⁻ d, L d ∂μ := by
    by_contra! hle
    exact h1.not_ge (le_maxValidMix (ν := μ) le_rfl (by simpa using (hV μ inferInstance).2 hle))
  by_contra! h
  refine hone.not_ge ((lintegral_mono_ae ?_).trans (by simp : ∫⁻ _, 1 ∂μ ≤ 1))
  filter_upwards [ae_lt_top hL hfin] with d hd
  by_contra! hlt
  exact hd.not_ge (h d hlt)

omit [MeasurableSpace D] in
/-- If two nonnegative losses are related by `L - 1 = k (L' - 1)` and `L` has infimum `0`, then
`1 ≤ k`. -/
private lemma one_le_of_iInf_eq_zero {L L' : D → ℝ≥0∞} {k : ℝ} (hk : 0 < k) (hinf : ⨅ d, L d = 0)
    (h : ∀ d, L d ≠ ⊤ → (L d).toReal - 1 = k * ((L' d).toReal - 1)) : 1 ≤ k := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨d, hd⟩ := iInf_lt_iff.1 (hinf ▸ ENNReal.ofReal_pos.2 hε)
  have h1 := h d hd.ne_top
  have h2 : (L d).toReal < ε := (ENNReal.lt_ofReal_iff_toReal_lt hd.ne_top).1 hd
  nlinarith [mul_nonneg hk.le (ENNReal.toReal_nonneg (a := L' d))]

/-- **Uniqueness of the normalized loss**: two measurable losses with infimum `0` that represent the
same notion of validity are equal, if some law enters a valid mixture with a supremal probability in
`(0, 1)`. The uniqueness in [Kon26b, Theorem 4]. -/
lemma eq_of_forall_mem_iff_lintegral_le_one {L L' : D → ℝ≥0∞} (hL : Measurable L)
    (hL' : Measurable L')
    (hV : ∀ μ : Measure D, IsProbabilityMeasure μ → (μ ∈ V ↔ ∫⁻ d, L d ∂μ ≤ 1))
    (hV' : ∀ μ : Measure D, IsProbabilityMeasure μ → (μ ∈ V ↔ ∫⁻ d, L' d ∂μ ≤ 1))
    (hinf : ⨅ d, L d = 0) (hinf' : ⨅ d, L' d = 0) {μ : Measure D} [IsProbabilityMeasure μ]
    (h0 : 0 < maxValidMix V μ) (h1 : maxValidMix V μ < 1) : L = L' := by
  have hS := isScore_toReal_sub_one hL hV
  have hS' := isScore_toReal_sub_one hL' hV'
  -- A reference pair: `L a < 1 < L b < ∞`.
  obtain ⟨b, hb1, hb⟩ := exists_one_lt_lt_top hL hV h0 h1
  obtain ⟨a, ha⟩ := iInf_lt_iff.1 (hinf ▸ one_pos)
  have hga : (L a).toReal - 1 < 0 := by
    simpa using ENNReal.toReal_lt_of_lt_ofReal (b := 1) (by simpa using ha)
  have hgb : 0 < (L b).toReal - 1 := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hb.ne).2 hb1
  have hab : IsReferencePair V a b := by
    have hpos : 0 < ((L b).toReal - 1) - ((L a).toReal - 1) := by linarith
    refine ⟨fun hmem ↦ hgb.not_ge ((hS.dirac_mem_iff (mem_univ b)).1 hmem).2,
      ⟨((L b).toReal - 1) / (((L b).toReal - 1) - ((L a).toReal - 1)), by positivity,
        (div_le_one hpos).2 (by linarith)⟩, coe_ne_one.1 ?_, ?_⟩
    · exact ((div_lt_one hpos).2 (by linarith)).ne
    · refine (hS a (mem_univ a) b (mem_univ b) _).2 ⟨fun _ ↦ ha.ne_top, fun _ ↦ hb.ne, le_of_eq ?_⟩
      simp only
      field_simp
      ring
  obtain ⟨haJ, -, hbJ, -⟩ := hS.of_isReferencePair hab (mem_univ a) (mem_univ b)
  obtain ⟨haJ', hga', -, -⟩ := hS'.of_isReferencePair hab (mem_univ a) (mem_univ b)
  have hc : 0 < (-((L a).toReal - 1))⁻¹ := by simpa using hga
  have hc' : 0 < (-((L' a).toReal - 1))⁻¹ := by simpa using hga'
  have hnorm {x : ℝ} (hx : x < 0) : (-x)⁻¹ * x = -1 := by
    rw [← neg_eq_iff_eq_neg, ← mul_neg, inv_mul_cancel₀ (neg_ne_zero.2 hx.ne)]
  -- The two scores are proportional.
  have heq (d : D) := (hS.const_mul hc).eq_of_mem (hS'.const_mul hc') (mem_univ a) haJ haJ'
    (hnorm hga) (hnorm hga') (mem_univ b) hbJ (mul_pos hc hgb) (mem_univ d)
  set k := (-((L a).toReal - 1)) * (-((L' a).toReal - 1))⁻¹ with hk_def
  have hk : 0 < k := mul_pos (by simpa using hga) hc'
  have hkd (d : D) (hd : L d ≠ ⊤) : (L d).toReal - 1 = k * ((L' d).toReal - 1) := by
    have h := (heq d).2 hd
    rw [hk_def, mul_assoc, ← h, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.2 hga.ne), one_mul]
  have hk1 : 1 ≤ k := one_le_of_iInf_eq_zero hk hinf hkd
  have hk1' : 1 ≤ k⁻¹ := one_le_of_iInf_eq_zero (inv_pos.2 hk) hinf' fun d hd ↦ by
    rw [hkd d ((heq d).1.2 hd), inv_mul_cancel_left₀ hk.ne']
  have hkone : k = 1 := le_antisymm ((one_le_inv₀ hk).1 hk1') hk1
  ext1 d
  by_cases hd : L d = ⊤
  · rw [hd]
    by_contra hd'
    exact (heq d).1.2 (Ne.symm hd') hd
  · refine (ENNReal.toReal_eq_toReal_iff' hd ((heq d).1.1 hd)).1 ?_
    have := hkd d hd
    rw [hkone] at this
    linarith

end Koning2026Axioms
