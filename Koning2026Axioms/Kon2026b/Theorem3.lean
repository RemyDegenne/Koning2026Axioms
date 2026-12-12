/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.BinaryRepresentation

/-!
# Theorem 3: p-validity

On a probability space, a notion of validity of evidence variables that extends classical testing
[Kon26b, Axiom E2], is monotone [Kon26b, Axiom E4] and is stable under countable suprema of
comonotone valid evidence variables [Kon26b, Axiom E5] is p-validity: an evidence variable `e` is
valid exactly when `P(e ≽ r_α) ≤ α` for every `α ∈ (0, 1)`, that is `P(e ≥ 1 / α) ≤ α`
[Kon26b, Theorem 3]. Validity of `e` is membership of its law in `V`. P-validity itself satisfies
these axioms.

## Main statements

* `Koning2026Axioms.theorem_3`: the axioms give p-validity.
* `Koning2026Axioms.map_rejectAt_mem_iff`: the test at level `a` derived from an evidence variable
  `e`, which rejects when `e` is at least the rejection at level `a`, is valid exactly when this has
  probability at most `a`.
* `Koning2026Axioms.extendsClassicalTesting_pValidity`, `Koning2026Axioms.pValidity_mono`,
  `Koning2026Axioms.pValidity_iSup`: p-validity satisfies the axioms.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Koning2026Axioms

section RejectAt

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {V : Set (Measure ℝ≥0∞)}
  {e : Ω → ℝ≥0∞} {a : ℝ} {ω : Ω}

/-- The binary evidence variable `e_a` of [Kon26b, proof of Theorem 3]: it rejects at level `a` when
the evidence `e` is at least the rejection at level `a`. -/
noncomputable def rejectAt (e : Ω → ℝ≥0∞) (a : ℝ) : Ω → ℝ≥0∞ :=
  {ω | ENNReal.ofReal a⁻¹ ≤ e ω}.indicator fun _ ↦ ENNReal.ofReal a⁻¹

lemma rejectAt_of_le (h : ENNReal.ofReal a⁻¹ ≤ e ω) : rejectAt e a ω = ENNReal.ofReal a⁻¹ :=
  indicator_of_mem (s := {ω | ENNReal.ofReal a⁻¹ ≤ e ω}) h _

lemma rejectAt_of_lt (h : e ω < ENNReal.ofReal a⁻¹) : rejectAt e a ω = 0 :=
  indicator_of_notMem (s := {ω | ENNReal.ofReal a⁻¹ ≤ e ω}) h.not_ge _

lemma measurable_rejectAt (he : Measurable e) (a : ℝ) : Measurable (rejectAt e a) :=
  measurable_const.indicator (measurableSet_le measurable_const he)

lemma rejectAt_le (e : Ω → ℝ≥0∞) (a : ℝ) : rejectAt e a ≤ e :=
  fun _ ↦ indicator_apply_le id

/-- `rejectAt e a` is the non-rejection or the rejection at level `a`. -/
lemma rejectAt_eq_or (e : Ω → ℝ≥0∞) (a : ℝ) (ω : Ω) :
    rejectAt e a ω = 0 ∨ rejectAt e a ω = ENNReal.ofReal a⁻¹ :=
  (lt_or_ge (e ω) (ENNReal.ofReal a⁻¹)).imp rejectAt_of_lt rejectAt_of_le

lemma rejectAt_mem_evidenceValues (ha : a ∈ Ioo (0 : ℝ) 1) (ω : Ω) :
    rejectAt e a ω ∈ evidenceValues := by
  rcases rejectAt_eq_or e a ω with h | h
  · exact .inl h
  · exact .inr (h ▸ ⟨one_lt_ofReal_inv ha, ENNReal.ofReal_lt_top⟩)

/-- The evidence variables `rejectAt e a` are nondecreasing functions of `e`. -/
lemma rejectAt_mono {x y : Ω} (h : e y ≤ e x) (a : ℝ) : rejectAt e a y ≤ rejectAt e a x := by
  rcases lt_or_ge (e y) (ENNReal.ofReal a⁻¹) with hy | hy
  · simp [rejectAt_of_lt hy]
  · rw [rejectAt_of_le hy, rejectAt_of_le (hy.trans h)]

/-- The evidence variables `rejectAt e (a i)` are comonotone: all are nondecreasing in `e`. -/
lemma isComonotone_rejectAt (e : Ω → ℝ≥0∞) (a : ℕ → ℝ) :
    IsComonotone fun i ↦ rejectAt e (a i) :=
  fun _ _ _ _ h ↦ rejectAt_mono
    (not_le.1 fun hxy ↦ (rejectAt_mono hxy _).not_gt h).le _

/-- An evidence variable is the supremum of its tests at any family of levels that contains the
rational ones. -/
lemma iSup_rejectAt (he : ∀ ω, e ω ∈ evidenceValues) {ι : Type*} {a : ι → ℝ}
    (ha : ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → ∃ i, a i = q) (ω : Ω) :
    ⨆ i, rejectAt e (a i) ω = e ω := by
  refine le_antisymm (iSup_le fun i ↦ rejectAt_le e _ ω) ?_
  rcases he ω with h0 | ⟨h1, -⟩
  · simp [h0]
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨r, -, hr, hr_lt⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (max_lt hc h1)
  have hr1 : (1 : ℝ) < r := by
    have h := (le_max_right c 1).trans_lt hr
    rwa [← ENNReal.ofReal, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      zero_le_one] at h
  obtain ⟨i, hi⟩ := ha r⁻¹ (by
    push_cast
    exact ⟨inv_pos.2 (zero_lt_one.trans hr1), inv_lt_one_of_one_lt₀ hr1⟩)
  have hi_inv : ENNReal.ofReal (a i)⁻¹ = Real.toNNReal r := by simp [hi, ENNReal.ofReal]
  refine lt_of_lt_of_le ?_ (le_iSup _ i)
  rw [rejectAt_of_le (hi_inv ▸ hr_lt.le), hi_inv]
  exact (le_max_left c 1).trans_lt hr

/-- The test at level `a` of an evidence variable is valid exactly when the evidence reaches the
rejection at level `a` with probability at most `a`. -/
lemma map_rejectAt_mem_iff [IsProbabilityMeasure P] (hcal : ExtendsClassicalTesting V)
    (he : Measurable e) (ha : a ∈ Ioo (0 : ℝ) 1) :
    P.map (rejectAt e a) ∈ V ↔ P {ω | ENNReal.ofReal a⁻¹ ≤ e ω} ≤ ENNReal.ofReal a := by
  have h_meas := measurable_rejectAt he a
  have hbin : IsBinaryTestLaw (P.map (rejectAt e a)) a := by
    rw [IsBinaryTestLaw, Measure.map_apply h_meas (by measurability), preimage_compl,
      preimage_eq_univ_iff.2 (range_subset_iff.2 (rejectAt_eq_or e a)), compl_univ, measure_empty]
  have h_preimage : rejectAt e a ⁻¹' {ENNReal.ofReal a⁻¹} = {ω | ENNReal.ofReal a⁻¹ ≤ e ω} := by
    ext ω
    refine ⟨fun h ↦ ?_, rejectAt_of_le⟩
    by_contra h_lt
    exact ofReal_inv_ne_zero ha ((rejectAt_of_lt (not_le.1 h_lt)).symm.trans h).symm
  rw [hcal a ha _ inferInstance hbin, Measure.map_apply h_meas (measurableSet_singleton _),
    h_preimage]

end RejectAt

section Criterion

/-! ### The criterion satisfies the axioms

The three lemmas below check that p-validity satisfies the hypotheses of `theorem_3`, which are
therefore consistent. -/

/-- P-validity extends classical testing [Kon26b, proof of Theorem 3]. -/
lemma extendsClassicalTesting_pValidity :
    ExtendsClassicalTesting
      {μ | ∀ a ∈ Ioo (0 : ℝ) 1, μ {x | ENNReal.ofReal a⁻¹ ≤ x} ≤ ENNReal.ofReal a} := by
  intro a ha μ _ hμ
  refine ⟨fun h ↦ (measure_mono fun x hx ↦ (mem_singleton_iff.1 hx).ge).trans (h a ha),
    fun h b hb ↦ ?_⟩
  have hae : ∀ᵐ x ∂μ, x = 0 ∨ x = ENNReal.ofReal a⁻¹ := hμ
  rcases le_or_gt a b with hab | hab
  · refine (measure_mono_ae ?_).trans (h.trans (ENNReal.ofReal_le_ofReal hab))
    filter_upwards [hae] with x hx hbx
    refine hx.resolve_left ?_
    rintro rfl
    exact ofReal_inv_ne_zero hb (nonpos_iff_eq_zero.1 hbx)
  · refine (measure_eq_zero_iff_ae_notMem.2 ?_).trans_le zero_le
    filter_upwards [hae] with x hx hbx
    rcases hx with rfl | rfl
    · exact ofReal_inv_ne_zero hb (nonpos_iff_eq_zero.1 hbx)
    · exact ((inv_lt_inv₀ ha.1 hb.1).2 hab).not_ge
        ((ENNReal.ofReal_le_ofReal_iff (inv_pos.2 ha.1).le).1 hbx)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- P-validity is monotone [Kon26b, proof of Theorem 3]. -/
lemma pValidity_mono {e e' : Ω → ℝ≥0∞} (hle : e' ≤ e)
    (h : ∀ a ∈ Ioo (0 : ℝ) 1, P {ω | ENNReal.ofReal a⁻¹ ≤ e ω} ≤ ENNReal.ofReal a) :
    ∀ a ∈ Ioo (0 : ℝ) 1, P {ω | ENNReal.ofReal a⁻¹ ≤ e' ω} ≤ ENNReal.ofReal a :=
  fun a ha ↦ (measure_mono fun ω hω ↦ le_trans hω (hle ω)).trans (h a ha)

/-- P-validity is stable under countable suprema of comonotone evidence variables
[Kon26b, proof of Theorem 3]: for comonotone evidence variables, the events that they exceed a given
value are nested. -/
lemma pValidity_iSup {e : ℕ → Ω → ℝ≥0∞} (hcom : IsComonotone e)
    (h : ∀ i, ∀ a ∈ Ioo (0 : ℝ) 1, P {ω | ENNReal.ofReal a⁻¹ ≤ e i ω} ≤ ENNReal.ofReal a) :
    ∀ a ∈ Ioo (0 : ℝ) 1, P {ω | ENNReal.ofReal a⁻¹ ≤ ⨆ i, e i ω} ≤ ENNReal.ofReal a := by
  intro a ha
  -- It suffices to bound the probability by every `b > a`.
  refine ge_of_tendsto (x := 𝓝[>] a) ENNReal.continuous_ofReal.continuousWithinAt ?_
  filter_upwards [Ioo_mem_nhdsGT ha.2] with b hb
  have hb' : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans hb.1, hb.2⟩
  have h_nested : Directed (· ⊆ ·) fun i ↦ {ω | ENNReal.ofReal b⁻¹ < e i ω} := by
    intro i j
    by_cases hij : {ω | ENNReal.ofReal b⁻¹ < e i ω} ⊆ {ω | ENNReal.ofReal b⁻¹ < e j ω}
    · exact ⟨j, hij, subset_rfl⟩
    · obtain ⟨x, hxi, hxj⟩ := not_subset.1 hij
      refine ⟨i, subset_rfl, fun y hy ↦ ?_⟩
      exact lt_of_lt_of_le hxi (hcom j i y x ((not_lt.1 hxj).trans_lt hy))
  calc P {ω | ENNReal.ofReal a⁻¹ ≤ ⨆ i, e i ω}
      ≤ P (⋃ i, {ω | ENNReal.ofReal b⁻¹ < e i ω}) := by
        have h_lt : ENNReal.ofReal b⁻¹ < ENNReal.ofReal a⁻¹ :=
          (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 ha.1)).2 ((inv_lt_inv₀ hb'.1 ha.1).2 hb.1)
        refine measure_mono fun ω hω ↦ ?_
        obtain ⟨i, hi⟩ := lt_iSup_iff.1 (h_lt.trans_le hω)
        exact mem_iUnion.2 ⟨i, hi⟩
    _ = ⨆ i, P {ω | ENNReal.ofReal b⁻¹ < e i ω} := h_nested.measure_iUnion
    _ ≤ ENNReal.ofReal b :=
        iSup_le fun i ↦ (measure_mono (ofPred_subset_ofPred.2 fun ω ↦ le_of_lt)).trans (h i b hb')

end Criterion

/-- **P-validity** [Kon26b, Theorem 3]. -/
theorem theorem_3 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Set (Measure ℝ≥0∞)} (hcal : ExtendsClassicalTesting V)
    (hmono : ∀ e e' : Ω → ℝ≥0∞, Measurable e → Measurable e' → (∀ ω, e' ω ∈ evidenceValues) →
      P.map e ∈ V → e' ≤ e → P.map e' ∈ V)
    (hcomon : ∀ e : ℕ → Ω → ℝ≥0∞, (∀ i, Measurable (e i)) →
      (∀ i ω, e i ω ∈ evidenceValues) → IsComonotone e → (∀ i, P.map (e i) ∈ V) →
        (∀ ω, ⨆ i, e i ω ∈ evidenceValues) → P.map (fun ω ↦ ⨆ i, e i ω) ∈ V)
    {e : Ω → ℝ≥0∞} (he : Measurable e) (heE : ∀ ω, e ω ∈ evidenceValues) :
    P.map e ∈ V ↔ ∀ a ∈ Ioo (0 : ℝ) 1, P {ω | ENNReal.ofReal a⁻¹ ≤ e ω} ≤ ENNReal.ofReal a := by
  refine ⟨fun h a ha ↦ (map_rejectAt_mem_iff hcal he ha).1 (hmono e _ he (measurable_rejectAt he a)
    (rejectAt_mem_evidenceValues ha) h (rejectAt_le e a)), fun h ↦ ?_⟩
  -- The tests of `e` at the rational levels are valid and comonotone, and their supremum is `e`.
  have h_half : ((1 / 2 : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have : Nonempty {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1} := ⟨⟨1 / 2, h_half⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}
  have h_sup (ω : Ω) : ⨆ i, rejectAt e (f i : ℚ) ω = e ω :=
    iSup_rejectAt heE (fun q hq ↦ (hf ⟨q, hq⟩).imp fun i hi ↦ by rw [hi]) ω
  have h_mem := hcomon (fun i ↦ rejectAt e (f i : ℚ)) (fun i ↦ measurable_rejectAt he _)
    (fun i ↦ rejectAt_mem_evidenceValues (f i).property) (isComonotone_rejectAt e _)
    (fun i ↦ (map_rejectAt_mem_iff hcal he (f i).property).2 (h _ (f i).property))
    (fun ω ↦ (h_sup ω).symm ▸ heE ω)
  simpa only [h_sup] using h_mem

end Koning2026Axioms
