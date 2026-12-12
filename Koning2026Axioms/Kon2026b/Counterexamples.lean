/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs
import Koning2026Axioms.ForLMLExplore.MeasureTheory.Constructions.Polish.AnalyticNotMeasurable
import Koning2026Axioms.Kon2026b.ExpectedLoss
import Mathlib.Analysis.Real.Cardinality
import TauCeti.MeasureTheory.MeasurableSpace.Analytic

/-!
# Counterexamples to four headline statements, as frozen at the end of phase 1

The first versions of four headline statements missed a convention that the paper states, and are
false without it. The paper's results are not affected, and the headline statements have been
corrected. See `notes/statement-corrections.md`.

* **Measurability of the valid indices.** [Kon26b, §5] assumes, in a footnote, that for every
  jointly measurable family `(e_t)` of decision variables the set of the `t` such that `e_t` is
  valid is measurable. Without it, the axioms do not give a measurable loss: for a set `s` that is
  null-measurable for every probability measure and not measurable, such as an analytic set that is
  not a Borel set, the loss that is `0` on `s` and `∞` outside satisfies the axioms, and no
  measurable loss represents the same notion of validity. This refutes the frozen forms of
  Theorem 4, Corollary 3 and Proposition 7 of [Kon26b].
* **Randomization.** [Kon26b, §2] enlarges the probability space silently by auxiliary random
  variables that are independent of the data. Without it, a valid evidence variable can be optimal
  only for lack of randomness: on a space with one point no valid evidence variable rejects, and
  every valid one is optimal. This refutes the frozen form of Proposition 8 of [Kon26b].

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-! ### Measurability of the valid indices -/

/-- The statement of Theorem 4 of [Kon26b] without the measurability of the set of valid indices
fails for the decision space `ℕ → ℕ`. -/
lemma not_forall_exists_measurable_loss : ¬∀ V : Set (Measure (ℕ → ℕ)),
    (SelectsValid V ∧ SelectsInvalid V ∧ StableInvalidity V ↔
      ∃ L : (ℕ → ℕ) → ℝ≥0∞, Measurable L ∧
        ∀ μ : Measure (ℕ → ℕ), IsProbabilityMeasure μ → (μ ∈ V ↔ ∫⁻ d, L d ∂μ ≤ 1)) := by
  intro h
  obtain ⟨s, hs, hs'⟩ := exists_analyticSet_not_measurableSet
  set L : (ℕ → ℕ) → ℝ≥0∞ := sᶜ.indicator fun _ ↦ ⊤ with hL_def
  have hL (μ : Measure (ℕ → ℕ)) (_ : IsProbabilityMeasure μ) : AEMeasurable L μ :=
    aemeasurable_const.indicator₀ (hs.nullMeasurableSet μ).compl
  obtain ⟨L', hL', hLL'⟩ := (h {μ | ∫⁻ d, L d ∂μ ≤ 1}).1
    ⟨selectsValid_lintegral_le_one hL, selectsInvalid_lintegral_le_one hL,
      stableInvalidity_lintegral_le_one L⟩
  -- Read on the point masses, `s` would be the sublevel set of a measurable loss.
  have hset : s = {d | L' d ≤ 1} := by
    ext d
    have hd := hLL' (Measure.dirac d) inferInstance
    rw [mem_ofPred_eq, lintegral_dirac, lintegral_dirac] at hd
    refine Iff.trans ?_ hd
    by_cases hds : d ∈ s <;> simp [hL_def, hds]
  rw [hset] at hs'
  exact hs' (measurableSet_le hL' measurable_const)

/-- The statement of Corollary 3 of [Kon26b] without the measurability of the set of valid indices
fails for one hypothesis and the decision space `ℕ → ℕ`. -/
lemma not_forall_exists_measurable_loss_family : ¬∀ V : Unit → Set (Measure (ℕ → ℕ)),
    ((∀ P, SelectsValid (V P) ∧ SelectsInvalid (V P) ∧ StableInvalidity (V P)) ↔
      ∃ L : Unit → (ℕ → ℕ) → ℝ≥0∞, (∀ P, Measurable (L P)) ∧
        ∀ P (μ : Measure (ℕ → ℕ)), IsProbabilityMeasure μ → (μ ∈ V P ↔ ∫⁻ d, L P d ∂μ ≤ 1)) := by
  refine fun h ↦ not_forall_exists_measurable_loss fun V ↦ ⟨fun hV ↦ ?_, fun ⟨L, hL, hV⟩ ↦ ?_⟩
  · obtain ⟨L, hL, hLV⟩ := (h fun _ ↦ V).1 fun _ ↦ hV
    exact ⟨L (), hL (), hLV ()⟩
  · exact (h fun _ ↦ V).2 ⟨fun _ ↦ L, fun _ ↦ hL, fun _ ↦ hV⟩ ()

/-- There is a subset of `(0, 1)` that is null-measurable for every finite measure and not
measurable. -/
private lemma exists_nullMeasurableSet_not_measurableSet :
    ∃ s : Set (Ioo (0 : ℝ) 1), ¬MeasurableSet s ∧
      ∀ (ν : Measure (Ioo (0 : ℝ) 1)) [IsFiniteMeasure ν], NullMeasurableSet s ν := by
  obtain ⟨s, hs, hs'⟩ := exists_analyticSet_not_measurableSet
  have h_std : StandardBorelSpace (Ioo (0 : ℝ) 1) := measurableSet_Ioo.standardBorel
  have h_unc : ¬Countable (Ioo (0 : ℝ) 1) := by
    rw [countable_coe_iff, ← Cardinal.le_aleph0_iff_set_countable, not_le,
      Cardinal.mk_Ioo_real zero_lt_one]
    exact Cardinal.aleph0_lt_continuum
  let e : Ioo (0 : ℝ) 1 ≃ᵐ (ℕ → ℕ) :=
    PolishSpace.measurableEquivOfNotCountable h_unc fun _ ↦ hs' s.to_countable.measurableSet
  exact ⟨e ⁻¹' s, fun h ↦ hs' ((e.measurableSet_preimage).1 h), fun ν _ ↦
    (hs.nullMeasurableSet (ν.map e)).preimage (e.measurable.quasiMeasurePreserving ν)⟩

/-- The loss `l` of a non-rejection `n_a` that is `1 / 2` for `a ∈ s` and `0` otherwise. -/
private noncomputable def nonRejectionLoss (s : Set (Ioo (0 : ℝ) 1)) (a : Ioo (0 : ℝ) 1) : ℝ :=
  s.indicator (fun _ ↦ 1 / 2) a

/-- The loss on `{n_a, r_a}` with `L(n_a) = l a` calibrated to classical testing. -/
private noncomputable def calibratedLoss (l : Ioo (0 : ℝ) 1 → ℝ) (d : Bool × Ioo (0 : ℝ) 1) :
    ℝ≥0∞ :=
  ENNReal.ofReal (bif d.1 then (1 - (1 - d.2) * l d.2) / d.2 else l d.2)

private lemma calibratedLoss_calibrated {l : Ioo (0 : ℝ) 1 → ℝ} {a : Ioo (0 : ℝ) 1}
    (h0 : 0 ≤ l a) (h1 : l a < 1) :
    calibratedLoss l (false, a) < 1 ∧ ENNReal.ofReal (1 - a) * calibratedLoss l (false, a) +
      ENNReal.ofReal a * calibratedLoss l (true, a) = 1 := by
  obtain ⟨ha0, ha1⟩ := a.property
  refine ⟨by simpa [calibratedLoss] using h1, ?_⟩
  have h2 : 0 ≤ 1 - (1 - (a : ℝ)) * l a := by nlinarith
  simp only [calibratedLoss, Bool.cond_false, Bool.cond_true]
  rw [← ENNReal.ofReal_mul (sub_nonneg.2 ha1.le), ← ENNReal.ofReal_mul ha0.le,
    mul_div_cancel₀ _ ha0.ne', ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 ha1.le) h0) h2]
  simp

/-- The frozen statement of Proposition 7 of [Kon26b], without the measurability of the set of
valid indices, fails. -/
lemma not_forall_exists_measurable_distinct_loss :
    ¬∀ V : Set (Measure (Bool × Ioo (0 : ℝ) 1)),
    ((∀ a : Ioo (0 : ℝ) 1, ∀ μ : Measure (Bool × Ioo (0 : ℝ) 1), IsProbabilityMeasure μ →
        μ {(false, a), (true, a)}ᶜ = 0 → (μ ∈ V ↔ μ {(true, a)} ≤ ENNReal.ofReal a)) ∧
      SelectsValid V ∧ SelectsInvalid V ∧ StableInvalidity V) ↔
    ∃ L : Bool × Ioo (0 : ℝ) 1 → ℝ≥0∞, Measurable L ∧ (∀ d, L d ≠ ⊤) ∧
      (∀ μ : Measure (Bool × Ioo (0 : ℝ) 1), IsProbabilityMeasure μ →
        (μ ∈ V ↔ ∫⁻ d, L d ∂μ ≤ 1)) ∧
      ⨅ a, L (false, a) = 0 ∧
      ∀ a : Ioo (0 : ℝ) 1, L (false, a) < 1 ∧
        ENNReal.ofReal (1 - a) * L (false, a) + ENNReal.ofReal a * L (true, a) = 1 := by
  intro h
  obtain ⟨s, hs, hs'⟩ := exists_nullMeasurableSet_not_measurableSet
  set L := calibratedLoss (nonRejectionLoss s) with hL_def
  have hl0 (a : Ioo (0 : ℝ) 1) : 0 ≤ nonRejectionLoss s a :=
    indicator_nonneg (fun _ _ ↦ by norm_num) a
  have hl1 (a : Ioo (0 : ℝ) 1) : nonRejectionLoss s a < 1 := by
    by_cases ha : a ∈ s <;> norm_num [nonRejectionLoss, ha]
  -- `L` is measurable up to null sets for every probability measure.
  have hL (μ : Measure (Bool × Ioo (0 : ℝ) 1)) (_ : IsProbabilityMeasure μ) :
      AEMeasurable L μ := by
    have hl : AEMeasurable (fun d : Bool × Ioo (0 : ℝ) 1 ↦ nonRejectionLoss s d.2) μ := by
      have h2 : NullMeasurableSet (Prod.snd ⁻¹' s) μ :=
        (hs' (μ.map Prod.snd)).preimage (measurable_snd.quasiMeasurePreserving μ)
      exact (aemeasurable_const (b := (1 / 2 : ℝ))).indicator₀ h2
    have hd : AEMeasurable (fun d : Bool × Ioo (0 : ℝ) 1 ↦ (d.2 : ℝ)) μ := by fun_prop
    have hg : Measurable fun p : Bool × ℝ × ℝ ↦
        bif p.1 then (1 - (1 - p.2.1) * p.2.2) / p.2.1 else p.2.2 := by
      refine measurable_from_prod_countable_right fun b ↦ ?_
      cases b <;> simp only [Bool.cond_false, Bool.cond_true] <;> fun_prop
    exact (hg.comp_aemeasurable
      (measurable_fst.aemeasurable.prodMk (hd.prodMk hl))).ennreal_ofReal
  obtain ⟨L', hL', -, hLL', -⟩ := (h {μ | ∫⁻ d, L d ∂μ ≤ 1}).1
    ⟨fun a μ _ hμ ↦ lintegral_le_one_iff_measure_le ENNReal.ofReal_ne_top
        (calibratedLoss_calibrated (hl0 a) (hl1 a)).1 (calibratedLoss_calibrated (hl0 a) (hl1 a)).2
        hμ,
      selectsValid_lintegral_le_one hL, selectsInvalid_lintegral_le_one hL,
      stableInvalidity_lintegral_le_one L⟩
  -- Take `b ∉ s`: the mixture `b δ_{r_b} + (1 - b) δ_{n_a}` is valid exactly when `a ∉ s`.
  obtain ⟨b, hb⟩ : ∃ b, b ∉ s := by
    by_contra! hall
    exact hs (by simp [eq_univ_of_forall hall])
  obtain ⟨hb0, hb1⟩ := b.property
  have hp : ENNReal.ofReal b + ENNReal.ofReal (1 - b) = 1 := by
    rw [← ENNReal.ofReal_add hb0.le (sub_nonneg.2 hb1.le)]
    simp
  have hmix (a : Ioo (0 : ℝ) 1) : a ∉ s ↔
      ENNReal.ofReal b * L' (true, b) + ENNReal.ofReal (1 - b) * L' (false, a) ≤ 1 := by
    have hprob : IsProbabilityMeasure
        (ENNReal.ofReal b • Measure.dirac ((true, b) : Bool × Ioo (0 : ℝ) 1) +
          ENNReal.ofReal (1 - b) • Measure.dirac (false, a)) := ⟨by simpa using hp⟩
    have hiff := hLL' _ hprob
    simp only [mem_ofPred_eq, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul] at hiff
    rw [← hiff]
    have hLb : ENNReal.ofReal b * L (true, b) = 1 := by
      simp only [hL_def, calibratedLoss, Bool.cond_true, nonRejectionLoss, indicator_of_notMem hb]
      rw [← ENNReal.ofReal_mul hb0.le]
      simp [hb0.ne']
    rw [hLb]
    by_cases ha : a ∈ s
    · have h1b : ENNReal.ofReal (1 - b) * 2⁻¹ ≠ 0 :=
        mul_ne_zero (by simpa using hb1) (by simp)
      simpa [hL_def, calibratedLoss, nonRejectionLoss, ha] using
        ENNReal.lt_add_right ENNReal.one_ne_top h1b
    · simp [hL_def, calibratedLoss, nonRejectionLoss, ha]
  have hset : sᶜ = {a | ENNReal.ofReal b * L' (true, b) +
      ENNReal.ofReal (1 - b) * L' (false, a) ≤ 1} := ext hmix
  refine hs (MeasurableSet.of_compl ?_)
  rw [hset]
  exact measurableSet_le (by fun_prop) measurable_const

/-! ### Randomization -/

/-- The frozen statement of Proposition 8 of [Kon26b], without auxiliary randomization, fails on a
space with one point, for the loss `L(n_a) = a / 2`: no valid evidence variable rejects, so every
valid one is optimal, and no non-rejection has loss `0`. -/
lemma not_forall_existsUnique_loss_eq_zero : ¬∀ (P Q : Measure Unit) (_ : IsProbabilityMeasure P)
    (_ : IsProbabilityMeasure Q) (L : Bool × Ioo (0 : ℝ) 1 → ℝ≥0∞) (_ : Measurable L)
    (_ : ∀ d, L d ≠ ⊤) (_ : ⨅ a, L (false, a) = 0)
    (_ : ∀ a : Ioo (0 : ℝ) 1, L (false, a) < 1 ∧
      ENNReal.ofReal (1 - a) * L (false, a) + ENNReal.ofReal a * L (true, a) = 1)
    (_ : ∀ b c : Ioo (0 : ℝ) 1, b ≠ c → L (false, b) ≠ L (false, c)) (α : Ioo (0 : ℝ) 1)
    (e : Unit → Bool × Ioo (0 : ℝ) 1) (_ : Measurable e) (_ : ∫⁻ x, L (e x) ∂P ≤ 1)
    (_ : ∀ e' : Unit → Bool × Ioo (0 : ℝ) 1, Measurable e' → ∫⁻ x, L (e' x) ∂P ≤ 1 →
      Q {x | e' x = (true, α)} ≤ Q {x | e x = (true, α)})
    (_ : Q {x | e x = (true, α)} < 1),
    ∃! b : Ioo (0 : ℝ) 1, L (false, b) = 0 := by
  intro h
  set l : Ioo (0 : ℝ) 1 → ℝ := fun a ↦ a / 2
  have hl0 (a : Ioo (0 : ℝ) 1) : 0 < l a := half_pos a.property.1
  have hl1 (a : Ioo (0 : ℝ) 1) : l a < 1 := by
    have := a.property.2
    simp only [l]
    linarith
  have hfalse (a : Ioo (0 : ℝ) 1) : calibratedLoss l (false, a) = ENNReal.ofReal (l a) := by
    simp [calibratedLoss]
  let α : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hα : 1 < calibratedLoss l (true, α) := by
    simp only [calibratedLoss, Bool.cond_true, l, α, ENNReal.one_lt_ofReal]
    norm_num
  obtain ⟨b, hb, -⟩ := h (Measure.dirac ()) (Measure.dirac ()) inferInstance inferInstance
    (calibratedLoss l)
    (by
      refine measurable_from_prod_countable_right fun b ↦ ?_
      cases b <;> simp only [calibratedLoss, Bool.cond_false, Bool.cond_true, l] <;> fun_prop)
    (fun _ ↦ ENNReal.ofReal_ne_top)
    (by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
      have hm : min (ε : ℝ) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
      refine (iInf_le _ ⟨_, hm⟩).trans ?_
      rw [zero_add, ← ENNReal.ofReal_coe_nnreal, hfalse]
      refine ENNReal.ofReal_le_ofReal ?_
      have := min_le_left (ε : ℝ) (1 / 2)
      have := hm.1
      simp only [l]
      linarith)
    (fun a ↦ calibratedLoss_calibrated (hl0 a).le (hl1 a))
    (fun b c hbc hL ↦ hbc <| by
      rw [hfalse, hfalse, ENNReal.ofReal_eq_ofReal_iff (hl0 b).le (hl0 c).le] at hL
      exact Subtype.ext (by simpa [l] using hL))
    α (fun _ ↦ (false, α)) measurable_const
    (by simpa [hfalse] using (hl1 α).le)
    (fun e' _ he' ↦ by
      rw [lintegral_dirac] at he'
      have h0 : {x : Unit | e' x = (true, α)} = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx ↦ ?_
        rw [mem_ofPred_eq] at hx
        rw [hx] at he'
        exact absurd he' (not_le.2 hα)
      simp [h0])
    (by simp)
  rw [hfalse, ENNReal.ofReal_eq_zero] at hb
  exact absurd hb (not_le.2 (hl0 b))

end Koning2026Axioms
