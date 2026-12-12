/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs
import Statlib.ForMathlib.Probability.Distributions.Bernoulli

/-!
# Proposition 8: power and non-rejections

With the loss `L` of Proposition 7, distinct on the non-rejections, if a valid evidence variable
`e` maximizes the probability `Q(e = r_α)` of rejecting at level `α` under an alternative `Q` among
valid evidence variables, with `Q(e = r_α) < 1`, then exactly one non-rejection `n` has
`L(n) = 0`, and every maximizing evidence variable takes values in `{n, r_α}`, `P`- and
`Q`-almost surely [Kon26b, Proposition 8]. The paper takes `L` from Proposition 7; the statement
assumes its properties.

Evidence variables are randomized, as in the paper, which enlarges the probability space by
auxiliary variables independent of the data whenever randomization is needed (Section 2 of
[Kon26b]): they are the Markov kernels `κ` from the data space to the decisions, with laws `κ ∘ₘ P`
and `κ ∘ₘ Q`. A measurable function `e` of the data is the kernel `Kernel.deterministic e`. Among
functions of the data only, the statement fails (`not_forall_existsUnique_loss_eq_zero`).

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- A calibrated rejection has a finite loss, more than `1`. -/
private lemma one_lt_and_lt_top_of_calibration {x y : ℝ≥0∞} {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hx : x < 1) (h : ENNReal.ofReal (1 - a) * x + ENNReal.ofReal a * y = 1) : 1 < y ∧ y < ⊤ := by
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha.1).ne'
  have ha1 : ENNReal.ofReal (1 - a) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 ha.2)).ne'
  constructor
  · by_contra! hy
    refine h.not_lt ?_
    calc ENNReal.ofReal (1 - a) * x + ENNReal.ofReal a * y
      _ < ENNReal.ofReal (1 - a) * 1 + ENNReal.ofReal a * 1 :=
        ENNReal.add_lt_add_of_lt_of_le
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hy.trans_lt ENNReal.one_lt_top).ne)
          (ENNReal.mul_lt_mul_right ha1 ENNReal.ofReal_ne_top hx) (by gcongr)
      _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.2 ha.2.le) ha.1.le]
        simp
  · rw [lt_top_iff_ne_top]
    rintro rfl
    simp [ENNReal.mul_top ha0] at h

/-- Let `μ` and `ν` be the laws of an evidence variable under `P` and `Q`, whose power at level `α`,
less than `1`, cannot be increased by a randomized modification of the decisions with expected loss
at most `1`. Then it takes its values in `{n, r_α}`, for a non-rejection `n` with loss `0`. -/
private lemma exists_loss_eq_zero_ae_eq {L : Bool × Ioo (0 : ℝ) 1 → ℝ≥0∞}
    (hL : Measurable L) (hinf : ⨅ a, L (false, a) = 0)
    (hcal : ∀ a : Ioo (0 : ℝ) 1, L (false, a) < 1 ∧
      ENNReal.ofReal (1 - a) * L (false, a) + ENNReal.ofReal a * L (true, a) = 1)
    (hdist : ∀ b c : Ioo (0 : ℝ) 1, b ≠ c → L (false, b) ≠ L (false, c)) (α : Ioo (0 : ℝ) 1)
    {μ ν : Measure (Bool × Ioo (0 : ℝ) 1)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∫⁻ d, L d ∂μ ≤ 1)
    (hmax : ∀ ξ : Kernel (Bool × Ioo (0 : ℝ) 1) (Bool × Ioo (0 : ℝ) 1), IsMarkovKernel ξ →
      ∫⁻ d, L d ∂(ξ ∘ₘ μ) ≤ 1 → (ξ ∘ₘ ν) {(true, α)} ≤ ν {(true, α)})
    (hlt : ν {(true, α)} < 1) :
    ∃ b : Ioo (0 : ℝ) 1, L (false, b) = 0 ∧ (∀ᵐ d ∂μ, d = (false, b) ∨ d = (true, α)) ∧
      ∀ᵐ d ∂ν, d = (false, b) ∨ d = (true, α) := by
  classical
  set r : Bool × Ioo (0 : ℝ) 1 := (true, α) with hr
  have hLr (a : Ioo (0 : ℝ) 1) : 1 < L (true, a) ∧ L (true, a) < ⊤ :=
    one_lt_and_lt_top_of_calibration a.property (hcal a).1 (hcal a).2
  have hrm : MeasurableSet {r} := measurableSet_singleton r
  have hsplit (f : Bool × Ioo (0 : ℝ) 1 → ℝ≥0∞) (ρ : Measure (Bool × Ioo (0 : ℝ) 1)) :
      ∫⁻ d, f d ∂ρ = f r * ρ {r} + ∫⁻ d in {r}ᶜ, f d ∂ρ := by
    rw [← lintegral_add_compl f hrm, lintegral_singleton]
  -- Step 1: the decisions other than `r` have loss `0`.
  have hC : ∫⁻ d in {r}ᶜ, L d ∂μ = 0 := by
    by_contra hC
    set C := ∫⁻ d in {r}ᶜ, L d ∂μ with hC_def
    have hμC : ∫⁻ d, L d ∂μ = L r * μ {r} + C := hsplit L μ
    have hCtop : C ≠ ⊤ := ((le_add_self.trans hμC.ge).trans hμ).trans_lt ENNReal.one_lt_top |>.ne
    -- `n_β` has a loss smaller than `C`: there is room for a rejection with probability `t`.
    obtain ⟨β, hβ⟩ := iInf_lt_iff.1 (hinf ▸ pos_iff_ne_zero.2 hC)
    set t : ℝ≥0∞ := min 1 ((C - L (false, β)) / L r) with ht_def
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht0 : 0 < t :=
      lt_min one_pos (ENNReal.div_pos (tsub_pos_of_lt hβ).ne' (hLr α).2.ne)
    have htC : t * L r + L (false, β) ≤ C := by
      calc t * L r + L (false, β)
        _ ≤ (C - L (false, β)) / L r * L r + L (false, β) := by
          gcongr
          exact min_le_right _ _
        _ = C := by
          rw [ENNReal.div_mul_cancel (zero_lt_one.trans (hLr α).1).ne' (hLr α).2.ne,
            tsub_add_cancel_of_le hβ.le]
    let p : unitInterval := ⟨t.toReal, ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal
      zero_le_one (by simpa using ht1)⟩
    have hp : ENNReal.ofReal p = t := ENNReal.ofReal_toReal (ht1.trans_lt ENNReal.one_lt_top).ne
    have hp' : ENNReal.ofReal (1 - p) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith [p.property.1])
    let ξ : Kernel (Bool × Ioo (0 : ℝ) 1) (Bool × Ioo (0 : ℝ) 1) :=
      Kernel.piecewise hrm (Kernel.const _ (Measure.dirac r))
        (Kernel.const _ Ber(r, (false, β), p))
    have hξr : ξ r = Measure.dirac r := by simp [ξ, Kernel.piecewise_apply]
    have hξ (d : Bool × Ioo (0 : ℝ) 1) (hd : d ∈ ({r}ᶜ : Set _)) :
        ξ d = Ber(r, (false, β), p) := by
      simp [ξ, Kernel.piecewise_apply, mem_compl_singleton_iff.1 hd]
    have hloss : ∫⁻ d, L d ∂(ξ ∘ₘ μ) ≤ 1 := by
      rw [Measure.lintegral_bind ξ.aemeasurable hL.aemeasurable, hsplit, hξr,
        lintegral_dirac' _ hL, setLIntegral_congr_fun hrm.compl fun d hd ↦ by rw [hξ d hd],
        lintegral_const, lintegral_bernoulliMeasure' _ _ _ hL, hp]
      refine le_trans ?_ (hμC.symm.le.trans hμ)
      gcongr
      calc (t * L r + ENNReal.ofReal (1 - p) * L (false, β)) * μ.restrict {r}ᶜ univ
        _ ≤ (t * L r + 1 * L (false, β)) * 1 := by
          gcongr
          rw [Measure.restrict_apply_univ]
          exact prob_le_one
        _ ≤ C := by rwa [mul_one, one_mul]
    have hpow : (ξ ∘ₘ ν) {r} = ν {r} + t * ν {r}ᶜ := by
      rw [Measure.bind_apply hrm ξ.aemeasurable, hsplit, hξr,
        setLIntegral_congr_fun hrm.compl fun d hd ↦ by rw [hξ d hd], lintegral_const,
        bernoulliMeasure_apply_singleton_left (by simp [hr]), hp]
      simp
    have hνr : ν {r}ᶜ ≠ 0 := by
      rw [prob_compl_eq_one_sub hrm]
      exact (tsub_pos_of_lt hlt).ne'
    refine (hmax ξ inferInstance hloss).not_gt ?_
    rw [hpow]
    exact ENNReal.lt_add_right (measure_ne_top ν _) (mul_ne_zero ht0.ne' hνr)
  have hzero : ∀ᵐ d ∂μ, d ≠ r → L d = 0 := by
    rw [lintegral_eq_zero_iff hL] at hC
    exact (ae_restrict_iff' hrm.compl).1 hC
  -- Step 2: some decision has loss `0`. It is a non-rejection, and is unique.
  obtain ⟨b, hb⟩ : ∃ b : Ioo (0 : ℝ) 1, L (false, b) = 0 := by
    by_contra! hnone
    have hae : ∀ᵐ d ∂μ, L d = L r := by
      filter_upwards [hzero] with d hd
      by_contra hdr
      have hd0 := hd fun h ↦ hdr (h ▸ rfl)
      obtain ⟨_ | _, a⟩ := d
      exacts [hnone a hd0, (zero_lt_one.trans (hLr a).1).ne' hd0]
    rw [lintegral_congr_ae hae] at hμ
    simp only [lintegral_const, measure_univ, mul_one] at hμ
    exact hμ.not_gt (hLr α).1
  have huniq (d : Bool × Ioo (0 : ℝ) 1) (hd : L d = 0) : d = (false, b) := by
    obtain ⟨_ | _, a⟩ := d
    · by_contra h
      exact hdist a b (fun hab ↦ h (hab ▸ rfl)) (hd.trans hb.symm)
    · exact absurd hd (zero_lt_one.trans (hLr a).1).ne'
  have hμb : ∀ᵐ d ∂μ, d = (false, b) ∨ d = r := by
    filter_upwards [hzero] with d hd
    by_cases h : d = r
    exacts [.inr h, .inl (huniq d (hd h))]
  refine ⟨b, hb, hμb, ?_⟩
  -- Step 3: rejecting instead of taking the other decisions costs nothing under `μ`.
  let m : Bool × Ioo (0 : ℝ) 1 → Bool × Ioo (0 : ℝ) 1 := fun d ↦ if d = (false, b) then d else r
  have hm : Measurable m :=
    Measurable.ite (measurableSet_singleton _) measurable_id measurable_const
  have hloss : ∫⁻ d, L d ∂(Kernel.deterministic m hm ∘ₘ μ) ≤ 1 := by
    rw [Measure.deterministic_comp_eq_map, lintegral_map hL hm]
    refine (lintegral_congr_ae ?_).trans_le hμ
    filter_upwards [hμb] with d hd
    rcases hd with rfl | rfl <;> simp [m, hr]
  have hpow := hmax (Kernel.deterministic m hm) inferInstance hloss
  have hpre : m ⁻¹' {r} = {(false, b)}ᶜ := by
    ext d
    by_cases h : d = (false, b) <;> simp [m, h, hr]
  rw [Measure.deterministic_comp_eq_map, Measure.map_apply hm hrm, hpre] at hpow
  have hsub : ({r} : Set (Bool × Ioo (0 : ℝ) 1)) ⊆ {(false, b)}ᶜ := by simp [hr]
  have hnull : ν ({(false, b)}ᶜ \ {r}) = 0 := by
    rw [measure_sdiff hsub hrm.nullMeasurableSet (measure_ne_top ν _)]
    exact tsub_eq_zero_of_le hpow
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with d hd
  by_contra! h
  exact hd ⟨h.1, h.2⟩

/-- **Power and non-rejections** [Kon26b, Proposition 8], for randomized evidence variables. The
finiteness of `L` is not assumed, since `hcal` implies it. -/
theorem proposition_8 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {L : Bool × Ioo (0 : ℝ) 1 → ℝ≥0∞}
    (hL : Measurable L) (hinf : ⨅ a, L (false, a) = 0)
    (hcal : ∀ a : Ioo (0 : ℝ) 1, L (false, a) < 1 ∧
      ENNReal.ofReal (1 - a) * L (false, a) + ENNReal.ofReal a * L (true, a) = 1)
    (hdist : ∀ b c : Ioo (0 : ℝ) 1, b ≠ c → L (false, b) ≠ L (false, c)) (α : Ioo (0 : ℝ) 1)
    {κ : Kernel Ω (Bool × Ioo (0 : ℝ) 1)} [IsMarkovKernel κ] (hκ : ∫⁻ d, L d ∂(κ ∘ₘ P) ≤ 1)
    (hmax : ∀ η : Kernel Ω (Bool × Ioo (0 : ℝ) 1), IsMarkovKernel η →
      ∫⁻ d, L d ∂(η ∘ₘ P) ≤ 1 → (η ∘ₘ Q) {(true, α)} ≤ (κ ∘ₘ Q) {(true, α)})
    (hlt : (κ ∘ₘ Q) {(true, α)} < 1) :
    (∃! b : Ioo (0 : ℝ) 1, L (false, b) = 0) ∧
      ∀ η : Kernel Ω (Bool × Ioo (0 : ℝ) 1), IsMarkovKernel η → ∫⁻ d, L d ∂(η ∘ₘ P) ≤ 1 →
        (η ∘ₘ Q) {(true, α)} = (κ ∘ₘ Q) {(true, α)} →
        ∃ b : Ioo (0 : ℝ) 1, L (false, b) = 0 ∧
          (∀ᵐ d ∂(η ∘ₘ P), d = (false, b) ∨ d = (true, α)) ∧
          ∀ᵐ d ∂(η ∘ₘ Q), d = (false, b) ∨ d = (true, α) := by
  -- Every maximizing evidence variable satisfies the assumptions of the lemma.
  have key (η : Kernel Ω (Bool × Ioo (0 : ℝ) 1)) (_ : IsMarkovKernel η)
      (hη : ∫⁻ d, L d ∂(η ∘ₘ P) ≤ 1) (hηκ : (η ∘ₘ Q) {(true, α)} = (κ ∘ₘ Q) {(true, α)}) :=
    exists_loss_eq_zero_ae_eq hL hinf hcal hdist α hη (ν := η ∘ₘ Q) (fun ξ _ hξ ↦ by
      rw [hηκ, Measure.comp_assoc]
      rw [Measure.comp_assoc] at hξ
      exact hmax _ inferInstance hξ) (hηκ ▸ hlt)
  obtain ⟨b, hb, -⟩ := key κ inferInstance hκ rfl
  refine ⟨⟨b, hb, fun c hc ↦ ?_⟩, key⟩
  by_contra h
  exact hdist c b h (hc.trans hb.symm)

end Koning2026Axioms
