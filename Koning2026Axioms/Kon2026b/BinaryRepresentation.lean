/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.ForLMLExplore.Probability.Distributions.Bernoulli.LevelDecomposition
public import Koning2026Axioms.Kon2026b.Defs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Representation of the laws on the evidence space by binary tests

Every law `μ` on the evidence space of tests is the law of a level `a` test at an independent
random level: `μ = κ ∘ₘ ν` for a probability measure `ν` on the levels `(0, 1)`, where `κ a` is the
law of a level `a` test. If the expected e-value `∫⁻ x, x ∂μ` is at most `1`, all these tests can be
chosen classically valid, and if it is more than `1`, all classically invalid. Theorems 1 and 2 and
Proposition 1 of [Kon26b] follow from it.

## Main statements

* `Koning2026Axioms.lintegral_le_one_iff_of_isBinaryTestLaw`: a level `a` test has expected e-value
  at most `1` exactly when it rejects with probability at most `a`.
* `Koning2026Axioms.exists_comp_eq_of_lintegral_le_one`,
  `Koning2026Axioms.exists_comp_eq_of_one_lt_lintegral`: the representation, in the two cases.
* `Koning2026Axioms.exists_comp_real_eq_of_lintegral_le_one`,
  `Koning2026Axioms.exists_comp_real_eq_of_one_lt_lintegral`: the same with a real index, the form
  of `Koning2026Axioms.SelectsLevel`.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace Koning2026Axioms

variable {μ : Measure ℝ≥0∞} {a : ℝ}

/-- The evidence space of tests is `{0} ∪ (1, ∞)`. -/
lemma evidenceValues_eq : evidenceValues = insert 0 (Ioo 1 ∞) := rfl

lemma measurableSet_evidenceValues : MeasurableSet evidenceValues := by
  rw [evidenceValues_eq]
  exact measurableSet_Ioo.insert 0

/-! ### Tests at one level -/

/-- The e-value `1 / a` of the rejection at level `a ∈ (0, 1)` is more than `1`. -/
lemma one_lt_ofReal_inv (ha : a ∈ Ioo (0 : ℝ) 1) : 1 < ENNReal.ofReal a⁻¹ := by
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 ha.1)]
  exact (one_lt_inv₀ ha.1).2 ha.2

/-- The e-value of the rejection at level `a ∈ (0, 1)` is not that of the non-rejection. -/
lemma ofReal_inv_ne_zero (ha : a ∈ Ioo (0 : ℝ) 1) : ENNReal.ofReal a⁻¹ ≠ 0 :=
  (zero_lt_one.trans (one_lt_ofReal_inv ha)).ne'

/-- The e-values `1 / a` of the rejections, at the levels `a ∈ (0, 1)`, are the points of
`(1, ∞)`. -/
lemma range_ofReal_inv : range (fun a : Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (a : ℝ)⁻¹) = Ioo 1 ∞ := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨one_lt_ofReal_inv a.property, ENNReal.ofReal_lt_top⟩
  · rintro ⟨hx1, hx_top⟩
    have hx : 1 < x.toReal := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.one_ne_top).1
      (by rwa [ENNReal.ofReal_toReal hx_top.ne]) 
    exact ⟨⟨x.toReal⁻¹, inv_pos.2 (by positivity), inv_lt_one_of_one_lt₀ hx⟩,
      by simp [ENNReal.ofReal_toReal hx_top.ne]⟩

/-- The expected e-value of a level `a` test. -/
lemma lintegral_of_isBinaryTestLaw (ha : a ∈ Ioo (0 : ℝ) 1) (hμ : IsBinaryTestLaw μ a) :
    ∫⁻ x, x ∂μ = ENNReal.ofReal a⁻¹ * μ {ENNReal.ofReal a⁻¹} := by
  have h := Measure.restrict_eq_self_of_ae_mem (μ := μ) (s := {0, ENNReal.ofReal a⁻¹}) hμ
  conv_lhs => rw [← h]
  rw [lintegral_insert (by simpa using (ofReal_inv_ne_zero ha).symm), lintegral_singleton,
    zero_mul, zero_add]

/-- A level `a` test has expected e-value at most `1` exactly when it rejects with probability at
most `a`. -/
lemma lintegral_le_one_iff_of_isBinaryTestLaw (ha : a ∈ Ioo (0 : ℝ) 1)
    (hμ : IsBinaryTestLaw μ a) :
    ∫⁻ x, x ∂μ ≤ 1 ↔ μ {ENNReal.ofReal a⁻¹} ≤ ENNReal.ofReal a := by
  rw [lintegral_of_isBinaryTestLaw ha hμ, ENNReal.ofReal_inv_of_pos ha.1, mul_comm,
    ← div_eq_mul_inv, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 ha.1).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- The law of a level `a` test that rejects with probability `q`. -/
lemma isBinaryTestLaw_bernoulliMeasure (a : ℝ) (q : I) :
    IsBinaryTestLaw Ber(ENNReal.ofReal a⁻¹, 0, q) a := by
  rw [IsBinaryTestLaw, bernoulliMeasure_apply_of_notMem_of_notMem _ (by measurability) (by simp)
    (by simp)]

/-- The laws of the tests that reject with probability `q a` at level `a`. -/
noncomputable def binaryTestKernel {q : Ioo (0 : ℝ) 1 → I} (hq : Measurable q) :
    Kernel (Ioo (0 : ℝ) 1) ℝ≥0∞ where
  toFun a := Ber(ENNReal.ofReal (a : ℝ)⁻¹, 0, q a)
  measurable' := by fun_prop

lemma binaryTestKernel_apply {q : Ioo (0 : ℝ) 1 → I} (hq : Measurable q) (a : Ioo (0 : ℝ) 1) :
    binaryTestKernel hq a = Ber(ENNReal.ofReal (a : ℝ)⁻¹, 0, q a) := (rfl)

instance {q : Ioo (0 : ℝ) 1 → I} (hq : Measurable q) : IsMarkovKernel (binaryTestKernel hq) :=
  ⟨fun a ↦ by rw [binaryTestKernel_apply]; infer_instance⟩

/-- The probability that the test at level `a` rejects. -/
lemma binaryTestKernel_apply_singleton {q : Ioo (0 : ℝ) 1 → I} (hq : Measurable q)
    (a : Ioo (0 : ℝ) 1) :
    binaryTestKernel hq a {ENNReal.ofReal (a : ℝ)⁻¹} = ENNReal.ofReal (q a) :=
  bernoulliMeasure_apply_singleton_left (ofReal_inv_ne_zero a.property) _

/-! ### The rejection measure -/

/-- The law `μ` of a decision is determined by its rejection measure `R` on the levels, where `R B`
is the probability to reject at a level in `B`: the missing mass is that of the non-rejection. The
expected e-value is the integral of `1 / a` against `R`. -/
lemma exists_map_add_smul_dirac_eq [IsProbabilityMeasure μ] (hμ : μ evidenceValuesᶜ = 0) :
    ∃ R : Measure (Ioo (0 : ℝ) 1), R univ ≤ 1 ∧
      R.map (fun a : Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (a : ℝ)⁻¹) +
        (1 - R univ) • Measure.dirac 0 = μ ∧
        ∫⁻ a : Ioo (0 : ℝ) 1, (ENNReal.ofReal a)⁻¹ ∂R = ∫⁻ x, x ∂μ := by
  set f : Ioo (0 : ℝ) 1 → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (a : ℝ)⁻¹
  have hf : Measurable f := by fun_prop
  have hf_emb : MeasurableEmbedding f := by
    have : StandardBorelSpace (Ioo (0 : ℝ) 1) := measurableSet_Ioo.standardBorel
    refine hf.measurableEmbedding fun a b hab ↦ Subtype.ext (inv_injective ?_)
    exact (ENNReal.ofReal_eq_ofReal_iff (inv_pos.2 a.property.1).le
      (inv_pos.2 b.property.1).le).1 hab
  have h0 : Disjoint (Ioo (1 : ℝ≥0∞) ∞) {0} := by simp
  have h_mass : 1 - μ (Ioo 1 ∞) = μ {0} := by
    refine ENNReal.sub_eq_of_eq_add_rev (measure_ne_top μ _) ?_
    rw [← measure_union h0 (measurableSet_singleton _), union_singleton, ← evidenceValues_eq]
    exact ((prob_compl_eq_zero_iff measurableSet_evidenceValues).1 hμ).symm
  have h_eq : (μ.comap f).map f + (1 - μ.comap f univ) • Measure.dirac 0 = μ := by
    rw [hf_emb.map_comap, hf_emb.comap_apply, image_univ, range_ofReal_inv, h_mass,
      ← Measure.restrict_singleton, ← Measure.restrict_union h0 (measurableSet_singleton _),
      union_singleton, ← evidenceValues_eq]
    exact Measure.restrict_eq_self_of_ae_mem hμ
  refine ⟨μ.comap f, ?_, h_eq, ?_⟩
  · rw [hf_emb.comap_apply]
    exact prob_le_one
  · conv_rhs => rw [← h_eq, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_zero, add_zero, lintegral_map (f := fun x ↦ x) measurable_id hf]
    exact lintegral_congr fun a ↦ (ENNReal.ofReal_inv_of_pos a.property.1).symm

/-! ### The representation -/

/-- **Representation by valid binary tests** [Kon26b, Lemma 1]: a law on the evidence space with
expected e-value at most `1` is a mixture, over an independent level, of laws of classically valid
tests. -/
lemma exists_comp_eq_of_lintegral_le_one [IsProbabilityMeasure μ] (hμ : μ evidenceValuesᶜ = 0)
    (h : ∫⁻ x, x ∂μ ≤ 1) :
    ∃ (ν : Measure (Ioo (0 : ℝ) 1)) (κ : Kernel (Ioo (0 : ℝ) 1) ℝ≥0∞), IsProbabilityMeasure ν ∧
      IsMarkovKernel κ ∧ (∀ a, IsBinaryTestLaw (κ a) a) ∧
        (∀ a : Ioo (0 : ℝ) 1, κ a {ENNReal.ofReal (a : ℝ)⁻¹} ≤ ENNReal.ofReal a) ∧ κ ∘ₘ ν = μ := by
  obtain ⟨R, -, hR, hRμ⟩ := exists_map_add_smul_dirac_eq hμ
  have : Nonempty (Ioo (0 : ℝ) 1) := (nonempty_Ioo.2 zero_lt_one).to_subtype
  obtain ⟨ν, q, hν, hq, hqa, hν_eq⟩ := exists_bind_bernoulliMeasure_eq_of_lintegral_inv_le_one
    (μ := R) (a := fun a : Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal a)
    (f := fun a : Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (a : ℝ)⁻¹)
    (by fun_prop) (fun a ↦ ENNReal.ofReal_le_one.2 a.property.2.le) (hRμ ▸ h) (by fun_prop) 0
  exact ⟨ν, binaryTestKernel hq, hν, inferInstance, fun a ↦ isBinaryTestLaw_bernoulliMeasure _ _,
    fun a ↦ (binaryTestKernel_apply_singleton hq a).trans_le (hqa a), hν_eq.trans hR⟩

/-- **Representation by invalid binary tests** [Kon26b, Lemma 1]: a law on the evidence space with
expected e-value more than `1` is a mixture, over an independent level, of laws of classically
invalid tests. -/
lemma exists_comp_eq_of_one_lt_lintegral [IsProbabilityMeasure μ] (hμ : μ evidenceValuesᶜ = 0)
    (h : 1 < ∫⁻ x, x ∂μ) :
    ∃ (ν : Measure (Ioo (0 : ℝ) 1)) (κ : Kernel (Ioo (0 : ℝ) 1) ℝ≥0∞), IsProbabilityMeasure ν ∧
      IsMarkovKernel κ ∧ (∀ a, IsBinaryTestLaw (κ a) a) ∧
        (∀ a : Ioo (0 : ℝ) 1, ENNReal.ofReal a < κ a {ENNReal.ofReal (a : ℝ)⁻¹}) ∧ κ ∘ₘ ν = μ := by
  obtain ⟨R, hR_le, hR, hRμ⟩ := exists_map_add_smul_dirac_eq hμ
  obtain ⟨ν, q, hν, hq, hqa, hν_eq⟩ := exists_bind_bernoulliMeasure_eq_of_one_lt_lintegral_inv
    (μ := R) (a := fun a : Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal a)
    (f := fun a : Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (a : ℝ)⁻¹)
    (by fun_prop) (fun a ↦ ENNReal.ofReal_lt_one.2 a.property.2) hR_le (hRμ ▸ h) (by fun_prop) 0
  exact ⟨ν, binaryTestKernel hq, hν, inferInstance, fun a ↦ isBinaryTestLaw_bernoulliMeasure _ _,
    fun a ↦ (hqa a).trans_eq (binaryTestKernel_apply_singleton hq a).symm, hν_eq.trans hR⟩

/-- A mixture over the levels `(0, 1)` is a mixture over a real index that is almost surely in
`(0, 1)`, with the same laws at the levels. -/
lemma exists_kernel_real_comp_eq (ν : Measure (Ioo (0 : ℝ) 1)) [IsProbabilityMeasure ν]
    (κ : Kernel (Ioo (0 : ℝ) 1) ℝ≥0∞) [IsMarkovKernel κ] :
    ∃ (ρ : Measure ℝ) (κ' : Kernel ℝ ℝ≥0∞), IsProbabilityMeasure ρ ∧ IsMarkovKernel κ' ∧
      ρ (Ioo 0 1)ᶜ = 0 ∧ (∀ a : Ioo (0 : ℝ) 1, κ' a = κ a) ∧ κ' ∘ₘ ρ = κ ∘ₘ ν := by
  have h_coe : MeasurableEmbedding ((↑) : Ioo (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ioo
  obtain ⟨g, hg, hg_eq⟩ := h_coe.exists_measurable_extend measurable_id
    fun _ ↦ (nonempty_Ioo.2 zero_lt_one).to_subtype
  have hg_coe (a : Ioo (0 : ℝ) 1) : g a = a := congr_fun hg_eq a
  refine ⟨ν.map (↑), κ.comap g hg, inferInstance, inferInstance,
    ?_, fun a ↦ by rw [Kernel.comap_apply, hg_coe], ?_⟩
  · rw [Measure.map_apply measurable_subtypeVal measurableSet_Ioo.compl]
    simp
  · rw [Measure.bind_map (by fun_prop) (Kernel.aemeasurable _)]
    simp_rw [Kernel.comap_apply, hg_coe]

/-- `exists_comp_eq_of_lintegral_le_one` with a real index, the form of `SelectsLevel`. -/
lemma exists_comp_real_eq_of_lintegral_le_one [IsProbabilityMeasure μ]
    (hμ : μ evidenceValuesᶜ = 0) (h : ∫⁻ x, x ∂μ ≤ 1) :
    ∃ (ρ : Measure ℝ) (κ : Kernel ℝ ℝ≥0∞), IsProbabilityMeasure ρ ∧ IsMarkovKernel κ ∧
      ρ (Ioo 0 1)ᶜ = 0 ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, IsBinaryTestLaw (κ a) a ∧
        κ a {ENNReal.ofReal a⁻¹} ≤ ENNReal.ofReal a) ∧
      κ ∘ₘ ρ = μ := by
  obtain ⟨ν, κ, hν, hκ, hbin, hκa, rfl⟩ := exists_comp_eq_of_lintegral_le_one hμ h
  obtain ⟨ρ, κ', hρ, hκ', hρ0, hκ'_eq, hcomp⟩ := exists_kernel_real_comp_eq ν κ
  refine ⟨ρ, κ', hρ, hκ', hρ0, fun a ha ↦ ?_, hcomp⟩
  rw [hκ'_eq ⟨a, ha⟩]
  exact ⟨hbin ⟨a, ha⟩, hκa ⟨a, ha⟩⟩

/-- `exists_comp_eq_of_one_lt_lintegral` with a real index, the form of `SelectsLevel`. -/
lemma exists_comp_real_eq_of_one_lt_lintegral [IsProbabilityMeasure μ]
    (hμ : μ evidenceValuesᶜ = 0) (h : 1 < ∫⁻ x, x ∂μ) :
    ∃ (ρ : Measure ℝ) (κ : Kernel ℝ ℝ≥0∞), IsProbabilityMeasure ρ ∧ IsMarkovKernel κ ∧
      ρ (Ioo 0 1)ᶜ = 0 ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, IsBinaryTestLaw (κ a) a ∧
        ENNReal.ofReal a < κ a {ENNReal.ofReal a⁻¹}) ∧
      κ ∘ₘ ρ = μ := by
  obtain ⟨ν, κ, hν, hκ, hbin, hκa, rfl⟩ := exists_comp_eq_of_one_lt_lintegral hμ h
  obtain ⟨ρ, κ', hρ, hκ', hρ0, hκ'_eq, hcomp⟩ := exists_kernel_real_comp_eq ν κ
  refine ⟨ρ, κ', hρ, hκ', hρ0, fun a ha ↦ ?_, hcomp⟩
  rw [hκ'_eq ⟨a, ha⟩]
  exact ⟨hbin ⟨a, ha⟩, hκa ⟨a, ha⟩⟩

end Koning2026Axioms
