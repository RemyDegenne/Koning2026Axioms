/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Koning2026Axioms.Kon2026b.Defs
public import LMLExplore.MeasureTheory.Order.Argmax

/-!
# Corollary 4: the e-closure principle

For finitely many hypotheses indexed by `ι`, a composite family `Hyp` of measures, and
losses `L P R` of the rejection sets `R`, a nonempty decision set `C` of rejection sets is
post-hoc valid under every `P ∈ Hyp` (every selection `R` of `C` has `E_P[L P R] ≤ 1`) exactly when
it is supported by a family `(e P)` of e-variables valid under each `P`:
`L P R ≤ e P x` for every `R ∈ C x` [Kon26b, Corollary 4], which recovers the e-closure principle of
Xu et al. Selections are measurable as maps to the finite set of rejection sets.

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

/-- **The e-closure principle** [Kon26b, Corollary 4]. -/
theorem corollary_4 {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Finite ι] {Hyp : Set (Measure Ω)}
    (L : Measure Ω → Finset ι → ℝ≥0∞)
    {C : Ω → Set (Finset ι)} (hC : ∀ R, MeasurableSet {x | R ∈ C x}) (hne : ∀ x, (C x).Nonempty) :
    (∀ P ∈ Hyp, ∀ R : Ω → Finset ι, (∀ R₀, MeasurableSet {x | R x = R₀}) → (∀ x, R x ∈ C x) →
        ∫⁻ x, L P (R x) ∂P ≤ 1) ↔
      ∃ e : Measure Ω → Ω → ℝ≥0∞, (∀ P ∈ Hyp, Measurable (e P) ∧ ∫⁻ x, e P x ∂P ≤ 1) ∧
        ∀ x, ∀ R ∈ C x, ∀ P ∈ Hyp, L P R ≤ e P x := by
  let : MeasurableSpace (Finset ι) := ⊤
  have : Finite (Finset ι) := by
    cases nonempty_fintype ι
    infer_instance
  refine ⟨fun h ↦ ?_, fun ⟨e, he, heC⟩ P hP R _ hRC ↦
    (lintegral_mono fun x ↦ heC x (R x) (hRC x) P hP).trans (he P hP).2⟩
  have hCmeas : Measurable C := measurable_set_iff.2 fun R ↦ measurableSet_setOfPred.1 (hC R)
  -- Under each `P`, select a rejection set of `C x` with the largest loss: `e P` is its loss.
  choose R hR hRmax using fun P ↦ exists_measurable_forall_mem_isMaxOn hCmeas hne (L P)
  exact ⟨fun P x ↦ L P (R P x), fun P hP ↦ ⟨Measurable.of_discrete.comp (hR P),
    h P hP (R P) (fun R₀ ↦ hR P (MeasurableSet.singleton R₀)) fun x ↦ (hRmax P x).1⟩,
    fun x R₀ hR₀ P _ ↦ isMaxOn_iff.1 (hRmax P x).2 R₀ hR₀⟩

end Koning2026Axioms
