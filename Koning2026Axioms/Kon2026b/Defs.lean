/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Notions of validity and their axioms

A *notion of validity* under a fixed probability measure is represented by the set `V` of the laws
of the valid decision variables [Kon26b, §3–5]: this builds in law invariance
[Kon26b, Axioms 1 and E1], under which validity only depends on the law of the decision. The
axioms on `V`:

* independent selection [Kon26b, Axiom E3]: `SelectsValid V`, a mixture `κ ∘ₘ ρ` of valid laws
  over an independent index with law `ρ` is valid, and `SelectsInvalid V`, a mixture of invalid
  laws is invalid;
* stability of invalidity [Kon26b, Axiom E6]: `StableInvalidity V`, an invalid law `μ` has
  `maxValidMix V μ < 1`, where `maxValidMix V μ` is the supremal `q ∈ [0, 1]` such that
  `q μ + (1 - q) ν` is valid for some law `ν` [Kon26b, §5.1];
* measurability of the valid indices, a standing assumption of the paper (footnote 3 of [Kon26b]):
  `MeasurableValidity V`, the indices `t` such that `κ t` is valid form a measurable set, for every
  Markov kernel `κ`.

The index spaces of the mixtures and of the kernels are in the universe of the decision space: the
proof of the expected-loss representation mixes over pairs of decisions.

For the evidence space of tests at all levels [Kon26b, §2, §4], a decision is represented by its
e-value: the rejection `r_α` at level `α ∈ (0, 1)` by `1 / α` and the non-rejection `n` by `0`, so
that the decisions are the points of `evidenceValues = {0} ∪ (1, ∞)` of `[0, ∞]`, the order of
evidence is the order of `[0, ∞]`, and the loss `L(n) = 0`, `L(r_α) = 1 / α` of e-validity is the
identity. A level `α` test is a `{0, 1/α}`-valued evidence variable (`IsBinaryTestLaw`), and
`ExtendsClassicalTesting V` is calibration to classical testing [Kon26b, Axioms 2 and E2].

## References

* [Kon26b] N. W. Koning, *Axioms for validity: from tests, e-values and p-values to decisions*,
  arXiv:2605.28429v7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Koning2026Axioms

universe u

/-- The e-values of the decisions of the evidence space of tests [Kon26b, §2]: `0` for the
non-rejection and `1 / α ∈ (1, ∞)` for the rejection at level `α ∈ (0, 1)`. -/
def evidenceValues : Set ℝ≥0∞ := {x | x = 0 ∨ (1 < x ∧ x < ⊤)}

/-- A law of a level `a` test: it is carried by the non-rejection `0` and the rejection `1 / a`. -/
def IsBinaryTestLaw (μ : Measure ℝ≥0∞) (a : ℝ) : Prop :=
  μ {0, ENNReal.ofReal a⁻¹}ᶜ = 0

/-- **Extending classical testing** [Kon26b, Axioms 2 and E2]: a level `a` test is valid exactly
when it rejects with probability at most `a`. -/
def ExtendsClassicalTesting (V : Set (Measure ℝ≥0∞)) : Prop :=
  ∀ a ∈ Ioo (0 : ℝ) 1, ∀ μ : Measure ℝ≥0∞, IsProbabilityMeasure μ → IsBinaryTestLaw μ a →
    (μ ∈ V ↔ μ {ENNReal.ofReal a⁻¹} ≤ ENNReal.ofReal a)

/-- **Independent selection of the level** [Kon26b, Axiom 3]: testing at a random level `α̃` with
law `ρ`, independent of the family of tests, whose test at level `a` has law `κ a`, is valid if
the test is valid at almost every level, and invalid if it is invalid at almost every level. -/
def SelectsLevel (V : Set (Measure ℝ≥0∞)) : Prop :=
  ∀ (ρ : Measure ℝ) (κ : Kernel ℝ ℝ≥0∞), IsProbabilityMeasure ρ → IsMarkovKernel κ →
    ρ (Ioo 0 1)ᶜ = 0 → (∀ a ∈ Ioo (0 : ℝ) 1, IsBinaryTestLaw (κ a) a) →
      ((∀ᵐ a ∂ρ, κ a ∈ V) → κ ∘ₘ ρ ∈ V) ∧ ((∀ᵐ a ∂ρ, κ a ∉ V) → κ ∘ₘ ρ ∉ V)

/-- **Independent selection, valid part** [Kon26b, Axiom E3(a)]: mixtures of valid laws over an
independent index are valid. -/
def SelectsValid {D : Type u} [MeasurableSpace D] (V : Set (Measure D)) : Prop :=
  ∀ (T : Type u) [MeasurableSpace T] (ρ : Measure T) (κ : Kernel T D), IsProbabilityMeasure ρ →
    IsMarkovKernel κ → (∀ t, κ t ∈ V) → κ ∘ₘ ρ ∈ V

/-- **Independent selection, invalid part** [Kon26b, Axiom E3(b)]: mixtures of invalid laws over
an independent index are invalid. -/
def SelectsInvalid {D : Type u} [MeasurableSpace D] (V : Set (Measure D)) : Prop :=
  ∀ (T : Type u) [MeasurableSpace T] (ρ : Measure T) (κ : Kernel T D), IsProbabilityMeasure ρ →
    IsMarkovKernel κ → (∀ t, κ t ∉ V) → κ ∘ₘ ρ ∉ V

/-- The supremal probability `q_δ` with which a law `μ` can be selected as part of a valid
procedure [Kon26b, §5.1]: the supremum of the `q ∈ [0, 1]` such that `q μ + (1 - q) ν` is valid
for some law `ν`, `0` if there is none. -/
noncomputable def maxValidMix {D : Type*} [MeasurableSpace D] (V : Set (Measure D))
    (μ : Measure D) : ℝ≥0∞ :=
  ⨆ (q : ℝ≥0∞) (_ : q ≤ 1)
    (_ : ∃ ν : Measure D, IsProbabilityMeasure ν ∧ q • μ + (1 - q) • ν ∈ V), q

/-- **Stability of invalidity** [Kon26b, Axiom E6]: an invalid law cannot be selected with
probability arbitrarily close to `1` in a valid procedure. -/
def StableInvalidity {D : Type*} [MeasurableSpace D] (V : Set (Measure D)) : Prop :=
  ∀ μ : Measure D, IsProbabilityMeasure μ → μ ∉ V → maxValidMix V μ < 1

/-- **Measurability of the valid indices** (footnote 3 of [Kon26b]): for every family of laws that
depends measurably on an index, the set of the indices whose law is valid is measurable. The paper
assumes it throughout its Section 5. -/
def MeasurableValidity {D : Type u} [MeasurableSpace D] (V : Set (Measure D)) : Prop :=
  ∀ (T : Type u) [MeasurableSpace T] (κ : Kernel T D), IsMarkovKernel κ →
    MeasurableSet {t | κ t ∈ V}

/-- A countable family of evidence variables is **comonotone** [Kon26b, Definition 3]: whenever
one of them strictly prefers an outcome `x` to `y`, every one weakly prefers `x` to `y`. -/
def IsComonotone {Ω : Type*} (e : ℕ → Ω → ℝ≥0∞) : Prop :=
  ∀ i j x y, e i y < e i x → e j y ≤ e j x

/-- The decisions are supported by evidence `e` [Kon26b, §6.2]: the decisions `d` whose evidence
`π d` is at most `e`. -/
def supported {𝓓 𝓔 : Type*} [Preorder 𝓔] (π : 𝓓 → 𝓔) (e : 𝓔) : Set 𝓓 :=
  {d | π d ≤ e}

/-- A decision set `C` is **post-hoc valid** [Kon26b, Definition 4] for the validity `VE` of
evidence variables and the map `π` from decisions to evidence: every measurable selection `δ` of
`C` has valid evidence `π ∘ δ`. -/
def IsPostHocValid {Ω 𝓓 𝓔 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓓]
    (VE : (Ω → 𝓔) → Prop) (π : 𝓓 → 𝓔) (C : Ω → Set 𝓓) : Prop :=
  ∀ δ : Ω → 𝓓, Measurable δ → (∀ x, δ x ∈ C x) → VE (π ∘ δ)

end Koning2026Axioms
