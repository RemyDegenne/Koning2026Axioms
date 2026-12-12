# Paper roadmap: Axioms for validity: from tests, e-values and p-values to decisions

Paper: RemyDegenne/Koning2026Axioms · LMLExplore 93b50b7a82d5 · LMLRoadmaps 46bbb375594b · Refreshed 2026-12-12

## Items

| Id | Item | Tag | Link | Status | Files |
|---|---|---|---|---|---|
| R1 | Integrals against a mixture of laws over an independent index | exists | `MeasureTheory.Measure.lintegral_bind` | – | |
| R2 | Laws on two points and their Markov kernel | exists | `ProbabilityTheory.bernoulliKernel` | – | |
| R3 | Decomposition of a law into laws on two points with the same mean of a given function | staged | S1 | todo | `ForLMLExplore/Probability/Distributions/Bernoulli/MeanDecomposition.lean` |
| R4 | Factorization of a sub-probability measure through a level, and the representation of a law by binary tests | staged | S1 | todo | `ForLMLExplore/Probability/Distributions/Bernoulli/LevelDecomposition.lean` |
| R5 | Complementary convex subsets of a finite-dimensional convex set: the closed one is cut by an affine function on a face | staged | S2 | todo | `ForLMLExplore/Analysis/Convex/ComplementaryConvex.lean` |
| R6 | An analytic subset of the Baire space that is not a Borel set | staged | S3 | proved | `ForLMLExplore/MeasureTheory/Constructions/Polish/AnalyticNotMeasurable.lean` |
| R7 | Universal measurability of analytic sets | exists | `MeasureTheory.AnalyticSet.nullMeasurableSet` | – | |
| R8 | Every law on `[0, ∞]` is the law of a function of a uniform variable | exists | `MeasureTheory.Measure.exists_measurable_map_eq` | – | |
| R9 | Invariance of the uniform law on the circle under translations | exists | `MeasureTheory.lintegral_add_left_eq_self` | – | |
| R10 | Law of a selected variable given an independent index | exists | `ProbabilityTheory.IndepFun.measure_inter_preimage_eq_mul` | – | |
| R11 | Measurable selection of a maximizer in a random subset of a finite type | exists | `MeasureTheory.exists_measurable_forall_mem_isMaxOn` | – | |
| R12 | Closure operator of a Galois connection | exists | `GaloisConnection.closureOperator` | – | |
| R13 | Notions of validity, their axioms, and the axioms for expected-loss bounds | paper | | proved | `Kon2026b/Defs.lean`, `Kon2026b/ExpectedLoss.lean` |
| R14 | Score of a decision from the valid mixtures of three reference decisions, and its measurability | paper | | todo | `Kon2026b/Score.lean` |

## Notes

- No item is a `target`: the targets nearest to the paper are in LMLExplore already. EValues 0.4
  (post-hoc validity of a family of tests) is `ProbabilityTheory.IsPostHocValid`, a different notion
  from the paper's post-hoc valid decision sets, `Koning2026Axioms.IsPostHocValid`. EValues 8.1 (the
  e-closure principle at a fixed time) is
  `ProbabilityTheory.forall_lintegral_biSup_le_iff_exists_isECollection`; its losses depend on the
  set of true hypotheses, and those of Corollary 4 of [Kon26b] on the probability measure, so that
  Corollary 4 is proved directly from R11.
- R1, R2: R1 is in Mathlib, for integrands measurable up to null sets; R2 is in Statlib, with
  `ProbabilityTheory.lintegral_bernoulliMeasure` and
  `ProbabilityTheory.bernoulliMeasure_eq_smul_add_smul`.
- R3: Lemma 3 of Appendix E of [Kon26b], for Theorem 4. EValues 7.2 asks for the characterization of
  ie-merging functions by two-point laws, which LMLExplore proves without this decomposition
  (`LMLExplore/EValues/Merging/Independent/TwoPoint.lean`), so the item does not advance it. The case
  of an infinite mean follows by truncation: the laws on two points then have mean more than any
  given finite bound.
- R4: Lemma 1 of [Kon26b], for Theorems 1–2 and Proposition 1 (`lem:binary-representation`). Its
  proof uses no structure on `(0, 1)`: state it for a measure `μ` with mass at most `1` on a
  nonempty measurable space and a measurable level `a` with values in `(0, 1)`.
- R5: for Theorem 4 (`lem:separation`). LMLExplore has the faces of a convex set
  (`LMLExplore/Analysis/Convex/Face.lean`, `Convex.exists_forall_sub_mem_faceDirection`) and Mathlib
  the separation theorem. The face is needed: the scores of [Kon26b] take the value `∞` outside it.
- R6, R7: they refute the first versions of four statements, see `notes/statement-corrections.md`. R7 is in
  Tau Ceti. Identification excludes results that rest on a non-Borel analytic set from its scope.
- R8, R9: for Theorem 6, in Mathlib; `UnitAddCircle.measurePreserving_mk` links the circle to the
  unit interval. The quantile function is not needed.
- R10, R12: in Mathlib, for Proposition 9 and Corollary 5.
- R13: the statements of Theorem 4, Corollary 3 and Propositions 7–8 were corrected on 2026-12-12;
  R3, R5 and R14 are needed for Theorem 4 and Corollary 3. Corollary 3 does not assume the
  measurability of the valid indices: keep the construction of the score separate from its
  measurability.

## Proposed targets

### S1. Laws as mixtures of laws on two points

- For a probability measure `μ` on a measurable space `𝓧`, with no other assumption, and a measurable
  `f : 𝓧 → ℝ≥0∞` with `m = ∫⁻ f ∂μ < ∞`, a probability measure `ρ` on `𝓧 × 𝓧` and a measurable weight
  `q : 𝓧 × 𝓧 → [0, 1]` such that `μ` is the mixture over `(x, y) ∼ ρ` of the laws
  `q(x, y) δ_x + (1 - q(x, y)) δ_y`, each with mean `m` for `f`; the same for an integrable real `f`.
  For `f` the identity of `ℝ` and `m = 0`, it is the decomposition behind Skorokhod's embedding.
- When the mean is infinite, for every finite `c`, the same with means of at least `c`.
- For a measure `μ` with mass at most `1` on a nonempty measurable space and a measurable
  `a : 𝓧 → (0, 1)`, with `m = ∫⁻ a⁻¹ ∂μ`, a probability measure `ν` and a measurable `q : 𝓧 → [0, 1]`
  with `μ = ν.withDensity q`, and with `q ≤ a` everywhere if `m ≤ 1` and `a < q` everywhere if
  `1 < m ≤ ∞` [Kon26b, Lemma 1]. A law of an e-value is thus a mixture of laws on `{0, x}`, all with
  mean at most `1` or all with mean more than `1`.
- For finitely many moment constraints on a standard Borel space, the extreme points of the set of
  laws that satisfy them are the laws with finitely many atoms, at most one more than the number of
  constraints [Win88].

References: [Kon26b] N. W. Koning, arXiv:2605.28429v7, Lemma 1 and Appendix E; [Win88] G. Winkler,
*Extreme points of moment sets*, Math. Oper. Res. 13 (1988), 581–587; [VW24] V. Vovk and R. Wang,
*Merging sequential e-values via martingales*, Electron. J. Statist. 18 (2024), Section 2.

### S2. Complementary convex sets

- For a convex set `C` in a finite-dimensional real vector space and a nonempty `A ⊆ C`, closed in
  `C`, with `A` and `C \ A` convex: on the smallest face `F` of `C` that contains `A`, there is an
  affine function `ℓ` with `A = {x ∈ F | ℓ x ≤ 0}`.
- For `C` the simplex of a finite type, `A = {p | ∑ i, p i * g i ≤ 1}` for a score `g` with values in
  `(-∞, ∞]`, infinite at the vertices outside `F`; with a vertex `a ∈ A`, a vertex `b ∉ A` and a
  point of `A` in the open segment between them, `g` is unique under the normalization `g a = 0`.
- The general hemispace (a convex set with convex complement) in finite dimension, described by a
  lexicographic order, of which a closed set needs the first coordinate on each face only.

References: [Kon26b], Appendix E, Lemma 2; J.-E. Martínez-Legaz and I. Singer, Linear Algebra Appl.
110 (1988), 117–179, for the structure of hemispaces.

### S3. Analytic sets that are not Borel

- For a Polish space `X`, a closed subset of `(ℕ → ℕ) × X` that is universal for the closed subsets of
  `X`, and an analytic subset of `(ℕ → ℕ) × X` that is universal for the analytic subsets of `X`.
- Every uncountable standard Borel space has an analytic subset that is not measurable
  [Kec95, Theorem 14.2], null-measurable for every s-finite measure by Tau Ceti's
  `MeasureTheory.AnalyticSet.nullMeasurableSet`. R6 has the case of `ℕ → ℕ`.

References: [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics
156, Springer, 1995, Section 14.
