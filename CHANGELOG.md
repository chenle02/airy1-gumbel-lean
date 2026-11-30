# Changelog

Result numbers are those of arXiv:2611.23658v1.

## 0.11.0

Zenodo: version DOI [10.5281/zenodo.24690322](https://doi.org/10.5281/zenodo.24690322); concept DOI [10.5281/zenodo.24398888](https://doi.org/10.5281/zenodo.24398888).

- Four input-free corollaries in `Airy1Gumbel/QRComposedCorollaries.lean`: the general
  block-maxima theorems `pair_adjacent_isEquivalent`, `touching_of_QR`,
  `separated_pair_bound` and `separated_of_QR` at the constructed block maxima
  `airy1BlockMax airy1FddPositive_holds` under `airy1Law airy1FddPositive_holds`, with the
  Quastel–Remenik block laws supplied by the input-free v0.10.0 corollaries:
  `pair_adjacent_isEquivalent_airy1_no_fdd_goe_input` (Corollary 1.3 in its joint form
  `P(Y₀ > M, Y₁ > M) ~ ρ(M)/(4M)`), `touching_airy1_no_fdd_goe_input` (the Section 5
  touching estimate), `separated_pair_bound_airy1_no_fdd_goe_input` (the bound of
  Proposition 1.4 in a two-constant form implying (1.4)) and
  `separated_airy1_no_fdd_goe_input` (the sum at Gumbel levels). Four claims appended to
  `claims.yaml`, all `internal` (built, not compared); the comparator configurations are
  unchanged.
- `coverage.yaml`: the Corollary 1.3 and Proposition 1.4 rows move to `same-assumptions`,
  naming the new input-free claims and the input-free Quastel–Remenik law corollaries; each
  note names the general originals, which take the QR records. Four rows are now
  `same-assumptions`.
- No existing statement, proof, claim or input changed; no input is added.
- Both packages move to version 0.11.0; the lower-tier and comparator receipts of both are
  re-cut.

## 0.10.1

Zenodo: version DOI [10.5281/zenodo.24684407](https://doi.org/10.5281/zenodo.24684407); concept DOI [10.5281/zenodo.24398888](https://doi.org/10.5281/zenodo.24398888).

Docs-only release (the v0.10.0 carry-overs). No statement, proof, claim or input changed;
`claims.yaml` and `contrib/claims.yaml` are unchanged.

- `coverage.yaml`: the rows of Proposition 1.2 and Lemma 3.1 move to `same-assumptions`:
  each now names only its input-free `_no_fdd_goe_input` claims (since v0.10.0), which take
  no named input; the note says that the original theorems are unchanged and take
  `Airy1FddPositive` and `GOELeftTail`. The rows of Corollary 1.3 and Proposition 1.4 stay
  `inputs-supplied`: their statements are proved for a general process
  (`touching_of_QR`, `separated_of_QR`) under the records `QRUnitBlockLaw`,
  `QRTwoBlockLaw` and `QRTwoIntervalLaw`, which are proved with no input for the
  constructed process, but no single input-free theorem states the result for it; the rows
  now list those records and say so.
- `Challenge.lean` module docstring (comment only, the code tokens are unchanged): it said
  the comparator "does not verify the inputs themselves"; since v0.10.0 the comparator
  checks `goeLeftTail_holds` and `airy1FddPositive_holds`, while `CubicStrongMixing` and
  the other named inputs remain assumed.
- README: the Proposition 1.2 and Lemma 3.1 items mention their input-free forms.
- Both packages move to version 0.10.1; the lower-tier and comparator receipts of both are
  re-cut (`Challenge.lean` and the lakefiles are build inputs).

## 0.10.0

Zenodo: version DOI [10.5281/zenodo.24507461](https://doi.org/10.5281/zenodo.24507461); concept DOI [10.5281/zenodo.24398888](https://doi.org/10.5281/zenodo.24398888).

- `GOELeftTail` and `Airy1FddPositive` are proved with no hypothesis:
  `Airy1Gumbel.goeLeftTail_holds : GOELeftTail` in `Airy1Gumbel/GOELeftTailDischarge.lean`
  (the cubic left-tail bound with `c = 1/163840`: Hermite localization of the GOE kernel
  operator, Hadamard's inequality on finite sections and a uniform trace bound at
  nonpositive cuts, in `Airy1Gumbel/GOETraceBound.lean` and five new modules under
  `contrib/Airy1GumbelContrib/GOE/`), and
  `Airy1Gumbel.airy1FddPositive_holds : Airy1FddPositive := airy1FddPositive_of_goeLeftTail
  goeLeftTail_holds` in `Airy1Gumbel/GOELeftTailCorollaries.lean`. The two records are now
  theorems.
- New headline form:
  `Airy1Gumbel.gumbel_limit_continuum_real_normalized_airy1_final₂_no_fdd_goe_input
  (M : CubicStrongMixing (airy1SRP airy1FddPositive_holds goeLeftTail_holds)) (z : ℝ)`,
  Theorem 1.1 under `CubicStrongMixing` only. With it, 15 input-free corollaries of paper
  statements in `Airy1Gumbel/GOELeftTailCorollaries.lean`, each its original with
  `Airy1FddPositive` and `GOELeftTail` supplied by the two theorems and every other
  hypothesis kept (Proposition 1.2, Corollary 1.3, Lemma 3.1 and the steps (4.10), (4.11)
  with no named input; Lemma 4.1, Lemma 4.2, Proposition 4.3 and Remark 5.3 under their
  own inputs only).
- No input is added. `_final₂`, `_final₂_no_fdd_input` and every original statement are
  unchanged and still take the records as hypotheses. The main comparator checks three
  more statements (Le's decision): `goeLeftTail_holds`, `airy1FddPositive_holds` and
  `_final₂_no_fdd_goe_input`, each stated in `Challenge.lean` from its meaning (the last is
  the first `_final₂` statement without the hypotheses `Airy1FddPositive` and
  `GOELeftTail`) and proved in one line in `Solution.lean`; their claims are `reusable`.
  18 claims appended to `claims.yaml` (those three compared, 15 `internal`) and 12 to
  `contrib/claims.yaml` (`internal`).
- `coverage.yaml`: a row "Theorem 1.1, one-input form" under `CubicStrongMixing` only; the
  three- and two-input rows are kept. That row names `goeLeftTail_holds` and
  `airy1FddPositive_holds` (the two records, proved with no hypothesis) beside the
  headline; all three are compared. The Proposition 1.2 row is checked against the current library: it names the
  process-level expansion for every `T > 0` and the actual-process determinant law for
  `T ≥ 1` (the earlier `block-law-core`, under the extra hypothesis `MeshHittingLimit`, and
  the sharp one-block tail `sharp-tail-discharge` are no longer listed there). The 15
  corollaries are named on their paper rows. Lemmas 3.3–3.8 and B.1–B.6 are unchanged.
- The contrib module directory `GOE/` holds the development line's `Stage13` modules.
- Both packages move to version 0.10.0; the lower-tier and comparator receipts of both are
  re-cut.

## 0.9.0

Zenodo: version DOI [10.5281/zenodo.24488645](https://doi.org/10.5281/zenodo.24488645); concept DOI [10.5281/zenodo.24398888](https://doi.org/10.5281/zenodo.24398888).

- `Airy1FddPositive` is proved under `GOELeftTail`, not unconditionally:
  `Airy1Gumbel.airy1FddPositive_of_goeLeftTail (hT : GOELeftTail) : Airy1FddPositive` in
  `Airy1Gumbel/FddFromTasep.lean`. The contrib package formalizes flat discrete TASEP
  (sequential update) and its finite-window law, expresses its gap probabilities as
  Fredholm series of the Borodin–Ferrari–Prähofer kernel, and proves that the rescaled
  distribution functions converge to the extended Airy₁ determinants `AiryFdd.airy1FinCdf`
  (nine new modules under `contrib/Airy1GumbelContrib/FddMeasure/`). The limits are
  nonnegative, monotone and have nonnegative rectangle increments, which the v0.8.0
  reduction `airy1FddPositive_of_rectangle` turns into the finite-dimensional laws.
- New headline form:
  `Airy1Gumbel.gumbel_limit_continuum_real_normalized_airy1_final₂_no_fdd_input
  (hT : GOELeftTail) (M : CubicStrongMixing (airy1SRP (airy1FddPositive_of_goeLeftTail hT) hT)) (z : ℝ)`,
  the conclusion of `_final₂` under `GOELeftTail` and `CubicStrongMixing` only. With it,
  175 `_no_fdd_input` forms of earlier results in `Airy1Gumbel/FddFromTasepCorollaries.lean`,
  each its original with `Airy1FddPositive` supplied by `airy1FddPositive_of_goeLeftTail`
  and every other hypothesis kept.
- No input is added. `_final₂`, `_final₂_coord` and every earlier statement are
  unchanged and still take `Airy1FddPositive` as a hypothesis. The main comparator checks
  two more statements (Le's decision): `airy1FddPositive_of_goeLeftTail` and
  `_final₂_no_fdd_input`, each stated in `Challenge.lean` from its meaning (the second is
  the first `_final₂` statement without the hypothesis `Airy1FddPositive`) and proved in
  one line in `Solution.lean`; their claims are `reusable`. 44 claims appended to
  `claims.yaml` (those two compared, 42 `internal`) and 9 to `contrib/claims.yaml`
  (`internal`).
- `coverage.yaml`: a row "Theorem 1.1, two-input form" with the two inputs `GOELeftTail`
  and `CubicStrongMixing`; the Theorem 1.1 row keeps its three inputs and says that the
  first is now proved under `GOELeftTail`. The single row "Lemmas 3.3-3.8" is replaced by
  one row per lemma, each giving the contrib declarations that prove it: Lemmas 3.6 and
  3.7 as stated, 3.3, 3.4 and 3.5 in a different form, 3.8 in a weaker form
  (Hilbert–Schmidt norms, not trace norms). New rows for Lemmas B.1–B.6 of Appendix B,
  each proved in the contrib library as stated (B.4 and B.6 on a larger parameter range),
  with no named input. All twelve are shown as outside only because coverage rows can
  name main-package claims alone.
- The docstring of `FerrariLiuPersistence` cites Ferrari–Liu by the numbering of their
  published paper (Electron. J. Probab. 29 (2024), paper 149) instead of line numbers of a
  local source (comment only).
- Both packages move to version 0.9.0; the lower-tier and comparator receipts of both are
  re-cut.

## 0.8.0

Zenodo: version DOI [10.5281/zenodo.24466896](https://doi.org/10.5281/zenodo.24466896); concept DOI [10.5281/zenodo.24398888](https://doi.org/10.5281/zenodo.24398888).

- Remark 5.3 (the Gumbel limit derived from the Ferrari–Liu persistence estimates) is
  now proved for the constructed continuous Airy₁ process, along integer lengths as the
  remark states: `Airy1Gumbel.gumbel_limit_continuum_airy1_ferrariLiu` in
  `Airy1Gumbel/FerrariLiuRoute.lean`. For every real `z`,
  `ℙ{Ã(x) ≤ a_N + b_N z for all x ∈ [0, N]} → exp(−e^{−z})` as `N → ∞` through the
  integers.
- Inputs: the standing inputs `Airy1FddPositive` and `GOELeftTail`, and a new named input,
  `Airy1Gumbel.FerrariLiuPersistence`: the finite-length persistence expansion of
  Ferrari–Liu (2024, Theorem 1.1, with the bounds of their Proposition 2.5 and
  Section 2.4), `ℙ{Ã ≤ c on [0, L]} = exp(−L κ(c) − S(c) + E(c, L))` for `c ≥ 3/2`,
  `L ≥ 1`, with their bounds on `S` and `E`. It is assumed, not proved, here (including
  their identity `log det(1 − K) = −Σ_n Tr(Kⁿ)/n`), and it is used only by Remark 5.3.
  Proved: the bound on the parameter `β(c)`, the summation of the error series, the
  vanishing of the offset, and `κ(c) ~ ρ(c)`. 25 claims appended to `claims.yaml`, all
  `internal` (built, not compared). `coverage.yaml`: the Remark 5.3 row moves from outside
  to inputs supplied, with `FerrariLiuPersistence` on the row as an assumption.
- A first step towards proving `Airy1FddPositive` (still an input): the finite-box measure
  constructor `AiryFdd.exists_measure_of_box_cdf` in the contrib package
  (`contrib/Airy1GumbelContrib/FddMeasure/BoxCdf.lean`: a continuous, nonnegative,
  monotone function with nonnegative rectangle increments and the two limits at `−∞` and
  `+∞` is the orthant distribution function of a probability measure), and the reduction
  `Airy1Gumbel.airy1FddPositive_of_rectangle` in `Airy1Gumbel/FddRectangle.lean`, which
  derives `Airy1FddPositive` from `GOELeftTail` and three properties of
  `AiryFdd.airy1FinCdf` (nonnegativity, monotonicity, nonnegative rectangle increments)
  taken as hypotheses. No input is removed. One claim appended to each `claims.yaml`, both
  `internal`; the contrib comparator keeps its 103 compared theorems.
- No existing statement or proof changed. The headline theorem still uses exactly its
  three inputs and neither the new input nor the reduction; the comparator statements are
  the same.
- Both packages move to version 0.8.0 (the contrib package from 0.4.0); the lower-tier
  and comparator receipts of both are re-cut.

## 0.7.0

Zenodo: version DOI [10.5281/zenodo.24442505](https://doi.org/10.5281/zenodo.24442505); concept DOI [10.5281/zenodo.24398888](https://doi.org/10.5281/zenodo.24398888).

A documentation-only release: four docstrings in `Airy1Gumbel/TailSensitiveNewman.lean`.

- The docstring of `goe_singleton_right_tail_sub_profile_isLittleO` states the sharp
  prefactor (the tail equals `rhoM u / (8 * u)` up to `o(rhoM u / u)`) and no longer says
  that it is used in Lemma 4.2: Lemma 4.2 of arXiv:2611.23658v1 needs only the two-sided
  bound derived from it (`one_point_tail_profile_bounds_airy1`).
- The docstrings of the two one-point tail lemmas, `one_point_tail_profile_bounds_airy1`
  and `one_point_tail_shift_le_airy1`, name their inputs `Airy1FddPositive` and
  `GOELeftTail`.
- The docstring of `tail_sensitive_newman_airy1` (Lemma 4.2) names the standing inputs
  `Airy1FddPositive` and `GOELeftTail` and the association input `ProcessAssociated`, and
  says that `GOELeftTail` is not a hypothesis of the paper's Lemma 4.2.
- No statement, proof, claim or input changed; the comment-stripped source is the same as
  v0.6.0's. The contrib package `airy1-gumbel-lean-contrib` is unchanged; its version
  stays 0.4.0 and its v0.4.0 receipts still bind.

## 0.6.0

Zenodo: version DOI [10.5281/zenodo.24428431](https://doi.org/10.5281/zenodo.24428431); concept DOI [10.5281/zenodo.24398888](https://doi.org/10.5281/zenodo.24398888).

- Proposition 4.3 (the mesoscopic sum, eq. (4.6)) is now proved as a standalone result
  for the constructed continuous Airy₁ process, along the paper's route:
  `Airy1Gumbel.mesoscopic_sum_airy1` in `Airy1Gumbel/MesoscopicStandalone.lean`. For the
  block maxima `Y_j` (the maximum of `Ã` over `[j, j + 1]`), every `χ` with
  `(1/2)^{1/3} < χ < 1` and every cutoff `R(M) = O(√M)`,
  `Σ_{⌈χ√(2M)⌉ ≤ j ≤ ⌊R(M)⌋} ℙ{Y_0 > M, Y_j > M} = o(ρ(M))` as `M → ∞` through the reals.
- Inputs: five hypotheses. The standing inputs `Airy1FddPositive` and `GOELeftTail`, and
  three named inputs, each assumed, not proved:
  `NonnegativeWindowModulusEstimate` (the transferred local oscillation bound (4.2) on
  windows inside `[0, ∞)`, Basu–Bhattacharjee 2024; already the input of Lemma 4.1),
  `ProcessAssociated` (the association of the Airy₁ process, Pu 2025, Theorem 1.2;
  already the input of Lemma 4.2) and `CubicCovarianceDecay` (the covariance asymptotic
  of the Airy₁ process, Basu–Busani–Ferrari 2023, Theorem 1.1; until this release used
  only by the earlier association-route headline `_final` and its intermediate forms).
  No new named input.
- Proved helpers: the unit-block oscillation event of (4.9) and its shift invariance
  (`block_oscillation_probability_shift_airy1`), the block-to-grid cover (4.10)
  (`block_pair_grid_cover_airy1`) and the one-point bound (4.11) at level `M − 1`
  (`one_point_tail_minus_one_airy1`).
- Docstrings, from the review of the development line: the shift lemma's docstring now
  says that it is shift invariance of the law applied to the oscillation event of
  Lemma 4.1 and that Lemma 4.1 itself is not used; the docstrings of
  `one_point_tail_minus_one_airy1` and `mesoscopic_sum_airy1` name their inputs.
- No existing statement or proof changed. The headline theorem still uses exactly its
  three inputs and none of the three named inputs above; the comparator statements are
  the same. Five claims are appended to `claims.yaml`, all `internal` (built, not
  compared). `coverage.yaml`: the Proposition 4.3 row moves from outside to inputs
  supplied, with the three named inputs on the row as assumptions.
- The contrib package `airy1-gumbel-lean-contrib` is unchanged; its version stays 0.4.0
  and its v0.4.0 receipts still bind.

## 0.5.0

Zenodo: version DOI [10.5281/zenodo.24421088](https://doi.org/10.5281/zenodo.24421088); concept DOI [10.5281/zenodo.24398888](https://doi.org/10.5281/zenodo.24398888).

- Lemma 4.2 (the threshold-sensitive Newman bound, eq. (4.3)) is now proved for the
  constructed continuous Airy₁ process: `Airy1Gumbel.tail_sensitive_newman_airy1` in
  `Airy1Gumbel/TailSensitiveNewman.lean`. There are `C > 0` and `u₀` such that, for every
  `u ≥ u₀` and every lag `d ≥ 0`,
  `ℙ{Ã(0) > u, Ã(d) > u} ≤ C ℙ{Ã(0) > u}² + C u Cov(Ã(0), Ã(d))`; the constants do not
  depend on `d`.
- Inputs: the standing inputs `Airy1FddPositive` and `GOELeftTail`, and the association
  input `ProcessAssociated`: the association of the Airy₁ process (Pu 2025, Theorem 1.2),
  for bounded, monotone, measurable test functions of finitely many coordinates.
  `ProcessAssociated` is an existing named input, assumed, not proved; until this release
  only the earlier association-route headline `_final` and its intermediate forms used it,
  and it is now also used by Lemma 4.2. `GOELeftTail` is not a hypothesis of the paper's
  Lemma 4.2. No new named input: the one-point tail ratio
  `ℙ{Ã(0) > u − u^{−1/2}} ≤ K ℙ{Ã(0) > u}`, which the paper takes from a density bound,
  is proved here from the GOE Fredholm determinant (`one_point_tail_shift_le_airy1`,
  `one_point_tail_profile_bounds_airy1`, `goe_singleton_right_tail_sub_profile_isLittleO`,
  `trace_goeOp_eq_half_integral`).
- The covariance in (4.3) is a genuine one: every time marginal is proved
  square-integrable (`memLp_two_airy1ContR`).
- No existing statement or proof changed. The headline theorem still uses exactly its
  three inputs and does not use `ProcessAssociated`; the comparator statements are the
  same. Six claims are appended to `claims.yaml`, all `internal` (built, not compared).
  `coverage.yaml`: the Lemma 4.2 row moves from outside to inputs supplied, with
  `ProcessAssociated` named on the row as an assumption.
- The contrib package `airy1-gumbel-lean-contrib` is unchanged; its version stays 0.4.0
  and its v0.4.0 receipts still bind.

## 0.4.0

Zenodo: version DOI [10.5281/zenodo.24410662](https://doi.org/10.5281/zenodo.24410662); concept DOI [10.5281/zenodo.24398888](https://doi.org/10.5281/zenodo.24398888).

- Lemma 4.1 (the block modulus, eq. (4.1)) is now proved for the constructed Airy₁
  process under `Airy1FddPositive`, `GOELeftTail` and a new, fourth named input:
  `Airy1Gumbel.block_modulus_airy1` in `Airy1Gumbel/BlockModulus.lean`. For some
  `C, c, h₀ > 0` and every `0 < δ ≤ h₀`, the probability that `|Ã(x) − Ã(y)| > 1` for
  some `x, y ∈ [0, 1]` with `|x − y| ≤ 2δ` is at most `C δ⁻¹ e^{−c δ^{−1/2}}`.
- This is the first release that adds a named input. The new input,
  `Airy1Gumbel.NonnegativeWindowModulusEstimate`, is the transferred local oscillation
  bound (4.2) of arXiv:2611.23658v1 on windows inside `[0, ∞)`: there are `C₀, c₀ > 0`
  such that, for all sufficiently large `ℓ`, every radius `0 < s ≤ 1` and every centre
  `c ≥ s`, the probability that `|Ã(t₁) − Ã(t₂)| > C₀ ℓ √s` for some
  `t₁, t₂ ∈ [c − s, c + s]` is at most `C₀ e^{−c₀ ℓ}`. The paper derives it from
  Basu–Bhattacharjee (2024, arXiv 2406.11826, Lemma 5.1 with Theorem 1.4); here it is
  assumed, not proved. It is not a verbatim Basu–Bhattacharjee statement. Two audit
  theorems show that it is neither vacuous nor trivially true: the zero process satisfies
  it (`nonnegativeWindowModulusEstimate_const`) and the process `t²` violates it
  (`isEmpty_nonnegativeWindowModulusEstimate_sq`). The earlier record
  `LocalModulusEstimate` is unchanged.
- No existing statement or proof changed. The headline theorem still uses exactly its
  three inputs and does not use the new one; the comparator statements of both packages
  are the same. Four claims are appended to `claims.yaml`, all `internal` (built, not
  compared). `coverage.yaml`: the Lemma 4.1 row moves from outside to inputs supplied,
  with the new input named on the row.

## 0.3.1

Zenodo: version DOI [10.5281/zenodo.24408134](https://doi.org/10.5281/zenodo.24408134); concept DOI [10.5281/zenodo.24398888](https://doi.org/10.5281/zenodo.24398888).

- Comparator tier for the contrib package `airy1-gumbel-lean-contrib`: every one of the 103
  theorem claims of `contrib/claims.yaml` is now compared (`contrib/comparator.json`, 103
  theorem names `Airy1GumbelLeanContribAudit.<decl>`, no definition holes, permitted axioms
  `propext`, `Quot.sound`, `Classical.choice`). The Challenge (`contrib/Comparator/Challenge.lean`)
  states each claimed theorem with proof `sorry`: 76 statements are the elaborated types as Lean
  prints them (exact under lean-pkg's round-trip check) and 27 are the declarations' own source
  statements in the scope context of their files. The definitions the statements use come from
  `contrib/Comparator/Defs`, a verbatim copy of the library (only its imports are redirected to
  the copies); the Solution proves each statement by the copied library theorem, and neither
  imports the library. `contrib/scripts/comparator/CheckFidelity.lean` checks with `Expr`
  equality that the 4238 copied constants equal the library's and that each of the 103
  Challenge statements equals the claimed declaration's type; a planted mutation (a copied
  definition body wrapped in `id`, a Challenge numeral `2` changed to `3`) is reported.
- No statement and no proof changed. The headline theorem, its three inputs, the main
  package's comparator statements and the claims of both packages are the same; the 103
  contrib theorem claims keep the status `internal` (now judged by the comparator).

## 0.3.0

Zenodo: version DOI [10.5281/zenodo.24405700](https://doi.org/10.5281/zenodo.24405700); concept DOI [10.5281/zenodo.24398888](https://doi.org/10.5281/zenodo.24398888).

- Lemma 3.1 (the two-interval determinant formula) is now proved for the constructed
  Airy₁ process for two intervals of any equal length `T > 0`, under `Airy1FddPositive`
  and `GOELeftTail`: `Airy1Gumbel.airy1Law_two_blocks_le_eq_fredholmDet_of_length`, for
  `T > 0`, `r > 0`, `M > 0`, `x ≥ 0` and any weight `a ≥ 2T + r + 1`. The statement is
  the trace-class form (3.3) of Remark 3.2, `det(I − K̃∪)` with the conjugated kernel of
  (3.2); the determinant displayed in (3.1) has no separate Lean definition. Versions
  0.1.0 and 0.2.0 had the law for two unit intervals only.
- New results on the way, in `contrib/Airy1GumbelContrib/Mesh/TwoBlockMesh.lean`: the
  conjugated kernel for equal lengths is square-integrable and its operator is trace
  class (`AiryFdd.memLp_kcupKerT_of_length`, `AiryFdd.isTraceClass_kcupKerT_of_length`),
  it is the unit-interval kernel at `T = 1` (`AiryFdd.kcupKerT_of_length_one`), and the
  dyadic two-interval limit holds at any weight `a ≥ 2T + r + 1`
  (`AiryFdd.tendsto_airy1FinCdf_cupSet_of_length`).
- No statement of version 0.2.0 changed. The unit-interval statements
  (`Airy1Gumbel.airy1Law_two_blocks_le_eq_fredholmDet`,
  `AiryFdd.tendsto_airy1FinCdf_cupSet`) are the same and are now derived from the
  equal-length ones. The headline theorem, its three inputs and the comparator
  statements are the same.
- `coverage.yaml`: the row for Lemma 3.1 is no longer a special case.

## 0.2.0

Zenodo: version DOI [10.5281/zenodo.24403196](https://doi.org/10.5281/zenodo.24403196); concept DOI [10.5281/zenodo.24398888](https://doi.org/10.5281/zenodo.24398888).

- Proposition 1.2 (two-term expansion of the tail of the maximum over a fixed interval)
  is now proved for the constructed Airy₁ process for every length `T > 0`, under
  `Airy1FddPositive` and `GOELeftTail`:
  `Airy1Gumbel.airy1Law_interval_tail_sub_traceLead_isLittleO`. Version 0.1.0 had the
  process-level statement for `T ≥ 1` only.
- New results on the way: the interval hitting law at any weight `a ≥ T + 1` for every
  `T > 0` (`Airy1Gumbel.airy1Law_sup_le_eq_fredholmDet_at_weight`,
  `Airy1Gumbel.airy1Law_sup_le_eq_fredholmDet_at_weight'`) and the dyadic mesh limit at
  any such weight (`AiryFdd.tendsto_airy1FinCdf_meshSet_at_weight`). The statements for
  `T ≥ 1` at weight `2T` are unchanged and are now derived from these.
- No statement of version 0.1.0 changed. The headline theorem, its three inputs and the
  comparator statements are the same.
- Documentation: the overview comment of `Challenge.lean` states the scope of the two
  compared statements more precisely; docstrings in
  `contrib/Airy1GumbelContrib/AiryKernel/TailAsymptotic.lean` cite the arXiv numbering.

## 0.1.0

- First public release: the normalized Gumbel limit of Theorem 1.1 for a constructed
  Airy₁ process with continuous paths, under the three named inputs `Airy1FddPositive`,
  `GOELeftTail` and `CubicStrongMixing`, with the comparator check of the headline.
