/-
Copyright (c) 2026 Le Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Le Chen
-/
import Airy1Gumbel.GOELeftTailCorollaries
import Airy1Gumbel.Separated
import Airy1Gumbel.Touching

open Asymptotics Filter MeasureTheory
open scoped BigOperators Topology

namespace Airy1Gumbel

/-- Corollary of `touching_of_QR` for the constructed block maxima
`airy1BlockMax airy1FddPositive_holds` under `airy1Law airy1FddPositive_holds`, with no input records. -/
theorem touching_airy1_no_fdd_goe_input (z : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) * (airy1Law airy1FddPositive_holds).real
      {ω | airy1BlockMax airy1FddPositive_holds 0 ω > gumbelU N z ∧
        airy1BlockMax airy1FddPositive_holds 1 ω > gumbelU N z}) atTop (𝓝 0) :=
  touching_of_QR (measurable_airy1BlockMax airy1FddPositive_holds)
    (airy1BlockMax_stat_marginal airy1FddPositive_holds goeLeftTail_holds)
    qrUnitBlockLaw_airy1'_no_fdd_goe_input qrTwoBlockLaw_airy1'_no_fdd_goe_input z

/-- Corollary of `separated_of_QR` for the constructed block maxima
`airy1BlockMax airy1FddPositive_holds` under `airy1Law airy1FddPositive_holds`, with no input records. -/
theorem separated_airy1_no_fdd_goe_input :
    ∀ (z χ : ℝ), (1 / 2) ^ ((1 : ℝ) / 3) < χ → χ < 1 →
      Tendsto (fun N : ℕ => (N : ℝ) * ∑ j ∈ Finset.Icc 2 (mN χ z N),
        (airy1Law airy1FddPositive_holds).real
          {ω | airy1BlockMax airy1FddPositive_holds 0 ω > gumbelU N z ∧
            airy1BlockMax airy1FddPositive_holds j ω > gumbelU N z}) atTop (𝓝 0) :=
  separated_of_QR (measurable_airy1BlockMax airy1FddPositive_holds)
    (airy1BlockMax_stat_marginal airy1FddPositive_holds goeLeftTail_holds)
    qrUnitBlockLaw_airy1'_no_fdd_goe_input qrTwoIntervalLaw_airy1_no_fdd_goe_input

/-- Joint-exceedance form of Corollary 1.3, obtained from `pair_adjacent_isEquivalent`
for `airy1BlockMax airy1FddPositive_holds` under `airy1Law airy1FddPositive_holds`, with no input records. -/
theorem pair_adjacent_isEquivalent_airy1_no_fdd_goe_input :
    (fun u => (airy1Law airy1FddPositive_holds).real
      {ω | airy1BlockMax airy1FddPositive_holds 0 ω > u ∧
        airy1BlockMax airy1FddPositive_holds 1 ω > u}) ~[atTop] fun u => AiryConj.rhoM u / (4 * u) :=
  pair_adjacent_isEquivalent (measurable_airy1BlockMax airy1FddPositive_holds)
    (airy1BlockMax_stat_marginal airy1FddPositive_holds goeLeftTail_holds)
    qrUnitBlockLaw_airy1'_no_fdd_goe_input qrTwoBlockLaw_airy1'_no_fdd_goe_input

/-- Pointwise bound (1.4) of Proposition 1.4, obtained from `separated_pair_bound`
for `airy1BlockMax airy1FddPositive_holds` under `airy1Law airy1FddPositive_holds`, with no input records. -/
theorem separated_pair_bound_airy1_no_fdd_goe_input {χ : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) :
    ∃ C₁ K C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ K ∧ 0 ≤ C₂ ∧ ∀ᶠ u in atTop, 1 ≤ u ∧
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ χ * Real.sqrt (2 * u) →
        (airy1Law airy1FddPositive_holds).real
          {ω | airy1BlockMax airy1FddPositive_holds 0 ω > u ∧
            airy1BlockMax airy1FddPositive_holds (r + 1) ω > u} ≤
          C₁ * u ^ K * ((1 + (r : ℝ)) ^ K * Real.exp (-2 * ((4 * Real.sqrt 2 / 3) * u ^ (3 / 2 : ℝ)))) +
          C₂ * u ^ (1 / 2 : ℝ) * ((1 + (r : ℝ)) ^ (1 / 2 : ℝ) * Real.exp (-AiryConj.saddleJ u r)) :=
  separated_pair_bound (measurable_airy1BlockMax airy1FddPositive_holds)
    (airy1BlockMax_stat_marginal airy1FddPositive_holds goeLeftTail_holds)
    qrUnitBlockLaw_airy1'_no_fdd_goe_input qrTwoIntervalLaw_airy1_no_fdd_goe_input hχ0 hχ1

end Airy1Gumbel
