/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Defs

/-!
# Continuity of the denominator of the scalar problem

`Extremal.Dxy x y k` is defined by two formulas, one on the overlap region `x + y < 1` and one
on the ordered region `1 ≤ x + y`.  This file proves that it is jointly continuous in
`(x, y, k)` on `[0, 1] × [0, 1] × (0, 1)`, including across the line `x + y = 1` and at the
points with `x = 0` or `y = 0` (`continuousOn_Dxy`), and the same for
`Extremal.DAB A B k = Dxy (A ^ (1 / k)) (B ^ (1 / k)) k` in the atom masses (`continuousOn_DAB`).

The only term that is not a composition of continuous elementary functions is
`x ^ k * y ^ k * Hint x y k`.  On the closed overlap region `overlapRegion`
(`0 ≤ x`, `0 ≤ y`, `x + y ≤ 1`, `0 < k`) it is the integral over the real line of
`hintWeighted (x, y, k) t`, the function `x ^ k * y ^ k * (t ^ (-k) * (1 - t) ^ (-k))` cut off
outside `(x, 1 - y]` (`rpow_mul_rpow_mul_Hint_eq_integral`).  This integrand is bounded by the
indicator of `(0, 1]` (`abs_hintWeighted_le`), and for every `t` other than the two limits it is
continuous in the parameters (`continuousWithinAt_hintWeighted`); dominated convergence gives
`continuousOn_rpow_mul_Hint`.  Where `x + y = 1` the integral vanishes and the two formulas of
`Dxy` agree (`Dxy_overlap_formula_eq_of_add_eq_one`).
-/

open MeasureTheory Set Filter

open scoped Topology

namespace Auctions

namespace Extremal

/-- The closed overlap region in the coordinates `(x, y, k)`: `0 ≤ x`, `0 ≤ y`, `x + y ≤ 1`
and `0 < k`. -/
def overlapRegion : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.1 + p.2.1 ≤ 1 ∧ 0 < p.2.2}

/-- For `p = (x, y, k)`: the function `t ↦ x ^ k * y ^ k * (t ^ (-k) * (1 - t) ^ (-k))` on
`(x, 1 - y]`, extended by zero.  Its integral over the real line is `x ^ k * y ^ k * Hint x y k`
when `x + y ≤ 1`. -/
noncomputable def hintWeighted (p : ℝ × ℝ × ℝ) (t : ℝ) : ℝ :=
  (Ioc p.1 (1 - p.2.1)).indicator
    (fun t => p.1 ^ p.2.2 * p.2.1 ^ p.2.2 * (t ^ (-p.2.2) * (1 - t) ^ (-p.2.2))) t

/-- For `0 ≤ x ≤ t` and `0 < k`: `0 ≤ x ^ k * t ^ (-k) ≤ 1`.

Proof sketch.  Nonnegativity by `Real.rpow_nonneg` twice.  For the upper bound: if `t = 0`
then `x = 0` and the product is `0` (`Real.zero_rpow hk.ne'`).  If `0 < t`, rewrite
`t ^ (-k) = (t ^ k)⁻¹` (`Real.rpow_neg`), so the product is `x ^ k / t ^ k = (x / t) ^ k`
(`Real.div_rpow`), and `(x / t) ^ k ≤ 1` by `Real.rpow_le_one` with `div_nonneg`,
`div_le_one_of_le₀` and `hk.le`. -/
theorem rpow_mul_rpow_neg_mem_Icc {x t k : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (hxt : x ≤ t) :
    x ^ k * t ^ (-k) ∈ Icc (0:ℝ) 1 := by
  sorry

/-- For `x + y ≤ 1`, `x ^ k * y ^ k * Hint x y k` is the integral of `hintWeighted (x, y, k)`
over the real line.

Proof sketch.  Unfold `hintWeighted` and `Hint`.  `MeasureTheory.integral_indicator
measurableSet_Ioc` turns the right side into a set integral over `Ioc x (1 - y)`, which is the
interval integral by `intervalIntegral.integral_of_le` (`x ≤ 1 - y` by `linarith`); pull the
constant out with `intervalIntegral.integral_const_mul`.  No integrability is needed. -/
theorem rpow_mul_rpow_mul_Hint_eq_integral {x y k : ℝ} (hxy : x + y ≤ 1) :
    x ^ k * y ^ k * Hint x y k = ∫ t, hintWeighted (x, y, k) t := by
  sorry

/-- On the closed overlap region the integrand `hintWeighted p` is bounded in absolute value by
the indicator of `(0, 1]`.

Proof sketch.  `by_cases ht : t ∈ Ioc p.1 (1 - p.2.1)`.  If not, the left side is `0`
(`Set.indicator_of_notMem`) and the right side is nonnegative (`Set.indicator_nonneg`).  If so,
`0 ≤ p.1 < t ≤ 1 - p.2.1 ≤ 1`, so `t ∈ Ioc 0 1` and the right side is `1`; the left side is the
product of `p.1 ^ k * t ^ (-k)` and `p.2.1 ^ k * (1 - t) ^ (-k)` (`ring`), both in `[0, 1]` by
`rpow_mul_rpow_neg_mem_Icc` (with `p.1 ≤ t` and `p.2.1 ≤ 1 - t`); conclude with
`abs_of_nonneg`, `mul_nonneg`, and `mul_le_mul` against `1 * 1` (`one_mul`). -/
theorem abs_hintWeighted_le {p : ℝ × ℝ × ℝ} (hp : p ∈ overlapRegion) (t : ℝ) :
    |hintWeighted p t| ≤ (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) t := by
  sorry

/-- For `t` different from the two limits `x₀` and `1 - y₀`, the integrand
`p ↦ hintWeighted p t` is continuous at `p₀ = (x₀, y₀, k₀)` within the closed overlap region.

Proof sketch.  Three cases.  (i) `t < p₀.1`: then `t < p.1` for `p` near `p₀`
(`(continuous_fst.tendsto p₀).eventually (lt_mem_nhds ‹_›)`), so `hintWeighted p t = 0` near
`p₀`: `ContinuousWithinAt.congr_of_eventuallyEq` with `continuousWithinAt_const`.
(ii) `1 - p₀.2.1 < t`: the same with the upper limit.  (iii) `p₀.1 < t < 1 - p₀.2.1`: then
`0 < t < 1` (by `hp₀`), and for `p` near `p₀` the indicator is `1`, so near `p₀` the function is
`p ↦ p.1 ^ p.2.2 * p.2.1 ^ p.2.2 * (t ^ (-p.2.2) * (1 - t) ^ (-p.2.2))`, which is continuous at
`p₀`: the first two factors by `Real.continuousAt_rpow _ (Or.inr hp₀.2.2.2)` composed with
`p ↦ (p.1, p.2.2)` and `p ↦ (p.2.1, p.2.2)`; the last two by `Real.continuousAt_const_rpow`
(bases `t ≠ 0`, `1 - t ≠ 0`) composed with `p ↦ -p.2.2`. -/
theorem continuousWithinAt_hintWeighted {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ overlapRegion) {t : ℝ}
    (ht₁ : t ≠ p₀.1) (ht₂ : t ≠ 1 - p₀.2.1) :
    ContinuousWithinAt (fun p => hintWeighted p t) overlapRegion p₀ := by
  sorry

/-- `(x, y, k) ↦ x ^ k * y ^ k * Hint x y k` is continuous on the closed overlap region
`0 ≤ x`, `0 ≤ y`, `x + y ≤ 1`, `0 < k`; in particular it tends to `0` at the line `x + y = 1`
and at the points with `x = 0` or `y = 0`.

Proof sketch.  Fix `p₀ ∈ overlapRegion`.  On `overlapRegion` the function equals
`p ↦ ∫ t, hintWeighted p t` (`rpow_mul_rpow_mul_Hint_eq_integral`), so by
`ContinuousWithinAt.congr` it suffices to apply `MeasureTheory.continuousWithinAt_of_dominated`
with `bound = (Ioc 0 1).indicator fun _ => 1`: measurability of `hintWeighted p` from
`Measurable.indicator` (the function is a product of measurable powers: `measurability` or
`Measurable.pow_const`) and `measurableSet_Ioc`; the bound from `abs_hintWeighted_le` on
`self_mem_nhdsWithin` (`Real.norm_eq_abs`); integrability of the bound from
`(integrable_indicator_iff measurableSet_Ioc).2 integrableOn_const` (the measure of `Ioc 0 1`
is finite); the continuity from `continuousWithinAt_hintWeighted` for all `t` outside the
finite set `{p₀.1, 1 - p₀.2.1}`, which is null (`Set.Finite.measure_zero`,
`MeasureTheory.measure_mono_null` or `compl_mem_ae_iff`). -/
theorem continuousOn_rpow_mul_Hint :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1 ^ p.2.2 * p.2.1 ^ p.2.2 * Hint p.1 p.2.1 p.2.2)
      overlapRegion := by
  sorry

/-- Where `x + y = 1`, the formula of `Dxy` for the overlap region takes the same value as the
formula for the ordered region.

Proof sketch.  Substitute `y = 1 - x`: then `1 - y = x`, `Hint x (1 - x) k = 0`
(`intervalIntegral.integral_same` after `unfold Hint`), and `x ^ k * x ^ (1 - k) = x` for
`0 ≤ x` (`← Real.rpow_add` and `Real.rpow_one` if `0 < x`; `Real.zero_rpow hk.ne'` if `x = 0`),
likewise for `y`.  The difference of the two sides is then `2 - 2 * (x + y) = 0`: `linarith`
or `nlinarith`. -/
theorem Dxy_overlap_formula_eq_of_add_eq_one {x y k : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y = 1) :
    1 - k + k * (x + y) + x ^ k + y ^ k - 2 * x ^ k * (1 - y) ^ (1 - k)
        - 2 * y ^ k * (1 - x) ^ (1 - k) + 2 * (1 - k) * (x ^ k * y ^ k) * Hint x y k
      = x ^ k + y ^ k - k * (x + y) - 1 + k := by
  sorry

/-- `Dxy` is jointly continuous in `(x, y, k)` on `[0, 1] × [0, 1] × (0, 1)`, including across
the line `x + y = 1`.

Proof sketch.  `Dxy p.1 p.2.1 p.2.2` is `if p.1 + p.2.1 < 1 then f p else g p` with the two
formulas `f`, `g`; apply `ContinuousOn.if`.  The frontier of `{p | p.1 + p.2.1 < 1}` is
contained in `{p | p.1 + p.2.1 = 1}` (`frontier_lt_subset_eq` with `continuous_fst.add
(continuous_fst.comp continuous_snd)` and `continuous_const`), where `f = g` by
`Dxy_overlap_formula_eq_of_add_eq_one`.  The closure of `{p | p.1 + p.2.1 < 1}` is contained in
`{p | p.1 + p.2.1 ≤ 1}` (`closure_lt_subset_le`), so the set for `f` is contained in
`overlapRegion`: there `p.1 ^ p.2.2`, `p.2.1 ^ p.2.2`, `(1 - p.2.1) ^ (1 - p.2.2)` and
`(1 - p.1) ^ (1 - p.2.2)` are continuous by `ContinuousOn.rpow` with `Or.inr` (the exponents
`k` and `1 - k` are positive), and the last term by `continuousOn_rpow_mul_Hint`
(`ContinuousOn.mono`, after `mul_assoc`).  `g` is continuous on the whole set by the same
`ContinuousOn.rpow` facts. -/
theorem continuousOn_Dxy :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => Dxy p.1 p.2.1 p.2.2)
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
  sorry

/-- `DAB` is jointly continuous in `(A, B, k)` on `[0, 1] × [0, 1] × (0, 1)`, including across
the surface `A ^ (1 / k) + B ^ (1 / k) = 1` and at `A = 0` or `B = 0`.

Proof sketch.  `DAB p.1 p.2.1 p.2.2 = Dxy (p.1 ^ (1 / p.2.2)) (p.2.1 ^ (1 / p.2.2)) p.2.2`, so
`continuousOn_Dxy.comp` with the map
`p ↦ (p.1 ^ (1 / p.2.2), p.2.1 ^ (1 / p.2.2), p.2.2)`.  This map is continuous on the set
(`ContinuousOn.rpow` with `Or.inr (one_div_pos.2 _)`; `p ↦ 1 / p.2.2` is continuous where
`p.2.2 ≠ 0` by `ContinuousOn.div`; `ContinuousOn.prodMk`) and maps it into itself
(`Real.rpow_nonneg` and `Real.rpow_le_one` with exponent `1 / k ≥ 0`). -/
theorem continuousOn_DAB :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => DAB p.1 p.2.1 p.2.2)
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
  sorry

/-- Sanity check: `hintWeighted` vanishes at and below the lower limit. -/
example (x y k : ℝ) : hintWeighted (x, y, k) x = 0 := by
  simp [hintWeighted]

/-- Sanity check: inside `(x, 1 - y]` the function `hintWeighted` is the weighted integrand. -/
example (x y k t : ℝ) (ht : t ∈ Ioc x (1 - y)) :
    hintWeighted (x, y, k) t = x ^ k * y ^ k * (t ^ (-k) * (1 - t) ^ (-k)) := by
  simp [hintWeighted, Set.indicator_of_mem ht]

/-- Sanity check: the point `(1 / 4, 1 / 4, 1 / 2)` lies in the closed overlap region. -/
example : ((1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ overlapRegion := by
  simp only [overlapRegion, Set.mem_ofPred_eq]
  norm_num

end Extremal

end Auctions
