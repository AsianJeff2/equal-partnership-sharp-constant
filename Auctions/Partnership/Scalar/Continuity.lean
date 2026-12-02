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
indicator of `(0, 1]` (`abs_hintWeighted_le`), which is integrable
(`integrable_indicator_Ioc_zero_one`); it is measurable (`aestronglyMeasurable_hintWeighted`);
and for every `t` other than the two limits it is continuous in the parameters
(`continuousWithinAt_hintWeighted`: near the parameter point it is zero if `t` is outside the
closed interval between the limits, `eventually_hintWeighted_eq_zero`, and it is the weighted
integrand without the cut-off if `t` is strictly between them, `eventually_hintWeighted_eq` and
`continuousAt_rpow_mul_rpow_mul_hintIntegrand`), hence for almost every `t`
(`ae_continuousWithinAt_hintWeighted`).  Dominated convergence gives
`continuousOn_rpow_mul_Hint`.  Where `x + y = 1` the integral vanishes and the two formulas of
`Dxy` agree (`Dxy_overlap_formula_eq_of_add_eq_one`).  The two formulas are the functions
`DxyOverlapTriple` and `DxyOrdered` of `p = (x, y, k)` (`Dxy_eq_ite`), continuous on the closed overlap
region with `k < 1` and where `0 < k` respectively.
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
  have ht : 0 ≤ t := hx.trans hxt
  refine ⟨mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg ht _), ?_⟩
  rcases ht.eq_or_lt with h0 | h0
  · have hx0 : x = 0 := le_antisymm (by linarith) hx
    rw [hx0, Real.zero_rpow hk.ne', zero_mul]
    exact zero_le_one
  · rw [Real.rpow_neg ht, ← div_eq_mul_inv, ← Real.div_rpow hx ht]
    exact Real.rpow_le_one (div_nonneg hx ht) (div_le_one_of_le₀ hxt ht) hk.le

/-- For `x + y ≤ 1`, `x ^ k * y ^ k * Hint x y k` is the integral of `hintWeighted (x, y, k)`
over the real line.

Proof sketch.  Unfold `hintWeighted` and `Hint`.  `MeasureTheory.integral_indicator
measurableSet_Ioc` turns the right side into a set integral over `Ioc x (1 - y)`, which is the
interval integral by `intervalIntegral.integral_of_le` (`x ≤ 1 - y` by `linarith`); pull the
constant out with `intervalIntegral.integral_const_mul`.  No integrability is needed. -/
theorem rpow_mul_rpow_mul_Hint_eq_integral {x y k : ℝ} (hxy : x + y ≤ 1) :
    x ^ k * y ^ k * Hint x y k = ∫ t, hintWeighted (x, y, k) t := by
  unfold hintWeighted Hint
  simp only
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]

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
  obtain ⟨hx, hy, hxy, hk⟩ := hp
  by_cases ht : t ∈ Ioc p.1 (1 - p.2.1)
  · have ht01 : t ∈ Ioc (0:ℝ) 1 := ⟨hx.trans_lt ht.1, ht.2.trans (by linarith)⟩
    rw [hintWeighted, Set.indicator_of_mem ht, Set.indicator_of_mem ht01]
    have h1 := rpow_mul_rpow_neg_mem_Icc hk hx ht.1.le
    have h2 := rpow_mul_rpow_neg_mem_Icc hk hy (by linarith [ht.2] : p.2.1 ≤ 1 - t)
    have e : p.1 ^ p.2.2 * p.2.1 ^ p.2.2 * (t ^ (-p.2.2) * (1 - t) ^ (-p.2.2))
        = p.1 ^ p.2.2 * t ^ (-p.2.2) * (p.2.1 ^ p.2.2 * (1 - t) ^ (-p.2.2)) := by ring
    rw [e, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
    calc p.1 ^ p.2.2 * t ^ (-p.2.2) * (p.2.1 ^ p.2.2 * (1 - t) ^ (-p.2.2))
        ≤ 1 * 1 := mul_le_mul h1.2 h2.2 h2.1 zero_le_one
      _ = 1 := one_mul 1
  · rw [hintWeighted, Set.indicator_of_notMem ht, abs_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) t

/-- For `t` strictly below the lower limit `x₀` or strictly above the upper limit `1 - y₀` of
`p₀ = (x₀, y₀, k₀)`, the integrand `hintWeighted p t` vanishes for all `p` near `p₀`.

Proof sketch.  If `t < p₀.1` then `t < p.1` for `p` near `p₀`
(`(continuous_fst.tendsto p₀).eventually (lt_mem_nhds ‹_›)`), so `t ∉ Ioc p.1 (1 - p.2.1)` and
the indicator is `0` (`Set.indicator_of_notMem`).  If `1 - p₀.2.1 < t`, the same with the
continuous function `p ↦ 1 - p.2.1` and `gt_mem_nhds`. -/
theorem eventually_hintWeighted_eq_zero {p₀ : ℝ × ℝ × ℝ} {t : ℝ}
    (ht : t < p₀.1 ∨ 1 - p₀.2.1 < t) : ∀ᶠ p in 𝓝 p₀, hintWeighted p t = 0 := by
  rcases ht with ht | ht
  · filter_upwards [(continuous_fst.tendsto p₀).eventually (lt_mem_nhds ht)] with p hp
    rw [hintWeighted]
    exact Set.indicator_of_notMem (show t ∉ Ioc p.1 (1 - p.2.1) from fun h => lt_asymm hp h.1) _
  · have hc : Continuous fun p : ℝ × ℝ × ℝ => 1 - p.2.1 :=
      continuous_const.sub (continuous_fst.comp continuous_snd)
    filter_upwards [(hc.tendsto p₀).eventually (gt_mem_nhds ht)] with p hp
    rw [hintWeighted]
    exact Set.indicator_of_notMem (show t ∉ Ioc p.1 (1 - p.2.1) from fun h => not_lt.2 h.2 hp) _

/-- For `t` strictly between the limits `x₀` and `1 - y₀` of `p₀ = (x₀, y₀, k₀)`, the cut-off in
`hintWeighted p t` is inactive for all `p` near `p₀`.

Proof sketch.  `p.1 < t` and `t < 1 - p.2.1` hold for `p` near `p₀` by continuity of the two
limits (`gt_mem_nhds`, `lt_mem_nhds`), so `t ∈ Ioc p.1 (1 - p.2.1)`:
`Set.indicator_of_mem`. -/
theorem eventually_hintWeighted_eq {p₀ : ℝ × ℝ × ℝ} {t : ℝ} (ht₁ : p₀.1 < t)
    (ht₂ : t < 1 - p₀.2.1) :
    ∀ᶠ p in 𝓝 p₀, hintWeighted p t
      = p.1 ^ p.2.2 * p.2.1 ^ p.2.2 * (t ^ (-p.2.2) * (1 - t) ^ (-p.2.2)) := by
  have hc : Continuous fun p : ℝ × ℝ × ℝ => 1 - p.2.1 :=
    continuous_const.sub (continuous_fst.comp continuous_snd)
  filter_upwards [(continuous_fst.tendsto p₀).eventually (gt_mem_nhds ht₁),
    (hc.tendsto p₀).eventually (lt_mem_nhds ht₂)] with p h1 h2
  rw [hintWeighted]
  exact Set.indicator_of_mem (show t ∈ Ioc p.1 (1 - p.2.1) from ⟨h1, h2.le⟩) _

/-- For fixed `t ∈ (0, 1)` the weighted integrand
`(x, y, k) ↦ x ^ k * y ^ k * (t ^ (-k) * (1 - t) ^ (-k))` is continuous at every point
`p₀ = (x₀, y₀, k₀)` with `0 < k₀`, whatever `x₀` and `y₀` are.

Proof sketch.  `p.1 ^ p.2.2` and `p.2.1 ^ p.2.2` by `ContinuousAt.rpow` with `Or.inr hk` (the
exponent is positive at `p₀`); `t ^ (-p.2.2)` and `(1 - t) ^ (-p.2.2)` by `ContinuousAt.rpow`
with `Or.inl` (the constant bases `t` and `1 - t` are nonzero); `ContinuousAt.mul`. -/
theorem continuousAt_rpow_mul_rpow_mul_hintIntegrand {p₀ : ℝ × ℝ × ℝ} (hk : 0 < p₀.2.2) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ =>
      p.1 ^ p.2.2 * p.2.1 ^ p.2.2 * (t ^ (-p.2.2) * (1 - t) ^ (-p.2.2))) p₀ := by
  have hk' : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.2) p₀ :=
    (continuous_snd.comp continuous_snd).continuousAt
  have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.1 ^ p.2.2) p₀ :=
    continuousAt_fst.rpow hk' (Or.inr hk)
  have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.1 ^ p.2.2) p₀ :=
    (continuous_fst.comp continuous_snd).continuousAt.rpow hk' (Or.inr hk)
  have h3 : ContinuousAt (fun p : ℝ × ℝ × ℝ => t ^ (-p.2.2)) p₀ :=
    continuousAt_const.rpow hk'.neg (Or.inl ht.1.ne')
  have h4 : ContinuousAt (fun p : ℝ × ℝ × ℝ => (1 - t) ^ (-p.2.2)) p₀ :=
    continuousAt_const.rpow hk'.neg (Or.inl (sub_pos.2 ht.2).ne')
  exact (h1.mul h2).mul (h3.mul h4)

/-- For `t` different from the two limits `x₀` and `1 - y₀`, the integrand
`p ↦ hintWeighted p t` is continuous at `p₀ = (x₀, y₀, k₀)` within the closed overlap region.

Proof sketch.  Three cases.  (i) `t < p₀.1` and (ii) `1 - p₀.2.1 < t`: the function is `0`
near `p₀` (`eventually_hintWeighted_eq_zero`), so it is continuous at `p₀`
(`ContinuousAt.congr` from `continuousAt_const`).  (iii) `p₀.1 < t < 1 - p₀.2.1`: then
`0 < t < 1` (by `hp₀`), near `p₀` the function is the weighted integrand without the cut-off
(`eventually_hintWeighted_eq`), and that is continuous at `p₀`
(`continuousAt_rpow_mul_rpow_mul_hintIntegrand`, with `0 < p₀.2.2` from `hp₀`).  In all cases
conclude with `ContinuousAt.continuousWithinAt`. -/
theorem continuousWithinAt_hintWeighted {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ overlapRegion) {t : ℝ}
    (ht₁ : t ≠ p₀.1) (ht₂ : t ≠ 1 - p₀.2.1) :
    ContinuousWithinAt (fun p => hintWeighted p t) overlapRegion p₀ := by
  obtain ⟨hx, hy, -, hk⟩ := hp₀
  have hzero : (t < p₀.1 ∨ 1 - p₀.2.1 < t) →
      ContinuousAt (fun p => hintWeighted p t) p₀ := fun h =>
    (continuousAt_const (y := (0:ℝ))).congr
      ((eventually_hintWeighted_eq_zero h).mono fun p hp => hp.symm)
  rcases lt_or_gt_of_ne ht₁ with h1 | h1
  · exact (hzero (Or.inl h1)).continuousWithinAt
  rcases lt_or_gt_of_ne ht₂ with h2 | h2
  · have ht : t ∈ Ioo (0:ℝ) 1 := ⟨hx.trans_lt h1, by linarith⟩
    exact ((continuousAt_rpow_mul_rpow_mul_hintIntegrand hk ht).congr
      ((eventually_hintWeighted_eq h1 h2).mono fun p hp => hp.symm)).continuousWithinAt
  · exact (hzero (Or.inr h2)).continuousWithinAt

/-- For every parameter `p` the integrand `hintWeighted p` is measurable in `t`.

Proof sketch.  The function under the indicator is a constant times a product of two real
powers with constant exponent of the measurable functions `t` and `1 - t` (`fun_prop`);
`Measurable.indicator` with `measurableSet_Ioc`, then `Measurable.aestronglyMeasurable`. -/
theorem aestronglyMeasurable_hintWeighted (p : ℝ × ℝ × ℝ) :
    AEStronglyMeasurable (hintWeighted p) volume := by
  have h : Measurable fun t : ℝ =>
      p.1 ^ p.2.2 * p.2.1 ^ p.2.2 * (t ^ (-p.2.2) * (1 - t) ^ (-p.2.2)) := by
    fun_prop
  exact (h.indicator measurableSet_Ioc).aestronglyMeasurable

/-- The bound in `abs_hintWeighted_le`, the indicator of `(0, 1]`, is integrable.

Proof sketch.  `integrable_indicator_iff measurableSet_Ioc` and `integrableOn_const`: the
measure of `Ioc 0 1` is finite (`Real.volume_Ioc`). -/
theorem integrable_indicator_Ioc_zero_one :
    Integrable ((Ioc (0:ℝ) 1).indicator fun _ => (1:ℝ)) volume := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by simp)

/-- For almost every `t`, the integrand `p ↦ hintWeighted p t` is continuous at `p₀` within the
closed overlap region.

Proof sketch.  The set `{p₀.1, 1 - p₀.2.1}` of the two limits is finite, hence null
(`Set.Finite.measure_zero`), so its complement is in the almost-everywhere filter
(`compl_mem_ae_iff`); on the complement apply `continuousWithinAt_hintWeighted`. -/
theorem ae_continuousWithinAt_hintWeighted {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ overlapRegion) :
    ∀ᵐ t : ℝ, ContinuousWithinAt (fun p => hintWeighted p t) overlapRegion p₀ := by
  have hnull : volume ({p₀.1, 1 - p₀.2.1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  filter_upwards [compl_mem_ae_iff.2 hnull] with t ht
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at ht
  exact continuousWithinAt_hintWeighted hp₀ ht.1 ht.2

/-- `(x, y, k) ↦ x ^ k * y ^ k * Hint x y k` is continuous on the closed overlap region
`0 ≤ x`, `0 ≤ y`, `x + y ≤ 1`, `0 < k`; in particular it tends to `0` at the line `x + y = 1`
and at the points with `x = 0` or `y = 0`.

Proof sketch.  Fix `p₀ ∈ overlapRegion`.  On `overlapRegion` the function equals
`p ↦ ∫ t, hintWeighted p t` (`rpow_mul_rpow_mul_Hint_eq_integral`), so by
`ContinuousWithinAt.congr` it suffices to apply `MeasureTheory.continuousWithinAt_of_dominated`
with `bound = (Ioc 0 1).indicator fun _ => 1`: measurability from
`aestronglyMeasurable_hintWeighted`; the bound from `abs_hintWeighted_le` on
`self_mem_nhdsWithin` (`Real.norm_eq_abs`); integrability of the bound from
`integrable_indicator_Ioc_zero_one`; the continuity for almost every `t` from
`ae_continuousWithinAt_hintWeighted`. -/
theorem continuousOn_rpow_mul_Hint :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1 ^ p.2.2 * p.2.1 ^ p.2.2 * Hint p.1 p.2.1 p.2.2)
      overlapRegion := by
  intro p₀ hp₀
  have h : ContinuousWithinAt (fun p => ∫ t, hintWeighted p t) overlapRegion p₀ :=
    MeasureTheory.continuousWithinAt_of_dominated
      (bound := (Ioc (0:ℝ) 1).indicator fun _ => (1:ℝ))
      (Eventually.of_forall fun p => aestronglyMeasurable_hintWeighted p)
      (by
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs]
          exact abs_hintWeighted_le hp t)
      integrable_indicator_Ioc_zero_one (ae_continuousWithinAt_hintWeighted hp₀)
  exact h.congr (fun p hp => rpow_mul_rpow_mul_Hint_eq_integral hp.2.2.1)
    (rpow_mul_rpow_mul_Hint_eq_integral hp₀.2.2.1)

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
  have key : ∀ z : ℝ, 0 ≤ z → z ^ k * z ^ (1 - k) = z := by
    intro z hz
    rcases hz.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hk.ne', zero_mul]
    · rw [← Real.rpow_add h0, add_sub_cancel, Real.rpow_one]
  have h1 : 1 - y = x := by linarith
  have h2 : 1 - x = y := by linarith
  have hH : Hint x y k = 0 := by
    unfold Hint
    rw [h1]
    exact intervalIntegral.integral_same
  rw [h1, h2, hH]
  linear_combination (-2) * key x hx + (-2) * key y hy + (2 * k - 2) * hxy

/-- The formula of `Dxy` for the overlap region, as a function of `p = (x, y, k)`. -/
noncomputable def DxyOverlapTriple (p : ℝ × ℝ × ℝ) : ℝ :=
  1 - p.2.2 + p.2.2 * (p.1 + p.2.1) + p.1 ^ p.2.2 + p.2.1 ^ p.2.2
    - 2 * p.1 ^ p.2.2 * (1 - p.2.1) ^ (1 - p.2.2)
    - 2 * p.2.1 ^ p.2.2 * (1 - p.1) ^ (1 - p.2.2)
    + 2 * (1 - p.2.2) * (p.1 ^ p.2.2 * p.2.1 ^ p.2.2) * Hint p.1 p.2.1 p.2.2

/-- The formula of `Dxy` for the ordered region, as a function of `p = (x, y, k)`. -/
noncomputable def DxyOrdered (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ p.2.2 + p.2.1 ^ p.2.2 - p.2.2 * (p.1 + p.2.1) - 1 + p.2.2

/-- `Dxy` is `DxyOverlapTriple` where `x + y < 1` and `DxyOrdered` elsewhere. -/
theorem Dxy_eq_ite (p : ℝ × ℝ × ℝ) :
    Dxy p.1 p.2.1 p.2.2 = if p.1 + p.2.1 < 1 then DxyOverlapTriple p else DxyOrdered p :=
  rfl

/-- The overlap formula is continuous on the closed overlap region with `k < 1`.

Proof sketch.  Unfold `DxyOverlapTriple` (`unfold DxyOverlapTriple` or `show ContinuousOn (fun p => …) _`).
At a point with `0 < k < 1` the powers `p.1 ^ p.2.2`, `p.2.1 ^ p.2.2`,
`(1 - p.2.1) ^ (1 - p.2.2)` and `(1 - p.1) ^ (1 - p.2.2)` are continuous by
`ContinuousOn.rpow` (or `Real.continuousAt_rpow` composed with the continuous projections) with
`Or.inr`: the exponents `k` and `1 - k` are positive, and no condition on the base is needed.
The last term is `2 * (1 - k)` times the function of `continuousOn_rpow_mul_Hint`
(`ContinuousOn.mono` with `inter_subset_left`, after `mul_assoc`).  Combine with
`ContinuousOn.add`, `ContinuousOn.sub`, `ContinuousOn.mul`, `continuousOn_const`,
`continuousOn_fst`, `continuousOn_snd` (or `fun_prop` for the polynomial part). -/
theorem continuousOn_DxyOverlap :
    ContinuousOn DxyOverlapTriple (overlapRegion ∩ {p | p.2.2 < 1}) := by
  rintro p ⟨hreg, hk1⟩
  have hk0 : 0 < p.2.2 := hreg.2.2.2
  have hk1' : 0 < 1 - p.2.2 := sub_pos.2 hk1
  have hk' : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.2) p :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hy' : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.1) p :=
    (continuous_fst.comp continuous_snd).continuousAt
  have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.1 ^ p.2.2) p :=
    continuousAt_fst.rpow hk' (Or.inr hk0)
  have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.1 ^ p.2.2) p := hy'.rpow hk' (Or.inr hk0)
  have h3 : ContinuousAt (fun p : ℝ × ℝ × ℝ => (1 - p.2.1) ^ (1 - p.2.2)) p :=
    (continuousAt_const.sub hy').rpow (continuousAt_const.sub hk') (Or.inr hk1')
  have h4 : ContinuousAt (fun p : ℝ × ℝ × ℝ => (1 - p.1) ^ (1 - p.2.2)) p :=
    (continuousAt_const.sub continuousAt_fst).rpow (continuousAt_const.sub hk') (Or.inr hk1')
  have h5 : ContinuousWithinAt
      (fun p : ℝ × ℝ × ℝ => p.1 ^ p.2.2 * p.2.1 ^ p.2.2 * Hint p.1 p.2.1 p.2.2)
      (overlapRegion ∩ {p | p.2.2 < 1}) p :=
    (continuousOn_rpow_mul_Hint p hreg).mono inter_subset_left
  have h6 : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
      1 - p.2.2 + p.2.2 * (p.1 + p.2.1) + p.1 ^ p.2.2 + p.2.1 ^ p.2.2
        - 2 * p.1 ^ p.2.2 * (1 - p.2.1) ^ (1 - p.2.2)
        - 2 * p.2.1 ^ p.2.2 * (1 - p.1) ^ (1 - p.2.2)) p :=
    (((((continuousAt_const.sub hk').add (hk'.mul (continuousAt_fst.add hy'))).add h1).add
      h2).sub ((continuousAt_const.mul h1).mul h3)).sub ((continuousAt_const.mul h2).mul h4)
  have h7 : ContinuousAt (fun p : ℝ × ℝ × ℝ => 2 * (1 - p.2.2)) p :=
    continuousAt_const.mul (continuousAt_const.sub hk')
  have h8 := h6.continuousWithinAt.add (h7.continuousWithinAt.mul h5)
  refine h8.congr (fun q _ => ?_) ?_ <;> simp only [DxyOverlapTriple, Pi.add_apply, Pi.mul_apply] <;>
    ring

/-- The ordered formula is continuous where `0 < k`.

Proof sketch.  Unfold `DxyOrdered`.  `p.1 ^ p.2.2` and `p.2.1 ^ p.2.2` are continuous at every
point with `0 < p.2.2` (`ContinuousOn.rpow` with `Or.inr`, or `Real.continuousAt_rpow`); the
remaining terms are polynomial in the coordinates. -/
theorem continuousOn_DxyOrdered : ContinuousOn DxyOrdered {p | 0 < p.2.2} := by
  intro p hp
  have hk' : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.2) p :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hy' : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.1) p :=
    (continuous_fst.comp continuous_snd).continuousAt
  have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.1 ^ p.2.2) p :=
    continuousAt_fst.rpow hk' (Or.inr hp)
  have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.1 ^ p.2.2) p := hy'.rpow hk' (Or.inr hp)
  have h : ContinuousAt DxyOrdered p := by
    unfold DxyOrdered
    exact (((h1.add h2).sub (hk'.mul (continuousAt_fst.add hy'))).sub continuousAt_const).add hk'
  exact h.continuousWithinAt

/-- `Dxy` is jointly continuous in `(x, y, k)` on `[0, 1] × [0, 1] × (0, 1)`, including across
the line `x + y = 1`.

Proof sketch.  By `Dxy_eq_ite` the function is `if p.1 + p.2.1 < 1 then DxyOverlapTriple p else
DxyOrdered p`; apply `ContinuousOn.if`.  The frontier of `{p | p.1 + p.2.1 < 1}` is contained
in `{p | p.1 + p.2.1 = 1}` (`frontier_lt_subset_eq`), where the two formulas agree by
`Dxy_overlap_formula_eq_of_add_eq_one`.  The closure of `{p | p.1 + p.2.1 < 1}` is contained in
`{p | p.1 + p.2.1 ≤ 1}` (`closure_lt_subset_le`), so the set for the first formula is contained
in `overlapRegion ∩ {p | p.2.2 < 1}` (`continuousOn_DxyOverlap`); the second formula is
continuous on the whole set (`continuousOn_DxyOrdered`). -/
theorem continuousOn_Dxy :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => Dxy p.1 p.2.1 p.2.2)
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
  have hcont : Continuous fun p : ℝ × ℝ × ℝ => p.1 + p.2.1 :=
    continuous_fst.add (continuous_fst.comp continuous_snd)
  simp only [Dxy_eq_ite]
  refine ContinuousOn.if ?_ ?_ ?_
  · rintro p ⟨hp, hfr⟩
    obtain ⟨hx, hy, hk⟩ := hp
    have hxy : p.1 + p.2.1 = 1 := frontier_lt_subset_eq hcont continuous_const hfr
    exact Dxy_overlap_formula_eq_of_add_eq_one hk.1 hx.1 hy.1 hxy
  · refine continuousOn_DxyOverlap.mono ?_
    rintro p ⟨⟨hx, hy, hk⟩, hcl⟩
    have hxy : p.1 + p.2.1 ≤ 1 := closure_lt_subset_le hcont continuous_const hcl
    exact ⟨⟨hx.1, hy.1, hxy, hk.1⟩, hk.2⟩
  · refine continuousOn_DxyOrdered.mono ?_
    rintro p ⟨⟨_, _, hk⟩, _⟩
    exact hk.1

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
  have hmap : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => (p.1 ^ (1 / p.2.2), p.2.1 ^ (1 / p.2.2), p.2.2))
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    rintro p ⟨-, -, hk⟩
    have hk' : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.2) p :=
      (continuous_snd.comp continuous_snd).continuousAt
    have hy' : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.1) p :=
      (continuous_fst.comp continuous_snd).continuousAt
    have hinv : ContinuousAt (fun p : ℝ × ℝ × ℝ => 1 / p.2.2) p :=
      continuousAt_const.div hk' hk.1.ne'
    have hpos : 0 < 1 / p.2.2 := one_div_pos.2 hk.1
    exact ((continuousAt_fst.rpow hinv (Or.inr hpos)).prodMk
      ((hy'.rpow hinv (Or.inr hpos)).prodMk hk')).continuousWithinAt
  have hmaps : MapsTo (fun p : ℝ × ℝ × ℝ => (p.1 ^ (1 / p.2.2), p.2.1 ^ (1 / p.2.2), p.2.2))
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1)
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    rintro p ⟨hx, hy, hk⟩
    have hpos : 0 ≤ 1 / p.2.2 := (one_div_pos.2 hk.1).le
    exact ⟨⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 hpos⟩,
      ⟨Real.rpow_nonneg hy.1 _, Real.rpow_le_one hy.1 hy.2 hpos⟩, hk⟩
  exact (continuousOn_Dxy.comp hmap hmaps).congr fun p _ => rfl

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
