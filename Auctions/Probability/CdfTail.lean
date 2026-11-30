/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.MeasureTheory.LayerCake
import Auctions.Probability.LawIntegral

/-!
# The distribution function off the interval, and the expected excess over a threshold

For a `ValueDistribution` the library's statements about `cdf` are mostly restricted to the
interval `[lo, hi]`.  This file records what happens outside it, and the layer-cake formula for
the expected excess of the valuation over a threshold.

## Main statements

* `ValueDistribution.cdf_of_le_lo`, `ValueDistribution.cdf_of_hi_le`: the distribution function
  is `0` below the interval and `1` above it.
* `ValueDistribution.cdf_pos_of_lo_lt`, `ValueDistribution.cdf_lt_one_of_lt_hi`: it is positive
  strictly above `lo` and less than one strictly below `hi`, at every real number.
* `ValueDistribution.integral_max_sub_law`: for a threshold `s` and `H` with `hi ≤ H`,
  `E[max (v - s) 0] = ∫ t in s..H, (1 - cdf t)`.
-/

open MeasureTheory Set

namespace Auctions

namespace ValueDistribution

variable (F : ValueDistribution)

/-- The distribution function vanishes at and below the lowest valuation. -/
theorem cdf_of_le_lo {u : ℝ} (hu : u ≤ F.lo) : F.cdf u = 0 :=
  le_antisymm (F.cdf_lo ▸ F.monotone_cdf hu) (F.cdf_nonneg u)

/-- The distribution function equals one at and above the highest valuation. -/
theorem cdf_of_hi_le {u : ℝ} (hu : F.hi ≤ u) : F.cdf u = 1 :=
  le_antisymm (F.cdf_le_one u) (F.cdf_hi ▸ F.monotone_cdf hu)

/-- The distribution function is positive strictly above the lowest valuation. -/
theorem cdf_pos_of_lo_lt {u : ℝ} (hu : F.lo < u) : 0 < F.cdf u := by
  rcases le_total u F.hi with h | h
  · exact F.cdf_pos ⟨hu, h⟩
  · rw [F.cdf_of_hi_le h]; exact one_pos

/-- The distribution function is less than one strictly below the highest valuation. -/
theorem cdf_lt_one_of_lt_hi {u : ℝ} (hu : u < F.hi) : F.cdf u < 1 := by
  rcases le_total F.lo u with h | h
  · exact F.cdf_lt_one ⟨h, hu⟩
  · rw [F.cdf_of_le_lo h]; exact one_pos

/-- The distribution function is measurable. -/
theorem measurable_cdf : Measurable F.cdf :=
  F.monotone_cdf.measurable

/-- Almost every valuation is at most the highest one. -/
theorem ae_le_hi : ∀ᵐ v ∂F.law, v ≤ F.hi :=
  F.ae_mem_Icc.mono fun _ h => h.2

/-- The distribution function is interval integrable between any two points. -/
theorem intervalIntegrable_cdf (s t : ℝ) : IntervalIntegrable F.cdf volume s t :=
  F.monotone_cdf.intervalIntegrable

/-- Above the highest valuation the survival function integrates to zero. -/
theorem intervalIntegral_one_sub_cdf_of_hi_le {a b : ℝ} (ha : F.hi ≤ a) (hb : F.hi ≤ b) :
    ∫ t in a..b, (1 - F.cdf t) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
  · simp
  · have ht' : F.hi ≤ t := (le_min ha hb).trans ht.1
    simp [F.cdf_of_hi_le ht']

/-- The valuation never exceeds a threshold at or above the highest valuation. -/
theorem integral_max_sub_law_of_hi_le {s : ℝ} (hs : F.hi ≤ s) :
    ∫ v, max (v - s) 0 ∂F.law = 0 :=
  integral_eq_zero_of_ae (F.ae_le_hi.mono fun _ hv => max_eq_right (sub_nonpos.mpr (hv.trans hs)))

/-- Expected excess over a threshold below the highest valuation: the layer-cake formula. -/
theorem integral_max_sub_law_of_le {s : ℝ} (hs : s ≤ F.hi) :
    ∫ v, max (v - s) 0 ∂F.law = ∫ t in s..F.hi, (1 - F.cdf t) := by
  have h1 : ∫ v, max s v ∂F.law = F.hi - ∫ u in s..F.hi, F.cdf u :=
    integral_max_eq_sub_intervalIntegral_measureReal F.law measurable_id hs F.ae_le_hi
  have hint : Integrable (fun v : ℝ => max s v) F.law := by
    refine Integrable.of_bound (measurable_const.max measurable_id).aestronglyMeasurable
      (max |s| |F.hi|) (F.ae_le_hi.mono fun v hv => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le s).trans (le_max_left _ _))
    · exact max_le ((le_abs_self s).trans (le_max_left _ _))
        (hv.trans ((le_abs_self _).trans (le_max_right _ _)))
  have hfun : (fun v : ℝ => max (v - s) 0) = fun v => max s v - s := by
    funext v
    rw [max_comm s v, ← max_sub_sub_right, sub_self]
  rw [hfun, integral_sub hint (integrable_const _), h1, integral_const, probReal_univ,
    one_smul, intervalIntegral.integral_sub intervalIntegrable_const (F.intervalIntegrable_cdf _ _),
    intervalIntegral.integral_const]
  simp
  ring

/-- **Expected excess over a threshold.**  For a threshold `s` and any `H` at or above the highest
valuation, `E[max (v - s) 0] = ∫ t in s..H, (1 - cdf t)`.  (If `H < s` both sides vanish.) -/
theorem integral_max_sub_law {s H : ℝ} (hH : F.hi ≤ H) :
    ∫ v, max (v - s) 0 ∂F.law = ∫ t in s..H, (1 - F.cdf t) := by
  have hint (a b : ℝ) : IntervalIntegrable (fun t => 1 - F.cdf t) volume a b :=
    intervalIntegrable_const.sub (F.intervalIntegrable_cdf a b)
  rcases le_total s F.hi with h | h
  · rw [F.integral_max_sub_law_of_le h, ← intervalIntegral.integral_add_adjacent_intervals
      (hint s F.hi) (hint F.hi H), F.intervalIntegral_one_sub_cdf_of_hi_le le_rfl hH, add_zero]
  · rw [F.integral_max_sub_law_of_hi_le h, F.intervalIntegral_one_sub_cdf_of_hi_le h hH]

example : (uniform 0 1 one_pos).cdf 2 = 1 :=
  cdf_of_hi_le _ (by norm_num [uniform])

example : (uniform 0 1 one_pos).cdf (-1) = 0 :=
  cdf_of_le_lo _ (by norm_num [uniform])

end ValueDistribution

end Auctions
