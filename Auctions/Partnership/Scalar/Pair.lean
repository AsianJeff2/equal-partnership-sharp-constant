/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.PairInterior
import Auctions.Partnership.Scalar.Potential

/-!
# The scalar denominator as an expectation

For `x, y ∈ [0, 1]` and `0 < k < 1` let `V_x`, `V_y` be independent with the laws
`Extremal.powerMeasure x k`, `Extremal.powerMeasure y k`.

## Main statements

* `Extremal.integral_abs_powerMeasure`: `(1 - k) * E|V_x + V_y - 1| = Dxy x y k`, in the overlap
  case `x + y < 1`, in the ordered case `1 ≤ x + y`, and when `x` or `y` is `0` or `1`.
* `Extremal.integral_posPart_same_le`: `(1 - k) * E[(V_x - V_y)⁺] ≤ x ^ k * (1 - y ^ k)`.
* `Extremal.Dxy_self_eq_FB`: for `0 < x < 1 / 2`, `Dxy x x k = 2 * (1 - k) * FB (1 / 2) x k`,
  the first best of the family of `Auctions.Partnership.Extremal.FirstBest` at equal shares.

The interior case of the first statement is `Extremal.integral_abs_buyerMeasure`.  When one of
the two laws is a point mass, the expectation is a potential at `0` or `1`
(`Extremal.potential_zero`, `Extremal.potential_one`).
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

variable {x y k : ℝ}

/-- For fixed `v`, `E|v + V_y - 1|` is the potential of `V_y` at `1 - v`. -/
theorem integral_abs_add_sub_one (y k v : ℝ) :
    ∫ s, |v + s - 1| ∂powerMeasure y k = potential y k (1 - v) := by
  unfold potential
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  show |v + s - 1| = |s - (1 - v)|
  congr 1
  ring

/-- The case `x = 0` of `integral_abs_powerMeasure`: `(1 - k) * E|V_y - 1| = Dxy 0 y k`.

Proof sketch.  `powerMeasure_zero`, `integral_dirac`, `integral_abs_add_sub_one` and
`potential_one hy hk` (after `sub_zero`) give `(1 - k) * (1 - buyerMean y k)` on the left, that
is `1 - k - y ^ k + k * y` (`buyerMean`, `field_simp`).  On the right unfold `Dxy` with
`Real.zero_rpow hk.1.ne'`, `sub_zero`, `Real.one_rpow`: if `0 + y < 1` the overlap formula is
`1 - k + k * y + y ^ k - 2 * y ^ k`; otherwise `y = 1` (`le_antisymm`) and both sides are `0`
(`Real.one_rpow`). -/
theorem integral_abs_powerMeasure_zero_left (hy : y ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ v, ∫ s, |v + s - 1| ∂powerMeasure y k ∂powerMeasure 0 k = Dxy 0 y k := by
  sorry

/-- The case `x = 1` of `integral_abs_powerMeasure`: `(1 - k) * E[V_y] = Dxy 1 y k`.

Proof sketch.  `powerMeasure_one`, `integral_dirac`, `integral_abs_add_sub_one` and
`potential_zero hy hk` (after `sub_self`) give `(1 - k) * buyerMean y k = y ^ k - k * y`.  On the
right `1 + y < 1` fails (`0 ≤ y`), so `Dxy 1 y k = 1 ^ k + y ^ k - k * (1 + y) - 1 + k`;
`Real.one_rpow`, `field_simp`, `ring`. -/
theorem integral_abs_powerMeasure_one_left (hy : y ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ v, ∫ s, |v + s - 1| ∂powerMeasure y k ∂powerMeasure 1 k = Dxy 1 y k := by
  sorry

/-- The case `y = 0` of `integral_abs_powerMeasure`: `(1 - k) * E|V_x - 1| = Dxy x 0 k`.

Proof sketch.  The inner integral is `|v + 0 - 1| = |v - 1|` (`powerMeasure_zero`,
`integral_dirac`, `add_zero`), so the outer integral is `potential x k 1 = 1 - buyerMean x k`
(`potential_one hx hk`).  On the right, as in `integral_abs_powerMeasure_zero_left`:
`Real.zero_rpow hk.1.ne'`, `sub_zero`, `Real.one_rpow`; if `x + 0 < 1` the overlap formula is
`1 - k + k * x + x ^ k - 2 * x ^ k`, otherwise `x = 1` and both sides are `0`. -/
theorem integral_abs_powerMeasure_zero_right (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ v, ∫ s, |v + s - 1| ∂powerMeasure 0 k ∂powerMeasure x k = Dxy x 0 k := by
  sorry

/-- The case `y = 1` of `integral_abs_powerMeasure`: `(1 - k) * E[V_x] = Dxy x 1 k`.

Proof sketch.  The inner integral is `|v + 1 - 1| = |v - 0|` (`powerMeasure_one`,
`integral_dirac`), so the outer integral is `potential x k 0 = buyerMean x k`
(`potential_zero hx hk`).  On the right `x + 1 < 1` fails, so
`Dxy x 1 k = x ^ k + 1 ^ k - k * (x + 1) - 1 + k`; `Real.one_rpow`, `field_simp`, `ring`. -/
theorem integral_abs_powerMeasure_one_right (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ v, ∫ s, |v + s - 1| ∂powerMeasure 1 k ∂powerMeasure x k = Dxy x 1 k := by
  sorry

/-- **Headline.**  For `x, y ∈ [0, 1]` and `0 < k < 1`, and independent `V_x`, `V_y` with the
power laws `powerMeasure x k`, `powerMeasure y k`:
`(1 - k) * E|V_x + V_y - 1| = Dxy x y k`.  This covers the overlap case `x + y < 1`, the ordered
case `1 ≤ x + y`, and the point masses `x, y ∈ {0, 1}`. -/
theorem integral_abs_powerMeasure (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ v, ∫ s, |v + s - 1| ∂powerMeasure y k ∂powerMeasure x k = Dxy x y k := by
  rcases eq_zero_or_eq_one_or_mem_Ioo hx with rfl | rfl | hx'
  · exact integral_abs_powerMeasure_zero_left hy hk
  · exact integral_abs_powerMeasure_one_left hy hk
  · rcases eq_zero_or_eq_one_or_mem_Ioo hy with rfl | rfl | hy'
    · exact integral_abs_powerMeasure_zero_right hx hk
    · exact integral_abs_powerMeasure_one_right hx hk
    · rw [powerMeasure_of_mem_Ioo hx', powerMeasure_of_mem_Ioo hy']
      exact integral_abs_buyerMeasure hx' hy' hk

/-- For `v ∈ [0, 1]`: `E[(v - V_y)⁺] ≤ v * (1 - y ^ k)`, because `V_y = 1` with probability
`y ^ k` and `V_y ≥ 0`.

Proof sketch.  Let `g s = v * (1 - ({1} : Set ℝ).indicator 1 s)`.  For `s ∈ [0, 1]`,
`max (v - s) 0 ≤ g s`: at `s = 1` both sides are `0` (`v ≤ 1`), otherwise the right side is `v`
and `v - s ≤ v`, `0 ≤ v`.  `integral_mono_ae` along `ae_mem_unitInterval_powerMeasure hy hk`
(both sides integrable by `integrable_powerMeasure`).  The integral of `g` is
`v * (1 - (powerMeasure y k).real {1})` (`integral_const_mul`, `integral_sub`,
`integral_indicator_one (measurableSet_singleton 1)`, `probReal_univ`), and
`powerMeasure_real_singleton_one hy hk`. -/
theorem integral_posPart_sub_powerMeasure_le (hy : y ∈ Icc (0 : ℝ) 1) (hk : 0 < k) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    ∫ s, max (v - s) 0 ∂powerMeasure y k ≤ v * (1 - y ^ k) := by
  sorry

/-- **Headline.**  For `x, y ∈ [0, 1]` and `0 < k < 1`, and independent `V_x`, `V_y` with the
power laws `powerMeasure x k`, `powerMeasure y k`:
`(1 - k) * E[(V_x - V_y)⁺] ≤ x ^ k * (1 - y ^ k)`.

Proof sketch.  `integral_mono_of_nonneg` for the outer integral: the inner integral is
nonnegative (`integral_nonneg`, `le_max_right`), it is at most `v * (1 - y ^ k)` for almost
every `v` (`ae_mem_unitInterval_powerMeasure hx hk.1`, `integral_posPart_sub_powerMeasure_le`),
and `v ↦ v * (1 - y ^ k)` is integrable (`integrable_powerMeasure`).  Then
`integral_mul_const`, `integral_id_powerMeasure hx hk`:
`(1 - k) * (buyerMean x k * (1 - y ^ k)) = (x ^ k - k * x) * (1 - y ^ k)` (`buyerMean`,
`field_simp`), at most `x ^ k * (1 - y ^ k)` because `0 ≤ k * x` and `y ^ k ≤ 1`
(`Real.rpow_le_one hy.1 hy.2 hk.1.le`); `nlinarith`. -/
theorem integral_posPart_same_le (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ v, ∫ s, max (v - s) 0 ∂powerMeasure y k ∂powerMeasure x k ≤
      x ^ k * (1 - y ^ k) := by
  sorry

/-- Consistency with the family of `Auctions.Partnership.Extremal.FirstBest`: for
`0 < x < 1 / 2` the diagonal value `Dxy x x k` is `2 * (1 - k)` times the closed form
`FB (1 / 2) x k` of the first best at equal shares (`firstBest_family`). -/
theorem Dxy_self_eq_FB (hx : 0 < x) (hx2 : x < 1 / 2) (hk : k ∈ Ioo (0 : ℝ) 1) :
    Dxy x x k = 2 * (1 - k) * FB (1 / 2) x k := by
  rw [Dxy_of_lt hx hx hk.2 (by linarith), revPair_self, FB, meanGap]
  ring

/-- Sanity check: with two point masses at `0` the expectation is `E|0 + 0 - 1| = 1`, and
`Dxy 0 0 k = 1 - k`. -/
example (hk : k ∈ Ioo (0 : ℝ) 1) : Dxy 0 0 k = 1 - k := by
  rw [← integral_abs_powerMeasure (left_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) hk]
  simp

/-- Sanity check: the first best of the family at equal shares is half of `E|V_x + V_x' - 1|`
for two independent copies. -/
example (hx : 0 < x) (hx2 : x < 1 / 2) (hk : k ∈ Ioo (0 : ℝ) 1) :
    ∫ v, ∫ s, |v + s - 1| ∂powerMeasure x k ∂powerMeasure x k = 2 * FB (1 / 2) x k := by
  have h := integral_abs_powerMeasure (x := x) (y := x) ⟨hx.le, by linarith⟩
    ⟨hx.le, by linarith⟩ hk
  rw [Dxy_self_eq_FB hx hx2 hk] at h
  have h1 : (1 - k) ≠ 0 := by linarith [hk.2]
  have h2 : (1 - k) * ∫ v, ∫ s, |v + s - 1| ∂powerMeasure x k ∂powerMeasure x k =
      (1 - k) * (2 * FB (1 / 2) x k) := by rw [h]; ring
  exact mul_left_cancel₀ h1 h2

end Extremal

end Auctions
