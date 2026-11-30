/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Extremal.Law

/-!
# An explicit family of pairs of value laws: tails and distribution functions

For the laws of `Auctions.Partnership.Extremal.Law` (`0 < x < 1`, `0 < k`):

* `Extremal.buyerMeasure_real_Ici`: `P(v₀ ≥ s) = (x / s) ^ k` for `s ∈ [x, 1]`;
* `Extremal.buyerLaw_cdf`: `P(v₀ ≤ t) = 1 - (x / t) ^ k` for `t ∈ [x, 1)`;
* `Extremal.sellerMeasure_real_Iio`: `P(v₁ < s) = (x / (1 - s)) ^ k` for `s ∈ (0, 1 - x]`;
* `Extremal.sellerLaw_cdf`: `P(v₁ ≤ t) = (x / (1 - t)) ^ k` for `t ∈ [0, 1 - x]`.

Outside these ranges the distribution functions are `0` or `1` (`ValueLaw.cdf_of_lt_lo`,
`ValueLaw.cdf_of_hi_le`).
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

variable {x k : ℝ}

/-- The density integrates to `(x / a) ^ k - (x / b) ^ k` over `(a, b)`, for `x ≤ a ≤ b`.

Proof sketch.  As `integral_density`: `integral_Ioc_eq_integral_Ioo`,
`intervalIntegral.integral_of_le hab`, `intervalIntegral.integral_const_mul` and `integral_rpow`
(exponent `-k - 1`, `0 ∉ [a, b]`), giving `k * x ^ k * (b ^ (-k) - a ^ (-k)) / (-k)`.  Rewrite
`(x / a) ^ k = x ^ k * a ^ (-k)` with `Real.div_rpow hx.le`, `Real.rpow_neg`, `div_eq_mul_inv`;
`field_simp`, `ring`. -/
theorem integral_density_Ioo (hx : 0 < x) (hk : 0 < k) {a b : ℝ} (ha : x ≤ a) (hab : a ≤ b) :
    ∫ t in Ioo a b, density x k t = (x / a) ^ k - (x / b) ^ k := by
  sorry

/-- The measure of a measurable set for partner `0`'s law: the integral of the density over the
part of the set in `(x, 1)`, plus the atom when `1` is in the set.

Proof sketch.  `integral_buyerMeasure` applied to the indicator `s.indicator 1` (integrable:
bounded and measurable, for the probability measure `isProbabilityMeasure_buyerMeasure`), with
`integral_indicator_one` on the left (`measureReal_def`) and, on the right,
`Set.indicator_apply` pointwise followed by `setIntegral_indicator`/`integral_indicator`
(`Ioo x 1 ∩ s` is measurable). -/
theorem buyerMeasure_real_eq (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (buyerMeasure x k).real s =
      (∫ t in Ioo x 1 ∩ s, density x k t) + x ^ k * s.indicator (fun _ => (1 : ℝ)) 1 := by
  sorry

/-- The upper tail of partner `0`'s law: `P(v₀ ≥ s) = (x / s) ^ k` for `s ∈ [x, 1]`.

Proof sketch.  `buyerMeasure_real_eq` with the set `Ici s`: `Ioo x 1 ∩ Ici s` and `Ioo s 1`
differ by the point `s` only, so the set integrals agree
(`setIntegral_congr_set` with `Ioo_ae_eq_Ico`-type lemmas, or split `s = x` and `x < s` and use
`integral_Ico_eq_integral_Ioo`); `integral_density_Ioo` gives `(x / s) ^ k - (x / 1) ^ k`; the
atom is in the set (`Set.indicator_of_mem`); `div_one`, `ring`. -/
theorem buyerMeasure_real_Ici (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) {s : ℝ}
    (hs : s ∈ Icc x 1) : (buyerMeasure x k).real (Ici s) = (x / s) ^ k := by
  sorry

/-- The strict upper tail of partner `0`'s law: `P(v₀ > s) = (x / s) ^ k` for `s ∈ [x, 1)`.

Proof sketch.  As `buyerMeasure_real_Ici`, with the set `Ioi s`: `Ioo x 1 ∩ Ioi s = Ioo s 1`
(`Set.ext`, using `x ≤ s`), and `1 ∈ Ioi s`. -/
theorem buyerMeasure_real_Ioi (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) {s : ℝ}
    (hs : s ∈ Ico x 1) : (buyerMeasure x k).real (Ioi s) = (x / s) ^ k := by
  sorry

/-- The distribution function of partner `0`'s law: `1 - (x / t) ^ k` for `t ∈ [x, 1)`.

Proof sketch.  `ValueLaw.cdf` is `law.real (Iic t)`, and `Iic t` is the complement of `Ioi t`:
`measureReal_compl measurableSet_Ioi`/`probReal_compl_eq_one_sub` with
`isProbabilityMeasure_buyerMeasure` and `buyerMeasure_real_Ioi`. -/
theorem buyerLaw_cdf (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) {t : ℝ} (ht : t ∈ Ico x 1) :
    (buyerLaw hx hx1 hk).cdf t = 1 - (x / t) ^ k := by
  sorry

/-- The measure of a set for partner `1`'s law is the measure of its reflection for partner
`0`'s law. -/
theorem sellerMeasure_real (x k : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (sellerMeasure x k).real s = (buyerMeasure x k).real ((fun v => 1 - v) ⁻¹' s) := by
  have hm : Measurable fun v : ℝ => 1 - v := measurable_const.sub measurable_id
  rw [sellerMeasure, map_measureReal_apply hm hs]

/-- The strict lower tail of partner `1`'s law: `P(v₁ < s) = (x / (1 - s)) ^ k` for
`s ∈ (0, 1 - x]`.

Proof sketch.  `sellerMeasure_real` with `Iio s`, whose preimage under `v ↦ 1 - v` is
`Ioi (1 - s)` (`Set.ext`, `sub_lt_comm`); `buyerMeasure_real_Ioi` at `1 - s ∈ Ico x 1`. -/
theorem sellerMeasure_real_Iio (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) {s : ℝ}
    (hs : s ∈ Ioc 0 (1 - x)) : (sellerMeasure x k).real (Iio s) = (x / (1 - s)) ^ k := by
  sorry

/-- The distribution function of partner `1`'s law: `(x / (1 - t)) ^ k` for `t ∈ [0, 1 - x]`.

Proof sketch.  `sellerMeasure_real` with `Iic t`, whose preimage under `v ↦ 1 - v` is
`Ici (1 - t)`; `buyerMeasure_real_Ici` at `1 - t ∈ Icc x 1`. -/
theorem sellerLaw_cdf (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) {t : ℝ}
    (ht : t ∈ Icc 0 (1 - x)) : (sellerLaw hx hx1 hk).cdf t = (x / (1 - t)) ^ k := by
  sorry

/-- Sanity check: the distribution function of partner `0`'s law is `1` at `1` and `0` below
`x`, and that of partner `1`'s law is `1` at `1 - x`. -/
example (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) {t : ℝ} (ht : t < x) :
    (buyerLaw hx hx1 hk).cdf 1 = 1 ∧ (buyerLaw hx hx1 hk).cdf t = 0 ∧
      (sellerLaw hx hx1 hk).cdf (1 - x) = 1 :=
  ⟨ValueLaw.cdf_of_hi_le _ le_rfl, ValueLaw.cdf_of_lt_lo _ ht, ValueLaw.cdf_of_hi_le _ le_rfl⟩

end Extremal

end Auctions
