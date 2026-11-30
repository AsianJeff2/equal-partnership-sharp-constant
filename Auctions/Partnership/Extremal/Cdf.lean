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
  have ha0 : 0 < a := hx.trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]; intro h; exact absurd h.1 (not_le.2 ha0)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  simp only [density]
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
  rw [Real.div_rpow hx.le ha0.le, Real.div_rpow hx.le hb0.le]
  have e1 : -k - 1 + 1 = -k := by ring
  rw [e1, Real.rpow_neg ha0.le, Real.rpow_neg hb0.le]
  have hak : 0 < a ^ k := Real.rpow_pos_of_pos ha0 k
  have hbk : 0 < b ^ k := Real.rpow_pos_of_pos hb0 k
  field_simp
  ring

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
  have := isProbabilityMeasure_buyerMeasure hx hx1 hk
  have hint : Integrable (s.indicator (1 : ℝ → ℝ)) (buyerMeasure x k) :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [← integral_indicator_one hs, integral_buyerMeasure hx hk hint]
  congr 1
  · have : (fun t => s.indicator (1 : ℝ → ℝ) t * density x k t) =
        s.indicator (density x k) := by
      funext t
      by_cases h : t ∈ s <;> simp [h]
    rw [this, integral_indicator hs, Measure.restrict_restrict hs, inter_comm]

/-- The upper tail of partner `0`'s law: `P(v₀ ≥ s) = (x / s) ^ k` for `s ∈ [x, 1]`.

Proof sketch.  `buyerMeasure_real_eq` with the set `Ici s`: `Ioo x 1 ∩ Ici s` and `Ioo s 1`
differ by the point `s` only, so the set integrals agree
(`setIntegral_congr_set` with `Ioo_ae_eq_Ico`-type lemmas, or split `s = x` and `x < s` and use
`integral_Ico_eq_integral_Ioo`); `integral_density_Ioo` gives `(x / s) ^ k - (x / 1) ^ k`; the
atom is in the set (`Set.indicator_of_mem`); `div_one`, `ring`. -/
theorem buyerMeasure_real_Ici (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) {s : ℝ}
    (hs : s ∈ Icc x 1) : (buyerMeasure x k).real (Ici s) = (x / s) ^ k := by
  obtain ⟨hxs, hs1⟩ := hs
  have hs0 : 0 < s := hx.trans_le hxs
  rw [buyerMeasure_real_eq hx hx1 hk measurableSet_Ici,
    indicator_of_mem (show (1 : ℝ) ∈ Ici s from hs1)]
  have hI : ∫ t in Ioo x 1 ∩ Ici s, density x k t = ∫ t in Ioo s 1, density x k t := by
    rcases hxs.lt_or_eq with h | h
    · have : Ioo x 1 ∩ Ici s = Ico s 1 := by
        ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h.trans_le h1, h2⟩, h1⟩
      rw [this, integral_Ico_eq_integral_Ioo]
    · subst h
      rw [inter_eq_left.2 (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self)]
  rw [hI, integral_density_Ioo hx hk hxs hs1, div_one]
  ring

/-- The strict upper tail of partner `0`'s law: `P(v₀ > s) = (x / s) ^ k` for `s ∈ [x, 1)`.

Proof sketch.  As `buyerMeasure_real_Ici`, with the set `Ioi s`: `Ioo x 1 ∩ Ioi s = Ioo s 1`
(`Set.ext`, using `x ≤ s`), and `1 ∈ Ioi s`. -/
theorem buyerMeasure_real_Ioi (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) {s : ℝ}
    (hs : s ∈ Ico x 1) : (buyerMeasure x k).real (Ioi s) = (x / s) ^ k := by
  obtain ⟨hxs, hs1⟩ := hs
  rw [buyerMeasure_real_eq hx hx1 hk measurableSet_Ioi,
    indicator_of_mem (show (1 : ℝ) ∈ Ioi s from hs1)]
  have : Ioo x 1 ∩ Ioi s = Ioo s 1 := by
    ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hxs.trans_lt h1, h2⟩, h1⟩
  rw [this, integral_density_Ioo hx hk hxs hs1.le, div_one]
  ring

/-- The distribution function of partner `0`'s law: `1 - (x / t) ^ k` for `t ∈ [x, 1)`.

Proof sketch.  `ValueLaw.cdf` is `law.real (Iic t)`, and `Iic t` is the complement of `Ioi t`:
`measureReal_compl measurableSet_Ioi`/`probReal_compl_eq_one_sub` with
`isProbabilityMeasure_buyerMeasure` and `buyerMeasure_real_Ioi`. -/
theorem buyerLaw_cdf (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) {t : ℝ} (ht : t ∈ Ico x 1) :
    (buyerLaw hx hx1 hk).cdf t = 1 - (x / t) ^ k := by
  have := isProbabilityMeasure_buyerMeasure hx hx1 hk
  show (buyerMeasure x k).real (Iic t) = _
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
    buyerMeasure_real_Ioi hx hx1 hk ht]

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
  obtain ⟨hs0, hs1⟩ := hs
  have hpre : (fun v : ℝ => 1 - v) ⁻¹' Iio s = Ioi (1 - s) := by
    ext v; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
  rw [sellerMeasure_real x k measurableSet_Iio, hpre,
    buyerMeasure_real_Ioi hx hx1 hk ⟨by linarith, by linarith⟩]

/-- The distribution function of partner `1`'s law: `(x / (1 - t)) ^ k` for `t ∈ [0, 1 - x]`.

Proof sketch.  `sellerMeasure_real` with `Iic t`, whose preimage under `v ↦ 1 - v` is
`Ici (1 - t)`; `buyerMeasure_real_Ici` at `1 - t ∈ Icc x 1`. -/
theorem sellerLaw_cdf (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) {t : ℝ}
    (ht : t ∈ Icc 0 (1 - x)) : (sellerLaw hx hx1 hk).cdf t = (x / (1 - t)) ^ k := by
  obtain ⟨ht0, ht1⟩ := ht
  show (sellerMeasure x k).real (Iic t) = _
  have hpre : (fun v : ℝ => 1 - v) ⁻¹' Iic t = Ici (1 - t) := by
    ext v; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
  rw [sellerMeasure_real x k measurableSet_Iic, hpre,
    buyerMeasure_real_Ici hx hx1 hk ⟨by linarith, by linarith⟩]

/-- Sanity check: the distribution function of partner `0`'s law is `1` at `1` and `0` below
`x`, and that of partner `1`'s law is `1` at `1 - x`. -/
example (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) {t : ℝ} (ht : t < x) :
    (buyerLaw hx hx1 hk).cdf 1 = 1 ∧ (buyerLaw hx hx1 hk).cdf t = 0 ∧
      (sellerLaw hx hx1 hk).cdf (1 - x) = 1 :=
  ⟨ValueLaw.cdf_of_hi_le _ le_rfl, ValueLaw.cdf_of_lt_lo _ ht, ValueLaw.cdf_of_hi_le _ le_rfl⟩

end Extremal

end Auctions
