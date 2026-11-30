/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Extremal.Law

/-!
# An explicit family of pairs of value laws: means and atoms

For the laws of `Auctions.Partnership.Extremal.Law` (`0 < x < 1`, `0 < k < 1`), with
`A = x ^ k`:

* `Extremal.mean_buyerLaw`, `Extremal.mean_sellerLaw`: the means are
  `buyerMean x k = (A - k * x) / (1 - k)` and `1 - buyerMean x k`;
* `Extremal.buyerWeight`, `Extremal.sellerWeight`, `Extremal.buyerAtom`, `Extremal.sellerAtom`:
  the weights and indicators of the multiplier argument of
  `Auctions.Partnership.Extremal.Dual`;
* `Extremal.integral_buyerWeight`: `E[v₀ ; v₀ < 1] = k * (A - x) / (1 - k)`;
* `Extremal.integral_buyerAtom`, `Extremal.integral_sellerAtom`: `P(v₀ = 1) = P(v₁ = 0) = A`.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

/-- The weight `v ↦ v * 1{v < 1}` of partner `0`'s valuation in the multiplier argument. -/
noncomputable def buyerWeight (t : ℝ) : ℝ :=
  if t < 1 then t else 0

/-- The weight `v ↦ (1 - v) * 1{0 < v}` of partner `1`'s valuation in the multiplier
argument. -/
noncomputable def sellerWeight (t : ℝ) : ℝ :=
  if 0 < t then 1 - t else 0

/-- The indicator of partner `0`'s atom `v = 1`. -/
noncomputable def buyerAtom (t : ℝ) : ℝ :=
  if t = 1 then 1 else 0

/-- The indicator of partner `1`'s atom `v = 0`. -/
noncomputable def sellerAtom (t : ℝ) : ℝ :=
  if t = 0 then 1 else 0

theorem measurable_buyerWeight : Measurable buyerWeight :=
  Measurable.ite measurableSet_Iio measurable_id measurable_const

theorem measurable_sellerWeight : Measurable sellerWeight :=
  Measurable.ite measurableSet_Ioi (measurable_const.sub measurable_id) measurable_const

theorem measurable_buyerAtom : Measurable buyerAtom :=
  Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const

theorem measurable_sellerAtom : Measurable sellerAtom :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

/-- `|w₀(t)| ≤ 1` for `0 ≤ t`. -/
theorem abs_buyerWeight_le_one {t : ℝ} (ht : 0 ≤ t) : |buyerWeight t| ≤ 1 := by
  unfold buyerWeight
  split_ifs with h
  · rw [abs_of_nonneg ht]
    exact h.le
  · simp

/-- `|w₁(t)| ≤ 1` for `t ≤ 1`. -/
theorem abs_sellerWeight_le_one {t : ℝ} (ht : t ≤ 1) : |sellerWeight t| ≤ 1 := by
  unfold sellerWeight
  split_ifs with h
  · rw [abs_le]
    constructor <;> linarith
  · simp

theorem abs_buyerAtom_le_one (t : ℝ) : |buyerAtom t| ≤ 1 := by
  unfold buyerAtom
  split_ifs <;> simp

theorem abs_sellerAtom_le_one (t : ℝ) : |sellerAtom t| ≤ 1 := by
  unfold sellerAtom
  split_ifs <;> simp

variable {x k : ℝ}

/-- A bounded measurable function is integrable for partner `0`'s law. -/
theorem integrable_buyerMeasure (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ t, |g t| ≤ C) : Integrable g (buyerMeasure x k) :=
  haveI := isProbabilityMeasure_buyerMeasure hx hx1 hk
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hC t)

/-- `∫ t in Ioo x 1, t * density x k t = k * (x ^ k - x) / (1 - k)`.

Proof sketch.  On `Ioo x 1`, `t * density x k t = k * x ^ k * t ^ (-k)`
(`Real.rpow_add`/`Real.rpow_sub_one` for `t > 0`; `setIntegral_congr_fun measurableSet_Ioo`).
Then `integral_Ioc_eq_integral_Ioo`, `intervalIntegral.integral_of_le`, `integral_rpow` (exponent
`-k > -1`): `∫ t in x..1, t ^ (-k) = (1 - x ^ (1 - k)) / (1 - k)`; finally
`x ^ k * x ^ (1 - k) = x` (`Real.rpow_add hx`, `Real.rpow_one`), `field_simp`, `ring`. -/
theorem integral_mul_density (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) (hk1 : k < 1) :
    ∫ t in Ioo x 1, t * density x k t = k * (x ^ k - x) / (1 - k) := by
  sorry

/-- The mean of partner `0`'s law is `buyerMean x k = (x ^ k - k * x) / (1 - k)`.

Proof sketch.  `ValueLaw.mean` is `∫ u, u ∂buyerMeasure x k`.  The identity is integrable
(`Integrable.of_bound` with the bound `1` almost everywhere, from
`(buyerLaw hx hx1 hk).ae_mem_Icc`), so `integral_buyerMeasure` gives
`∫ t in Ioo x 1, t * density x k t + x ^ k * 1`; `integral_mul_density`, unfold `buyerMean`,
`field_simp`, `ring`. -/
theorem mean_buyerLaw (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) (hk1 : k < 1) :
    (buyerLaw hx hx1 hk).mean = buyerMean x k := by
  sorry

/-- The mean of partner `1`'s law is `1 - buyerMean x k`.

Proof sketch.  `integral_sellerMeasure` turns the mean into `∫ v, (1 - v) ∂buyerMeasure x k`;
`integral_sub` (constant and identity integrable as in `mean_buyerLaw`), `integral_const`,
`probReal_univ`, and `mean_buyerLaw`. -/
theorem mean_sellerLaw (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) (hk1 : k < 1) :
    (sellerLaw hx hx1 hk).mean = 1 - buyerMean x k := by
  sorry

/-- `E[v₀ ; v₀ < 1] = k * (x ^ k - x) / (1 - k)`.

Proof sketch.  `integral_buyerMeasure` for `buyerWeight` (measurable by
`Measurable.ite measurableSet_Iio`, and `|buyerWeight t| ≤ 1` for `t ∈ Icc x 1`, so integrable by
`Integrable.of_bound` with `(buyerLaw hx hx1 hk).ae_mem_Icc`).  On `Ioo x 1` the condition holds
(`if_pos`), and `buyerWeight 1 = 0` (`if_neg`); `integral_mul_density`. -/
theorem integral_buyerWeight (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) (hk1 : k < 1) :
    ∫ t, buyerWeight t ∂buyerMeasure x k = k * (x ^ k - x) / (1 - k) := by
  sorry

/-- `P(v₀ = 1) = x ^ k`.

Proof sketch.  `integral_buyerMeasure` with `integrable_buyerMeasure` (bound `1`,
`Measurable.ite (measurableSet_singleton 1)`): on `Ioo x 1` the function vanishes (`t ≠ 1`), so
the set integral is `0` (`setIntegral_congr_fun measurableSet_Ioo`, `integral_zero`), and the
atom contributes `x ^ k * 1`. -/
theorem integral_buyerAtom (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) :
    ∫ t, buyerAtom t ∂buyerMeasure x k = x ^ k := by
  sorry

/-- `P(v₁ = 0) = x ^ k`.

Proof sketch.  `integral_sellerMeasure`, then `1 - v = 0 ↔ v = 1` (`sub_eq_zero`, `eq_comm`;
`integral_congr_ae` or `simp only`), and `integral_buyerAtom`. -/
theorem integral_sellerAtom (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) :
    ∫ t, sellerAtom t ∂sellerMeasure x k = x ^ k := by
  sorry

/-- `E[1 - v₁ ; v₁ > 0] = k * (x ^ k - x) / (1 - k)`: the mirror image of
`integral_buyerWeight`.

Proof sketch.  `integral_sellerMeasure`; `0 < 1 - v ↔ v < 1` and `1 - (1 - v) = v`
(`sub_pos`, `sub_sub_cancel`), then `integral_buyerWeight`. -/
theorem integral_sellerWeight (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) (hk1 : k < 1) :
    ∫ t, sellerWeight t ∂sellerMeasure x k = k * (x ^ k - x) / (1 - k) := by
  sorry

/-- Sanity check: the difference of the two means is `meanGap x k`. -/
example (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) (hk1 : k < 1) :
    (buyerLaw hx hx1 hk).mean - (sellerLaw hx hx1 hk).mean = meanGap x k := by
  rw [mean_buyerLaw hx hx1 hk hk1, mean_sellerLaw hx hx1 hk hk1, meanGap]
  ring

end Extremal

end Auctions
