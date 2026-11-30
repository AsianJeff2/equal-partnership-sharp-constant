/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.DoubleAuction
import Auctions.Examples.UniformBilateralTrade

/-!
# Example: the linear strategies in the uniform double auction

Cost and value are uniform on `[0, 1]`.  The seller's linear strategy is
`ask v = 2 / 3 * v + 1 / 4` and the buyer's is `bid v = 2 / 3 * v + 1 / 12` (Chatterjee and
Samuelson 1983).  The ask is at most the bid exactly when the value exceeds the cost by at least
`1 / 4`.

The file also has the two truncation lemmas for integrals over `0..1` that the best-response
computations in `Auctions.Examples.UniformBuyerBestResponse` and
`Auctions.Examples.UniformSellerBestResponse` use.
-/

open MeasureTheory Set

namespace Auctions

namespace BilateralTrade

namespace Uniform

open DoubleAuction

/-- The seller's linear equilibrium strategy. -/
noncomputable def ask (v : ℝ) : ℝ :=
  2 / 3 * v + 1 / 4

/-- The buyer's linear equilibrium strategy. -/
noncomputable def bid (v : ℝ) : ℝ :=
  2 / 3 * v + 1 / 12

/-- The ask is at most the bid exactly when the value exceeds the cost by at least `1 / 4`. -/
theorem ask_le_bid_iff (v w : ℝ) : ask v ≤ bid w ↔ v + 1 / 4 ≤ w := by
  unfold ask bid
  constructor <;> intro h <;> linarith

/-- The linear strategies are admissible.

Proof sketch. Measurability: `(measurable_const.mul measurable_id).add measurable_const`
(or `Continuous.measurable` with `fun_prop`).  Bounds: on `Icc 0 1`, `|ask v| ≤ 1` and
`|bid v| ≤ 1` by `abs_le` and `constructor <;> linarith` after unfolding. -/
theorem isAdmissible : IsAdmissible U U ask bid where
  measurable_seller := by unfold ask; fun_prop
  measurable_buyer := by unfold bid; fun_prop
  bounded_seller := ⟨1, fun v hv => by
    obtain ⟨h0, h1⟩ := hv
    change (0 : ℝ) ≤ v at h0
    change v ≤ (1 : ℝ) at h1
    unfold ask
    rw [abs_le]
    constructor <;> linarith⟩
  bounded_buyer := ⟨1, fun v hv => by
    obtain ⟨h0, h1⟩ := hv
    change (0 : ℝ) ≤ v at h0
    change v ≤ (1 : ℝ) at h1
    unfold bid
    rw [abs_le]
    constructor <;> linarith⟩

/-- Truncating an integrand above a point `z ∈ [0, 1]`.

Proof sketch. `intervalIntegral.integral_add_adjacent_intervals` splits `0..1` at `z` (both
pieces are interval integrable: on `0..z` the integrand agrees with `h`, on `z..1` it vanishes
almost everywhere).  On `uIoc 0 z = Ioc 0 z` the integrand is `h w`
(`intervalIntegral.integral_congr_ae` or `integral_congr` on `uIcc`), on `Ioc z 1` it is `0`
(`if_neg (not_le.mpr hw.1)`), so the second piece is `intervalIntegral.integral_zero`. -/
theorem integral_ite_le {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 1) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) :
    ∫ w in (0 : ℝ)..1, (if w ≤ z then h w else 0) = ∫ w in (0 : ℝ)..z, h w := by
  have hf : (fun w => if w ≤ z then h w else 0) = (Iic z).indicator h := by
    ext w
    simp [Set.indicator_apply]
  rw [hf, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hz.1,
    setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hz.2]

/-- Truncating an integrand below a point `y ∈ [0, 1]`.

Proof sketch. As `integral_ite_le`: split at `y`; on `Ioc 0 y` the condition `y ≤ w` fails
except at `w = y` (a null set: use `Ioo_ae_eq_Ioc`/`integral_congr_ae` with
`Ioo_ae_eq_Ioc.symm`, or `setIntegral_congr_set`), and on `Ioc y 1` it holds. -/
theorem integral_ite_ge {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 1) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    ∫ w in (0 : ℝ)..1, (if y ≤ w then h w else 0) = ∫ w in y..(1 : ℝ), h w := by
  have hf : (fun w => if y ≤ w then h w else 0) = (Ici y).indicator h := by
    ext w
    simp [Set.indicator_apply]
  have hset : Ioc (0 : ℝ) 1 ∩ Ici y =ᵐ[volume] Ioc y 1 := by
    have := Filter.EventuallyEqSet.inter (Filter.EventuallyEqSet.refl (ae (volume : Measure ℝ)) (Ioc (0 : ℝ) 1))
      (Ioi_ae_eq_Ici (μ := volume) (a := y)).symm
    rwa [Ioc_inter_Ioi, max_eq_right hy.1] at this
  rw [hf, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hy.2,
    setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hset]

end Uniform

end BilateralTrade

end Auctions
