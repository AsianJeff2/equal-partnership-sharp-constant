/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Examples.UniformLinearStrategies

/-!
# Example: the buyer's best response in the uniform double auction

The expected payoff of every real bid of a buyer of value `v` against the seller's linear
strategy `ask`, in the three regimes "never trade" (`b < 1 / 4`), "interior" and "always trade"
(`11 / 12 < b`).  It is at most `(max (v - 1 / 4) 0) ^ 2 / 2`, with equality at `bid v`.

All integrals are one-dimensional integrals of polynomials of degree one.
-/

open MeasureTheory Set

namespace Auctions

namespace BilateralTrade

namespace Uniform

open DoubleAuction

/-- The integral of the affine function `w ↦ c - w / 3` over `0..z`. -/
private theorem integral_affine (c z : ℝ) :
    ∫ w in (0 : ℝ)..z, (c - w / 3) = c * z - z ^ 2 / 6 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_id.div_const 3), intervalIntegral.integral_const,
    intervalIntegral.integral_div, integral_id]
  simp only [smul_eq_mul, sub_zero]
  ring

/-- The payoff of a buyer against the linear ask, as an affine function of the cost. -/
private theorem payoff_affine (v b w : ℝ) :
    v - (ask w + b) / 2 = (v - b / 2 - 1 / 8) - w / 3 := by
  unfold ask; ring

/-- A bid below every ask never trades.

Proof sketch. `ValueDistribution.integral_uniform_law`; for `w ∈ [0, 1]`,
`b < 1 / 4 ≤ ask w`, so `buyerPayoff v (ask w) b = 0` (`if_neg`);
`intervalIntegral.integral_congr` and `intervalIntegral.integral_zero`. -/
theorem integral_buyerPayoff_of_lt (v : ℝ) {b : ℝ} (hb : b < 1 / 4) :
    ∫ w, buyerPayoff v (ask w) b ∂U.law = 0 := by
  rw [ValueDistribution.integral_uniform_law]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro w hw
  rw [uIcc_of_le zero_le_one] at hw
  have : b < ask w := by unfold ask; linarith [hw.1]
  simp [buyerPayoff, not_le.mpr this]

/-- The expected payoff of an interior bid, in terms of the highest cost `z` that it trades
with.

Proof sketch. `ValueDistribution.integral_uniform_law`.  For every `w`,
`ask w ≤ b ↔ w ≤ 3 / 2 * (b - 1 / 4)` (unfold `ask`; `linarith`), so the integrand is
`if w ≤ z then v - (ask w + b) / 2 else 0` with `z = 3 / 2 * (b - 1 / 4) ∈ Icc 0 1` (from
`hb`).  `integral_ite_le` (the function `w ↦ v - (ask w + b) / 2` is continuous, hence
interval integrable), then the integral of the affine function by
`intervalIntegral.integral_sub`, `integral_id`, `intervalIntegral.integral_const` (or
`simp`/`norm_num` with `integral_comp`-free rewriting `v - (ask w + b) / 2 =
(v - b / 2 - 1 / 8) - w / 3`); `ring`. -/
theorem integral_buyerPayoff_of_mem (v : ℝ) {b : ℝ} (hb : b ∈ Icc (1 / 4 : ℝ) (11 / 12)) :
    ∫ w, buyerPayoff v (ask w) b ∂U.law =
      3 / 2 * (b - 1 / 4) * (v - 1 / 4) - (3 / 2 * (b - 1 / 4)) ^ 2 / 2 := by
  rw [ValueDistribution.integral_uniform_law]
  set z := 3 / 2 * (b - 1 / 4) with hz
  have hiff : ∀ w, ask w ≤ b ↔ w ≤ z := fun w => by
    unfold ask; rw [hz]; constructor <;> intro h <;> linarith
  have hzI : z ∈ Icc (0 : ℝ) 1 := by rw [hz]; constructor <;> linarith [hb.1, hb.2]
  simp only [buyerPayoff, hiff, payoff_affine]
  rw [integral_ite_le ((by fun_prop : Continuous _).intervalIntegrable _ _) hzI, integral_affine]
  ring

/-- A bid above every ask always trades.

Proof sketch. `ValueDistribution.integral_uniform_law`; for `w ∈ [0, 1]`,
`ask w ≤ 11 / 12 < b`, so the integrand is `v - (ask w + b) / 2 = (v - b / 2 - 1 / 8) - w / 3`
(`intervalIntegral.integral_congr`); integrate with `intervalIntegral.integral_sub`,
`intervalIntegral.integral_const`, `integral_id`; `ring`/`norm_num`. -/
theorem integral_buyerPayoff_of_gt (v : ℝ) {b : ℝ} (hb : 11 / 12 < b) :
    ∫ w, buyerPayoff v (ask w) b ∂U.law = v - b / 2 - 7 / 24 := by
  rw [ValueDistribution.integral_uniform_law]
  rw [intervalIntegral.integral_congr (g := fun w => (v - b / 2 - 1 / 8) - w / 3),
    integral_affine]
  · ring
  intro w hw
  rw [uIcc_of_le zero_le_one] at hw
  have : ask w ≤ b := by unfold ask; linarith [hw.2]
  simp only [buyerPayoff, this, ite_true, payoff_affine]

/-- **No bid gives a buyer of value `v` more than `(max (v - 1 / 4) 0) ^ 2 / 2`.**

Proof sketch. Let `m = max (v - 1 / 4) 0`, so `0 ≤ m` and `v - 1 / 4 ≤ m`.  Three cases on `b`.
`b < 1 / 4`: the payoff is `0 ≤ m ^ 2 / 2`.  `b ∈ Icc (1 / 4) (11 / 12)`: with
`z = 3 / 2 * (b - 1 / 4) ≥ 0` the payoff is `z * (v - 1 / 4) - z ^ 2 / 2 ≤ z * m - z ^ 2 / 2 ≤
m ^ 2 / 2` (`nlinarith [sq_nonneg (z - m)]`).  `11 / 12 < b`: the payoff is below
`v - 3 / 4 = (v - 1 / 4) - 1 / 2 ≤ m - 1 / 2 ≤ m ^ 2 / 2` (`nlinarith [sq_nonneg (m - 1)]`). -/
theorem integral_buyerPayoff_le {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (b : ℝ) :
    ∫ w, buyerPayoff v (ask w) b ∂U.law ≤ max (v - 1 / 4) 0 ^ 2 / 2 := by
  set m := max (v - 1 / 4) 0
  have hm0 : 0 ≤ m := le_max_right _ _
  have hvm : v - 1 / 4 ≤ m := le_max_left _ _
  rcases lt_or_ge b (1 / 4) with h1 | h1
  · rw [integral_buyerPayoff_of_lt v h1]; positivity
  rcases le_or_gt b (11 / 12) with h2 | h2
  · rw [integral_buyerPayoff_of_mem v ⟨h1, h2⟩]
    have hz : 0 ≤ 3 / 2 * (b - 1 / 4) := by linarith
    nlinarith [sq_nonneg (3 / 2 * (b - 1 / 4) - m), mul_le_mul_of_nonneg_left hvm hz]
  · rw [integral_buyerPayoff_of_gt v h2]
    nlinarith [sq_nonneg (m - 1)]

/-- **The linear bid attains the bound.**

Proof sketch. If `v < 1 / 4` then `bid v < 1 / 4` (unfold `bid`), `integral_buyerPayoff_of_lt`
and `max_eq_right`.  Otherwise `bid v ∈ Icc (1 / 4) (11 / 12)` (from `hv`),
`integral_buyerPayoff_of_mem`, `3 / 2 * (bid v - 1 / 4) = v - 1 / 4` (`ring`), `max_eq_left`;
`ring`. -/
theorem integral_buyerPayoff_bid {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∫ w, buyerPayoff v (ask w) (bid v) ∂U.law = max (v - 1 / 4) 0 ^ 2 / 2 := by
  rcases lt_or_ge v (1 / 4) with h | h
  · have hb : bid v < 1 / 4 := by unfold bid; linarith [hv.1]
    rw [integral_buyerPayoff_of_lt v hb, max_eq_right (by linarith)]
    ring
  · have hb : bid v ∈ Icc (1 / 4 : ℝ) (11 / 12) := by
      unfold bid; constructor <;> linarith [hv.2]
    rw [integral_buyerPayoff_of_mem v hb, max_eq_left (by linarith)]
    unfold bid; ring

end Uniform

end BilateralTrade

end Auctions
