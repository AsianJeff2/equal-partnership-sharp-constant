/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Examples.UniformLinearStrategies

/-!
# Example: the seller's best response in the uniform double auction

The expected payoff of every real ask of a seller of cost `v` against the buyer's linear
strategy `bid`, in the three regimes "never trade" (`3 / 4 < s`), "interior" and "always trade"
(`s < 1 / 12`).  It is at most `(max (3 / 4 - v) 0) ^ 2 / 2`, with equality at `ask v`.

All integrals are one-dimensional integrals of polynomials of degree one.
-/

open MeasureTheory Set

namespace Auctions

namespace BilateralTrade

namespace Uniform

open DoubleAuction

/-- An ask above every bid never trades.

Proof sketch. As `integral_buyerPayoff_of_lt` in `Auctions.Examples.UniformBuyerBestResponse`:
for `w ∈ [0, 1]`, `bid w ≤ 3 / 4 < s`. -/
theorem integral_sellerPayoff_of_gt (v : ℝ) {s : ℝ} (hs : 3 / 4 < s) :
    ∫ w, sellerPayoff v s (bid w) ∂U.law = 0 := by
  rw [ValueDistribution.integral_uniform_law]
  have : ∀ w ∈ uIcc (0 : ℝ) 1, sellerPayoff v s (bid w) = 0 := by
    intro w hw
    rw [uIcc_of_le zero_le_one] at hw
    have : bid w < s := by unfold bid; linarith [hw.2]
    unfold sellerPayoff
    split_ifs with h
    · linarith
    · rfl
  rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]

/-- The expected payoff of an interior ask, in terms of the lowest value `y` that it trades
with.

Proof sketch. As `integral_buyerPayoff_of_mem`: `s ≤ bid w ↔ 3 / 2 * (s - 1 / 12) ≤ w`, then
`integral_ite_ge` with `y = 3 / 2 * (s - 1 / 12) ∈ Icc 0 1` and the integral of the affine
function `w ↦ (s + bid w) / 2 - v = (s / 2 + 1 / 24 - v) + w / 3` over `y..1`; `ring`. -/
theorem integral_sellerPayoff_of_mem (v : ℝ) {s : ℝ} (hs : s ∈ Icc (1 / 12 : ℝ) (3 / 4)) :
    ∫ w, sellerPayoff v s (bid w) ∂U.law =
      (1 - 3 / 2 * (s - 1 / 12)) * (3 / 2 * (s - 1 / 12) / 2 + 1 / 4 - v) := by
  rw [ValueDistribution.integral_uniform_law]
  have hy : 3 / 2 * (s - 1 / 12) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have heq : (fun w => sellerPayoff v s (bid w)) = fun w =>
      if 3 / 2 * (s - 1 / 12) ≤ w then (s / 2 + 1 / 24 - v) + w / 3 else 0 := by
    funext w
    unfold sellerPayoff bid
    split_ifs with h₁ h₂ h₂
    · ring
    · exact absurd (by linarith) h₂
    · exact absurd (by linarith) h₁
    · rfl
  have hc : Continuous fun w : ℝ => (s / 2 + 1 / 24 - v) + w / 3 := by fun_prop
  rw [heq, integral_ite_ge (hc.intervalIntegrable 0 1) hy]
  simp only [intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_id.div_const 3), intervalIntegral.integral_const,
    intervalIntegral.integral_div, integral_id, smul_eq_mul]
  ring

/-- An ask below every bid always trades.

Proof sketch. As `integral_buyerPayoff_of_gt`: for `w ∈ [0, 1]`, `s < 1 / 12 ≤ bid w`, and
`∫ w in 0..1, ((s / 2 + 1 / 24 - v) + w / 3) = s / 2 + 5 / 24 - v`. -/
theorem integral_sellerPayoff_of_lt (v : ℝ) {s : ℝ} (hs : s < 1 / 12) :
    ∫ w, sellerPayoff v s (bid w) ∂U.law = s / 2 + 5 / 24 - v := by
  rw [ValueDistribution.integral_uniform_law]
  have : ∀ w ∈ uIcc (0 : ℝ) 1, sellerPayoff v s (bid w) = (s / 2 + 1 / 24 - v) + w / 3 := by
    intro w hw
    rw [uIcc_of_le zero_le_one] at hw
    unfold sellerPayoff bid
    split_ifs with h
    · ring
    · exact absurd (by linarith [hw.1]) h
  rw [intervalIntegral.integral_congr this]
  simp only [intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_id.div_const 3), intervalIntegral.integral_const,
    intervalIntegral.integral_div, integral_id, smul_eq_mul]
  ring

/-- **No ask gives a seller of cost `v` more than `(max (3 / 4 - v) 0) ^ 2 / 2`.**

Proof sketch. Let `m = max (3 / 4 - v) 0`.  `3 / 4 < s`: payoff `0`.
`s ∈ Icc (1 / 12) (3 / 4)`: with `u = 1 - 3 / 2 * (s - 1 / 12) ∈ [0, 1]` the payoff is
`u * (3 / 4 - v) - u ^ 2 / 2 ≤ u * m - u ^ 2 / 2 ≤ m ^ 2 / 2` (`nlinarith [sq_nonneg (u - m)]`).
`s < 1 / 12`: the payoff is below `1 / 4 - v = (3 / 4 - v) - 1 / 2 ≤ m - 1 / 2 ≤ m ^ 2 / 2`. -/
theorem integral_sellerPayoff_le {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    ∫ w, sellerPayoff v s (bid w) ∂U.law ≤ max (3 / 4 - v) 0 ^ 2 / 2 := by
  have hm : 3 / 4 - v ≤ max (3 / 4 - v) 0 := le_max_left _ _
  have hm0 : 0 ≤ max (3 / 4 - v) 0 := le_max_right _ _
  rcases lt_or_ge (3 / 4) s with hs | hs
  · rw [integral_sellerPayoff_of_gt v hs]
    positivity
  rcases lt_or_ge s (1 / 12) with hs' | hs'
  · rw [integral_sellerPayoff_of_lt v hs']
    nlinarith [sq_nonneg (max (3 / 4 - v) 0 - 1)]
  · rw [integral_sellerPayoff_of_mem v ⟨hs', hs⟩]
    set u := 1 - 3 / 2 * (s - 1 / 12) with hu
    have hu0 : 0 ≤ u := by linarith
    have : (1 - 3 / 2 * (s - 1 / 12)) * (3 / 2 * (s - 1 / 12) / 2 + 1 / 4 - v) =
        u * (3 / 4 - v) - u ^ 2 / 2 := by rw [hu]; ring
    rw [this]
    nlinarith [sq_nonneg (u - max (3 / 4 - v) 0), mul_le_mul_of_nonneg_left hm hu0]

/-- **The linear ask attains the bound.**

Proof sketch. If `3 / 4 < v` then `3 / 4 < ask v`, `integral_sellerPayoff_of_gt`,
`max_eq_right`.  Otherwise `ask v ∈ Icc (1 / 12) (3 / 4)`, `integral_sellerPayoff_of_mem`,
`3 / 2 * (ask v - 1 / 12) = v + 1 / 4`, `max_eq_left`; `ring`. -/
theorem integral_sellerPayoff_ask {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∫ w, sellerPayoff v (ask v) (bid w) ∂U.law = max (3 / 4 - v) 0 ^ 2 / 2 := by
  rcases lt_or_ge (3 / 4) v with hv' | hv'
  · rw [integral_sellerPayoff_of_gt v (by unfold ask; linarith), max_eq_right (by linarith)]
    ring
  · have hs : ask v ∈ Icc (1 / 12 : ℝ) (3 / 4) :=
      ⟨by unfold ask; linarith [hv.1], by unfold ask; linarith⟩
    rw [integral_sellerPayoff_of_mem v hs, max_eq_left (by linarith)]
    unfold ask
    ring

end Uniform

end BilateralTrade

end Auctions
