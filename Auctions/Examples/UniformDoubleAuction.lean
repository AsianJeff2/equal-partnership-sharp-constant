/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.Overlap
import Auctions.Examples.UniformBuyerBestResponse
import Auctions.Examples.UniformSellerBestResponse

/-!
# Example: the Chatterjee–Samuelson equilibrium attains the second best

Cost and value are uniform on `[0, 1]`.

* The linear strategies `ask v = 2 / 3 * v + 1 / 4`, `bid v = 2 / 3 * v + 1 / 12` are a Bayesian
  Nash equilibrium of the split-the-difference double auction, against deviations to any real
  number (`Uniform.isBayesNash`).
* The direct mechanism they induce (`Uniform.linearMechanism`) is incentive compatible, interim
  individually rational and budget balanced, trades exactly when the value exceeds the cost by
  at least `1 / 4`, which is `tradeRule U U (1 / 3)`, and has expected gains from trade `9 / 64`.
* The virtual surplus of `tradeRule U U (1 / 3)` is zero, so by Myerson and Satterthwaite's
  Theorem 2 no incentive compatible, individually rational, budget balanced direct mechanism
  has expected gains above `9 / 64` (`Uniform.gains_le`).  The first best would be `1 / 6`.

This is the example of Section 4 of Myerson and Satterthwaite (1983), who give `α = 1 / 3`, the
threshold `1 / 4` and the linear strategies of Chatterjee and Samuelson (1983); the number
`9 / 64` is computed here.

No two-dimensional integral is computed: the virtual surplus is zero because the worst-off
types get zero in the equilibrium, and the gains are the sum of the two agents' expected
utilities.
-/

open MeasureTheory Set

namespace Auctions

namespace BilateralTrade

namespace Uniform

open DoubleAuction

/-- **Headline** (Chatterjee and Samuelson 1983).  With cost and value uniform on `[0, 1]`, the
linear strategies `ask v = 2 / 3 * v + 1 / 4` and `bid v = 2 / 3 * v + 1 / 12` are a Bayesian
Nash equilibrium of the split-the-difference double auction: no type gains by deviating to any
real ask or bid.

Proof sketch. `integral_sellerPayoff_le` with `integral_sellerPayoff_ask`, and
`integral_buyerPayoff_le` with `integral_buyerPayoff_bid`. -/
theorem isBayesNash : IsBayesNash U U ask bid where
  seller _ hv s := (integral_sellerPayoff_le hv s).trans_eq (integral_sellerPayoff_ask hv).symm
  buyer _ hv b := (integral_buyerPayoff_le hv b).trans_eq (integral_buyerPayoff_bid hv).symm

/-- The direct mechanism induced by the linear equilibrium of the double auction. -/
noncomputable def linearMechanism : Mechanism (env U U) :=
  mechanism isAdmissible

theorem isBIC_linearMechanism : linearMechanism.IsBIC :=
  isBayesNash.isBIC isAdmissible

theorem isIR_linearMechanism : linearMechanism.IsIR :=
  isBayesNash.isIR isAdmissible

theorem isBudgetBalanced_linearMechanism : linearMechanism.IsBudgetBalanced :=
  isBudgetBalanced_mechanism isAdmissible

/-- The equilibrium trades exactly when the value exceeds the cost by at least `1 / 4`. -/
theorem alloc_linearMechanism_eq_one_iff (θ : Fin 2 → ℝ) :
    linearMechanism.alloc θ = 1 ↔ θ 0 + 1 / 4 ≤ θ 1 := by
  rw [← ask_le_bid_iff]
  simp only [linearMechanism, alloc_mechanism, DoubleAuction.alloc]
  split_ifs with h <;> simp [h]

/-- On the type box the equilibrium trade rule is `tradeRule U U (1 / 3)`.

Proof sketch. Both sides are `1` or `0` (`DoubleAuction.alloc` and `tradeRule` are `ite`s), and
they are `1` under the same condition by `alloc_linearMechanism_eq_one_iff` and
`tradeRule_third_eq_one_iff hθ`; `by_cases h : θ 0 + 1 / 4 ≤ θ 1` and rewrite each side
(`tradeRule_of_mem`/`tradeRule_of_notMem`, `if_pos`/`if_neg` after `ask_le_bid_iff`). -/
theorem alloc_linearMechanism {θ : Fin 2 → ℝ} (hθ : θ ∈ (env U U).typeBox) :
    linearMechanism.alloc θ = tradeRule U U (1 / 3) θ := by
  by_cases h : θ 0 + 1 / 4 ≤ θ 1
  · rw [(alloc_linearMechanism_eq_one_iff θ).mpr h, (tradeRule_third_eq_one_iff hθ).mpr h]
  · have hn : ¬ ask (θ 0) ≤ bid (θ 1) := by rwa [ask_le_bid_iff]
    have ht : θ ∉ tradeSet U U (1 / 3) := fun hm =>
      h ((tradeRule_third_eq_one_iff hθ).mp (tradeRule_of_mem hm))
    rw [tradeRule_of_notMem ht]
    simp [linearMechanism, DoubleAuction.alloc, hn]

/-- The equilibrium utility of a seller of cost `v`. -/
theorem truthfulUtility_linearMechanism_zero {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    linearMechanism.truthfulUtility 0 v = max (3 / 4 - v) 0 ^ 2 / 2 := by
  rw [Mechanism.truthfulUtility, linearMechanism, interimUtility_mechanism_zero]
  exact integral_sellerPayoff_ask hv

/-- The equilibrium utility of a buyer of value `v`. -/
theorem truthfulUtility_linearMechanism_one {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    linearMechanism.truthfulUtility 1 v = max (v - 1 / 4) 0 ^ 2 / 2 := by
  rw [Mechanism.truthfulUtility, linearMechanism, interimUtility_mechanism_one]
  exact integral_buyerPayoff_bid hv

/-- **With uniform types, `tradeRule U U (1 / 3)` has zero virtual surplus.**

Proof sketch. By `virtualSurplus_congr` and `alloc_linearMechanism` (almost every profile is in
the type box: `(env U U).ae_mem_typeBox`), the virtual surplus is that of
`linearMechanism.alloc`.  By `virtualSurplus_eq_of_isBudgetBalanced U U isBIC_linearMechanism
isBudgetBalanced_linearMechanism` it is the sum of the utilities of the seller of cost `1` and
the buyer of value `0`, which are `0` by `truthfulUtility_linearMechanism_zero`,
`truthfulUtility_linearMechanism_one` and `norm_num` (`max_eq_right`). -/
theorem virtualSurplus_tradeRule_third : virtualSurplus U U (tradeRule U U (1 / 3)) = 0 := by
  rw [← virtualSurplus_congr U U ((env U U).ae_mem_typeBox.mono fun θ hθ =>
      alloc_linearMechanism hθ),
    virtualSurplus_eq_of_isBudgetBalanced U U isBIC_linearMechanism
      isBudgetBalanced_linearMechanism, show U.hi = 1 from rfl, show U.lo = 0 from rfl,
    truthfulUtility_linearMechanism_zero (by norm_num), truthfulUtility_linearMechanism_one
      (by norm_num)]
  norm_num

/-- The integral of the seller's equilibrium utility.

Proof sketch. Split `0..1` at `3 / 4` (`intervalIntegral.integral_add_adjacent_intervals`).  On
`[0, 3 / 4]` the integrand is `(3 / 4 - t) ^ 2 / 2` (`max_eq_left`), with antiderivative
`-(3 / 4 - t) ^ 3 / 6` (`intervalIntegral.integral_eq_sub_of_hasDerivAt`, or expand the square
and use `integral_pow`, `integral_id`); on `[3 / 4, 1]` it is `0` (`max_eq_right`). -/
theorem integral_max_sub_sq :
    ∫ t in (0 : ℝ)..1, max (3 / 4 - t) 0 ^ 2 / 2 = 9 / 128 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => max (3 / 4 - t) 0 ^ 2 / 2) volume a b :=
    fun a b => (by fun_prop : Continuous fun t : ℝ => max (3 / 4 - t) 0 ^ 2 / 2).intervalIntegrable
      a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 3 / 4) (hint _ _) (hint _ _)]
  have h1 : ∫ t in (0 : ℝ)..3 / 4, max (3 / 4 - t) 0 ^ 2 / 2 =
      ∫ t in (0 : ℝ)..3 / 4, (3 / 4 - t) ^ 2 / 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [max_eq_left (sub_nonneg.mpr ht.2)]
  have h2 : ∫ t in (3 / 4 : ℝ)..1, max (3 / 4 - t) 0 ^ 2 / 2 = ∫ t in (3 / 4 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [max_eq_right (sub_nonpos.mpr ht.1)]
    norm_num
  have h3 : ∫ t in (0 : ℝ)..3 / 4, (3 / 4 - t) ^ 2 / 2 = 9 / 128 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -(3 / 4 - t) ^ 3 / 6)
      (fun t _ => by
        refine ((((hasDerivAt_id' t).const_sub (3 / 4 : ℝ)).pow 3).neg.div_const 6).congr_deriv ?_
        norm_num
        ring)
      ((by fun_prop : Continuous fun t : ℝ => (3 / 4 - t) ^ 2 / 2).intervalIntegrable _ _)]
    norm_num
  rw [h1, h2, h3, intervalIntegral.integral_zero, add_zero]

/-- The integral of the buyer's equilibrium utility.

Proof sketch. As `integral_max_sub_sq`, splitting at `1 / 4`. -/
theorem integral_max_sub_sq' :
    ∫ t in (0 : ℝ)..1, max (t - 1 / 4) 0 ^ 2 / 2 = 9 / 128 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => max (t - 1 / 4) 0 ^ 2 / 2) volume a b :=
    fun a b => (by fun_prop : Continuous fun t : ℝ => max (t - 1 / 4) 0 ^ 2 / 2).intervalIntegrable
      a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 4) (hint _ _) (hint _ _)]
  have h1 : ∫ t in (0 : ℝ)..1 / 4, max (t - 1 / 4) 0 ^ 2 / 2 = ∫ t in (0 : ℝ)..1 / 4, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [max_eq_right (sub_nonpos.mpr ht.2)]
    norm_num
  have h2 : ∫ t in (1 / 4 : ℝ)..1, max (t - 1 / 4) 0 ^ 2 / 2 =
      ∫ t in (1 / 4 : ℝ)..1, (t - 1 / 4) ^ 2 / 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [max_eq_left (sub_nonneg.mpr ht.1)]
  have h3 : ∫ t in (1 / 4 : ℝ)..1, (t - 1 / 4) ^ 2 / 2 = 9 / 128 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => (t - 1 / 4) ^ 3 / 6)
      (fun t _ => by
        refine ((((hasDerivAt_id' t).sub_const (1 / 4 : ℝ)).pow 3).div_const 6).congr_deriv ?_
        norm_num
        ring)
      ((by fun_prop : Continuous fun t : ℝ => (t - 1 / 4) ^ 2 / 2).intervalIntegrable _ _)]
    norm_num
  rw [h1, h2, h3, intervalIntegral.integral_zero, zero_add]

/-- **The linear equilibrium of the double auction has expected gains from trade `9 / 64`.**

Proof sketch. `gains_eq_of_isBudgetBalanced U U isBudgetBalanced_linearMechanism` gives the sum
of the two expected utilities.  Each is an integral over `U.law`; rewrite the integrand on
`Icc 0 1` with `truthfulUtility_linearMechanism_zero`/`_one` (`integral_congr_ae` with
`U.ae_mem_Icc`), then `ValueDistribution.integral_uniform_law`, `integral_max_sub_sq` and
`integral_max_sub_sq'`; `norm_num`. -/
theorem gains_linearMechanism : gains U U linearMechanism.alloc = 9 / 64 := by
  rw [gains_eq_of_isBudgetBalanced U U isBudgetBalanced_linearMechanism,
    integral_congr_ae (U.ae_mem_Icc.mono fun t ht => truthfulUtility_linearMechanism_zero ht),
    integral_congr_ae (U.ae_mem_Icc.mono fun t ht => truthfulUtility_linearMechanism_one ht),
    ValueDistribution.integral_uniform_law, ValueDistribution.integral_uniform_law,
    integral_max_sub_sq, integral_max_sub_sq']
  norm_num

/-- **Headline**.  With cost and value uniform on `[0, 1]`, trading exactly when the value
exceeds the cost by at least `1 / 4` yields expected gains from trade `9 / 64`.

Proof sketch. `gains_congr` with `alloc_linearMechanism` on the type box
(`(env U U).ae_mem_typeBox`), then `gains_linearMechanism`. -/
theorem gains_tradeRule_third : gains U U (tradeRule U U (1 / 3)) = 9 / 64 := by
  rw [← gains_linearMechanism]
  exact gains_congr U U ((env U U).ae_mem_typeBox.mono fun θ hθ => (alloc_linearMechanism hθ).symm)

/-- **Headline** (the example in Myerson and Satterthwaite 1983, Section 4).  With cost and
value uniform on `[0, 1]`, no incentive compatible, interim individually rational, ex post
budget balanced direct mechanism has expected gains from trade above `9 / 64`.  The paper gives
`α = 1 / 3` and the threshold `1 / 4`; the value `9 / 64` is computed here
(`gains_tradeRule_third`).

Proof sketch. `gains_le_of_virtualSurplus_eq_zero` at `α = 1 / 3` with
`virtualSurplus_tradeRule_third`, then `gains_tradeRule_third`. -/
theorem gains_le {M : Mechanism (env U U)} (hBIC : M.IsBIC) (hIR : M.IsIR)
    (hBB : M.IsBudgetBalanced) : gains U U M.alloc ≤ 9 / 64 := by
  rw [← gains_tradeRule_third]
  exact gains_le_of_virtualSurplus_eq_zero U U ⟨by norm_num, by norm_num⟩
    virtualSurplus_tradeRule_third hBIC hIR hBB

/-- **Headline**.  The linear equilibrium of the split-the-difference double auction implements
the second best: its direct mechanism is incentive compatible, interim individually rational
and budget balanced, its trade rule is `tradeRule U U (1 / 3)` on the type box, and its expected
gains from trade `9 / 64` are the largest among all incentive compatible, individually rational,
budget balanced direct mechanisms.

The comparison is with direct mechanisms.  That this covers the equilibria of every bargaining
game (the revelation principle) is not formalized in general; `DoubleAuction.IsBayesNash.isBIC`
and `DoubleAuction.IsBayesNash.isIR` are that step for the double auction. -/
theorem linearMechanism_isSecondBest :
    linearMechanism.IsBIC ∧ linearMechanism.IsIR ∧ linearMechanism.IsBudgetBalanced ∧
      (∀ θ ∈ (env U U).typeBox, linearMechanism.alloc θ = tradeRule U U (1 / 3) θ) ∧
      gains U U linearMechanism.alloc = 9 / 64 ∧
      ∀ M : Mechanism (env U U), M.IsBIC → M.IsIR → M.IsBudgetBalanced →
        gains U U M.alloc ≤ gains U U linearMechanism.alloc :=
  ⟨isBIC_linearMechanism, isIR_linearMechanism, isBudgetBalanced_linearMechanism,
    fun _ hθ => alloc_linearMechanism hθ, gains_linearMechanism, fun _ hBIC hIR hBB =>
      (gains_le hBIC hIR hBB).trans_eq gains_linearMechanism.symm⟩

end Uniform

end BilateralTrade

end Auctions
