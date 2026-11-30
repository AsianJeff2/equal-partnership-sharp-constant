/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.SymmetricAuction.FirstPriceEquilibrium
import Auctions.SymmetricAuction.Independent
import Auctions.SymmetricAuction.SecondPrice
import Auctions.SymmetricAuction.StrictRanking

/-!
# An affiliated example: the density `1 + x * y` on the unit square

The density `h x y = 1 + x * y` on `[0, 1]²` is continuous, positive, symmetric and strictly
affiliated:
`(1 + x y) (1 + x' y') - (1 + x y') (1 + x' y) = (x' - x) (y' - y)`.  With the private value
`v x y = x` every hypothesis of the theory holds, so the hypotheses are jointly satisfiable and
all headline theorems apply; in particular the revenue ranking is strict.

Closed forms (the first three are stated below, the others in
`Auctions.Examples.AffiliatedClosedForm`): `cum x y = y + x * y ^ 2 / 2`, `marginal x = 1 + x / 2`,
second-price payment `(x ^ 2 / 2 + x ^ 4 / 3) / (1 + x / 2)`; diagonal reverse hazard rate
`(1 + t ^ 2) / (t + t ^ 3 / 2)`, `L(y | x) = y √(2 + y²) / (x √(2 + x²))`, and
`b₁ x = x - ((2 + x²) ^ (3/2) - 2 √2) / (3 x √(2 + x²))`, so that at `x = 1` the first-price
payment is `b₁ 1 = 2 √6 / 9 ≈ 0.5443` against the second-price payment
`(5 / 6) / (3 / 2) = 5 / 9 ≈ 0.5556`.

The constant density `1` is the independent benchmark, where the two payments coincide.  The
density `2 * y` is the reduced form of three bidders with independent uniform signals; it
vanishes at `y = 0` and shows that the theory covers more than two bidders.
-/

open Set Function MeasureTheory intervalIntegral

namespace Auctions

namespace SymmetricAuction

namespace Example

/-- The density `1 + x * y` on the unit square. -/
noncomputable def density : SignalDensity where
  hi := 1
  hi_pos := one_pos
  pdf x y := 1 + x * y
  continuousOn_pdf := (show Continuous (fun p : ℝ × ℝ => 1 + p.1 * p.2) by fun_prop).continuousOn
  pdf_pos := fun x hx y hy => by have := mul_nonneg hx.1 hy.1.le; linarith

/-- The private value `v x y = x`. -/
def value : SignalValue density.hi where
  toFun x _ := x
  continuousOn' := continuous_fst.continuousOn
  monotoneOn_left' := fun _ _ _ _ _ _ hab => hab
  monotoneOn_right' := fun _ _ _ _ _ _ _ => le_rfl
  map_zero' := rfl

@[simp] theorem density_hi : density.hi = 1 := rfl

@[simp] theorem density_pdf (x y : ℝ) : density.pdf x y = 1 + x * y := rfl

@[simp] theorem value_apply (x y : ℝ) : value x y = x := rfl

/-- The density `1 + x * y` is strictly affiliated. -/
theorem density_isStrictlyAffiliated : density.IsStrictlyAffiliated := by
  intro x _ x' _ y _ y' _ hxx hyy
  simp only [density_pdf]
  nlinarith [mul_pos (sub_pos.2 hxx) (sub_pos.2 hyy)]

theorem density_isAffiliated : density.IsAffiliated :=
  density_isStrictlyAffiliated.isAffiliated

/-- The density `1 + x * y` is symmetric: with two bidders, both face the same problem. -/
theorem density_isSymmetric : density.IsSymmetric := fun x _ y _ => by
  simp only [density_pdf, mul_comm]

theorem value_isStrictMono : value.IsStrictMono := fun _ _ _ _ _ _ hab => hab

/-- `cum x y = y + x * y ^ 2 / 2`.  Proof: `SignalDensity.cum`, `density_pdf`,
`intervalIntegral.integral_add`, `integral_const`, `intervalIntegral.integral_const_mul`,
`integral_id` (or `simp` then `ring`). -/
theorem cum_eq (x y : ℝ) : density.cum x y = y + x * y ^ 2 / 2 := by
  simp only [SignalDensity.cum, density_pdf]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegrable_id.const_mul x), intervalIntegral.integral_const_mul, integral_id]
  simp; ring

theorem marginal_eq (x : ℝ) : density.marginal x = 1 + x / 2 := by
  rw [← SignalDensity.cum_hi, cum_eq]; simp

/-- The second-price payment of type `x` is `(x ^ 2 / 2 + x ^ 4 / 3) / (1 + x / 2)`.  Proof:
unfold `secondPricePayment`, `SignalDensity.condPdf`, `marginal_eq`; pull out the division
(`intervalIntegral.integral_div` after `mul_div_assoc`), and
`∫ y in 0..x, y * (1 + x * y) = x ^ 2 / 2 + x ^ 4 / 3` (`integral_pow`, `simp`, `ring`). -/
theorem secondPricePayment_eq (x : ℝ) :
    secondPricePayment density value x = (x ^ 2 / 2 + x ^ 4 / 3) / (1 + x / 2) := by
  have hint : ∫ y in (0:ℝ)..x, y * (1 + x * y) = x ^ 2 / 2 + x ^ 4 / 3 := by
    have : (fun y : ℝ => y * (1 + x * y)) = fun y => y + x * y ^ 2 := by ext y; ring
    rw [this, intervalIntegral.integral_add intervalIntegrable_id
      ((continuous_pow 2).intervalIntegrable _ _ |>.const_mul x),
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    ring
  simp only [secondPricePayment, SignalDensity.condPdf, marginal_eq, density_pdf, value_apply,
    mul_div_assoc', intervalIntegral.integral_div, hint]

/-- **Headline** (example).  For the density `1 + x * y` and the value `v x y = x`, bidding the
own signal is an equilibrium of the second-price auction. -/
theorem isEquilibrium_secondPrice :
    IsEquilibrium 1 (secondPricePayoff density value) value.diag :=
  SymmetricAuction.isEquilibrium_secondPrice value_isStrictMono

/-- **Headline** (example).  For the density `1 + x * y` and the value `v x y = x`, the
Milgrom–Weber strategy is an equilibrium of the first-price auction. -/
theorem isEquilibrium_firstPrice :
    IsEquilibrium 1 (firstPricePayoff density value) (firstPriceBid density value) :=
  SymmetricAuction.isEquilibrium_firstPrice density_isAffiliated value_isStrictMono

/-- **Headline** (example).  For the density `1 + x * y` and the value `v x y = x`, every type
`x ∈ (0, 1]` pays strictly more in expectation in the second-price auction. -/
theorem firstPricePayment_lt_secondPricePayment {x : ℝ} (hx : x ∈ Ioc 0 1) :
    firstPricePayment density value x < secondPricePayment density value x :=
  SymmetricAuction.firstPricePayment_lt_secondPricePayment density_isStrictlyAffiliated
    value_isStrictMono hx

/-- **Headline** (example).  For the density `1 + x * y` and the value `v x y = x`, the
second-price auction has strictly higher expected revenue. -/
theorem firstPriceRevenue_lt_secondPriceRevenue :
    firstPriceRevenue density value < secondPriceRevenue density value :=
  SymmetricAuction.firstPriceRevenue_lt_secondPriceRevenue density_isStrictlyAffiliated
    value_isStrictMono

/-! ### The independent benchmark -/

/-- The uniform density on the unit square: independent signals. -/
noncomputable def uniformDensity : SignalDensity where
  hi := 1
  hi_pos := one_pos
  pdf _ _ := 1
  continuousOn_pdf := continuous_const.continuousOn
  pdf_pos := fun _ _ _ _ => one_pos

theorem uniformDensity_isProduct : uniformDensity.IsProduct :=
  ⟨fun _ => 1, fun _ => 1, fun _ _ _ _ => (one_mul 1).symm⟩

/-- The private value `v x y = x` over the uniform density. -/
def uniformValue : SignalValue uniformDensity.hi where
  toFun x _ := x
  continuousOn' := continuous_fst.continuousOn
  monotoneOn_left' := fun _ _ _ _ _ _ hab => hab
  monotoneOn_right' := fun _ _ _ _ _ _ _ => le_rfl
  map_zero' := rfl

/-- With independent uniform signals the two auctions give each type the same expected
payment. -/
theorem uniform_firstPricePayment_eq_secondPricePayment {x : ℝ} (hx : x ∈ Icc 0 1) :
    firstPricePayment uniformDensity uniformValue x
      = secondPricePayment uniformDensity uniformValue x :=
  SymmetricAuction.firstPricePayment_eq_secondPricePayment uniformDensity_isProduct hx

/-! ### Three bidders -/

/-- Three bidders with independent uniform signals: the joint density of the own signal and the
highest of the two rival signals is `2 * y`.  It vanishes at `y = 0`, as the reduced form of
three or more bidders does whenever the joint density of the signals is bounded. -/
noncomputable def threeBidderDensity : SignalDensity where
  hi := 1
  hi_pos := one_pos
  pdf _ y := 2 * y
  continuousOn_pdf := (show Continuous (fun p : ℝ × ℝ => 2 * p.2) by fun_prop).continuousOn
  pdf_pos := fun _ _ y hy => by linarith [hy.1]

theorem threeBidderDensity_isProduct : threeBidderDensity.IsProduct :=
  ⟨fun _ => 2, fun y => y, fun _ _ _ _ => rfl⟩

/-- The private value `v x y = x` over the three-bidder density. -/
def threeBidderValue : SignalValue threeBidderDensity.hi where
  toFun x _ := x
  continuousOn' := continuous_fst.continuousOn
  monotoneOn_left' := fun _ _ _ _ _ _ hab => hab
  monotoneOn_right' := fun _ _ _ _ _ _ _ => le_rfl
  map_zero' := rfl

/-- With three bidders and independent uniform private values, the first-price strategy is an
equilibrium of the reduced form. -/
theorem threeBidder_isEquilibrium_firstPrice :
    IsEquilibrium 1 (firstPricePayoff threeBidderDensity threeBidderValue)
      (firstPriceBid threeBidderDensity threeBidderValue) :=
  SymmetricAuction.isEquilibrium_firstPrice threeBidderDensity_isProduct.isAffiliated
    fun _ _ _ _ _ _ hab => hab

/-- With three bidders and independent uniform private values the two auctions give each type
the same expected payment. -/
theorem threeBidder_firstPricePayment_eq_secondPricePayment {x : ℝ} (hx : x ∈ Icc 0 1) :
    firstPricePayment threeBidderDensity threeBidderValue x
      = secondPricePayment threeBidderDensity threeBidderValue x :=
  SymmetricAuction.firstPricePayment_eq_secondPricePayment threeBidderDensity_isProduct hx

end Example

end SymmetricAuction

end Auctions
