/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.SymmetricAuction.Basic
import Auctions.MeasureTheory.SignChange

/-!
# The equilibrium of the second-price auction

In a second-price auction with interdependent values, bidding `b₂ x = v x x` is a best reply
when the rivals bid the same way, for every signal: the equilibrium condition
`SymmetricAuction.IsEquilibrium` of the reduced form, which in a symmetric model makes `b₂` a
symmetric equilibrium (Milgrom and Weber, 1982, Theorem 6; Krishna, *Auction Theory*,
Chapter 6).

The proof uses no derivative.  A bidder with signal `x` who wins against the rival type `y`
gains `v x y - v y y`, which is nonnegative for `y ≤ x` and nonpositive for `y ≥ x` because
`v` is nondecreasing in the own signal.  So the expected payoff from winning against a
measurable set `S` of rival types is largest for `S = [0, x]`
(`setIntegral_le_secondPriceDev`): whatever the bid and however ties are broken, the bidder
does no better than by bidding `v x x`.

Affiliation is not used, and neither is monotonicity of `v` in the rival signal.  Strict
monotonicity in the own signal is used only to know that the bid `v x x` wins exactly against
the types below `x`.

## Main statements

* `SymmetricAuction.setIntegral_le_secondPriceDev`: no win set beats `[0, x]`.
* `SymmetricAuction.secondPriceDev_le`: bidding as another type `z` is not profitable.
* `SymmetricAuction.isEquilibrium_secondPrice`: `v y y` is an equilibrium against all real
  bids.
-/

open Set Function MeasureTheory intervalIntegral

namespace Auctions

namespace SymmetricAuction

variable {h : SignalDensity} {v : SignalValue h.hi} {x y z : ℝ}

/-- The gain from winning against type `y`, weighted by the conditional density, is continuous
in `y`. -/
theorem continuousOn_secondPriceIntegrand (hx : x ∈ Icc 0 h.hi) :
    ContinuousOn (fun y => (v x y - v y y) * h.condPdf x y) (Icc 0 h.hi) :=
  ((v.continuousOn_right hx).sub v.continuousOn_diag).mul (h.continuousOn_condPdf hx)

/-- Winning against a type below the own signal is profitable. -/
theorem secondPriceIntegrand_nonneg (hx : x ∈ Icc 0 h.hi) (hy : y ∈ Icc 0 x) :
    0 ≤ (v x y - v y y) * h.condPdf x y := by
  have hy' : y ∈ Icc 0 h.hi := ⟨hy.1, hy.2.trans hx.2⟩
  exact mul_nonneg (sub_nonneg.2 (v.monotoneOn_left hy' hy' hx hy.2)) (h.condPdf_nonneg hx hy')

/-- Winning against a type above the own signal is unprofitable. -/
theorem secondPriceIntegrand_nonpos (hx : x ∈ Icc 0 h.hi) (hy : y ∈ Icc x h.hi) :
    (v x y - v y y) * h.condPdf x y ≤ 0 := by
  have hy' : y ∈ Icc 0 h.hi := ⟨hx.1.trans hy.1, hy.2⟩
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (v.monotoneOn_left hy' hx hy' hy.1))
    (h.condPdf_nonneg hx hy')

/-- **Headline** (second-price auction, any win set).  For a bidder with signal `x`, winning
against a measurable set `S ⊆ [0, hi]` of rival types, each of which bids `v y y`, is worth at
most the equilibrium payoff: no bid and no tie rule does better than winning exactly against
the types below `x`. -/
theorem setIntegral_le_secondPriceDev (hx : x ∈ Icc 0 h.hi) {S : Set ℝ} (hS : MeasurableSet S)
    (hSw : S ⊆ Icc 0 h.hi) :
    ∫ y in S, (v x y - v y y) * h.condPdf x y ≤ secondPriceDev h v x x :=
  setIntegral_le_intervalIntegral_of_sign hx (continuousOn_secondPriceIntegrand hx)
    (fun _ hy => secondPriceIntegrand_nonneg hx hy)
    (fun _ hy => secondPriceIntegrand_nonpos hx hy) hS hSw

/-- **Headline** (second-price auction, type deviations).  For every signal `x ∈ [0, hi]`,
bidding as type `z ∈ [0, hi]` gives at most the payoff from bidding as type `x`:
`∫ y in 0..z, (v x y - v y y) * g(y | x)` is maximal at `z = x`. -/
theorem secondPriceDev_le (hx : x ∈ Icc 0 h.hi) (hz : z ∈ Icc 0 h.hi) :
    secondPriceDev h v x z ≤ secondPriceDev h v x x := by
  rw [secondPriceDev, integral_of_le hz.1]
  exact setIntegral_le_secondPriceDev hx measurableSet_Ioc
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hz.2))

/-- Against rivals who bid `v y y`, every real bid gives at most the payoff of type `x`
bidding as type `x`.  Strict monotonicity of the value is not needed here. -/
theorem secondPricePayoff_le (hx : x ∈ Icc 0 h.hi) (β : ℝ) :
    secondPricePayoff h v v.diag x β ≤ secondPriceDev h v x x :=
  setIntegral_le_secondPriceDev hx (measurableSet_winSet v.continuousOn_diag β)
    (winSet_subset _ _ _)

/-- **Headline** (second-price auction, Milgrom and Weber).  If the value is strictly
increasing in the own signal, `b₂ y = v y y` satisfies the equilibrium condition of the
second-price auction: for every signal `x ∈ [0, hi]`, the bid `v x x` is a best reply among all
real bids when the rivals bid `v y y`.  Affiliation is not needed. -/
theorem isEquilibrium_secondPrice (hv : v.IsStrictMono) :
    IsEquilibrium h.hi (secondPricePayoff h v) v.diag := fun x hx β => by
  rw [secondPricePayoff_diag hv x hx]
  exact secondPricePayoff_le hx β

end SymmetricAuction

end Auctions
