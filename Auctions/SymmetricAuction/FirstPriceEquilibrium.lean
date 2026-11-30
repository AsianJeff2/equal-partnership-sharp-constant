/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.SymmetricAuction.FirstPrice

/-!
# The equilibrium of the first-price auction

With affiliated signals and a value that is strictly increasing in the own signal,
`firstPriceBid` is a best reply to itself against **all real bids**, for every signal: the
equilibrium condition `SymmetricAuction.IsEquilibrium` of the reduced form, which in a
symmetric model makes it a symmetric equilibrium of the first-price auction (Milgrom and Weber,
1982, Theorem 14; Krishna, *Auction Theory*, Chapter 6).

The strategy `b₁` is continuous and strictly increasing on `[0, hi]` with `b₁ 0 = 0`, so a real
bid `β` either wins against no type (`β ≤ 0`, payoff `0`), or is the bid `b₁ z` of some type
(payoff `firstPriceDev h v x z`), or exceeds `b₁ hi` and wins against every type while paying
more than `b₁ hi` would (`SymmetricAuction.winSet_trichotomy`).  In each case the payoff is at
most `firstPriceDev h v x x` by `firstPriceDev_le`.
-/

open Set Function MeasureTheory intervalIntegral

namespace Auctions

namespace SymmetricAuction

variable {h : SignalDensity} {v : SignalValue h.hi} {x : ℝ}

/-- A bid above the highest equilibrium bid wins against every type but pays more than the
highest equilibrium bid: the payoff is at most that of bidding as type `hi`.  Proof: unfold
`firstPricePayoff`, rewrite the win set, `integral_Icc_eq_integral_Ioc` and
`intervalIntegral.integral_of_le` turn `firstPriceDev h v x hi` into a set integral over the
same set; `setIntegral_mono_on` (both integrands continuous on `[0, hi]`:
`SignalValue.continuousOn_right`, `SignalDensity.continuousOn_condPdf`,
`ContinuousOn.integrableOn_Icc`) with `(v x y - β) * g ≤ (v x y - b₁ hi) * g` since
`0 ≤ g` (`condPdf_nonneg`). -/
theorem firstPricePayoff_le_of_winSet_eq_Icc (hx : x ∈ Icc 0 h.hi) {β : ℝ}
    (hβ : firstPriceBid h v h.hi ≤ β)
    (hwin : winSet h.hi (firstPriceBid h v) β = Icc 0 h.hi) :
    firstPricePayoff h v (firstPriceBid h v) x β ≤ firstPriceDev h v x h.hi := by
  have hint : ∀ c : ℝ, IntegrableOn (fun y => (v x y - c) * h.condPdf x y) (Icc 0 h.hi) :=
    fun c => (((v.continuousOn_right hx).sub continuousOn_const).mul
      (h.continuousOn_condPdf hx)).integrableOn_Icc
  rw [firstPricePayoff, hwin, firstPriceDev, integral_of_le h.hi_pos.le,
    ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_mono_on (hint β) (hint _) measurableSet_Icc fun y hy => ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (h.condPdf_nonneg hx hy)

/-- Against rivals who use `b₁`, every real bid gives at most the equilibrium payoff.
Proof: `winSet_trichotomy` with `continuousOn_firstPriceBid` and `strictMonoOn_firstPriceBid`.
Empty win set: the payoff is `0` (`Measure.restrict_empty`, `integral_zero_measure`) and
`firstPriceDev_nonneg`.  Full win set: `hi` belongs to it, so `b₁ hi < β`; apply
`firstPricePayoff_le_of_winSet_eq_Icc` and `firstPriceDev_le` at `z = hi`.  Otherwise
`β = b₁ z`: `firstPricePayoff_firstPriceBid` and `firstPriceDev_le`. -/
theorem firstPricePayoff_le (haff : h.IsAffiliated) (hv : v.IsStrictMono) (hx : x ∈ Icc 0 h.hi)
    (β : ℝ) : firstPricePayoff h v (firstPriceBid h v) x β ≤ firstPriceDev h v x x := by
  have hhi : h.hi ∈ Icc 0 h.hi := right_mem_Icc.2 h.hi_pos.le
  rcases winSet_trichotomy h.hi_pos.le (continuousOn_firstPriceBid (v := v) haff)
    (strictMonoOn_firstPriceBid haff hv) β with hw | hw | ⟨z, hz, rfl, -⟩
  · rw [firstPricePayoff, hw, Measure.restrict_empty, integral_zero_measure]
    exact firstPriceDev_nonneg haff hx
  · have hlt : firstPriceBid h v h.hi < β := by
      have : h.hi ∈ winSet h.hi (firstPriceBid h v) β := hw ▸ hhi
      exact this.2
    exact (firstPricePayoff_le_of_winSet_eq_Icc hx hlt.le hw).trans
      (firstPriceDev_le haff hx hhi)
  · rw [firstPricePayoff_firstPriceBid haff hv x hz]
    exact firstPriceDev_le haff hx hz

/-- **Headline** (first-price auction, Milgrom and Weber).  With affiliated signals and a value
strictly increasing in the own signal, `b₁ x = ∫ y in 0..x, v y y dL(y | x)` satisfies the
equilibrium condition of the first-price auction: for every signal `x ∈ [0, hi]`, the bid
`b₁ x` is a best reply among all real bids when the rivals use `b₁`. -/
theorem isEquilibrium_firstPrice (haff : h.IsAffiliated) (hv : v.IsStrictMono) :
    IsEquilibrium h.hi (firstPricePayoff h v) (firstPriceBid h v) := fun x hx β => by
  rw [firstPricePayoff_firstPriceBid haff hv x hx]
  exact firstPricePayoff_le haff hv hx β

end SymmetricAuction

end Auctions
