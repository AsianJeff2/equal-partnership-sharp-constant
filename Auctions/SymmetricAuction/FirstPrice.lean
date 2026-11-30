/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.SymmetricAuction.FirstPriceBid
import Auctions.Analysis.DeviationPayoff

/-!
# The first-price strategy is optimal among the bids of other types

For affiliated signals, a bidder with signal `x` facing rivals who use `firstPriceBid` cannot
gain by bidding as another type `z`: `firstPriceDev h v x z ≤ firstPriceDev h v x x` for all
`x, z ∈ [0, hi]`, endpoints included (Milgrom and Weber, 1982, Theorem 14; Krishna, *Auction
Theory*, Chapter 6).

Fix `x`.  Up to the positive factor `marginal x`, the payoff from bidding as type `z` is
`deviationValue a k b₁ z` with `a y = v x y * h x y` and `k y = h x y`
(`firstPriceDev_eq_div`).  By the differential equation of `b₁`, its derivative at `z` is
`v x z * h x z - ((v z z - b₁ z) * s z * cum x z + b₁ z * h x z)` with `s` the diagonal reverse
hazard rate.  Affiliation gives `s z * cum x z ≤ h x z` for `z < x` and the reverse for
`z > x`; with `b₁ z ≤ v z z` and the monotonicity of `v` in the own signal the derivative is
nonnegative below `x` and nonpositive above.  Derivatives are taken only on the open intervals
`(0, x)` and `(x, hi)`; the payoff is continuous on `[0, hi]`.

Only weak monotonicity of `v` is used.
-/

open Set Function MeasureTheory intervalIntegral

namespace Auctions

namespace SymmetricAuction

variable {h : SignalDensity} {v : SignalValue h.hi} {x z : ℝ}

theorem continuousOn_value_mul_pdf (hx : x ∈ Icc 0 h.hi) :
    ContinuousOn (fun y => v x y * h.pdf x y) (Icc 0 h.hi) :=
  (v.continuousOn_right hx).mul (h.continuousOn_pdf_right hx)

/-- The payoff from bidding as type `z` is a deviation value divided by the marginal.
Proof: unfold `firstPriceDev`, `condPdf`, `deviationValue`; write the integrand as
`(v x y * h x y - b₁ z * h x y) / marginal x`, pull out the division
(`intervalIntegral.integral_div`), split the difference (`intervalIntegral.integral_sub`,
`intervalIntegral.integral_const_mul`) using `continuousOn_value_mul_pdf` and
`SignalDensity.intervalIntegrable_pdf` on `[0, z] ⊆ [0, hi]`. -/
theorem firstPriceDev_eq_div (hx : x ∈ Icc 0 h.hi) (hz : z ∈ Icc 0 h.hi) :
    firstPriceDev h v x z =
      deviationValue (fun y => v x y * h.pdf x y) (h.pdf x) (firstPriceBid h v) z /
        h.marginal x := by
  have ha : IntervalIntegrable (fun y => v x y * h.pdf x y) volume 0 z :=
    ((continuousOn_value_mul_pdf hx).mono (by
      rw [uIcc_of_le hz.1]; exact Icc_subset_Icc_right hz.2)).intervalIntegrable
  have hk : IntervalIntegrable (h.pdf x) volume 0 z :=
    h.intervalIntegrable_pdf hx (left_mem_Icc.2 h.hi_pos.le) hz
  unfold firstPriceDev deviationValue SignalDensity.condPdf
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ha (hk.const_mul _),
    ← intervalIntegral.integral_div]
  congr 1
  funext y
  ring

/-- Below the own signal the derivative of the deviation value is nonnegative.  Proof: with
`s = h.diagHazard z`: `0 ≤ v z z - b₁ z` (`firstPriceBid_le`), `s * cum x z ≤ h x z`
(`IsAffiliated.diagHazard_mul_cum_le`), so the left side is at most
`(v z z - b₁ z) * h x z + b₁ z * h x z = v z z * h x z ≤ v x z * h x z`
(`SignalValue.monotoneOn_left`, `pdf_nonneg`); `mul_assoc`, `mul_le_mul_of_nonneg_left`. -/
theorem firstPrice_slope_le (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi) (hz : z ∈ Ioo 0 x) :
    (v z z - firstPriceBid h v z) * h.diagHazard z * h.cum x z + firstPriceBid h v z * h.pdf x z
      ≤ v x z * h.pdf x z := by
  have hzI : z ∈ Ioc 0 h.hi := ⟨hz.1, hz.2.le.trans hx.2⟩
  have hzC : z ∈ Icc 0 h.hi := Ioc_subset_Icc_self hzI
  have hgap : 0 ≤ v z z - firstPriceBid h v z := sub_nonneg.2 (firstPriceBid_le v haff hzI)
  have hs := mul_le_mul_of_nonneg_left (haff.diagHazard_mul_cum_le hx hzI hz.2.le) hgap
  have hv := mul_le_mul_of_nonneg_right (v.monotoneOn_left hzC hzC hx hz.2.le)
    (h.pdf_nonneg hx hzC)
  rw [mul_assoc]
  linarith

/-- Above the own signal the derivative of the deviation value is nonpositive.  Proof:
`v x z * h x z ≤ v z z * h x z = (v z z - b₁ z) * h x z + b₁ z * h x z` and
`h x z ≤ s * cum x z` (`IsAffiliated.pdf_le_diagHazard_mul_cum`), `0 ≤ v z z - b₁ z`
(`firstPriceBid_le`). -/
theorem firstPrice_le_slope (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi)
    (hz : z ∈ Ioo x h.hi) :
    v x z * h.pdf x z ≤
      (v z z - firstPriceBid h v z) * h.diagHazard z * h.cum x z
        + firstPriceBid h v z * h.pdf x z := by
  have hzI : z ∈ Ioc 0 h.hi := ⟨hx.1.trans_lt hz.1, hz.2.le⟩
  have hzC : z ∈ Icc 0 h.hi := Ioc_subset_Icc_self hzI
  have hgap : 0 ≤ v z z - firstPriceBid h v z := sub_nonneg.2 (firstPriceBid_le v haff hzI)
  have hs := mul_le_mul_of_nonneg_left (haff.pdf_le_diagHazard_mul_cum hx hzI hz.1.le) hgap
  have hv := mul_le_mul_of_nonneg_right (v.monotoneOn_left hzC hx hzC hz.1.le)
    (h.pdf_nonneg hx hzC)
  rw [mul_assoc]
  linarith

/-- The payoff from bidding as type `z` is nondecreasing in `z` on `[0, x]`.  Proof:
`monotoneOn_deviationValue` with `a y = v x y * h x y`, `k = h.pdf x`, `b = firstPriceBid h v`,
`b' z = (v z z - b₁ z) * h.diagHazard z` (`continuousOn_value_mul_pdf`,
`continuousOn_pdf_right`, `continuousOn_firstPriceBid`, `hasDerivAt_firstPriceBid`,
`firstPrice_slope_le`; `cum x z` is the integral by `rfl`); then `firstPriceDev_eq_div` and
`div_le_div_of_nonneg_right` with `marginal_pos`. -/
theorem monotoneOn_firstPriceDev (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi) :
    MonotoneOn (firstPriceDev h v x) (Icc 0 x) := by
  have hD := monotoneOn_deviationValue (w := h.hi) (a := fun y => v x y * h.pdf x y)
    (k := h.pdf x) (b' := fun z => (v z z - firstPriceBid h v z) * h.diagHazard z) hx
    (continuousOn_value_mul_pdf hx) (h.continuousOn_pdf_right hx)
    (continuousOn_firstPriceBid v haff) (fun z hz => hasDerivAt_firstPriceBid v haff hz)
    (fun z hz => firstPrice_slope_le haff hx hz)
  intro a ha b hb hab
  rw [firstPriceDev_eq_div hx ⟨ha.1, ha.2.trans hx.2⟩,
    firstPriceDev_eq_div hx ⟨hb.1, hb.2.trans hx.2⟩]
  exact div_le_div_of_nonneg_right (hD ha hb hab) (h.marginal_pos hx).le

/-- The payoff from bidding as type `z` is nonincreasing in `z` on `[x, hi]`.  Proof: as
`monotoneOn_firstPriceDev`, with `antitoneOn_deviationValue` and `firstPrice_le_slope`. -/
theorem antitoneOn_firstPriceDev (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi) :
    AntitoneOn (firstPriceDev h v x) (Icc x h.hi) := by
  have hD := antitoneOn_deviationValue (w := h.hi) (a := fun y => v x y * h.pdf x y)
    (k := h.pdf x) (b' := fun z => (v z z - firstPriceBid h v z) * h.diagHazard z) hx
    (continuousOn_value_mul_pdf hx) (h.continuousOn_pdf_right hx)
    (continuousOn_firstPriceBid v haff) (fun z hz => hasDerivAt_firstPriceBid v haff hz)
    (fun z hz => firstPrice_le_slope haff hx hz)
  intro a ha b hb hab
  rw [firstPriceDev_eq_div hx ⟨hx.1.trans ha.1, ha.2⟩,
    firstPriceDev_eq_div hx ⟨hx.1.trans hb.1, hb.2⟩]
  exact div_le_div_of_nonneg_right (hD ha hb hab) (h.marginal_pos hx).le

/-- **Headline** (first-price auction, type deviations; Milgrom and Weber).  With affiliated
signals, for every signal `x ∈ [0, hi]`, bidding as type `z ∈ [0, hi]` against rivals who use
`b₁` gives at most the payoff from bidding as type `x`:
`∫ y in 0..z, (v x y - b₁ z) * g(y | x)` is maximal at `z = x`. -/
theorem firstPriceDev_le (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi) (hz : z ∈ Icc 0 h.hi) :
    firstPriceDev h v x z ≤ firstPriceDev h v x x := by
  rcases le_total z x with hzx | hxz
  · exact monotoneOn_firstPriceDev haff hx ⟨hz.1, hzx⟩ (right_mem_Icc.2 hx.1) hzx
  · exact antitoneOn_firstPriceDev haff hx (left_mem_Icc.2 hx.2) ⟨hxz, hz.2⟩ hxz

/-- The equilibrium payoff in the first-price auction is nonnegative. -/
theorem firstPriceDev_nonneg (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi) :
    0 ≤ firstPriceDev h v x x := by
  simpa using firstPriceDev_le (v := v) haff hx (left_mem_Icc.2 h.hi_pos.le)

end SymmetricAuction

end Auctions
