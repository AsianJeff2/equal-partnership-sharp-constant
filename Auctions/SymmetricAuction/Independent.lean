/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.SymmetricAuction.RevenueRanking

/-!
# Independent signals: revenue equivalence

If the own signal and the highest rival signal are independent (the density is a product), the
two auctions give every type the same expected payment, hence the same expected revenue, and
the first-price strategy is the classical `b₁ x = E[v(Y, Y) | Y < x]`.

For a product density the hazard comparison holds with equality
(`SignalDensity.IsProduct.diagHazard_mul_cum_eq`), so the payment gap of
`Auctions.SymmetricAuction.RevenueRanking` has zero derivative on `(0, x)`: it is both
nondecreasing and nonincreasing on `[0, x]`, hence equal to its value `0` at `z = 0`.
-/

open Set Function MeasureTheory intervalIntegral

namespace Auctions

namespace SymmetricAuction

variable {h : SignalDensity} {v : SignalValue h.hi} {x z : ℝ}

/-- For independent signals the derivative of the payment gap vanishes.  Proof:
`h.diagHazard z * cum x z = h x z` (`IsProduct.diagHazard_mul_cum_eq`), then `mul_assoc` and
`ring`. -/
theorem paymentGap_slope_eq (hp : h.IsProduct) (hx : x ∈ Icc 0 h.hi) (hz : z ∈ Ioc 0 h.hi) :
    (v z z - firstPriceBid h v z) * h.diagHazard z * h.cum x z + firstPriceBid h v z * h.pdf x z
      = v z z * h.pdf x z := by
  rw [mul_assoc, hp.diagHazard_mul_cum_eq hx hz]
  ring

/-- For independent signals the payment gap is nonincreasing on `[0, x]`.  Proof:
`antitoneOn_deviationValue` on the interval `[0, x]` with split point `0` (so `w := x`,
`x := 0`): continuity on `[0, x] ⊆ [0, hi]` (`continuousOn_diag_mul_pdf`,
`continuousOn_pdf_right`, `continuousOn_firstPriceBid`, `ContinuousOn.mono`), the derivative
of `b₁` on `(0, x) ⊆ (0, hi)` (`hasDerivAt_firstPriceBid`), and `paymentGap_slope_eq` as an
inequality (`Eq.ge`/`Eq.le`). -/
theorem antitoneOn_paymentGap (hp : h.IsProduct) (hx : x ∈ Icc 0 h.hi) :
    AntitoneOn (paymentGap h v x) (Icc 0 x) := by
  have haff := hp.isAffiliated
  have hsub : Icc 0 x ⊆ Icc 0 h.hi := Icc_subset_Icc_right hx.2
  refine antitoneOn_deviationValue (w := x) (x := 0) (left_mem_Icc.2 hx.1)
    ((continuousOn_diag_mul_pdf hx).mono hsub) ((h.continuousOn_pdf_right hx).mono hsub)
    ((continuousOn_firstPriceBid (v := v) haff).mono hsub)
    (b' := fun z => (v z z - firstPriceBid h v z) * h.diagHazard z)
    (fun z hz => hasDerivAt_firstPriceBid (v := v) haff ⟨hz.1, hz.2.trans_le hx.2⟩) ?_
  intro z hz
  exact (paymentGap_slope_eq hp hx ⟨hz.1, hz.2.le.trans hx.2⟩).ge

/-- For independent signals the payment gap vanishes.  Proof: `le_antisymm`: it is at most
its value `0` at `z = 0` by `antitoneOn_paymentGap`, and nonnegative by `paymentGap_nonneg`
with `IsProduct.isAffiliated`. -/
theorem paymentGap_eq_zero (hp : h.IsProduct) (hx : x ∈ Icc 0 h.hi) :
    paymentGap h v x x = 0 := by
  refine le_antisymm ?_ (paymentGap_nonneg hp.isAffiliated hx)
  simpa using antitoneOn_paymentGap (v := v) hp hx (left_mem_Icc.2 hx.1)
    (right_mem_Icc.2 hx.1) hx.1

/-- **Headline** (revenue equivalence, type by type).  With independent signals a bidder with
signal `x` expects to pay the same in the first-price and in the second-price auction. -/
theorem firstPricePayment_eq_secondPricePayment (hp : h.IsProduct) (hx : x ∈ Icc 0 h.hi) :
    firstPricePayment h v x = secondPricePayment h v x := by
  have := secondPricePayment_sub_firstPricePayment (h := h) (v := v) x
  rw [paymentGap_eq_zero hp hx, zero_div] at this
  linarith

/-- **Headline** (revenue equivalence).  With independent signals the two auctions have the
same expected revenue.  Proof: `intervalIntegral.integral_congr`; on `uIcc 0 hi = Icc 0 hi`
the integrands agree by `firstPricePayment_eq_secondPricePayment`. -/
theorem firstPriceRevenue_eq_secondPriceRevenue (hp : h.IsProduct) :
    firstPriceRevenue h v = secondPriceRevenue h v := by
  unfold firstPriceRevenue secondPriceRevenue
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le h.hi_pos.le] at hy
  simp only [firstPricePayment_eq_secondPricePayment hp hy]

/-- With independent signals the first-price bid is the expected second-price bid of the
highest rival conditional on winning: `b₁ x = (∫ y in 0..x, v y y * g(y | x)) / G(x | x)`.
Proof: `firstPricePayment_eq_secondPricePayment` reads `b₁ x * G(x | x) = ∫ …`; divide by
`G(x | x) > 0` (`condCdf_pos`, `eq_div_iff`). -/
theorem firstPriceBid_eq_condExp (hp : h.IsProduct) (hx : x ∈ Ioc 0 h.hi) :
    firstPriceBid h v x = (∫ y in (0:ℝ)..x, v y y * h.condPdf x y) / h.condCdf x x := by
  have h1 := firstPricePayment_eq_secondPricePayment (v := v) hp (Ioc_subset_Icc_self hx)
  rw [firstPricePayment, secondPricePayment] at h1
  rw [eq_div_iff (h.condCdf_pos (Ioc_subset_Icc_self hx) hx).ne', h1]

end SymmetricAuction

end Auctions
