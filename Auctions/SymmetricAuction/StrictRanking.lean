/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.SymmetricAuction.RevenueRanking

/-!
# Strict revenue ranking under strict affiliation

If the signals are strictly affiliated (the density is strictly totally positive of order two)
and the value is strictly increasing in the own signal, every type `x ∈ (0, hi]` expects to pay
strictly more in the second-price auction than in the first-price auction, and the expected
revenue is strictly higher.

The derivative of the payment gap on `(0, x)` is
`(v z z - b₁ z) * (h x z - s z * cum x z)`, a product of two positive factors:
`b₁ z < v z z` because `v y y` is strictly increasing, and `s z * cum x z < h x z` by strict
affiliation (`SignalDensity.IsStrictlyAffiliated.diagHazard_mul_cum_lt`).
-/

open Set Function MeasureTheory intervalIntegral

namespace Auctions

namespace SymmetricAuction

variable {h : SignalDensity} {v : SignalValue h.hi} {x z : ℝ}

/-- Under strict affiliation the derivative of the payment gap is positive below the own
signal.  Proof: `0 < v z z - b₁ z` (`firstPriceBid_lt`) and
`h.diagHazard z * cum x z < h x z` (`IsStrictlyAffiliated.diagHazard_mul_cum_lt`);
`mul_assoc`, `mul_lt_mul_of_pos_left`, then `ring_nf`/`linarith`. -/
theorem paymentGap_slope_lt (hst : h.IsStrictlyAffiliated) (hv : v.IsStrictMono)
    (hx : x ∈ Icc 0 h.hi) (hz : z ∈ Ioo 0 x) :
    (v z z - firstPriceBid h v z) * h.diagHazard z * h.cum x z + firstPriceBid h v z * h.pdf x z
      < v z z * h.pdf x z := by
  have hzi : z ∈ Ioc 0 h.hi := ⟨hz.1, hz.2.le.trans hx.2⟩
  have hd : 0 < v z z - firstPriceBid h v z :=
    sub_pos.2 (firstPriceBid_lt hst.isAffiliated hv hzi)
  have hc := hst.diagHazard_mul_cum_lt hx hz.1 hz.2
  have := mul_lt_mul_of_pos_left hc hd
  rw [mul_assoc]
  linarith

/-- Under strict affiliation the payment gap is strictly increasing on `[0, x]`.  Proof:
`strictMonoOn_deviationValue` with the data of `monotoneOn_paymentGap` and
`paymentGap_slope_lt`. -/
theorem strictMonoOn_paymentGap (hst : h.IsStrictlyAffiliated) (hv : v.IsStrictMono)
    (hx : x ∈ Icc 0 h.hi) : StrictMonoOn (paymentGap h v x) (Icc 0 x) := by
  have haff := hst.isAffiliated
  exact strictMonoOn_deviationValue hx (continuousOn_diag_mul_pdf hx)
    (h.continuousOn_pdf_right hx) (continuousOn_firstPriceBid v haff)
    (fun z hz => hasDerivAt_firstPriceBid v haff hz)
    (fun z hz => paymentGap_slope_lt hst hv hx hz)

theorem paymentGap_pos (hst : h.IsStrictlyAffiliated) (hv : v.IsStrictMono)
    (hx : x ∈ Ioc 0 h.hi) : 0 < paymentGap h v x x := by
  simpa using strictMonoOn_paymentGap hst hv (Ioc_subset_Icc_self hx) (left_mem_Icc.2 hx.1.le)
    (right_mem_Icc.2 hx.1.le) hx.1

/-- **Headline** (strict revenue ranking, type by type).  With strictly affiliated signals and
a value strictly increasing in the own signal, every type `x ∈ (0, hi]` expects to pay strictly
more in the second-price auction than in the first-price auction. -/
theorem firstPricePayment_lt_secondPricePayment (hst : h.IsStrictlyAffiliated)
    (hv : v.IsStrictMono) (hx : x ∈ Ioc 0 h.hi) :
    firstPricePayment h v x < secondPricePayment h v x := by
  rw [← sub_pos, secondPricePayment_sub_firstPricePayment]
  exact div_pos (paymentGap_pos hst hv hx) (h.marginal_pos (Ioc_subset_Icc_self hx))

/-- **Headline** (strict revenue ranking).  With strictly affiliated signals and a value
strictly increasing in the own signal, the expected revenue of the second-price auction is
strictly higher than that of the first-price auction.  Proof:
`intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt` on `[0, hi]`
(`hi_pos`; continuity from `continuousOn_firstPricePayment`, `continuousOn_secondPricePayment`,
`continuousOn_marginalPdf`, `ContinuousOn.mul`); the weak inequality on `(0, hi]` and the
strict one at `c = hi` both come from `firstPricePayment_lt_secondPricePayment` times
`0 < marginalPdf x` (`marginalPdf_pos`, `mul_lt_mul_of_pos_right`). -/
theorem firstPriceRevenue_lt_secondPriceRevenue (hst : h.IsStrictlyAffiliated)
    (hv : v.IsStrictMono) : firstPriceRevenue h v < secondPriceRevenue h v := by
  have haff := hst.isAffiliated
  have hlt : ∀ x ∈ Ioc 0 h.hi,
      firstPricePayment h v x * h.marginalPdf x < secondPricePayment h v x * h.marginalPdf x :=
    fun x hx => mul_lt_mul_of_pos_right (firstPricePayment_lt_secondPricePayment hst hv hx)
      (h.marginalPdf_pos (Ioc_subset_Icc_self hx))
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h.hi_pos
    ((continuousOn_firstPricePayment haff).mul h.continuousOn_marginalPdf)
    (continuousOn_secondPricePayment.mul h.continuousOn_marginalPdf)
    (fun x hx => (hlt x hx).le) ⟨h.hi, right_mem_Icc.2 h.hi_pos.le, hlt _ ⟨h.hi_pos, le_rfl⟩⟩

end SymmetricAuction

end Auctions
