/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.SymmetricAuction.FirstPrice

/-!
# Revenue ranking: the second-price auction earns at least as much as the first-price auction

With affiliated signals, a bidder with signal `x` expects to pay at least as much in the
second-price auction as in the first-price auction, for **every** `x ∈ [0, hi]`; hence the
expected revenue is ranked the same way (Milgrom and Weber, 1982, Theorem 15; Krishna,
*Auction Theory*, Chapter 6).

Expected payments of a bidder with signal `x` in the two equilibria:
`secondPricePayment h v x = ∫ y in 0..x, v y y * g(y | x)` and
`firstPricePayment h v x = b₁ x * G(x | x)`.  They are what the equilibrium payoffs subtract
from the expected value of winning (`secondPriceDev_self`, `firstPriceDev_self`).
`secondPriceRevenue` and `firstPriceRevenue` are the ex ante expected payments of one bidder,
`∫ x in 0..hi, payment x * marginalPdf x`.  In a symmetric model with `n` bidders the seller's
expected revenue, which is the expected price compared by Milgrom and Weber, is `n` times this
number, so the two are ranked the same way.

The proof avoids Stieltjes integrals and derivatives of `v`.  Fix `x` and consider
`paymentGap h v x z = ∫ y in 0..z, v y y * h x y - b₁ z * cum x z`, a `deviationValue`: it is
`marginal x` times (second-price minus first-price payment) of type `x` bidding as type `z`.
It vanishes at `z = 0`, and its derivative on `(0, x)` is
`(v z z - b₁ z) * (h x z - s z * cum x z) ≥ 0` by the hazard comparison of
`Auctions.Affiliation.DiagonalHazard`.  So the gap is nonnegative at `z = x`.
-/

open Set Function MeasureTheory intervalIntegral

namespace Auctions

namespace SymmetricAuction

variable (h : SignalDensity) (v : SignalValue h.hi) {x z : ℝ}

/-- The expected payment in the second-price equilibrium of a bidder with signal `x`:
`∫ y in 0..x, v y y * g(y | x)`. -/
noncomputable def secondPricePayment (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, v y y * h.condPdf x y

/-- The expected payment in the first-price equilibrium of a bidder with signal `x`:
`b₁ x * G(x | x)`. -/
noncomputable def firstPricePayment (x : ℝ) : ℝ := firstPriceBid h v x * h.condCdf x x

/-- The ex ante expected payment of one bidder in the second-price equilibrium: the seller's
expected revenue divided by the number of bidders. -/
noncomputable def secondPriceRevenue : ℝ :=
  ∫ x in (0:ℝ)..h.hi, secondPricePayment h v x * h.marginalPdf x

/-- The ex ante expected payment of one bidder in the first-price equilibrium: the seller's
expected revenue divided by the number of bidders. -/
noncomputable def firstPriceRevenue : ℝ :=
  ∫ x in (0:ℝ)..h.hi, firstPricePayment h v x * h.marginalPdf x

/-- `marginal x` times the difference between the second-price and the first-price payment of a
bidder with signal `x` who bids as type `z`:
`∫ y in 0..z, v y y * h x y - b₁ z * cum x z`. -/
noncomputable def paymentGap (x z : ℝ) : ℝ :=
  deviationValue (fun y => v y y * h.pdf x y) (h.pdf x) (firstPriceBid h v) z

@[simp] theorem paymentGap_zero (x : ℝ) : paymentGap h v x 0 = 0 := deviationValue_zero

@[simp] theorem secondPricePayment_zero : secondPricePayment h v 0 = 0 := by
  simp [secondPricePayment]

@[simp] theorem firstPricePayment_zero : firstPricePayment h v 0 = 0 := by
  simp [firstPricePayment]

variable {h v}

/-- The equilibrium payoff in the second-price auction is the expected value of winning minus
the expected payment. -/
theorem secondPriceDev_self (hx : x ∈ Icc 0 h.hi) :
    secondPriceDev h v x x =
      (∫ y in (0:ℝ)..x, v x y * h.condPdf x y) - secondPricePayment h v x := by
  have hsub : uIcc 0 x ⊆ Icc 0 h.hi := by
    rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
  have h1 : IntervalIntegrable (fun y => v x y * h.condPdf x y) volume 0 x :=
    (((v.continuousOn_right hx).mul (h.continuousOn_condPdf hx)).mono hsub).intervalIntegrable
  have h2 : IntervalIntegrable (fun y => v y y * h.condPdf x y) volume 0 x :=
    ((v.continuousOn_diag.mul (h.continuousOn_condPdf hx)).mono hsub).intervalIntegrable
  rw [secondPriceDev, secondPricePayment, ← intervalIntegral.integral_sub h1 h2]
  exact intervalIntegral.integral_congr fun y _ => sub_mul _ _ _

/-- The equilibrium payoff in the first-price auction is the expected value of winning minus
the expected payment. -/
theorem firstPriceDev_self (hx : x ∈ Icc 0 h.hi) :
    firstPriceDev h v x x =
      (∫ y in (0:ℝ)..x, v x y * h.condPdf x y) - firstPricePayment h v x := by
  have hsub : uIcc 0 x ⊆ Icc 0 h.hi := by
    rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
  have h1 : IntervalIntegrable (fun y => v x y * h.condPdf x y) volume 0 x :=
    (((v.continuousOn_right hx).mul (h.continuousOn_condPdf hx)).mono hsub).intervalIntegrable
  have h2 : IntervalIntegrable (fun y => firstPriceBid h v x * h.condPdf x y) volume 0 x :=
    ((h.continuousOn_condPdf hx).mono hsub).intervalIntegrable.const_mul _
  rw [firstPriceDev, firstPricePayment, ← h.integral_condPdf,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
  exact intervalIntegral.integral_congr fun y _ => sub_mul _ _ _

theorem continuousOn_diag_mul_pdf (hx : x ∈ Icc 0 h.hi) :
    ContinuousOn (fun y => v y y * h.pdf x y) (Icc 0 h.hi) :=
  v.continuousOn_diag.mul (h.continuousOn_pdf_right hx)

/-- The difference of the two payments is the payment gap at `z = x` over the marginal.
Proof: algebra only: unfold everything (`secondPricePayment`, `firstPricePayment`, `condPdf`,
`condCdf`, `paymentGap`, `deviationValue`, `SignalDensity.cum`), `mul_div_assoc`,
`intervalIntegral.integral_div`, `sub_div`. -/
theorem secondPricePayment_sub_firstPricePayment (x : ℝ) :
    secondPricePayment h v x - firstPricePayment h v x = paymentGap h v x x / h.marginal x := by
  simp only [secondPricePayment, firstPricePayment, SignalDensity.condPdf,
    SignalDensity.condCdf, paymentGap, deviationValue, SignalDensity.cum, ← mul_div_assoc,
    intervalIntegral.integral_div, sub_div]

/-- Below the own signal the derivative of the payment gap is nonnegative.  Proof:
`0 ≤ v z z - b₁ z` (`firstPriceBid_le`) and `h.diagHazard z * cum x z ≤ h x z`
(`IsAffiliated.diagHazard_mul_cum_le`), so the left side is at most
`(v z z - b₁ z) * h x z + b₁ z * h x z`. -/
theorem paymentGap_slope_le (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi) (hz : z ∈ Ioo 0 x) :
    (v z z - firstPriceBid h v z) * h.diagHazard z * h.cum x z + firstPriceBid h v z * h.pdf x z
      ≤ v z z * h.pdf x z := by
  have hzI : z ∈ Ioc 0 h.hi := ⟨hz.1, hz.2.le.trans hx.2⟩
  have hd : 0 ≤ v z z - firstPriceBid h v z := sub_nonneg.2 (firstPriceBid_le (v := v) haff hzI)
  have hs := haff.diagHazard_mul_cum_le hx hzI hz.2.le
  calc (v z z - firstPriceBid h v z) * h.diagHazard z * h.cum x z
        + firstPriceBid h v z * h.pdf x z
      = (v z z - firstPriceBid h v z) * (h.diagHazard z * h.cum x z)
        + firstPriceBid h v z * h.pdf x z := by ring
    _ ≤ (v z z - firstPriceBid h v z) * h.pdf x z + firstPriceBid h v z * h.pdf x z := by
        gcongr
    _ = v z z * h.pdf x z := by ring

/-- The payment gap is nondecreasing on `[0, x]`.  Proof: `monotoneOn_deviationValue` with
`a y = v y y * h x y`, `k = h.pdf x`, `b = firstPriceBid h v`,
`b' z = (v z z - b₁ z) * h.diagHazard z` (`continuousOn_diag_mul_pdf`,
`continuousOn_pdf_right`, `continuousOn_firstPriceBid`, `hasDerivAt_firstPriceBid`,
`paymentGap_slope_le`). -/
theorem monotoneOn_paymentGap (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi) :
    MonotoneOn (paymentGap h v x) (Icc 0 x) := by
  exact monotoneOn_deviationValue (w := h.hi)
    (b' := fun z => (v z z - firstPriceBid h v z) * h.diagHazard z) hx
    (continuousOn_diag_mul_pdf hx) (h.continuousOn_pdf_right hx)
    (continuousOn_firstPriceBid (v := v) haff)
    (fun z hz => hasDerivAt_firstPriceBid (v := v) haff hz)
    fun z hz => paymentGap_slope_le haff hx hz

theorem paymentGap_nonneg (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi) :
    0 ≤ paymentGap h v x x := by
  simpa using monotoneOn_paymentGap (v := v) haff hx (left_mem_Icc.2 hx.1)
    (right_mem_Icc.2 hx.1) hx.1

/-- **Headline** (revenue ranking, type by type; Milgrom and Weber).  With affiliated signals,
a bidder with signal `x` expects to pay at least as much in the second-price auction as in the
first-price auction, for every `x ∈ [0, hi]`. -/
theorem firstPricePayment_le_secondPricePayment (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi) :
    firstPricePayment h v x ≤ secondPricePayment h v x := by
  rw [← sub_nonneg, secondPricePayment_sub_firstPricePayment]
  exact div_nonneg (paymentGap_nonneg haff hx) (h.marginal_pos hx).le

/-- The second-price payment is continuous in the signal.  Proof: it equals
`(∫ y in 0..x, v y y * h x y) / marginal x` (`mul_div_assoc`, `intervalIntegral.integral_div`);
the numerator is continuous by `continuousOn_primitive_diag` applied to
`F x y = v y y * h x y`, continuous on the square (`SignalValue.continuousOn_diag` composed
with `Prod.snd`, `SignalDensity.continuousOn_pdf`); divide by `continuousOn_marginal`
(`ContinuousOn.div`, `marginal_pos`). -/
theorem continuousOn_secondPricePayment :
    ContinuousOn (secondPricePayment h v) (Icc 0 h.hi) := by
  have heq : secondPricePayment h v =
      fun x => (∫ y in (0:ℝ)..x, v y y * h.pdf x y) / h.marginal x := by
    funext x
    simp only [secondPricePayment, SignalDensity.condPdf, ← mul_div_assoc,
      intervalIntegral.integral_div]
  have hF : ContinuousOn (uncurry fun x y => v y y * h.pdf x y) (Icc 0 h.hi ×ˢ Icc 0 h.hi) :=
    (v.continuousOn_diag.comp continuousOn_snd fun (p : ℝ × ℝ) hp => (mem_prod.1 hp).2).mul
      h.continuousOn_pdf
  rw [heq]
  exact (continuousOn_primitive_diag h.hi_pos.le hF).div h.continuousOn_marginal
    fun x hx => (h.marginal_pos hx).ne'

/-- The first-price payment is continuous in the signal.  Proof: product of
`continuousOn_firstPriceBid` and `x ↦ cum x x / marginal x` (`continuousOn_cum_diag`,
`continuousOn_marginal`, `ContinuousOn.div`, `marginal_pos`). -/
theorem continuousOn_firstPricePayment (haff : h.IsAffiliated) :
    ContinuousOn (firstPricePayment h v) (Icc 0 h.hi) := by
  exact (continuousOn_firstPriceBid (v := v) haff).mul
    (h.continuousOn_cum_diag.div h.continuousOn_marginal fun x hx => (h.marginal_pos hx).ne')

/-- **Headline** (revenue ranking; Milgrom and Weber).  With affiliated signals the expected
revenue of the second-price auction is at least that of the first-price auction.  Proof:
`intervalIntegral.integral_mono_on` (`hi_pos.le`; integrability from
`continuousOn_firstPricePayment`, `continuousOn_secondPricePayment`,
`continuousOn_marginalPdf`, `ContinuousOn.intervalIntegrable`, `uIcc_of_le`), pointwise
`firstPricePayment_le_secondPricePayment` times `0 ≤ marginalPdf x` (`marginalPdf_pos`). -/
theorem firstPriceRevenue_le_secondPriceRevenue (haff : h.IsAffiliated) :
    firstPriceRevenue h v ≤ secondPriceRevenue h v := by
  have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 h.hi) →
      IntervalIntegrable (fun x => f x * h.marginalPdf x) volume 0 h.hi := fun hf => by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h.hi_pos.le]
    exact hf.mul h.continuousOn_marginalPdf
  refine intervalIntegral.integral_mono_on h.hi_pos.le
    (hint (continuousOn_firstPricePayment haff)) (hint continuousOn_secondPricePayment)
    fun x hx => ?_
  exact mul_le_mul_of_nonneg_right (firstPricePayment_le_secondPricePayment haff hx)
    (h.marginalPdf_pos hx).le

end SymmetricAuction

end Auctions
