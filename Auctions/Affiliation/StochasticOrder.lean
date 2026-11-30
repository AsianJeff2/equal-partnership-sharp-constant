/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Affiliation.Conditional

/-!
# Affiliation orders the conditional distributions

If the own signal `X` and the highest rival signal `Y` are affiliated, a higher own signal
makes high rival signals more likely, in two senses (Krishna, *Auction Theory*, Chapter 6;
Milgrom and Weber, 1982):

* the reverse hazard rate `g(y | x) / G(y | x)` is nondecreasing in `x`
  (`SignalDensity.IsAffiliated.revHazard_mono`);
* the conditional distribution function `G(y | x)` is nonincreasing in `x`: first-order
  stochastic dominance (`SignalDensity.IsAffiliated.condCdf_anti`).

Both follow, without derivatives and without exchanging integrals, from one inequality between
partial integrals (`SignalDensity.IsAffiliated.pdf_mul_cum_le`):
`h x s * ∫ t in 0..y, h x' t ≤ h x' s * ∫ t in 0..y, h x t` for `x ≤ x'` and `y ≤ s`,
obtained by integrating the TP2 inequality in `t`.  At `s = y` it is the reverse hazard rate
order; integrating it over `s ∈ [y, hi]` gives stochastic dominance.
-/

open Set Function MeasureTheory intervalIntegral

namespace Auctions

namespace SignalDensity

variable {h : SignalDensity} {x x' y s : ℝ}

/-- The workhorse: for `x ≤ x'` and `0 ≤ y ≤ s ≤ hi`,
`h x s * cum x' y ≤ h x' s * cum x y`.  Proof: the TP2 inequality at `t ≤ s` reads
`h x s * h x' t ≤ h x' s * h x t`; integrate over `t ∈ [0, y]`. -/
theorem IsAffiliated.pdf_mul_cum_le (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi)
    (hx' : x' ∈ Icc 0 h.hi) (hxx : x ≤ x') (hy : 0 ≤ y) (hys : y ≤ s) (hs : s ≤ h.hi) :
    h.pdf x s * h.cum x' y ≤ h.pdf x' s * h.cum x y := by
  have hsub : uIcc 0 y ⊆ Icc 0 h.hi := by
    rw [uIcc_of_le hy]; exact Icc_subset_Icc_right (hys.trans hs)
  unfold cum
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine integral_mono_on hy ?_ ?_ fun t ht => ?_
  · exact ((h.continuousOn_pdf_right hx').mono hsub).intervalIntegrable.const_mul _
  · exact ((h.continuousOn_pdf_right hx).mono hsub).intervalIntegrable.const_mul _
  · have := haff.tp2 hx hx' (y := t) (y' := s) ⟨ht.1, ht.2.trans (hys.trans hs)⟩
      ⟨hy.trans hys, hs⟩ hxx (ht.2.trans hys)
    linarith [mul_comm (h.pdf x' s) (h.pdf x t)]

/-- **Headline** (reverse hazard rate order).  Under affiliation the reverse hazard rate
`g(y | x) / G(y | x)` is nondecreasing in the own signal `x`, at every `y ∈ [0, hi]`.
Proof: at `y = 0` both sides are `0` (`revHazard_zero`).  For `y > 0` the two partial integrals
are positive (`cum_pos`), so by `div_le_div_iff₀` the claim is `pdf_mul_cum_le` at `s = y`
(up to `mul_comm`). -/
theorem IsAffiliated.revHazard_mono (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi)
    (hx' : x' ∈ Icc 0 h.hi) (hxx : x ≤ x') (hy : y ∈ Icc 0 h.hi) :
    h.revHazard x y ≤ h.revHazard x' y := by
  rcases hy.1.eq_or_lt with rfl | hy0
  · simp
  have hy' : y ∈ Ioc 0 h.hi := ⟨hy0, hy.2⟩
  unfold revHazard
  rw [div_le_div_iff₀ (h.cum_pos hx hy') (h.cum_pos hx' hy')]
  have := haff.pdf_mul_cum_le hx hx' hxx hy.1 le_rfl hy.2
  linarith [mul_comm (h.pdf x' y) (h.cum x y)]

/-- The partial integral and the integral over the rest add up to the marginal. -/
theorem cum_add_integral (hx : x ∈ Icc 0 h.hi) (hy : y ∈ Icc 0 h.hi) :
    h.cum x y + ∫ s in y..h.hi, h.pdf x s = h.marginal x :=
  integral_add_adjacent_intervals (h.intervalIntegrable_pdf hx ⟨le_rfl, h.hi_pos.le⟩ hy)
    (h.intervalIntegrable_pdf hx hy ⟨h.hi_pos.le, le_rfl⟩)

/-- Integrating the workhorse inequality over `s ∈ [y, hi]`:
`(∫ s in y..hi, h x s) * cum x' y ≤ (∫ s in y..hi, h x' s) * cum x y`.
Proof: `intervalIntegral.integral_mul_const` on both sides, then
`intervalIntegral.integral_mono_on` (`hy.2`, `intervalIntegrable_pdf` with
`IntervalIntegrable.mul_const`), the pointwise inequality being `pdf_mul_cum_le` at
`s ∈ [y, hi]`. -/
theorem IsAffiliated.integral_pdf_mul_cum_le (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi)
    (hx' : x' ∈ Icc 0 h.hi) (hxx : x ≤ x') (hy : y ∈ Icc 0 h.hi) :
    (∫ s in y..h.hi, h.pdf x s) * h.cum x' y ≤ (∫ s in y..h.hi, h.pdf x' s) * h.cum x y := by
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  refine integral_mono_on hy.2 ?_ ?_ fun s hs => ?_
  · exact (h.intervalIntegrable_pdf hx hy ⟨h.hi_pos.le, le_rfl⟩).mul_const _
  · exact (h.intervalIntegrable_pdf hx' hy ⟨h.hi_pos.le, le_rfl⟩).mul_const _
  · exact haff.pdf_mul_cum_le hx hx' hxx hy.1 hs.1 hs.2

/-- `marginal x * cum x' y ≤ marginal x' * cum x y` for `x ≤ x'`: stochastic dominance before
dividing.  Proof: substitute `∫ s in y..hi, h x s = marginal x - cum x y` (`cum_add_integral`)
in `integral_pdf_mul_cum_le`; the terms `cum x y * cum x' y` cancel (`nlinarith` or
`linarith` after `ring_nf`). -/
theorem IsAffiliated.marginal_mul_cum_le (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi)
    (hx' : x' ∈ Icc 0 h.hi) (hxx : x ≤ x') (hy : y ∈ Icc 0 h.hi) :
    h.marginal x * h.cum x' y ≤ h.marginal x' * h.cum x y := by
  have h1 := h.cum_add_integral hx hy
  have h2 := h.cum_add_integral hx' hy
  have := haff.integral_pdf_mul_cum_le hx hx' hxx hy
  rw [← h1, ← h2]
  nlinarith [this]

/-- **Headline** (first-order stochastic dominance).  Under affiliation the conditional
distribution function `G(y | x)` of the highest rival signal is nonincreasing in the own
signal `x`, at every `y ∈ [0, hi]`.  Proof: `div_le_div_iff₀` with `marginal_pos`, then
`marginal_mul_cum_le` (up to `mul_comm`). -/
theorem IsAffiliated.condCdf_anti (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi)
    (hx' : x' ∈ Icc 0 h.hi) (hxx : x ≤ x') (hy : y ∈ Icc 0 h.hi) :
    h.condCdf x' y ≤ h.condCdf x y := by
  unfold condCdf
  rw [div_le_div_iff₀ (h.marginal_pos hx') (h.marginal_pos hx)]
  have := haff.marginal_mul_cum_le hx hx' hxx hy
  linarith [mul_comm (h.marginal x) (h.cum x' y), mul_comm (h.marginal x') (h.cum x y)]

theorem IsAffiliated.antitoneOn_condCdf (haff : h.IsAffiliated) (hy : y ∈ Icc 0 h.hi) :
    AntitoneOn (fun x => h.condCdf x y) (Icc 0 h.hi) :=
  fun _ hx _ hx' hxx => haff.condCdf_anti hx hx' hxx hy

theorem IsAffiliated.monotoneOn_revHazard (haff : h.IsAffiliated) (hy : y ∈ Icc 0 h.hi) :
    MonotoneOn (fun x => h.revHazard x y) (Icc 0 h.hi) :=
  fun _ hx _ hx' hxx => haff.revHazard_mono hx hx' hxx hy

end SignalDensity

end Auctions
