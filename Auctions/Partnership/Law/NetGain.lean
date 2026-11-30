/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.NetGain
import Auctions.Probability.CdfLeft

/-!
# The expected first-best gain against a value law with atoms

`TwoPartner.netGain r a b = max a b - (r * a + (1 - r) * b)` is the first-best gain at the
values `a` of partner `0` and `b` of partner `1`.  For a value law `L` the functions
`t ↦ E_L[netGain r t v]` and `s ↦ E_L[netGain r v s]` are convex, with one-sided derivatives
`L.cdf t - r`, `L.cdfLeft t - r` and `L.cdf s - (1 - r)`, `L.cdfLeft s - (1 - r)`.  This file
proves the supporting-line inequalities for both one-sided derivatives and deduces that the
first function is smallest at an `r`-quantile of `L` and the second at a `(1 - r)`-quantile.
With atoms a quantile is a point `m` with `L.cdfLeft m ≤ r ≤ L.cdf m`.

## Main statements

* `LawTwoPartner.netGain_add_le_left_lt`, `LawTwoPartner.netGain_add_le_right_lt`: the
  supporting lines of `TwoPartner.netGain_add_le_left`, `TwoPartner.netGain_add_le_right` with
  the left derivative (strict indicator) in place of the right derivative; they hold for every
  real `r`.
* `LawTwoPartner.integral_netGain_le_left`, `LawTwoPartner.integral_netGain_le_right`: the
  expected first-best gain is smallest at a quantile.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

open TwoPartner (netGain)

variable {r : ℝ}

/-! ### Supporting lines with the left derivative -/

/-- The supporting line of `t ↦ netGain r t b` at `m` with the left derivative
`(if b < m then 1 else 0) - r`, for every real `r`: the terms in `r` cancel, and the inequality
is `max m b + (t - m) * (if b < m then 1 else 0) ≤ max t b`. -/
theorem netGain_add_le_left_lt (r m t b : ℝ) :
    netGain r m b + (t - m) * ((if b < m then 1 else 0) - r) ≤ netGain r t b := by
  unfold netGain
  split_ifs with h
  · rw [max_eq_left h.le]
    linarith [le_max_left t b]
  · rw [max_eq_right (not_lt.1 h)]
    linarith [le_max_right t b]

/-- The supporting line of `s ↦ netGain r a s` at `m` with the left derivative
`(if a < m then 1 else 0) - (1 - r)`, for every real `r`: the terms in `r` cancel, and the
inequality is `max a m + (s - m) * (if a < m then 1 else 0) ≤ max a s`. -/
theorem netGain_add_le_right_lt (r m s a : ℝ) :
    netGain r a m + (s - m) * ((if a < m then 1 else 0) - (1 - r)) ≤ netGain r a s := by
  unfold netGain
  split_ifs with h
  · rw [max_eq_right h.le]
    linarith [le_max_right a s]
  · rw [max_eq_left (not_lt.1 h)]
    linarith [le_max_left a s]

variable (L : ValueLaw)

/-! ### Integrability -/

/-- The first-best gain against a fixed value `t` of partner `0` is integrable in partner `1`'s
value. -/
theorem integrable_netGain_left (r t : ℝ) : Integrable (fun v => netGain r t v) L.law := by
  have hc : Continuous fun v => netGain r t v := by
    unfold netGain; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc L.lo L.hi)).exists_bound_of_continuousOn
    hc.continuousOn
  refine Integrable.of_bound hc.measurable.aestronglyMeasurable C ?_
  filter_upwards [L.ae_mem_Icc] with v hv
  exact hC v hv

/-- The first-best gain against a fixed value `s` of partner `1` is integrable in partner `0`'s
value. -/
theorem integrable_netGain_right (r s : ℝ) : Integrable (fun v => netGain r v s) L.law := by
  have hc : Continuous fun v => netGain r v s := by
    unfold netGain; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc L.lo L.hi)).exists_bound_of_continuousOn
    hc.continuousOn
  refine Integrable.of_bound hc.measurable.aestronglyMeasurable C ?_
  filter_upwards [L.ae_mem_Icc] with v hv
  exact hC v hv

/-! ### Supporting lines of the expected gain -/

/-- The supporting line of `t ↦ E_L[netGain r t v]` at `m` with slope `L.cdf m - r`.

Proof sketch.  Integrate `TwoPartner.netGain_add_le_left hr m t v` over `v` with
`MeasureTheory.integral_mono`: the right side is integrable by `integrable_netGain_left`, the
left side by `integrable_netGain_left`, `ValueLaw.integrable_ite_le` (`.sub`, `.const_mul`,
`integrable_const`).  Compute the integral of the left side with `integral_add`,
`integral_const_mul`, `integral_sub`, `ValueLaw.integral_ite_le` and `integral_const`
(`probReal_univ`): it is `∫ v, netGain r m v ∂L.law + (t - m) * (L.cdf m - r)`. -/
theorem integral_netGain_add_le_left (hr : r ∈ Icc (0 : ℝ) 1) (m t : ℝ) :
    ∫ v, netGain r m v ∂L.law + (t - m) * (L.cdf m - r) ≤ ∫ v, netGain r t v ∂L.law := by
  have hi1 := integrable_netGain_left L r m
  have hi2 : Integrable (fun v => (t - m) * ((if v ≤ m then (1 : ℝ) else 0) - r)) L.law :=
    ((L.integrable_ite_le m).sub (integrable_const r)).const_mul (t - m)
  have key : ∫ v, (netGain r m v + (t - m) * ((if v ≤ m then (1 : ℝ) else 0) - r)) ∂L.law ≤
      ∫ v, netGain r t v ∂L.law :=
    integral_mono (hi1.add hi2) (integrable_netGain_left L r t)
      (fun v => TwoPartner.netGain_add_le_left hr m t v)
  rw [integral_add hi1 hi2, integral_const_mul,
    integral_sub (L.integrable_ite_le m) (integrable_const r), L.integral_ite_le m,
    integral_const] at key
  simpa using key

/-- The supporting line of `t ↦ E_L[netGain r t v]` at `m` with slope `L.cdfLeft m - r`.

Proof sketch.  As `integral_netGain_add_le_left`, integrating `netGain_add_le_left_lt r m t v`
and using `ValueLaw.integrable_ite_lt`, `ValueLaw.integral_ite_lt`.  No condition on `r` is
needed. -/
theorem integral_netGain_add_le_left_lt (r m t : ℝ) :
    ∫ v, netGain r m v ∂L.law + (t - m) * (L.cdfLeft m - r) ≤ ∫ v, netGain r t v ∂L.law := by
  have hi1 := integrable_netGain_left L r m
  have hi2 : Integrable (fun v => (t - m) * ((if v < m then (1 : ℝ) else 0) - r)) L.law :=
    ((L.integrable_ite_lt m).sub (integrable_const r)).const_mul (t - m)
  have key : ∫ v, (netGain r m v + (t - m) * ((if v < m then (1 : ℝ) else 0) - r)) ∂L.law ≤
      ∫ v, netGain r t v ∂L.law :=
    integral_mono (hi1.add hi2) (integrable_netGain_left L r t)
      (fun v => netGain_add_le_left_lt r m t v)
  rw [integral_add hi1 hi2, integral_const_mul,
    integral_sub (L.integrable_ite_lt m) (integrable_const r), L.integral_ite_lt m,
    integral_const] at key
  simpa using key

/-- The supporting line of `s ↦ E_L[netGain r v s]` at `m` with slope `L.cdf m - (1 - r)`.

Proof sketch.  As `integral_netGain_add_le_left`, integrating
`TwoPartner.netGain_add_le_right hr m s v` and using `integrable_netGain_right`,
`ValueLaw.integrable_ite_le`, `ValueLaw.integral_ite_le`. -/
theorem integral_netGain_add_le_right (hr : r ∈ Icc (0 : ℝ) 1) (m s : ℝ) :
    ∫ v, netGain r v m ∂L.law + (s - m) * (L.cdf m - (1 - r)) ≤ ∫ v, netGain r v s ∂L.law := by
  have hi1 := integrable_netGain_right L r m
  have hi2 : Integrable (fun v => (s - m) * ((if v ≤ m then (1 : ℝ) else 0) - (1 - r))) L.law :=
    ((L.integrable_ite_le m).sub (integrable_const (1 - r))).const_mul (s - m)
  have key : ∫ v, (netGain r v m + (s - m) * ((if v ≤ m then (1 : ℝ) else 0) - (1 - r))) ∂L.law ≤
      ∫ v, netGain r v s ∂L.law :=
    integral_mono (hi1.add hi2) (integrable_netGain_right L r s)
      (fun v => TwoPartner.netGain_add_le_right hr m s v)
  rw [integral_add hi1 hi2, integral_const_mul,
    integral_sub (L.integrable_ite_le m) (integrable_const (1 - r)), L.integral_ite_le m,
    integral_const] at key
  simpa using key

/-- The supporting line of `s ↦ E_L[netGain r v s]` at `m` with slope
`L.cdfLeft m - (1 - r)`.

Proof sketch.  As `integral_netGain_add_le_right`, integrating
`netGain_add_le_right_lt r m s v` and using `ValueLaw.integrable_ite_lt`,
`ValueLaw.integral_ite_lt`.  No condition on `r` is needed. -/
theorem integral_netGain_add_le_right_lt (r m s : ℝ) :
    ∫ v, netGain r v m ∂L.law + (s - m) * (L.cdfLeft m - (1 - r)) ≤
      ∫ v, netGain r v s ∂L.law := by
  have hi1 := integrable_netGain_right L r m
  have hi2 : Integrable (fun v => (s - m) * ((if v < m then (1 : ℝ) else 0) - (1 - r))) L.law :=
    ((L.integrable_ite_lt m).sub (integrable_const (1 - r))).const_mul (s - m)
  have key : ∫ v, (netGain r v m + (s - m) * ((if v < m then (1 : ℝ) else 0) - (1 - r))) ∂L.law ≤
      ∫ v, netGain r v s ∂L.law :=
    integral_mono (hi1.add hi2) (integrable_netGain_right L r s)
      (fun v => netGain_add_le_right_lt r m s v)
  rw [integral_add hi1 hi2, integral_const_mul,
    integral_sub (L.integrable_ite_lt m) (integrable_const (1 - r)), L.integral_ite_lt m,
    integral_const] at key
  simpa using key

variable {L}

/-! ### The expected gain is smallest at a quantile -/

/-- If `m` is an `r`-quantile of `L`, that is `L.cdfLeft m ≤ r ≤ L.cdf m`, then the expected
first-best gain of partner `0` against `L` is smallest at the value `m`. -/
theorem integral_netGain_le_left {m : ℝ} (h₁ : L.cdfLeft m ≤ r) (h₂ : r ≤ L.cdf m) (t : ℝ) :
    ∫ v, netGain r m v ∂L.law ≤ ∫ v, netGain r t v ∂L.law := by
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨(L.cdfLeft_nonneg m).trans h₁, h₂.trans (L.cdf_le_one m)⟩
  rcases le_total m t with h | h
  · have h3 := integral_netGain_add_le_left L hr m t
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h₂)]
  · have h3 := integral_netGain_add_le_left_lt L r m t
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h₁)]

/-- If `m` is a `(1 - r)`-quantile of `L`, that is `L.cdfLeft m ≤ 1 - r ≤ L.cdf m`, then the
expected first-best gain of partner `1` against `L` is smallest at the value `m`. -/
theorem integral_netGain_le_right {m : ℝ} (h₁ : L.cdfLeft m ≤ 1 - r) (h₂ : 1 - r ≤ L.cdf m)
    (s : ℝ) : ∫ v, netGain r v m ∂L.law ≤ ∫ v, netGain r v s ∂L.law := by
  have hr : r ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [L.cdf_le_one m], by linarith [L.cdfLeft_nonneg m]⟩
  rcases le_total m s with h | h
  · have h3 := integral_netGain_add_le_right L hr m s
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h₂)]
  · have h3 := integral_netGain_add_le_right_lt L r m s
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h₁)]

/-- Sanity check: at an atom the two supporting lines differ.  With `r = 1 / 2`, `m = b = 0` and
`t = -1` the line with the left derivative gives `1 / 2 ≤ netGain (1 / 2) (-1) 0`, an equality,
while the line with the right derivative gives only `-1 / 2`. -/
example : netGain (1 / 2) 0 0 + ((-1 : ℝ) - 0) * ((if (0 : ℝ) < 0 then 1 else 0) - 1 / 2) =
    netGain (1 / 2) (-1) 0 := by
  norm_num [netGain]

end LawTwoPartner

end Auctions
