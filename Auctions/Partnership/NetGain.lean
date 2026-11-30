/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.TwoPartner
import Auctions.Probability.CdfLine

/-!
# The first-best gain at a pair of values

For shares `r`, `1 - r` and values `a` (partner `0`) and `b` (partner `1`), the first-best gain is

`TwoPartner.netGain r a b = max a b - (r * a + (1 - r) * b)
  = r * max (b - a) 0 + (1 - r) * max (a - b) 0`.

For `r ∈ [0, 1]` it is a convex, positively homogeneous function of `a - b`.  This file collects
the three pointwise inequalities that follow, and their integrated forms against the law of a
`ValueDistribution`:

* a supporting line in the first argument at `m`, with slope `1{b ≤ m} - r`
  (`netGain_add_le_left`), whose expectation over `b` has slope `F.cdf m - r`; so if
  `F.cdf m = r`, then `t ↦ E[netGain r t b]` is smallest at `t = m` (`integral_netGain_le_left`);
* a supporting line in the second argument at `m`, with slope `1{a ≤ m} - (1 - r)`
  (`netGain_add_le_right`); so if `F.cdf m = 1 - r`, then `s ↦ E[netGain r a s]` is smallest at
  `s = m` (`integral_netGain_le_right`);
* subadditivity through an intermediate point: `netGain r a b ≤ netGain r a m + netGain r m b`
  (`netGain_le_add`).
-/

open MeasureTheory Set

namespace Auctions

namespace TwoPartner

variable {r : ℝ}

/-- The first-best gain at the values `a` of partner `0` and `b` of partner `1`, for the shares
`r` and `1 - r`: the higher value minus the share-weighted value of the initial ownership. -/
def netGain (r a b : ℝ) : ℝ :=
  max a b - (r * a + (1 - r) * b)

theorem netGain_def (r a b : ℝ) : netGain r a b = max a b - (r * a + (1 - r) * b) :=
  rfl

/-- The first-best gain splits into the two directions of trade. -/
theorem netGain_eq (r a b : ℝ) :
    netGain r a b = r * max (b - a) 0 + (1 - r) * max (a - b) 0 :=
  firstBest_integrand_eq r a b

theorem netGain_nonneg (hr : r ∈ Icc (0 : ℝ) 1) (a b : ℝ) : 0 ≤ netGain r a b := by
  rw [netGain_eq]
  exact add_nonneg (mul_nonneg hr.1 (le_max_right _ _))
    (mul_nonneg (sub_nonneg.2 hr.2) (le_max_right _ _))

@[simp] theorem netGain_self (r a : ℝ) : netGain r a a = 0 := by
  simp [netGain_eq]

/-- The first-best gain is measurable in the pair of values. -/
theorem measurable_netGain (r : ℝ) : Measurable fun p : ℝ × ℝ => netGain r p.1 p.2 :=
  (measurable_fst.max measurable_snd).sub
    ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))

/-- A supporting line in partner `0`'s value: for `r ∈ [0, 1]`,
`netGain r m b + (t - m) * (1{b ≤ m} - r) ≤ netGain r t b`.

Proof sketch.  Unfold `netGain`; split on `b ≤ m` (`split_ifs`) and on `t ≤ b`
(`le_total`), rewrite the two maxima (`max_eq_left`, `max_eq_right`) and close each case with
`nlinarith`, using `hr.1`, `hr.2` and the sign of `t - b`. -/
theorem netGain_add_le_left (hr : r ∈ Icc (0 : ℝ) 1) (m t b : ℝ) :
    netGain r m b + (t - m) * ((if b ≤ m then 1 else 0) - r) ≤ netGain r t b := by
  have h0 := hr.1
  have h1 := sub_nonneg.2 hr.2
  unfold netGain
  split_ifs with h
  · rcases le_total t b with h' | h'
    · rw [max_eq_left h, max_eq_right h']
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h'), mul_nonneg h1 (sub_nonneg.2 h')]
    · rw [max_eq_left h, max_eq_left h']
      nlinarith
  · rcases le_total t b with h' | h'
    · rw [max_eq_right (not_le.1 h).le, max_eq_right h']
      nlinarith
    · rw [max_eq_right (not_le.1 h).le, max_eq_left h']
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h'), mul_nonneg h1 (sub_nonneg.2 h')]

/-- A supporting line in partner `1`'s value: for `r ∈ [0, 1]`,
`netGain r a m + (s - m) * (1{a ≤ m} - (1 - r)) ≤ netGain r a s`.

Proof sketch.  As `netGain_add_le_left`: split on `a ≤ m` and on `a ≤ s`, rewrite the maxima,
`nlinarith`. -/
theorem netGain_add_le_right (hr : r ∈ Icc (0 : ℝ) 1) (m s a : ℝ) :
    netGain r a m + (s - m) * ((if a ≤ m then 1 else 0) - (1 - r)) ≤ netGain r a s := by
  have h0 := hr.1
  have h1 := sub_nonneg.2 hr.2
  unfold netGain
  split_ifs with h
  · rcases le_total a s with h' | h'
    · rw [max_eq_right h, max_eq_right h']
      nlinarith
    · rw [max_eq_right h, max_eq_left h']
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h'), mul_nonneg h1 (sub_nonneg.2 h')]
  · rcases le_total a s with h' | h'
    · rw [max_eq_left (not_le.1 h).le, max_eq_right h']
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h'), mul_nonneg h1 (sub_nonneg.2 h')]
    · rw [max_eq_left (not_le.1 h).le, max_eq_left h']
      nlinarith

/-- Subadditivity through an intermediate point: for `r ∈ [0, 1]`,
`netGain r a b ≤ netGain r a m + netGain r m b`.

Proof sketch.  Rewrite with `netGain_eq`.  From `b - a = (b - m) + (m - a)`,
`max (b - a) 0 ≤ max (b - m) 0 + max (m - a) 0` and likewise for `a - b`
(`max_le`, `le_max_left`, `le_max_right`, `linarith`); multiply by `r ≥ 0` and `1 - r ≥ 0`
(`mul_le_mul_of_nonneg_left`) and add. -/
theorem netGain_le_add (hr : r ∈ Icc (0 : ℝ) 1) (a m b : ℝ) :
    netGain r a b ≤ netGain r a m + netGain r m b := by
  rw [netGain_eq, netGain_eq, netGain_eq]
  have h1 : max (b - a) 0 ≤ max (m - a) 0 + max (b - m) 0 :=
    max_le (by linarith [le_max_left (m - a) 0, le_max_left (b - m) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have h2 : max (a - b) 0 ≤ max (a - m) 0 + max (m - b) 0 :=
    max_le (by linarith [le_max_left (a - m) 0, le_max_left (m - b) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have h3 := mul_le_mul_of_nonneg_left h1 hr.1
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hr.2)
  linarith

variable (F : ValueDistribution)

/-- The first-best gain against a fixed value `t` of partner `0` is integrable in partner `1`'s
value.

Proof sketch.  `MeasureTheory.Integrable.of_bound` with measurability from `measurable_netGain`
composed with `v ↦ (t, v)` and an almost-everywhere bound from `F.ae_mem_Icc`: on `[F.lo, F.hi]`
the function `v ↦ netGain r t v` is continuous, hence bounded
(`IsCompact.exists_bound_of_continuousOn isCompact_Icc`), or bound it by hand with
`|max t v| ≤ |t| + |v|`. -/
theorem integrable_netGain_left (r t : ℝ) : Integrable (fun v => netGain r t v) F.law := by
  have hc : Continuous fun v => netGain r t v := by
    unfold netGain; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc F.lo F.hi)).exists_bound_of_continuousOn
    hc.continuousOn
  refine Integrable.of_bound hc.measurable.aestronglyMeasurable C ?_
  filter_upwards [F.ae_mem_Icc] with v hv
  exact hC v hv

/-- The first-best gain against a fixed value `s` of partner `1` is integrable in partner `0`'s
value.

Proof sketch.  As `integrable_netGain_left`, composing `measurable_netGain` with
`v ↦ (v, s)`. -/
theorem integrable_netGain_right (r s : ℝ) : Integrable (fun v => netGain r v s) F.law := by
  have hc : Continuous fun v => netGain r v s := by
    unfold netGain; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc F.lo F.hi)).exists_bound_of_continuousOn
    hc.continuousOn
  refine Integrable.of_bound hc.measurable.aestronglyMeasurable C ?_
  filter_upwards [F.ae_mem_Icc] with v hv
  exact hC v hv

variable {F}

/-- If `F.cdf m = r`, the expected first-best gain of partner `0` against a partner `1` with law
`F` is smallest at the value `m`: `E[netGain r m v] ≤ E[netGain r t v]` for every `t`.

Proof sketch.  `r ∈ [0, 1]` by `F.cdf_nonneg`, `F.cdf_le_one`.  Integrate
`netGain_add_le_left hr m t v` over `v` (`integral_mono`; the left side is integrable by
`integrable_netGain_left` plus a bounded measurable indicator, `Integrable.add`,
`Integrable.const_mul`, `integrable_const`, `Measurable.ite measurableSet_Iic`).  By
`integral_add`, `integral_const_mul`, `integral_sub`, `F.integral_ite_le` and
`integral_const` (probability measure) the left side is
`∫ netGain r m v + (t - m) * (F.cdf m - r)`, and the last term is `0` by `hm`. -/
theorem integral_netGain_le_left {m : ℝ} (hm : F.cdf m = r) (t : ℝ) :
    ∫ v, netGain r m v ∂F.law ≤ ∫ v, netGain r t v ∂F.law := by
  have hr : r ∈ Icc (0 : ℝ) 1 := hm ▸ ⟨F.cdf_nonneg m, F.cdf_le_one m⟩
  have hi1 := integrable_netGain_left F r m
  have hi2 : Integrable (fun v => (t - m) * ((if v ≤ m then (1 : ℝ) else 0) - r)) F.law :=
    ((F.integrable_ite_le m).sub (integrable_const r)).const_mul (t - m)
  have key : ∫ v, (netGain r m v + (t - m) * ((if v ≤ m then (1 : ℝ) else 0) - r)) ∂F.law ≤
      ∫ v, netGain r t v ∂F.law :=
    integral_mono (hi1.add hi2) (integrable_netGain_left F r t)
      (fun v => netGain_add_le_left hr m t v)
  rw [integral_add hi1 hi2, integral_const_mul,
    integral_sub (F.integrable_ite_le m) (integrable_const r), F.integral_ite_le, hm,
    integral_const] at key
  simpa using key

/-- If `F.cdf m = 1 - r`, the expected first-best gain of partner `1` against a partner `0` with
law `F` is smallest at the value `m`: `E[netGain r v m] ≤ E[netGain r v s]` for every `s`.

Proof sketch.  `r ∈ [0, 1]` because `1 - r = F.cdf m ∈ [0, 1]`.  Integrate
`netGain_add_le_right hr m s v` over `v` as in `integral_netGain_le_left`; the extra term is
`(s - m) * (F.cdf m - (1 - r)) = 0`. -/
theorem integral_netGain_le_right {m : ℝ} (hm : F.cdf m = 1 - r) (s : ℝ) :
    ∫ v, netGain r v m ∂F.law ≤ ∫ v, netGain r v s ∂F.law := by
  have hr : r ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [F.cdf_nonneg m, F.cdf_le_one m]
  have hi1 := integrable_netGain_right F r m
  have hi2 : Integrable (fun v => (s - m) * ((if v ≤ m then (1 : ℝ) else 0) - (1 - r)))
      F.law :=
    ((F.integrable_ite_le m).sub (integrable_const (1 - r))).const_mul (s - m)
  have key : ∫ v, (netGain r v m + (s - m) * ((if v ≤ m then (1 : ℝ) else 0) - (1 - r)))
      ∂F.law ≤ ∫ v, netGain r v s ∂F.law :=
    integral_mono (hi1.add hi2) (integrable_netGain_right F r s)
      (fun v => netGain_add_le_right hr m s v)
  rw [integral_add hi1 hi2, integral_const_mul,
    integral_sub (F.integrable_ite_le m) (integrable_const (1 - r)), F.integral_ite_le, hm,
    integral_const] at key
  simpa using key

/-- Sanity check: with equal shares the first-best gain is half the distance of the values. -/
example (a b : ℝ) : netGain (1 / 2) a b = |a - b| / 2 := by
  rcases le_total a b with h | h
  · rw [netGain_def, max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
    ring
  · rw [netGain_def, max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
    ring

/-- Sanity check: with `r = 1` (partner `0` owns everything) the first-best gain is the gain from
partner `0` selling to partner `1`. -/
example (a b : ℝ) : netGain 1 a b = max (b - a) 0 := by
  simp [netGain_eq]

end TwoPartner

end Auctions
