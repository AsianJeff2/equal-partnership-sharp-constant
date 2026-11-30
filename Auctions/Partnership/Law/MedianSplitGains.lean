/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.IntervalRestrict
import Auctions.Partnership.Law.LayerCake
import Auctions.Partnership.Law.MedianSplit

/-!
# The gains of the median-split rule

With `F`, `H` the distribution functions of `L₀`, `L₁`, put `X = 2 * F - 1`, `Y = 1 - 2 * H`,
`J = ∫ z in a..b, X z * Y z` and `K m = Y m * ∫ z in a..m, X z + X m * ∫ z in m..b, Y z`.  For
medians `a` of `L₀` and `b` of `L₁` and a cut `a ≤ m ≤ b`, the gains of the median-split rule at
equal shares are `firstBest (1/2) L₀ L₁ - (J - K m) / 4`.

The loss relative to the first best is the expected forgone trade in the two regions
`{θ 0 < θ 1 ≤ m}` and `{m < θ 0 < θ 1}`; the weighted layer-cake formula turns the two terms
into `∫ z in a..m, (F z - 1/2) * (H m - H z)` and `∫ z in m..b, (F z - F m) * (1/2 - H z)`.

## Main definitions

* `LawTwoPartner.splitX`, `LawTwoPartner.splitY`, `LawTwoPartner.splitJ`,
  `LawTwoPartner.splitK`.

## Main statements

* `LawTwoPartner.gains_splitRule_eq_sub`, `LawTwoPartner.integral_lossLow`,
  `LawTwoPartner.integral_lossHigh`.
* `LawTwoPartner.gains_splitRule`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (L₀ L₁ : ValueLaw) (a b m : ℝ)

/-- `X = 2 * F - 1`, with `F` the distribution function of `L₀`. -/
noncomputable def splitX (z : ℝ) : ℝ :=
  2 * L₀.cdf z - 1

/-- `Y = 1 - 2 * H`, with `H` the distribution function of `L₁`. -/
noncomputable def splitY (z : ℝ) : ℝ :=
  1 - 2 * L₁.cdf z

/-- `J = ∫ z in a..b, X z * Y z`. -/
noncomputable def splitJ : ℝ :=
  ∫ z in a..b, splitX L₀ z * splitY L₁ z

/-- `K m = Y m * ∫ z in a..m, X z + X m * ∫ z in m..b, Y z`. -/
noncomputable def splitK : ℝ :=
  splitY L₁ m * (∫ z in a..m, splitX L₀ z) + splitX L₀ m * ∫ z in m..b, splitY L₁ z

variable {L₀ L₁ a b}

/-- A measurable function that is bounded in absolute value is integrable for a law. -/
theorem integrable_law_of_abs_le (L : ValueLaw) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ s, |f s| ≤ C) : Integrable f L.law :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hC s)

variable (L₀ L₁) in
/-- A measurable weight with values in `[0, 1]` times the positive part of `θ 1 - θ 0` is
integrable for the prior. -/
theorem integrable_weight_mul_max {w : (Fin 2 → ℝ) → ℝ} (hw : Measurable w)
    (hb : ∀ θ, w θ ∈ Icc (0 : ℝ) 1) :
    Integrable (fun θ => w θ * max (θ 1 - θ 0) 0) (prior L₀ L₁) := by
  refine Integrable.mono' ((integrable_firstBest (1 / 2) L₀ L₁).const_mul 2)
    (hw.mul (((measurable_pi_apply 1).sub (measurable_pi_apply 0)).max
      measurable_const)).aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs]
  have h := hb θ
  have hm : 0 ≤ max (θ 1 - θ 0) 0 := le_max_right _ _
  rw [abs_of_nonneg (mul_nonneg h.1 hm)]
  rcases le_total (θ 0) (θ 1) with h01 | h01
  · rw [max_eq_left (by linarith : 0 ≤ θ 1 - θ 0), max_eq_right h01]; nlinarith [h.2]
  · rw [max_eq_right (by linarith : θ 1 - θ 0 ≤ 0), max_eq_left h01]; nlinarith

/-- The gains integrand of the median-split share at a profile: the first-best integrand minus
the forgone trade in the two regions.

Proof sketch.  Unfold `splitShare`.  If `θ 1 ≤ θ 0`: `max (θ 1 - θ 0) 0 = 0`,
`max (θ 0) (θ 1) = θ 0`, `ring`.  Otherwise `max (θ 1 - θ 0) 0 = θ 1 - θ 0` and
`max (θ 0) (θ 1) = θ 1`; split on `θ 1 ≤ m` (then `θ 0 ≤ m`) and on `m < θ 0` (then `m < θ 1`),
simplify the conditionals (`ite_eq_left`, `ite_eq_right`) and `ring` in each of the three cases. -/
theorem gains_integrand_splitShare (θ : Fin 2 → ℝ) :
    (splitShare L₀ L₁ a b m θ - 1 / 2) * θ 0 +
        ((1 - splitShare L₀ L₁ a b m θ) - (1 - 1 / 2)) * θ 1 =
      (max (θ 0) (θ 1) - (1 / 2 * θ 0 + (1 - 1 / 2) * θ 1)) -
        ((1 - L₀.lowerSel a (θ 0)) * (if θ 0 ≤ m then (1 : ℝ) else 0)) *
          (if θ 1 ≤ m then (1 : ℝ) else 0) * max (θ 1 - θ 0) 0 -
        (if m < θ 0 then (1 : ℝ) else 0) *
          (L₁.lowerSel b (θ 1) * (if m < θ 1 then (1 : ℝ) else 0)) * max (θ 1 - θ 0) 0 := by
  unfold splitShare
  rcases le_or_gt (θ 1) (θ 0) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : θ 1 - θ 0 ≤ 0)]
    split_ifs <;> first | (exfalso; linarith) | ring1
  · rw [max_eq_right h.le, max_eq_left (by linarith : (0 : ℝ) ≤ θ 1 - θ 0)]
    split_ifs <;> first | (exfalso; linarith) | ring1

/-- The gains of the median-split rule are the first best minus the two expected losses.

Proof sketch.  Unfold `gains`, `firstBest`; rewrite the integrand with `coe_splitRule` and
`gains_integrand_splitShare` (`integral_congr_ae`), and split with `integral_sub` twice.  The
first-best integrand is integrable by `integrable_firstBest`; each loss integrand is measurable
(`measurable_lowerSel`, `Measurable.ite`, `measurable_pi_apply`) and bounded on the type box by
`|θ 1| + |θ 0|` times `1` (`IsMedian.lowerSel_mem`), so
`Environment.integrable_of_abs_le_on_typeBox` applies. -/
theorem gains_splitRule_eq_sub (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) :
    gains (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) =
      firstBest (1 / 2) L₀ L₁ -
        (∫ θ, ((1 - L₀.lowerSel a (θ 0)) * (if θ 0 ≤ m then (1 : ℝ) else 0)) *
          (if θ 1 ≤ m then (1 : ℝ) else 0) * max (θ 1 - θ 0) 0 ∂prior L₀ L₁) -
        ∫ θ, (if m < θ 0 then (1 : ℝ) else 0) *
          (L₁.lowerSel b (θ 1) * (if m < θ 1 then (1 : ℝ) else 0)) * max (θ 1 - θ 0) 0
          ∂prior L₀ L₁ := by
  have hw1 : Measurable fun θ : Fin 2 → ℝ =>
      (1 - L₀.lowerSel a (θ 0)) * (if θ 0 ≤ m then (1 : ℝ) else 0) *
        (if θ 1 ≤ m then (1 : ℝ) else 0) :=
    ((measurable_const.sub ((L₀.measurable_lowerSel a).comp (measurable_pi_apply 0))).mul
      (Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const)
        measurable_const measurable_const)).mul
      (Measurable.ite (measurableSet_le (measurable_pi_apply 1) measurable_const)
        measurable_const measurable_const)
  have hw2 : Measurable fun θ : Fin 2 → ℝ =>
      (if m < θ 0 then (1 : ℝ) else 0) *
        (L₁.lowerSel b (θ 1) * (if m < θ 1 then (1 : ℝ) else 0)) :=
    (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0))
        measurable_const measurable_const).mul
      (((L₁.measurable_lowerSel b).comp (measurable_pi_apply 1)).mul
        (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 1))
          measurable_const measurable_const))
  have hLow := integrable_weight_mul_max L₀ L₁ hw1 fun θ => by
    have hl := h₀.lowerSel_mem (θ 0)
    split_ifs <;> refine ⟨?_, ?_⟩ <;> nlinarith [hl.1, hl.2]
  have hHigh := integrable_weight_mul_max L₀ L₁ hw2 fun θ => by
    have hl := h₁.lowerSel_mem (θ 1)
    split_ifs <;> refine ⟨?_, ?_⟩ <;> nlinarith [hl.1, hl.2]
  rw [gains, firstBest]
  simp only [coe_splitRule m h₀ h₁, gains_integrand_splitShare]
  have e := integral_sub ((integrable_firstBest (1 / 2) L₀ L₁).sub hLow) hHigh
  have e' := integral_sub (integrable_firstBest (1 / 2) L₀ L₁) hLow
  simp only [Pi.sub_apply] at e e'
  exact e.trans (congrArg (fun x => x - _) e')

/-- The expectation of the unselected part of partner `0`'s law on `{s ≤ z}`, for `z ≤ m`.

Proof sketch.  For `z ≤ m` the factor `if s ≤ m then 1 else 0` is `1` wherever
`if s ≤ z then 1 else 0` is, so the integrand is
`(if s ≤ z then 1 else 0) - L₀.lowerSel a s * (if s ≤ z then 1 else 0)`; `integral_sub`,
`ValueLaw.integral_ite_le` and `IsMedian.integral_lowerSel_mul_ite_le`; `split_ifs`, `ring`. -/
theorem integral_one_sub_lowerSel_mul_ite (h₀ : L₀.IsMedian a) {z : ℝ} (hz : z ≤ m) :
    ∫ s, ((1 - L₀.lowerSel a s) * (if s ≤ m then (1 : ℝ) else 0)) *
        (if s ≤ z then (1 : ℝ) else 0) ∂L₀.law =
      if z < a then 0 else L₀.cdf z - 1 / 2 := by
  have hl := fun s => h₀.lowerSel_mem s
  have hfun : (fun s => ((1 - L₀.lowerSel a s) * (if s ≤ m then (1 : ℝ) else 0)) *
      (if s ≤ z then (1 : ℝ) else 0)) = fun s => (if s ≤ z then (1 : ℝ) else 0) -
        L₀.lowerSel a s * (if s ≤ z then (1 : ℝ) else 0) := by
    funext s
    by_cases hs : s ≤ z
    · rw [ite_eq_left (hs.trans hz), ite_eq_left hs]; ring
    · rw [ite_eq_right hs]; ring
  have hind : Measurable fun s : ℝ => if s ≤ z then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const
  rw [hfun, integral_sub (integrable_law_of_abs_le L₀ hind (C := 1) fun s => by
      split_ifs <;> simp)
    (integrable_law_of_abs_le L₀
      (f := fun s => L₀.lowerSel a s * (if s ≤ z then (1 : ℝ) else 0))
      ((L₀.measurable_lowerSel a).mul hind) (C := 1) fun s => by
      rw [abs_le]; have := hl s; split_ifs <;> refine ⟨?_, ?_⟩ <;> nlinarith [this.1, this.2]),
    L₀.integral_ite_le, h₀.integral_lowerSel_mul_ite_le]
  split_ifs <;> ring

/-- The expected loss in the lower region `{θ 0 < θ 1 ≤ m}` is
`∫ z in a..m, (F z - 1/2) * (H m - H z)`.

Proof sketch.  `integral_mul_mul_max` on `[c, d] = [min L₀.lo L₁.lo, max L₀.hi L₁.hi]`
(`law_Icc_min_max_left`, `law_Icc_min_max_right`; weights bounded by `1`).  For `z ≤ m` the
first inner integral is `integral_one_sub_lowerSel_mul_ite`; the second is
`if z < m then H m - H z else 0` (`ValueLaw.integral_ite_lt_mul_ite_le`, `mul_comm`), and it
vanishes for `m ≤ z`.  So the integrand in `z` is `(F z - 1/2) * (H m - H z)` on `Ioo a m` and
`0` on `Ioo c a` and on `Ioo m d`; since `c ≤ a ≤ m ≤ d` (`IsMedian.mem_Icc`),
`intervalIntegral_eq_of_eq_on_Ioo` gives the claim (three pointwise goals, no integrability
needed). -/
theorem integral_lossLow (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (ham : a ≤ m) (hmb : m ≤ b) :
    ∫ θ, ((1 - L₀.lowerSel a (θ 0)) * (if θ 0 ≤ m then (1 : ℝ) else 0)) *
        (if θ 1 ≤ m then (1 : ℝ) else 0) * max (θ 1 - θ 0) 0 ∂prior L₀ L₁ =
      ∫ z in a..m, (L₀.cdf z - 1 / 2) * (L₁.cdf m - L₁.cdf z) := by
  have hl := fun s => h₀.lowerSel_mem s
  have hc : min L₀.lo L₁.lo ≤ a := (min_le_left _ _).trans h₀.mem_Icc.1
  have hd : m ≤ max L₀.hi L₁.hi := hmb.trans (h₁.mem_Icc.2.trans (le_max_right _ _))
  refine (integral_mul_mul_max L₀ L₁
    (φ := fun s => (1 - L₀.lowerSel a s) * (if s ≤ m then (1 : ℝ) else 0))
    (ψ := fun t => if t ≤ m then (1 : ℝ) else 0) (Cφ := 1) (Cψ := 1)
    ((measurable_const.sub (L₀.measurable_lowerSel a)).mul
      (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
        measurable_const))
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
        measurable_const)
    (fun s => by
      rw [abs_le]; have := hl s; split_ifs <;> refine ⟨?_, ?_⟩ <;> nlinarith [this.1, this.2])
    (fun t => by split_ifs <;> simp)
    (law_Icc_min_max_left L₀ L₁) (law_Icc_min_max_right L₀ L₁)).trans ?_
  have h2 : ∀ z, ∫ t, (if t ≤ m then (1 : ℝ) else 0) * (if z < t then (1 : ℝ) else 0) ∂L₁.law =
      if z < m then L₁.cdf m - L₁.cdf z else 0 := fun z => by
    rw [← L₁.integral_ite_lt_mul_ite_le z m]
    congr 1
    funext t
    ring
  refine intervalIntegral_eq_of_eq_on_Ioo hc ham hd (fun z hz => ?_) (fun z hz => ?_)
    (fun z hz => ?_)
  · rw [integral_one_sub_lowerSel_mul_ite m h₀ (hz.2.le.trans ham), ite_eq_left hz.2, zero_mul]
  · rw [integral_one_sub_lowerSel_mul_ite m h₀ hz.2.le, ite_eq_right (not_lt.2 hz.1.le), h2,
      ite_eq_left hz.2]
  · rw [h2, ite_eq_right (not_lt.2 hz.1.le), mul_zero]

/-- The expectation of the selected part of partner `1`'s law on `{z < t}`, for `m ≤ z`.

Proof sketch.  For `m ≤ z` the factor `if m < t then 1 else 0` is `1` wherever
`if z < t then 1 else 0` is, and `(if z < t then 1 else 0) = 1 - (if t ≤ z then 1 else 0)`, so
the integral is `1/2 - (if z < b then H z else 1/2)` by `IsMedian.integral_lowerSel` and
`IsMedian.integral_lowerSel_mul_ite_le`. -/
theorem integral_lowerSel_mul_ite_lt_mul_ite (h₁ : L₁.IsMedian b) {z : ℝ} (hz : m ≤ z) :
    ∫ t, (L₁.lowerSel b t * (if m < t then (1 : ℝ) else 0)) *
        (if z < t then (1 : ℝ) else 0) ∂L₁.law =
      if z < b then 1 / 2 - L₁.cdf z else 0 := by
  have hl := fun t => h₁.lowerSel_mem t
  have hfun : (fun t => (L₁.lowerSel b t * (if m < t then (1 : ℝ) else 0)) *
      (if z < t then (1 : ℝ) else 0)) = fun t => L₁.lowerSel b t -
        L₁.lowerSel b t * (if t ≤ z then (1 : ℝ) else 0) := by
    funext t
    by_cases ht : t ≤ z
    · rw [ite_eq_right (not_lt.2 ht), ite_eq_left ht]; ring
    · rw [not_le] at ht
      rw [ite_eq_left ht, ite_eq_left (hz.trans_lt ht), ite_eq_right (not_le.2 ht)]; ring
  have hind : Measurable fun t : ℝ => if t ≤ z then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const
  rw [hfun, integral_sub (integrable_law_of_abs_le L₁ (L₁.measurable_lowerSel b) (C := 1)
      fun t => by rw [abs_le]; exact ⟨by linarith [(hl t).1], (hl t).2⟩)
    (integrable_law_of_abs_le L₁
      (f := fun t => L₁.lowerSel b t * (if t ≤ z then (1 : ℝ) else 0))
      ((L₁.measurable_lowerSel b).mul hind) (C := 1) fun t => by
      rw [abs_le]; have := hl t; split_ifs <;> refine ⟨?_, ?_⟩ <;> nlinarith [this.1, this.2]),
    h₁.integral_lowerSel, h₁.integral_lowerSel_mul_ite_le]
  split_ifs <;> ring

/-- The expected loss in the upper region `{m < θ 0 < θ 1}` is
`∫ z in m..b, (F z - F m) * (1/2 - H z)`.

Proof sketch.  As `integral_lossLow`.  The first inner integral is
`if m < z then F z - F m else 0` (`ValueLaw.integral_ite_lt_mul_ite_le`); for `m ≤ z` the second
is `integral_lowerSel_mul_ite_lt_mul_ite`.  The integrand in `z` is
`(F z - F m) * (1/2 - H z)` on `Ioo m b` and `0` on `Ioo c m` and on `Ioo b d`; conclude with
`intervalIntegral_eq_of_eq_on_Ioo` (`c ≤ m ≤ b ≤ d`). -/
theorem integral_lossHigh (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (ham : a ≤ m)
    (hmb : m ≤ b) :
    ∫ θ, (if m < θ 0 then (1 : ℝ) else 0) *
        (L₁.lowerSel b (θ 1) * (if m < θ 1 then (1 : ℝ) else 0)) * max (θ 1 - θ 0) 0
        ∂prior L₀ L₁ =
      ∫ z in m..b, (L₀.cdf z - L₀.cdf m) * (1 / 2 - L₁.cdf z) := by
  have hl := fun t => h₁.lowerSel_mem t
  have hc : min L₀.lo L₁.lo ≤ m := (min_le_left _ _).trans (h₀.mem_Icc.1.trans ham)
  have hd : b ≤ max L₀.hi L₁.hi := h₁.mem_Icc.2.trans (le_max_right _ _)
  refine (integral_mul_mul_max L₀ L₁
    (φ := fun s => if m < s then (1 : ℝ) else 0)
    (ψ := fun t => L₁.lowerSel b t * (if m < t then (1 : ℝ) else 0)) (Cφ := 1) (Cψ := 1)
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const)
    ((L₁.measurable_lowerSel b).mul
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const))
    (fun s => by split_ifs <;> simp)
    (fun t => by
      rw [abs_le]; have := hl t; split_ifs <;> refine ⟨?_, ?_⟩ <;> nlinarith [this.1, this.2])
    (law_Icc_min_max_left L₀ L₁) (law_Icc_min_max_right L₀ L₁)).trans ?_
  refine intervalIntegral_eq_of_eq_on_Ioo hc hmb hd (fun z hz => ?_) (fun z hz => ?_)
    (fun z hz => ?_)
  · rw [L₀.integral_ite_lt_mul_ite_le, ite_eq_right (not_lt.2 hz.2.le), zero_mul]
  · rw [L₀.integral_ite_lt_mul_ite_le, ite_eq_left hz.1,
      integral_lowerSel_mul_ite_lt_mul_ite m h₁ hz.1.le, ite_eq_left hz.2]
  · rw [integral_lowerSel_mul_ite_lt_mul_ite m h₁ (hmb.trans hz.1.le),
      ite_eq_right (not_lt.2 hz.1.le), mul_zero]

/-- **Headline.**  For medians `a` of `L₀` and `b` of `L₁` and a cut `a ≤ m ≤ b`, the gains of
the median-split rule at equal shares are `firstBest (1/2) L₀ L₁ - (J - K m) / 4`.

Proof sketch.  `gains_splitRule_eq_sub`, `integral_lossLow`, `integral_lossHigh`.  Pointwise
`(F z - 1/2) * (H m - H z) = (X z * Y z - splitY L₁ m * X z) / 4` and
`(F z - F m) * (1/2 - H z) = (X z * Y z - splitX L₀ m * Y z) / 4` (`ring`); integrate with
`intervalIntegral.integral_sub`, `intervalIntegral.integral_const_mul`,
`intervalIntegral.integral_div` (the integrands are measurable and bounded, hence interval
integrable by `intervalIntegrable_of_abs_le`) and join `∫ a..m` and `∫ m..b` of `X * Y` with
`intervalIntegral.integral_add_adjacent_intervals`. -/
theorem gains_splitRule (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (ham : a ≤ m) (hmb : m ≤ b) :
    gains (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) =
      firstBest (1 / 2) L₀ L₁ - (splitJ L₀ L₁ a b - splitK L₀ L₁ a b m) / 4 := by
  rw [gains_splitRule_eq_sub m h₀ h₁, integral_lossLow m h₀ h₁ ham hmb,
    integral_lossHigh m h₀ h₁ ham hmb]
  have hX : Measurable (splitX L₀) :=
    (measurable_const.mul L₀.monotone_cdf.measurable).sub measurable_const
  have hY : Measurable (splitY L₁) :=
    measurable_const.sub (measurable_const.mul L₁.monotone_cdf.measurable)
  have hXb : ∀ z, |splitX L₀ z| ≤ 1 := fun z => by
    rw [abs_le, splitX]; constructor <;> linarith [L₀.cdf_nonneg z, L₀.cdf_le_one z]
  have hYb : ∀ z, |splitY L₁ z| ≤ 1 := fun z => by
    rw [abs_le, splitY]; constructor <;> linarith [L₁.cdf_nonneg z, L₁.cdf_le_one z]
  have iX := intervalIntegrable_of_abs_le hX hXb
  have iY := intervalIntegrable_of_abs_le hY hYb
  have iXY := intervalIntegrable_of_abs_le (f := fun z => splitX L₀ z * splitY L₁ z)
      (hX.mul hY) (C := 1) fun z => by
    rw [abs_mul]
    nlinarith [hXb z, hYb z, abs_nonneg (splitX L₀ z), abs_nonneg (splitY L₁ z)]
  have e1 : ∫ z in a..m, (L₀.cdf z - 1 / 2) * (L₁.cdf m - L₁.cdf z) =
      ((∫ z in a..m, splitX L₀ z * splitY L₁ z) - splitY L₁ m * ∫ z in a..m, splitX L₀ z) /
        4 := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (iXY a m) ((iX a m).const_mul _),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [splitX, splitY]
    ring
  have e2 : ∫ z in m..b, (L₀.cdf z - L₀.cdf m) * (1 / 2 - L₁.cdf z) =
      ((∫ z in m..b, splitX L₀ z * splitY L₁ z) - splitX L₀ m * ∫ z in m..b, splitY L₁ z) /
        4 := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (iXY m b) ((iY m b).const_mul _),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [splitX, splitY]
    ring
  rw [e1, e2, splitJ, splitK,
    ← intervalIntegral.integral_add_adjacent_intervals (iXY a m) (iXY m b)]
  ring

/-- Sanity check: `X` and `Y` at a point where both distribution functions equal `1/2`. -/
example {z : ℝ} (hF : L₀.cdf z = 1 / 2) (hH : L₁.cdf z = 1 / 2) :
    splitX L₀ z = 0 ∧ splitY L₁ z = 0 := by
  constructor <;> simp [splitX, splitY, hF, hH]

end LawTwoPartner

end Auctions
