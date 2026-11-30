/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Anchored
import Auctions.Partnership.Law.MedianSplitGains

/-!
# The median-split rule is feasible

For medians `a` of `L₀`, `b` of `L₁` and a cut `a < m < b`, the two expected rents of the
median-split rule with anchor `m` sum to at most its gains.  Both sides are written as Lebesgue
integrals over the interval `[min lo, max hi]`, and the integrands are compared pointwise: away
from `a`, `m`, `b` and the atoms of the two laws, the gains density exceeds the rent density by
`F * H` below `a`, by `H m / 2` on `(a, m)`, by `(1 - F m) / 2` on `(m, b)` and by
`(1 - F) * (1 - H)` above `b`.  With `LawTwoPartner.gains_mem_feasibleGains_of_anchored` the
gains of the rule are therefore attained by a Bayesian incentive compatible, interim
individually rational, ex post budget balanced mechanism.

## Main definitions

* `LawTwoPartner.gainDensity`, `LawTwoPartner.rentDensity`.

## Main statements

* `LawTwoPartner.intervalIntegrable_gainDensity`, `LawTwoPartner.intervalIntegrable_rentDensity`
  and the interval integrability of their pieces.
* `LawTwoPartner.gains_splitRule_eq_intervalIntegral`,
  `LawTwoPartner.rent_add_rent_eq_intervalIntegral`.
* `LawTwoPartner.rentDensity_add_of_lt_left`, `LawTwoPartner.rentDensity_add_of_mem_Ioo_left`,
  `LawTwoPartner.rentDensity_add_of_mem_Ioo_right`, `LawTwoPartner.rentDensity_add_of_right_lt`:
  the difference of the two densities in the four regions.
* `LawTwoPartner.rentDensity_le_gainDensity`, `LawTwoPartner.ae_rentDensity_le_gainDensity`,
  `LawTwoPartner.rent_add_rent_le_gains`.
* `LawTwoPartner.splitRule_gains_mem_feasibleGains`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (L₀ L₁ : ValueLaw) (a b m : ℝ)

/-- The density in `z` of the gains of the median-split rule: the first-best density minus the
loss densities on `(a, m]` and `(m, b]`. -/
noncomputable def gainDensity (z : ℝ) : ℝ :=
  1 / 2 * (L₀.cdf z * (1 - L₁.cdf z) + L₁.cdf z * (1 - L₀.cdf z)) -
    (if a < z ∧ z ≤ m then (L₀.cdf z - 1 / 2) * (L₁.cdf m - L₁.cdf z) else 0) -
    (if m < z ∧ z ≤ b then (L₀.cdf z - L₀.cdf m) * (1 / 2 - L₁.cdf z) else 0)

/-- The density in `z` of the sum of the two expected rents of the median-split rule with anchor
`m`: partner `i`'s interim slope at `z` times `1{m < z} - P(vᵢ < z)`, summed over the two
partners. -/
noncomputable def rentDensity (z : ℝ) : ℝ :=
  (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 0 z *
      ((if m < z then (1 : ℝ) else 0) - L₀.cdfLeft z) +
    (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 1 z *
      ((if m < z then (1 : ℝ) else 0) - L₁.cdfLeft z)

/-- The first-best density `1/2 * (F (1 - H) + H (1 - F))` is interval integrable on every
interval. -/
theorem intervalIntegrable_firstBestDensity (u v : ℝ) :
    IntervalIntegrable
      (fun z => 1 / 2 * (L₀.cdf z * (1 - L₁.cdf z) + L₁.cdf z * (1 - L₀.cdf z))) volume u v := by
  have hF := L₀.monotone_cdf.measurable
  have hH := L₁.monotone_cdf.measurable
  refine Auctions.intervalIntegrable_of_abs_le (C := 1) (measurable_const.mul
    ((hF.mul (measurable_const.sub hH)).add (hH.mul (measurable_const.sub hF))))
    (fun z => ?_) u v
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  have f0 := L₀.cdf_nonneg z
  have f1 := L₀.cdf_le_one z
  have h0 := L₁.cdf_nonneg z
  have h1 := L₁.cdf_le_one z
  rw [abs_le]; constructor <;>
    nlinarith [mul_nonneg f0 (sub_nonneg.2 h1), mul_nonneg h0 (sub_nonneg.2 f1),
      mul_le_of_le_one_left (sub_nonneg.2 h1) f1, mul_le_of_le_one_left (sub_nonneg.2 f1) h1]

/-- The loss density on `(a, m]` is interval integrable on every interval. -/
theorem intervalIntegrable_lossLowDensity (u v : ℝ) :
    IntervalIntegrable
      (fun z => if a < z ∧ z ≤ m then (L₀.cdf z - 1 / 2) * (L₁.cdf m - L₁.cdf z) else 0)
      volume u v := by
  have hF := L₀.monotone_cdf.measurable
  have hH := L₁.monotone_cdf.measurable
  refine Auctions.intervalIntegrable_of_abs_le (C := 1) (Measurable.ite measurableSet_Ioc
    ((hF.sub measurable_const).mul (measurable_const.sub hH)) measurable_const)
    (fun z => ?_) u v
  simp only [Pi.mul_apply, Pi.sub_apply]
  have f0 := L₀.cdf_nonneg z
  have f1 := L₀.cdf_le_one z
  have h0 := L₁.cdf_nonneg z
  have h1 := L₁.cdf_le_one z
  have h0' := L₁.cdf_nonneg m
  have h1' := L₁.cdf_le_one m
  split_ifs
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)).trans
      (abs_le.2 ⟨by linarith, by linarith⟩)
  · simp

/-- The loss density on `(m, b]` is interval integrable on every interval. -/
theorem intervalIntegrable_lossHighDensity (u v : ℝ) :
    IntervalIntegrable
      (fun z => if m < z ∧ z ≤ b then (L₀.cdf z - L₀.cdf m) * (1 / 2 - L₁.cdf z) else 0)
      volume u v := by
  have hF := L₀.monotone_cdf.measurable
  have hH := L₁.monotone_cdf.measurable
  refine Auctions.intervalIntegrable_of_abs_le (C := 1) (Measurable.ite measurableSet_Ioc
    ((hF.sub measurable_const).mul (measurable_const.sub hH)) measurable_const)
    (fun z => ?_) u v
  simp only [Pi.mul_apply, Pi.sub_apply]
  have f0 := L₀.cdf_nonneg z
  have f1 := L₀.cdf_le_one z
  have h0 := L₁.cdf_nonneg z
  have h1 := L₁.cdf_le_one z
  have f0' := L₀.cdf_nonneg m
  have f1' := L₀.cdf_le_one m
  split_ifs
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)).trans
      (abs_le.2 ⟨by linarith, by linarith⟩)
  · simp

/-- The gains density is interval integrable on every interval.

Proof.  Each of its three terms is measurable (`ValueLaw.monotone_cdf`, `Measurable.ite` with
`measurableSet_Ioc`) and at most `1` in absolute value, hence interval integrable
(`intervalIntegrable_firstBestDensity`, `intervalIntegrable_lossLowDensity`,
`intervalIntegrable_lossHighDensity`). -/
theorem intervalIntegrable_gainDensity (u v : ℝ) :
    IntervalIntegrable (gainDensity L₀ L₁ a b m) volume u v :=
  ((intervalIntegrable_firstBestDensity L₀ L₁ u v).sub
    (intervalIntegrable_lossLowDensity L₀ L₁ a m u v)).sub
    (intervalIntegrable_lossHighDensity L₀ L₁ b m u v)

/-- Each summand of the rent density, the interim slope of partner `i` times
`1{m < z} - G z` for a monotone `G` with values in `[0, 1]`, is interval integrable on every
interval. -/
theorem intervalIntegrable_interimSlope_mul (i : Fin 2) {G : ℝ → ℝ} (hG : Monotone G)
    (g0 : ∀ z, 0 ≤ G z) (g1 : ∀ z, G z ≤ 1) (u v : ℝ) :
    IntervalIntegrable (fun z => (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) i z *
      ((if m < z then (1 : ℝ) else 0) - G z)) volume u v := by
  obtain ⟨B, hB⟩ := (env (1 / 2) L₀ L₁).exists_abs_interimSlope_le (splitRule L₀ L₁ a b m) i
  refine Auctions.intervalIntegrable_of_abs_le (C := B * 1)
    (((env (1 / 2) L₀ L₁).measurable_interimSlope (measurable_splitRule L₀ L₁ a b m) i).mul
      ((Measurable.ite measurableSet_Ioi measurable_const measurable_const).sub
        hG.measurable)) (fun z => ?_) u v
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [abs_mul]
  refine mul_le_mul (hB z) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hB z))
  have := g0 z
  have := g1 z
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-- The rent density is interval integrable on every interval.

Proof sketch.  Each summand is the product of an interim slope, interval integrable by
`Environment.intervalIntegrable_interimSlope (measurable_splitRule L₀ L₁ a b m)`, and a
measurable function bounded by `1` in absolute value (`ValueLaw.monotone_cdfLeft`,
`ValueLaw.cdfLeft_nonneg`, `ValueLaw.cdfLeft_le_one`): `IntervalIntegrable.mul_bdd` (or
`intervalIntegrable_of_abs_le` for the product, with `Environment.measurable_interimSlope` and
`Environment.exists_abs_interimSlope_le`); then `IntervalIntegrable.add`. -/
theorem intervalIntegrable_rentDensity (u v : ℝ) :
    IntervalIntegrable (rentDensity L₀ L₁ a b m) volume u v :=
  (intervalIntegrable_interimSlope_mul L₀ L₁ a b m 0 L₀.monotone_cdfLeft L₀.cdfLeft_nonneg
    L₀.cdfLeft_le_one u v).add
    (intervalIntegrable_interimSlope_mul L₀ L₁ a b m 1 L₁.monotone_cdfLeft L₁.cdfLeft_nonneg
      L₁.cdfLeft_le_one u v)

variable {L₀ L₁ a b m}

/-- The gains of the median-split rule as one Lebesgue integral.

Proof sketch.  `gains_splitRule_eq_sub`, `integral_lossLow`, `integral_lossHigh`, and
`firstBest_half_eq_intervalIntegral` on `[c, d] = [min L₀.lo L₁.lo, max L₀.hi L₁.hi]`.  Since
`c ≤ a ≤ m ≤ b ≤ d` (`IsMedian.mem_Icc`), `∫ z in a..m, f z = ∫ z in c..d, if a < z ∧ z ≤ m then
f z else 0` (`intervalIntegral_ite_mem_Ioc`), and the same on `(m, b]`.  Join the three
integrals over `c..d` with `intervalIntegral.integral_sub` and
`intervalIntegral.integral_const_mul`; all integrands are measurable and bounded, hence interval
integrable (`intervalIntegrable_of_abs_le`). -/
theorem gains_splitRule_eq_intervalIntegral (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b)
    (ham : a ≤ m) (hmb : m ≤ b) :
    gains (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) =
      ∫ z in (min L₀.lo L₁.lo)..(max L₀.hi L₁.hi), gainDensity L₀ L₁ a b m z := by
  have hca : min L₀.lo L₁.lo ≤ a := (min_le_left _ _).trans h₀.mem_Icc.1
  have hcm : min L₀.lo L₁.lo ≤ m := hca.trans ham
  have hbd : b ≤ max L₀.hi L₁.hi := h₁.mem_Icc.2.trans (le_max_right _ _)
  have hmd : m ≤ max L₀.hi L₁.hi := hmb.trans hbd
  rw [gains_splitRule_eq_sub m h₀ h₁, integral_lossLow m h₀ h₁ ham hmb,
    integral_lossHigh m h₀ h₁ ham hmb,
    firstBest_half_eq_intervalIntegral L₀ L₁ (law_Icc_min_max_left L₀ L₁)
      (law_Icc_min_max_right L₀ L₁),
    ← intervalIntegral_ite_mem_Ioc _ hca ham hmd, ← intervalIntegral_ite_mem_Ioc _ hcm hmb hbd,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub,
    ← intervalIntegral.integral_sub]
  · rfl
  · exact (intervalIntegrable_firstBestDensity L₀ L₁ _ _).sub
      (intervalIntegrable_lossLowDensity L₀ L₁ a m _ _)
  · exact intervalIntegrable_lossHighDensity L₀ L₁ b m _ _
  · exact intervalIntegrable_firstBestDensity L₀ L₁ _ _
  · exact intervalIntegrable_lossLowDensity L₀ L₁ a m _ _

/-- Below `a` the gains density exceeds the rent density by `F z * H z`.

Proof.  The closed forms of the slopes at `z ≤ m`, with `ℓ z = 1`: the slopes are `H z - 1/2`
and `F z - 1/2`, and both conditionals of the gains density vanish. -/
theorem rentDensity_add_of_lt_left (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (ham : a < m)
    {z : ℝ} (hz : z < a) (hF : L₀.cdfLeft z = L₀.cdf z) (hH : L₁.cdfLeft z = L₁.cdf z) :
    rentDensity L₀ L₁ a b m z + L₀.cdf z * L₁.cdf z = gainDensity L₀ L₁ a b m z := by
  have hzm : z ≤ m := hz.le.trans ham.le
  have h1 : ¬m < z := not_lt.2 hzm
  have h2 : ¬a < z := not_lt.2 hz.le
  rw [rentDensity, gainDensity, interimSlope_splitRule_zero_of_le m h₀ h₁ hzm,
    interimSlope_splitRule_one_of_le m h₀ h₁ hzm, L₀.lowerSel_of_lt hz, hF, hH]
  simp only [h1, h2, hz.le, false_and, ite_true, ite_false]
  ring

/-- On `(a, m)` the gains density exceeds the rent density by `H m / 2`.

Proof.  The closed forms of the slopes at `z ≤ m`, with `ℓ z = 0`: the slopes are `H m - 1/2`
and `0`. -/
theorem rentDensity_add_of_mem_Ioo_left (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) {z : ℝ}
    (hza : a < z) (hzm : z < m) (hF : L₀.cdfLeft z = L₀.cdf z) :
    rentDensity L₀ L₁ a b m z + L₁.cdf m / 2 = gainDensity L₀ L₁ a b m z := by
  have h1 : ¬m < z := not_lt.2 hzm.le
  have h4 : ¬z ≤ a := not_le.2 hza
  rw [rentDensity, gainDensity, interimSlope_splitRule_zero_of_le m h₀ h₁ hzm.le,
    interimSlope_splitRule_one_of_le m h₀ h₁ hzm.le, L₀.lowerSel_of_gt hza, hF]
  simp only [h1, h4, hza, hzm.le, false_and, and_self, ite_true, ite_false]
  ring

/-- On `(m, b)` the gains density exceeds the rent density by `(1 - F m) / 2`.

Proof.  The closed forms of the slopes at `m < z`, with `k z = 1`: the slopes are `0` and
`F m - 1/2`. -/
theorem rentDensity_add_of_mem_Ioo_right (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) {z : ℝ}
    (hmz : m < z) (hzb : z < b) (hH : L₁.cdfLeft z = L₁.cdf z) :
    rentDensity L₀ L₁ a b m z + (1 - L₀.cdf m) / 2 = gainDensity L₀ L₁ a b m z := by
  have h2 : ¬z ≤ m := not_le.2 hmz
  rw [rentDensity, gainDensity, interimSlope_splitRule_zero_of_lt m h₀ h₁ hmz,
    interimSlope_splitRule_one_of_lt m h₀ h₁ hmz, L₁.lowerSel_of_lt hzb, hH]
  simp only [hmz, hzb, hzb.le, h2, and_false, and_self, ite_true, ite_false]
  ring

/-- Above `b` the gains density exceeds the rent density by `(1 - F z) * (1 - H z)`.

Proof.  The closed forms of the slopes at `m < z`, with `k z = 0`: the slopes are `H z - 1/2`
and `F z - 1/2`, and both conditionals of the gains density vanish. -/
theorem rentDensity_add_of_right_lt (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (hmb : m < b)
    {z : ℝ} (hz : b < z) (hF : L₀.cdfLeft z = L₀.cdf z) (hH : L₁.cdfLeft z = L₁.cdf z) :
    rentDensity L₀ L₁ a b m z + (1 - L₀.cdf z) * (1 - L₁.cdf z) =
      gainDensity L₀ L₁ a b m z := by
  have hmz : m < z := hmb.trans hz
  have h1 : ¬z < b := not_lt.2 hz.le
  have h2 : ¬z ≤ m := not_le.2 hmz
  have h3 : ¬z ≤ b := not_le.2 hz
  rw [rentDensity, gainDensity, interimSlope_splitRule_zero_of_lt m h₀ h₁ hmz,
    interimSlope_splitRule_one_of_lt m h₀ h₁ hmz, L₁.lowerSel_of_gt hz, hF, hH]
  simp only [hmz, h1, h2, h3, and_false, ite_true, ite_false]
  ring

/-- Away from `a`, `m`, `b` and from the atoms of the two laws, the rent density is at most the
gains density.

Proof.  The four cases `z < a`, `a < z < m`, `m < z < b`, `b < z` are
`rentDensity_add_of_lt_left`, `rentDensity_add_of_mem_Ioo_left`,
`rentDensity_add_of_mem_Ioo_right`, `rentDensity_add_of_right_lt`; the four differences `F * H`,
`H m / 2`, `(1 - F m) / 2`, `(1 - F) * (1 - H)` are nonnegative. -/
theorem rentDensity_le_gainDensity (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (ham : a < m)
    (hmb : m < b) {z : ℝ} (hza : z ≠ a) (hzm : z ≠ m) (hzb : z ≠ b)
    (hF : L₀.cdfLeft z = L₀.cdf z) (hH : L₁.cdfLeft z = L₁.cdf z) :
    (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 0 z *
          ((if m < z then (1 : ℝ) else 0) - L₀.cdfLeft z) +
        (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 1 z *
          ((if m < z then (1 : ℝ) else 0) - L₁.cdfLeft z) ≤
      gainDensity L₀ L₁ a b m z := by
  change rentDensity L₀ L₁ a b m z ≤ gainDensity L₀ L₁ a b m z
  rcases lt_or_gt_of_ne hza with h | h
  · have key := rentDensity_add_of_lt_left h₀ h₁ ham h hF hH
    nlinarith [mul_nonneg (L₀.cdf_nonneg z) (L₁.cdf_nonneg z)]
  rcases lt_or_gt_of_ne hzm with h' | h'
  · have key := rentDensity_add_of_mem_Ioo_left h₀ h₁ h h' hF
    linarith [L₁.cdf_nonneg m]
  rcases lt_or_gt_of_ne hzb with h'' | h''
  · have key := rentDensity_add_of_mem_Ioo_right h₀ h₁ h' h'' hH
    linarith [L₀.cdf_le_one m]
  · have key := rentDensity_add_of_right_lt h₀ h₁ hmb h'' hF hH
    nlinarith [mul_nonneg (sub_nonneg.2 (L₀.cdf_le_one z)) (sub_nonneg.2 (L₁.cdf_le_one z))]

/-- For Lebesgue-almost every `z` the rent density is at most the gains density.

Proof.  `rentDensity_le_gainDensity` applies outside `{a, m, b}` and the set where `cdfLeft` and
`cdf` differ for one of the two laws, a Lebesgue-null set (`ValueLaw.cdfLeft_ae_eq_cdf`). -/
theorem ae_rentDensity_le_gainDensity (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (ham : a < m)
    (hmb : m < b) :
    ∀ᵐ z ∂(volume : Measure ℝ), rentDensity L₀ L₁ a b m z ≤ gainDensity L₀ L₁ a b m z := by
  have hne : ∀ᵐ z ∂(volume : Measure ℝ), z ∉ ({a, m, b} : Set ℝ) :=
    (Set.toFinite {a, m, b}).countable.ae_notMem volume
  filter_upwards [L₀.cdfLeft_ae_eq_cdf, L₁.cdfLeft_ae_eq_cdf, hne] with z hF hH hz
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
  exact rentDensity_le_gainDensity h₀ h₁ ham hmb hz.1 hz.2.1 hz.2.2 hF hH

/-- The two expected rents of the median-split rule with anchor `m` as one Lebesgue integral.

Proof sketch.  With `c = min L₀.lo L₁.lo`, `d = max L₀.hi L₁.hi`: `rent_eq_intervalIntegral_ite`
for both partners (`law_Icc_min_max_left`, `law_Icc_min_max_right`, `laws_zero`, `laws_one`;
`m ∈ Icc c d` because `c ≤ a ≤ m ≤ b ≤ d`, `IsMedian.mem_Icc`).  Add the two integrals with
`intervalIntegral.integral_add`; each integrand is the product of an interval integrable slope
and a bounded measurable function, as in `intervalIntegrable_rentDensity`. -/
theorem rent_add_rent_eq_intervalIntegral (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b)
    (ham : a ≤ m) (hmb : m ≤ b) :
    rent (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) m 0 +
        rent (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) m 1 =
      ∫ z in (min L₀.lo L₁.lo)..(max L₀.hi L₁.hi), rentDensity L₀ L₁ a b m z := by
  have hm : m ∈ Icc (min L₀.lo L₁.lo) (max L₀.hi L₁.hi) :=
    ⟨(min_le_left _ _).trans (h₀.mem_Icc.1.trans ham),
      hmb.trans (h₁.mem_Icc.2.trans (le_max_right _ _))⟩
  rw [rent_eq_intervalIntegral_ite (r := 1 / 2) (L₀ := L₀) (L₁ := L₁)
      (hy := measurable_splitRule L₀ L₁ a b m) (m := m) 0
      (by simpa using law_Icc_min_max_left L₀ L₁) hm,
    rent_eq_intervalIntegral_ite (r := 1 / 2) (L₀ := L₀) (L₁ := L₁)
      (hy := measurable_splitRule L₀ L₁ a b m) (m := m) 1
      (by simpa using law_Icc_min_max_right L₀ L₁) hm,
    ← intervalIntegral.integral_add]
  · rfl
  · exact intervalIntegrable_interimSlope_mul L₀ L₁ a b m 0 L₀.monotone_cdfLeft
      L₀.cdfLeft_nonneg L₀.cdfLeft_le_one _ _
  · exact intervalIntegrable_interimSlope_mul L₀ L₁ a b m 1 L₁.monotone_cdfLeft
      L₁.cdfLeft_nonneg L₁.cdfLeft_le_one _ _

/-- The two expected rents of the median-split rule with anchor `m` sum to at most its gains.

Proof.  Both sides are integrals over `[min L₀.lo L₁.lo, max L₀.hi L₁.hi]`
(`rent_add_rent_eq_intervalIntegral`, `gains_splitRule_eq_intervalIntegral`) of interval
integrable densities, compared almost everywhere by `ae_rentDensity_le_gainDensity`. -/
theorem rent_add_rent_le_gains (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (ham : a < m)
    (hmb : m < b) :
    rent (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) m 0 +
        rent (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) m 1 ≤
      gains (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) := by
  have hcd : min L₀.lo L₁.lo ≤ max L₀.hi L₁.hi :=
    (min_le_left _ _).trans ((h₀.mem_Icc.1.trans h₀.mem_Icc.2).trans (le_max_left _ _))
  rw [rent_add_rent_eq_intervalIntegral h₀ h₁ ham.le hmb.le,
    gains_splitRule_eq_intervalIntegral h₀ h₁ ham.le hmb.le]
  exact intervalIntegral.integral_mono_ae hcd (intervalIntegrable_rentDensity L₀ L₁ a b m _ _)
    (intervalIntegrable_gainDensity L₀ L₁ a b m _ _)
    (ae_rentDensity_le_gainDensity h₀ h₁ ham hmb)

/-- **Headline.**  For medians `a` of `L₀` and `b` of `L₁` and every cut `a < m < b`, the gains
of the median-split rule at equal shares are attained by a Bayesian incentive compatible,
interim individually rational, ex post budget balanced mechanism. -/
theorem splitRule_gains_mem_feasibleGains (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b)
    (ham : a < m) (hmb : m < b) :
    gains (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) ∈ feasibleGains (1 / 2) L₀ L₁ :=
  gains_mem_feasibleGains_of_anchored (1 / 2) L₀ L₁ (measurable_splitRule L₀ L₁ a b m) m
    (Fin.forall_fin_two.2
      ⟨(monotone_interimSlope_splitRule_zero m h₀ h₁ ham hmb).monotoneOn _,
        (monotone_interimSlope_splitRule_one m h₀ h₁ ham hmb).monotoneOn _⟩)
    (fun i _ hu => interimSlope_splitRule_nonpos m h₀ h₁ ham hmb i hu)
    (fun i _ hu => interimSlope_splitRule_nonneg m h₀ h₁ ham hmb i hu)
    (rent_add_rent_le_gains h₀ h₁ ham hmb)

/-- For medians `a` of `L₀` and `b` of `L₁` and every cut `a < m < b`,
`firstBest (1/2) L₀ L₁ - (J - K m) / 4` is at most the second best. -/
theorem firstBest_sub_le_secondBest (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (ham : a < m)
    (hmb : m < b) :
    firstBest (1 / 2) L₀ L₁ - (splitJ L₀ L₁ a b - splitK L₀ L₁ a b m) / 4 ≤
      secondBest (1 / 2) L₀ L₁ := by
  rw [← gains_splitRule m h₀ h₁ ham.le hmb.le]
  exact le_secondBest_of_mem ⟨by norm_num, by norm_num⟩
    (splitRule_gains_mem_feasibleGains h₀ h₁ ham hmb)

/-- Sanity check: below `a` the gains density is the first-best density. -/
example {z : ℝ} (hz : z < a) (ham : a ≤ m) :
    gainDensity L₀ L₁ a b m z =
      1 / 2 * (L₀.cdf z * (1 - L₁.cdf z) + L₁.cdf z * (1 - L₀.cdf z)) := by
  have h1 : ¬(a < z ∧ z ≤ m) := fun h => absurd h.1 (not_lt.2 hz.le)
  have h2 : ¬(m < z ∧ z ≤ b) := fun h => absurd h.1 (not_lt.2 (hz.le.trans ham))
  simp [gainDensity, h1, h2]

end LawTwoPartner

end Auctions
