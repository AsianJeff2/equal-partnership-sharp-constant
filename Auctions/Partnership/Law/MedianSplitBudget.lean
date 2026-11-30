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

* `LawTwoPartner.gainDensity`.

## Main statements

* `LawTwoPartner.gains_splitRule_eq_intervalIntegral`,
  `LawTwoPartner.rentDensity_le_gainDensity`, `LawTwoPartner.rent_add_rent_le_gains`.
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

variable {L₀ L₁ a b m}

/-- The gains of the median-split rule as one Lebesgue integral.

Proof sketch.  `gains_splitRule_eq_sub`, `integral_lossLow`, `integral_lossHigh`, and
`firstBest_half_eq_intervalIntegral` on `[c, d] = [min L₀.lo L₁.lo, max L₀.hi L₁.hi]`.  Since
`c ≤ a ≤ m ≤ b ≤ d` (`IsMedian.mem_Icc`), `∫ z in a..m, f z = ∫ z in c..d, if a < z ∧ z ≤ m then
f z else 0` (`intervalIntegral.integral_of_le`, `integral_indicator measurableSet_Ioc`,
`Ioc a m ⊆ Ioc c d`), and the same on `(m, b]`.  Join the three integrals over `c..d` with
`intervalIntegral.integral_sub` and `intervalIntegral.integral_const_mul`; all integrands are
measurable and bounded, hence interval integrable. -/
theorem gains_splitRule_eq_intervalIntegral (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b)
    (ham : a ≤ m) (hmb : m ≤ b) :
    gains (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) =
      ∫ z in (min L₀.lo L₁.lo)..(max L₀.hi L₁.hi), gainDensity L₀ L₁ a b m z := by
  sorry

/-- Away from `a`, `m`, `b` and from the atoms of the two laws, the rent density is at most the
gains density.

Proof sketch.  Rewrite `cdfLeft` with `hF`, `hH` and the slopes with the closed forms of
`Auctions.Partnership.Law.MedianSplit`; write `F = L₀.cdf z`, `H = L₁.cdf z`.

* `z < a`: `ℓ z = 1` (`ValueLaw.lowerSel_of_lt`), slopes `H - 1/2` and `F - 1/2`; the difference
  of the two sides is `F * H ≥ 0`.
* `a < z < m`: `ℓ z = 0`, slopes `H m - 1/2` and `0`; the difference is `H m / 2 ≥ 0`.
* `m < z < b`: `k z = 1`, slopes `0` and `F m - 1/2`; the difference is `(1 - F m) / 2 ≥ 0`.
* `b < z`: `k z = 0`, slopes `H - 1/2` and `F - 1/2`; the difference is
  `(1 - F) * (1 - H) ≥ 0`.

In each case unfold `gainDensity`, resolve the conditionals and close with `nlinarith` from
`L.cdf_nonneg`, `L.cdf_le_one` (`mul_nonneg`). -/
theorem rentDensity_le_gainDensity (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (ham : a < m)
    (hmb : m < b) {z : ℝ} (hza : z ≠ a) (hzm : z ≠ m) (hzb : z ≠ b)
    (hF : L₀.cdfLeft z = L₀.cdf z) (hH : L₁.cdfLeft z = L₁.cdf z) :
    (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 0 z *
          ((if m < z then (1 : ℝ) else 0) - L₀.cdfLeft z) +
        (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 1 z *
          ((if m < z then (1 : ℝ) else 0) - L₁.cdfLeft z) ≤
      gainDensity L₀ L₁ a b m z := by
  sorry

/-- The two expected rents of the median-split rule with anchor `m` sum to at most its gains.

Proof sketch.  With `c = min L₀.lo L₁.lo`, `d = max L₀.hi L₁.hi`: the rents are
`rent_eq_intervalIntegral_ite` (`law_Icc_min_max_left`, `law_Icc_min_max_right`, `laws_zero`,
`laws_one`; `m ∈ [c, d]` from `IsMedian.mem_Icc`), the gains are
`gains_splitRule_eq_intervalIntegral`.  Add the two rent integrals
(`intervalIntegral.integral_add`; integrands measurable and bounded) and compare with
`intervalIntegral.integral_mono_ae`: the inequality `rentDensity_le_gainDensity` holds outside
`{a, m, b}` and the set where `cdfLeft ≠ cdf` for one of the laws, a Lebesgue-null set
(`ValueLaw.cdfLeft_ae_eq_cdf`, `Set.Finite.measure_zero`). -/
theorem rent_add_rent_le_gains (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (ham : a < m)
    (hmb : m < b) :
    rent (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) m 0 +
        rent (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) m 1 ≤
      gains (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) := by
  sorry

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
