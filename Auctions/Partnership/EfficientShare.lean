/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.PostedPrice
import Auctions.Partnership.EfficientRule

/-!
# An efficient share for every pair of value distributions

Partner `0` owns the share `r` and has value distribution `D₀`; partner `1` owns `1 - r` and has
value distribution `D₁` (`TwoPartner.env r D₀ D₁`).

Suppose a point `m` satisfies `D₁.cdf m = r` and `D₀.cdf m = 1 - r`: partner `0` at the value `m`
expects to win the asset with probability `r`, the share already owned, and partner `1` at the
value `m` expects to win with probability `1 - r`.  Then an efficient, Bayesian incentive
compatible, interim individually rational, ex post budget balanced dissolution mechanism exists
(`TwoPartner.exists_isEfficient_of_cdf_eq`), and the second best equals the first best:
`secondBest r D₀ D₁ = firstBest r D₀ D₁` (`TwoPartner.secondBest_eq_firstBest_of_cdf_eq`).

The proof checks the criterion of `TwoPartner.secondBest_eq_firstBest_of_vcgSurplus_nonneg`.
With `g = netGain r`, partner `0`'s interim welfare `t ↦ E[g t v₁]` is smallest at `t = m`
because `D₁.cdf m = r`, partner `1`'s interim welfare `s ↦ E[g v₀ s]` is smallest at `s = m`
because `D₀.cdf m = 1 - r`, and `g v₀ v₁ ≤ g v₀ m + g m v₁` gives
`firstBest ≤ E[g v₀ m] + E[g m v₁]`, the sum of the two least interim welfares.

Such a pair `(m, r)` exists for every `D₀`, `D₁`: the function `D₀.cdf + D₁.cdf` is continuous
and goes from `0` to `2`, so it takes the value `1` at some `m`
(`ValueDistribution.exists_cdf_add_cdf_eq_one`), and `r = D₁.cdf m` works
(`TwoPartner.exists_efficientShare`).  When the supports do not overlap this gives `r = 0` or
`r = 1`.

## Main statements

* `TwoPartner.exists_isEfficient_of_cdf_eq`: at a common quantile an efficient, Bayesian
  incentive compatible, interim individually rational, ex post budget balanced mechanism exists.
* `TwoPartner.secondBest_eq_firstBest_of_cdf_eq`: at a common quantile the second best equals
  the first best.
* `TwoPartner.exists_efficientShare`: every pair of value distributions has a share at which the
  first best is attained.
-/

open MeasureTheory Set

namespace Auctions

namespace TwoPartner

variable {r : ℝ} {D₀ D₁ : ValueDistribution}

/-- For `r ∈ [0, 1]` and every point `m`, the first best is at most the expected first-best gain
of partner `1` at the value `m` plus that of partner `0` at the value `m`. -/
theorem firstBest_le_integral_netGain_add (hr : r ∈ Icc (0 : ℝ) 1) (m : ℝ) :
    firstBest r D₀ D₁ ≤ ∫ v, netGain r v m ∂D₀.law + ∫ v, netGain r m v ∂D₁.law := by
  have hI := BilateralTrade.integrable_prior_add_eval D₀ D₁ (f := fun v => netGain r v m)
    (g := fun v => netGain r m v) (integrable_netGain_right D₀ r m)
    (integrable_netGain_left D₁ r m)
  have hE := BilateralTrade.integral_prior_add_eval D₀ D₁ (f := fun v => netGain r v m)
    (g := fun v => netGain r m v) (integrable_netGain_right D₀ r m)
    (integrable_netGain_left D₁ r m)
  rw [← hE]
  refine integral_mono (integrable_firstBest r D₀ D₁) hI fun θ => ?_
  show max (θ 0) (θ 1) - (r * θ 0 + (1 - r) * θ 1) ≤ netGain r (θ 0) m + netGain r m (θ 1)
  rw [← netGain_def]
  exact netGain_le_add hr (θ 0) m (θ 1)

/-- If `D₁.cdf m = r`, partner `0`'s least interim welfare is at least the expected first-best
gain at the value `m`. -/
theorem integral_netGain_le_minInterimWelfare_zero {m : ℝ} (h₁ : D₁.cdf m = r) :
    ∫ v, netGain r m v ∂D₁.law ≤ (env r D₀ D₁).minInterimWelfare 0 :=
  Environment.le_minInterimWelfare fun t _ => by
    rw [interimWelfare_zero]
    exact integral_netGain_le_left h₁ t

/-- If `D₀.cdf m = 1 - r`, partner `1`'s least interim welfare is at least the expected
first-best gain at the value `m`. -/
theorem integral_netGain_le_minInterimWelfare_one {m : ℝ} (h₀ : D₀.cdf m = 1 - r) :
    ∫ v, netGain r v m ∂D₀.law ≤ (env r D₀ D₁).minInterimWelfare 1 :=
  Environment.le_minInterimWelfare fun s _ => by
    rw [interimWelfare_one]
    exact integral_netGain_le_right h₀ s

/-- At a common quantile the VCG surplus of the dissolution environment is nonnegative. -/
theorem vcgSurplus_nonneg_of_cdf_eq {m : ℝ} (h₁ : D₁.cdf m = r) (h₀ : D₀.cdf m = 1 - r) :
    0 ≤ (env r D₀ D₁).vcgSurplus := by
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨h₁ ▸ D₁.cdf_nonneg m, h₁ ▸ D₁.cdf_le_one m⟩
  have h := firstBest_le_integral_netGain_add (D₀ := D₀) (D₁ := D₁) hr m
  have h0 := integral_netGain_le_minInterimWelfare_zero (D₀ := D₀) h₁
  have h1 := integral_netGain_le_minInterimWelfare_one (D₁ := D₁) h₀
  rw [vcgSurplus_eq]
  linarith

/-- **Headline.**  Let partner `0` own the share `r` and partner `1` the share `1 - r`, with
value distributions `D₀` and `D₁`.  If some point `m` satisfies `D₁.cdf m = r` and
`D₀.cdf m = 1 - r`, then there is an efficient, Bayesian incentive compatible, interim
individually rational, ex post budget balanced dissolution mechanism. -/
theorem exists_isEfficient_of_cdf_eq {m : ℝ} (h₁ : D₁.cdf m = r) (h₀ : D₀.cdf m = 1 - r) :
    ∃ M : Mechanism (env r D₀ D₁), M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced :=
  Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced (E := env r D₀ D₁)
    measurable_efficientRule isEfficient_efficientRule (vcgSurplus_nonneg_of_cdf_eq h₁ h₀)

/-- **Headline.**  Let partner `0` own the share `r` and partner `1` the share `1 - r`, with
value distributions `D₀` and `D₁`.  If some point `m` satisfies `D₁.cdf m = r` and
`D₀.cdf m = 1 - r`, then the second-best gains of dissolving the partnership equal the first-best
gains.  (A mechanism that attains them is given by `exists_isEfficient_of_cdf_eq`.) -/
theorem secondBest_eq_firstBest_of_cdf_eq {m : ℝ} (h₁ : D₁.cdf m = r) (h₀ : D₀.cdf m = 1 - r) :
    secondBest r D₀ D₁ = firstBest r D₀ D₁ :=
  secondBest_eq_firstBest_of_vcgSurplus_nonneg ⟨h₁ ▸ D₁.cdf_nonneg m, h₁ ▸ D₁.cdf_le_one m⟩
    (vcgSurplus_nonneg_of_cdf_eq h₁ h₀)

variable (D₀ D₁)

/-- **Headline.**  For every pair of value distributions `D₀`, `D₁` there are a point `m` and a
share `r ∈ [0, 1]` with `D₁.cdf m = r` and `D₀.cdf m = 1 - r`; at this share the second-best
gains of dissolving the partnership equal the first-best gains. -/
theorem exists_efficientShare :
    ∃ m r : ℝ, r ∈ Icc (0 : ℝ) 1 ∧ D₁.cdf m = r ∧ D₀.cdf m = 1 - r ∧
      secondBest r D₀ D₁ = firstBest r D₀ D₁ := by
  obtain ⟨m, hm⟩ := ValueDistribution.exists_cdf_add_cdf_eq_one D₀ D₁
  have h₀ : D₀.cdf m = 1 - D₁.cdf m := by linarith
  exact ⟨m, D₁.cdf m, ⟨D₁.cdf_nonneg m, D₁.cdf_le_one m⟩, rfl, h₀,
    secondBest_eq_firstBest_of_cdf_eq rfl h₀⟩

/-- Every pair of value distributions has a share in `[0, 1]` at which the first best is
attained. -/
theorem exists_secondBest_eq_firstBest :
    ∃ r ∈ Icc (0 : ℝ) 1, secondBest r D₀ D₁ = firstBest r D₀ D₁ := by
  obtain ⟨_, r, hr, -, -, h⟩ := exists_efficientShare D₀ D₁
  exact ⟨r, hr, h⟩

variable {D₀ D₁}

/-- Supports that do not overlap, partner `0` below partner `1`: the efficient share is `r = 0`
(partner `1`, who has the higher value, owns everything). -/
theorem secondBest_zero_eq_firstBest_of_le (h : D₀.hi ≤ D₁.lo) :
    secondBest 0 D₀ D₁ = firstBest 0 D₀ D₁ :=
  secondBest_eq_firstBest_of_cdf_eq (m := D₀.hi) (D₁.cdf_of_le_lo h) (by rw [D₀.cdf_hi, sub_zero])

/-- Supports that do not overlap, partner `1` below partner `0`: the efficient share is `r = 1`
(partner `0`, who has the higher value, owns everything). -/
theorem secondBest_one_eq_firstBest_of_le (h : D₁.hi ≤ D₀.lo) :
    secondBest 1 D₀ D₁ = firstBest 1 D₀ D₁ :=
  secondBest_eq_firstBest_of_cdf_eq (m := D₁.hi) D₁.cdf_hi (by rw [D₀.cdf_of_le_lo h, sub_self])

/-- Sanity check (Cramton, Gibbons and Klemperer's equal-shares case for two partners): two
partners with the uniform distribution on `[0, 1]` and equal shares attain the first best; the
common quantile is the median `m = 1 / 2`. -/
example :
    secondBest (1 / 2) (ValueDistribution.uniform 0 1 one_pos)
        (ValueDistribution.uniform 0 1 one_pos) =
      firstBest (1 / 2) (ValueDistribution.uniform 0 1 one_pos)
        (ValueDistribution.uniform 0 1 one_pos) :=
  secondBest_eq_firstBest_of_cdf_eq (m := 1 / 2)
    (by rw [ValueDistribution.cdf_uniform one_pos ⟨by norm_num, by norm_num⟩]; norm_num)
    (by rw [ValueDistribution.cdf_uniform one_pos ⟨by norm_num, by norm_num⟩]; norm_num)

/-- An instance with different distributions: partner `0` uniform on `[0, 1]`, partner `1`
uniform on `[0, 2]`.  At `m = 2 / 3` partner `1`'s distribution function is `1 / 3`, the
probability that partner `0` at the value `m` has the higher value, and partner `0`'s is `2 / 3`;
so the first best is attained when partner `0`, whose values are lower, owns `r = 1 / 3`. -/
example :
    secondBest (1 / 3) (ValueDistribution.uniform 0 1 one_pos)
        (ValueDistribution.uniform 0 2 two_pos) =
      firstBest (1 / 3) (ValueDistribution.uniform 0 1 one_pos)
        (ValueDistribution.uniform 0 2 two_pos) :=
  secondBest_eq_firstBest_of_cdf_eq (m := 2 / 3)
    (by rw [ValueDistribution.cdf_uniform two_pos ⟨by norm_num, by norm_num⟩]; norm_num)
    (by rw [ValueDistribution.cdf_uniform one_pos ⟨by norm_num, by norm_num⟩]; norm_num)

end TwoPartner

end Auctions
