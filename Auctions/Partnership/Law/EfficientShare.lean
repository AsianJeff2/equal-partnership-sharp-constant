/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.EfficientRule
import Auctions.Partnership.Law.Quantile

/-!
# The first best at a common quantile, for arbitrary value laws

Let partner `0` own the share `r` and partner `1` the share `1 - r`, with arbitrary value laws
`L₀` and `L₁` (atoms allowed).  If a point `m` is a common quantile at the share `r`
(`LawTwoPartner.IsCommonQuantile`: `P(v₁ < m) ≤ r ≤ P(v₁ ≤ m)` and
`P(v₀ < m) ≤ 1 - r ≤ P(v₀ ≤ m)`), then the VCG surplus of the dissolution environment is
nonnegative: each partner's interim welfare is smallest at the value `m`, and the first-best gain
is subadditive through `m`.  Hence an efficient, Bayesian incentive compatible, interim
individually rational, ex post budget balanced mechanism exists, and the second best equals the
first best.  In particular this holds at every share of the interval
`[shareLo L₀ L₁, shareHi L₀ L₁]`, which is nonempty (`LawTwoPartner.shareLo_le_shareHi`).

For laws with densities this is `TwoPartner.secondBest_eq_firstBest_of_cdf_eq`.

## Main statements

* `LawTwoPartner.exists_isEfficient_of_isCommonQuantile`.
* `LawTwoPartner.secondBest_eq_firstBest_of_isCommonQuantile`.
* `LawTwoPartner.secondBest_eq_firstBest_of_mem_Icc`.
* `LawTwoPartner.exists_secondBest_eq_firstBest`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

open TwoPartner (netGain netGain_def netGain_le_add efficientRule measurable_efficientRule)

variable {r : ℝ} {L₀ L₁ : ValueLaw}

/-- For `r ∈ [0, 1]` and every point `m`, the first best is at most the expected first-best gain
of partner `1` at the value `m` plus that of partner `0` at the value `m`.

Proof sketch.  Port of `TwoPartner.firstBest_le_integral_netGain_add`.  By
`integral_prior_add_eval L₀ L₁` with `f := fun v => netGain r v m`,
`g := fun v => netGain r m v` (integrable by `integrable_netGain_right L₀ r m`,
`integrable_netGain_left L₁ r m`) the right side is
`∫ θ, (netGain r (θ 0) m + netGain r m (θ 1)) ∂prior L₀ L₁`.  Compare with the first best by
`integral_mono` (`integrable_firstBest r L₀ L₁`, `integrable_prior_add_eval`): pointwise this is
`TwoPartner.netGain_le_add hr (θ 0) m (θ 1)` after `netGain_def`. -/
theorem firstBest_le_integral_netGain_add (hr : r ∈ Icc (0 : ℝ) 1) (m : ℝ) :
    firstBest r L₀ L₁ ≤ ∫ v, netGain r v m ∂L₀.law + ∫ v, netGain r m v ∂L₁.law := by
  have hI := integrable_prior_add_eval L₀ L₁ (f := fun v => netGain r v m)
    (g := fun v => netGain r m v) (integrable_netGain_right L₀ r m)
    (integrable_netGain_left L₁ r m)
  have hE := integral_prior_add_eval L₀ L₁ (f := fun v => netGain r v m)
    (g := fun v => netGain r m v) (integrable_netGain_right L₀ r m)
    (integrable_netGain_left L₁ r m)
  rw [← hE]
  refine integral_mono (integrable_firstBest r L₀ L₁) hI fun θ => ?_
  show max (θ 0) (θ 1) - (r * θ 0 + (1 - r) * θ 1) ≤ netGain r (θ 0) m + netGain r m (θ 1)
  rw [← netGain_def]
  exact netGain_le_add hr (θ 0) m (θ 1)

/-- If `m` is an `r`-quantile of `L₁`, partner `0`'s least interim welfare is at least the
expected first-best gain at the value `m`. -/
theorem integral_netGain_le_minInterimWelfare_zero {m : ℝ} (h₁ : L₁.cdfLeft m ≤ r)
    (h₂ : r ≤ L₁.cdf m) :
    ∫ v, netGain r m v ∂L₁.law ≤ (env r L₀ L₁).minInterimWelfare 0 :=
  Environment.le_minInterimWelfare fun t _ => by
    rw [interimWelfare_zero]
    exact integral_netGain_le_left h₁ h₂ t

/-- If `m` is a `(1 - r)`-quantile of `L₀`, partner `1`'s least interim welfare is at least the
expected first-best gain at the value `m`. -/
theorem integral_netGain_le_minInterimWelfare_one {m : ℝ} (h₁ : L₀.cdfLeft m ≤ 1 - r)
    (h₂ : 1 - r ≤ L₀.cdf m) :
    ∫ v, netGain r v m ∂L₀.law ≤ (env r L₀ L₁).minInterimWelfare 1 :=
  Environment.le_minInterimWelfare fun s _ => by
    rw [interimWelfare_one]
    exact integral_netGain_le_right h₁ h₂ s

/-- At a common quantile the VCG surplus of the dissolution environment is nonnegative. -/
theorem vcgSurplus_nonneg_of_isCommonQuantile {m : ℝ} (h : IsCommonQuantile r L₀ L₁ m) :
    0 ≤ (env r L₀ L₁).vcgSurplus := by
  have hF := firstBest_le_integral_netGain_add (L₀ := L₀) (L₁ := L₁) h.mem_Icc m
  have h0 := integral_netGain_le_minInterimWelfare_zero (L₀ := L₀) h.1 h.2.1
  have h1 := integral_netGain_le_minInterimWelfare_one (L₁ := L₁) h.2.2.1 h.2.2.2
  rw [vcgSurplus_eq]
  linarith

/-- **Headline.**  Let partner `0` own the share `r` and partner `1` the share `1 - r`, with
arbitrary value laws `L₀` and `L₁` (atoms allowed).  If some point `m` is an `r`-quantile of `L₁`
and a `(1 - r)`-quantile of `L₀`, that is `P(v₁ < m) ≤ r ≤ P(v₁ ≤ m)` and
`P(v₀ < m) ≤ 1 - r ≤ P(v₀ ≤ m)`, then there is an efficient, Bayesian incentive compatible,
interim individually rational, ex post budget balanced dissolution mechanism. -/
theorem exists_isEfficient_of_isCommonQuantile {m : ℝ} (h : IsCommonQuantile r L₀ L₁ m) :
    ∃ M : Mechanism (env r L₀ L₁), M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced :=
  exists_isEfficient_of_vcgSurplus_nonneg (vcgSurplus_nonneg_of_isCommonQuantile h)

/-- **Headline.**  Let partner `0` own the share `r` and partner `1` the share `1 - r`, with
arbitrary value laws `L₀` and `L₁` (atoms allowed).  If some point `m` is an `r`-quantile of `L₁`
and a `(1 - r)`-quantile of `L₀`, then the second-best gains equal the first-best gains. -/
theorem secondBest_eq_firstBest_of_isCommonQuantile {m : ℝ} (h : IsCommonQuantile r L₀ L₁ m) :
    secondBest r L₀ L₁ = firstBest r L₀ L₁ :=
  secondBest_eq_firstBest_of_vcgSurplus_nonneg h.mem_Icc (vcgSurplus_nonneg_of_isCommonQuantile h)

variable (L₀ L₁)

/-- **Headline.**  For arbitrary value laws `L₀` and `L₁`, let `m` be the least point with
`L₀.cdf m + L₁.cdf m ≥ 1` (`quantilePoint L₀ L₁`).  At every share `r` between
`shareLo L₀ L₁ = max (P(v₁ < m)) (1 - P(v₀ ≤ m))` and
`shareHi L₀ L₁ = min (P(v₁ ≤ m)) (1 - P(v₀ < m))` the second-best gains equal the first-best
gains.  The interval is nonempty and contained in `[0, 1]` (`shareLo_le_shareHi`,
`Icc_share_subset`). -/
theorem secondBest_eq_firstBest_of_mem_Icc {r : ℝ}
    (hr : r ∈ Icc (shareLo L₀ L₁) (shareHi L₀ L₁)) :
    secondBest r L₀ L₁ = firstBest r L₀ L₁ :=
  secondBest_eq_firstBest_of_isCommonQuantile (isCommonQuantile_quantilePoint_iff.2 hr)

/-- For arbitrary value laws there is a share in `[0, 1]` at which the second best equals the
first best. -/
theorem exists_secondBest_eq_firstBest :
    ∃ r ∈ Icc (0 : ℝ) 1, secondBest r L₀ L₁ = firstBest r L₀ L₁ :=
  ⟨shareLo L₀ L₁, Icc_share_subset L₀ L₁ ⟨le_rfl, shareLo_le_shareHi L₀ L₁⟩,
    secondBest_eq_firstBest_of_mem_Icc L₀ L₁ ⟨le_rfl, shareLo_le_shareHi L₀ L₁⟩⟩

/-- Sanity check: with a common median `m` of the two laws, the first best is attained at equal
shares. -/
example {m : ℝ} (h₁ : L₁.cdfLeft m ≤ 1 / 2) (h₁' : 1 / 2 ≤ L₁.cdf m) (h₀ : L₀.cdfLeft m ≤ 1 / 2)
    (h₀' : 1 / 2 ≤ L₀.cdf m) : secondBest (1 / 2) L₀ L₁ = firstBest (1 / 2) L₀ L₁ :=
  secondBest_eq_firstBest_of_isCommonQuantile (m := m)
    ⟨h₁, h₁', by linarith, by linarith⟩

end LawTwoPartner

end Auctions
