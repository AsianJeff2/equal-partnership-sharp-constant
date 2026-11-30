/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.KrishnaPerry
import Auctions.Partnership.NetGain

/-!
# Efficient dissolution of a two-person partnership and the VCG surplus

In the dissolution environment `TwoPartner.env r D₀ D₁` the welfare of the final share `x` of
partner `0` at the profile `θ` is `(x - r) * (θ 0 - θ 1)`.  It is largest when the whole asset
goes to the partner with the higher value (`TwoPartner.efficientRule`), where it equals the
first-best gain `TwoPartner.netGain r (θ 0) (θ 1)`.  Hence

* the expected maximal welfare is `TwoPartner.firstBest r D₀ D₁`;
* an efficient mechanism has gains `firstBest r D₀ D₁`;
* the interim welfare of partner `0` at the value `s` is `E[netGain r s v₁]`, that of partner `1`
  is `E[netGain r v₀ s]`;
* the VCG surplus `Environment.vcgSurplus` is the sum of the two least interim welfares minus the
  first best.

By the library's form of the Krishna–Perry criterion
(`Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced`), a nonnegative VCG surplus gives
an efficient, Bayesian incentive compatible, interim individually rational, ex post budget
balanced mechanism, so the second best equals the first best
(`TwoPartner.secondBest_eq_firstBest_of_vcgSurplus_nonneg`).  The mechanism behind the criterion
is the library's `Environment.balancedMechanism`: the efficient rule with the AGV (expected
externality) payments and lump-sum adjustments that sum to zero.  In it each partner's truthful
interim utility is the interim welfare minus the least interim welfare plus half of the VCG
surplus.

## Main definitions

* `TwoPartner.efficientRule`: the whole asset goes to the partner with the higher value.

## Main statements

* `TwoPartner.maxWelfare_eq`, `TwoPartner.expectedMaxWelfare_eq`,
  `TwoPartner.interimWelfare_zero`, `TwoPartner.interimWelfare_one`, `TwoPartner.vcgSurplus_eq`.
* `TwoPartner.secondBest_eq_firstBest_of_vcgSurplus_nonneg`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace TwoPartner

variable {r : ℝ} {D₀ D₁ : ValueDistribution}

/-- The welfare of partner `0`'s final share `x` at the profile `θ` is
`(x - r) * (θ 0 - θ 1)`. -/
theorem welfare_eq (x : unitInterval) (θ : Fin 2 → ℝ) :
    (env r D₀ D₁).welfare x θ = ((x : ℝ) - r) * (θ 0 - θ 1) := by
  simp only [Environment.welfare, Environment.value_def, Fin.sum_univ_two, env_q_zero, env_q_one,
    env_c]
  ring

/-- No final share has larger welfare than the first-best gain.

Proof sketch.  By `welfare_eq` and `netGain_def` the claim is
`x * θ 0 + (1 - x) * θ 1 ≤ max (θ 0) (θ 1)` for `x ∈ [0, 1]`: `mul_le_mul_of_nonneg_left`
with `le_max_left`, `le_max_right`, `x.2.1`, `sub_nonneg.2 x.2.2`, then `nlinarith` or
`linarith`. -/
theorem welfare_le_netGain (x : unitInterval) (θ : Fin 2 → ℝ) :
    (env r D₀ D₁).welfare x θ ≤ netGain r (θ 0) (θ 1) := by
  rw [welfare_eq, netGain_def]
  have h0 := mul_le_mul_of_nonneg_left (le_max_left (θ 0) (θ 1)) x.2.1
  have h1 := mul_le_mul_of_nonneg_left (le_max_right (θ 0) (θ 1)) (sub_nonneg.2 x.2.2)
  nlinarith

/-- The efficient reallocation: the whole asset goes to partner `0` when `θ 1 ≤ θ 0`, and to
partner `1` otherwise. -/
noncomputable def efficientRule (θ : Fin 2 → ℝ) : unitInterval :=
  if θ 1 ≤ θ 0 then 1 else 0

/-- Proof sketch.  `Measurable.ite` with the measurable set `{θ | θ 1 ≤ θ 0}`
(`measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)`) and two constants. -/
theorem measurable_efficientRule : Measurable efficientRule := by
  unfold efficientRule
  exact Measurable.ite (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0))
    measurable_const measurable_const

/-- The efficient rule attains the first-best gain at every profile.

Proof sketch.  `welfare_eq`, `netGain_def`, unfold `efficientRule` and `split_ifs`: with
`θ 1 ≤ θ 0` the share is `1` (`Set.Icc.coe_one`) and `max (θ 0) (θ 1) = θ 0`; otherwise the
share is `0` (`Set.Icc.coe_zero`) and the maximum is `θ 1`; `ring`. -/
theorem welfare_efficientRule (θ : Fin 2 → ℝ) :
    (env r D₀ D₁).welfare (efficientRule θ) θ = netGain r (θ 0) (θ 1) := by
  rw [welfare_eq, netGain_def, efficientRule]
  split_ifs with h
  · rw [max_eq_left h, Set.Icc.coe_one]
    ring
  · rw [max_eq_right (not_le.1 h).le, Set.Icc.coe_zero]
    ring

/-- The maximal welfare at a profile is the first-best gain. -/
theorem maxWelfare_eq (θ : Fin 2 → ℝ) :
    (env r D₀ D₁).maxWelfare θ = netGain r (θ 0) (θ 1) :=
  le_antisymm ((env r D₀ D₁).maxWelfare_le fun x => welfare_le_netGain x θ)
    ((welfare_efficientRule θ).symm.trans_le ((env r D₀ D₁).welfare_le_maxWelfare _ θ))

theorem isEfficient_efficientRule : (env r D₀ D₁).IsEfficient efficientRule :=
  fun θ _ x => (welfare_le_netGain x θ).trans_eq (welfare_efficientRule θ).symm

variable (r D₀ D₁) in
/-- The expected maximal welfare of the dissolution environment is the first best. -/
theorem expectedMaxWelfare_eq : (env r D₀ D₁).expectedMaxWelfare = firstBest r D₀ D₁ := by
  simp only [Environment.expectedMaxWelfare, maxWelfare_eq]
  rfl

/-- An efficient reallocation rule has the first-best gains.  (No measurability is needed: the
two integrands agree on the type box.)

Proof sketch.  Unfold `gains` and `firstBest`; `integral_congr_ae` along
`(env r D₀ D₁).ae_mem_typeBox`.  At `θ` in the type box the `gains` integrand is
`(env r D₀ D₁).welfare (x θ) θ` (`welfare_eq`, `ring`), which is the maximal welfare by
`Environment.IsEfficient.welfare_eq_maxWelfare`, that is `netGain r (θ 0) (θ 1)` by
`maxWelfare_eq`, the `firstBest` integrand (`netGain_def`). -/
theorem gains_eq_firstBest_of_isEfficient {x : (Fin 2 → ℝ) → unitInterval}
    (hx : (env r D₀ D₁).IsEfficient x) : gains r D₀ D₁ x = firstBest r D₀ D₁ := by
  unfold gains firstBest
  refine integral_congr_ae ((env r D₀ D₁).ae_mem_typeBox.mono fun θ hθ => ?_)
  have h := hx.welfare_eq_maxWelfare hθ
  rw [maxWelfare_eq, welfare_eq, netGain_def] at h
  simp only
  rw [← h]
  ring

/-- The interim welfare of partner `0` at the value `s` is the expected first-best gain against
partner `1`.

Proof sketch.  `Environment.interimWelfare` is `interim (env r D₀ D₁).μ maxWelfare 0 s`, and
`(env r D₀ D₁).μ` is `(BilateralTrade.env D₀ D₁).μ` by `rfl`.  Apply
`BilateralTrade.interim_zero D₀ D₁ (env r D₀ D₁).measurable_maxWelfare s`, then rewrite the
integrand with `maxWelfare_eq` (`Matrix.cons_val_zero`, `Matrix.cons_val_one`). -/
theorem interimWelfare_zero (s : ℝ) :
    (env r D₀ D₁).interimWelfare 0 s = ∫ v, netGain r s v ∂D₁.law := by
  have h := BilateralTrade.interim_zero D₀ D₁ (env r D₀ D₁).measurable_maxWelfare s
  rw [Environment.interimWelfare]
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
  simp only [maxWelfare_eq, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The interim welfare of partner `1` at the value `s` is the expected first-best gain against
partner `0`.

Proof sketch.  As `interimWelfare_zero`, with `BilateralTrade.interim_one`. -/
theorem interimWelfare_one (s : ℝ) :
    (env r D₀ D₁).interimWelfare 1 s = ∫ v, netGain r v s ∂D₀.law := by
  have h := BilateralTrade.interim_one D₀ D₁ (env r D₀ D₁).measurable_maxWelfare s
  rw [Environment.interimWelfare]
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
  simp only [maxWelfare_eq, Matrix.cons_val_zero, Matrix.cons_val_one]

variable (r D₀ D₁) in
/-- The VCG surplus of the dissolution environment: the two least interim welfares minus the
first best.

Proof sketch.  Unfold `Environment.vcgSurplus`; `Fin.sum_univ_two`, `Fintype.card_fin`,
`expectedMaxWelfare_eq`; `push_cast` and `ring`. -/
theorem vcgSurplus_eq :
    (env r D₀ D₁).vcgSurplus =
      (env r D₀ D₁).minInterimWelfare 0 + (env r D₀ D₁).minInterimWelfare 1 -
        firstBest r D₀ D₁ := by
  rw [Environment.vcgSurplus, Fin.sum_univ_two, Fintype.card_fin, expectedMaxWelfare_eq]
  push_cast
  ring

/-- If the VCG surplus of the dissolution environment is nonnegative, the first-best gains are
attained by a Bayesian incentive compatible, interim individually rational, ex post budget
balanced mechanism.

Proof sketch.  `Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced` at
`E := env r D₀ D₁`, with `measurable_efficientRule`, `isEfficient_efficientRule` and `hS`, gives
an efficient feasible mechanism `M`; `gains_eq_firstBest_of_isEfficient` applied to
`M.IsEfficient` (which unfolds to `(env r D₀ D₁).IsEfficient M.alloc`) computes its gains. -/
theorem firstBest_mem_feasibleGains_of_vcgSurplus_nonneg (hS : 0 ≤ (env r D₀ D₁).vcgSurplus) :
    firstBest r D₀ D₁ ∈ feasibleGains r D₀ D₁ := by
  obtain ⟨M, hEff, hBIC, hIR, hBB⟩ :=
    Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced (E := env r D₀ D₁)
      measurable_efficientRule isEfficient_efficientRule hS
  exact ⟨M, hBIC, hIR, hBB, gains_eq_firstBest_of_isEfficient hEff⟩

/-- For `r ∈ [0, 1]`, if the VCG surplus of the dissolution environment is nonnegative, the
second best equals the first best. -/
theorem secondBest_eq_firstBest_of_vcgSurplus_nonneg (hr : r ∈ Icc (0 : ℝ) 1)
    (hS : 0 ≤ (env r D₀ D₁).vcgSurplus) : secondBest r D₀ D₁ = firstBest r D₀ D₁ :=
  le_antisymm (secondBest_le_firstBest D₀ D₁ hr)
    (le_csSup (bddAbove_feasibleGains D₀ D₁ hr)
      (firstBest_mem_feasibleGains_of_vcgSurplus_nonneg hS))

/-- Sanity check: the efficient rule gives the asset to the partner with the higher value. -/
example (θ : Fin 2 → ℝ) (h : θ 0 < θ 1) : efficientRule θ = 0 := by
  simp [efficientRule, h]

example (θ : Fin 2 → ℝ) (h : θ 1 ≤ θ 0) : efficientRule θ = 1 := by
  simp [efficientRule, h]

end TwoPartner

end Auctions
