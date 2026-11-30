/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.KrishnaPerry
import Auctions.Partnership.EfficientRule
import Auctions.Partnership.Law.NetGain
import Auctions.Partnership.Law.Prior

/-!
# The efficient rule and the VCG surplus of a two-person partnership, for arbitrary laws

For the dissolution environment `LawTwoPartner.env r L₀ L₁` with arbitrary value laws, the
welfare of the final share `x` at the profile `θ` is `(x - r) * (θ 0 - θ 1)`; the rule
`TwoPartner.efficientRule`, which gives the asset to the partner with the higher value,
maximizes it, the maximal welfare is `TwoPartner.netGain r (θ 0) (θ 1)`, and its expectation is
the first best.  The interim welfare of a partner is the expected first-best gain against the
other partner's law.  By the library's criterion for efficient, incentive compatible,
individually rational, budget balanced mechanisms
(`Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced`, which holds for every
environment, so with atoms), a nonnegative VCG surplus implies that the second best equals the
first best.  The statements and proofs are those of `Auctions.Partnership.EfficientRule`.

## Main statements

* `LawTwoPartner.maxWelfare_eq`, `LawTwoPartner.isEfficient_efficientRule`,
  `LawTwoPartner.expectedMaxWelfare_eq`.
* `LawTwoPartner.interimWelfare_zero`, `LawTwoPartner.interimWelfare_one`,
  `LawTwoPartner.vcgSurplus_eq`.
* `LawTwoPartner.secondBest_eq_firstBest_of_vcgSurplus_nonneg`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

open TwoPartner (netGain netGain_def efficientRule measurable_efficientRule)

variable {r : ℝ} {L₀ L₁ : ValueLaw}

/-- The welfare of partner `0`'s final share `x` at the profile `θ` is
`(x - r) * (θ 0 - θ 1)`. -/
theorem welfare_eq (x : unitInterval) (θ : Fin 2 → ℝ) :
    (env r L₀ L₁).welfare x θ = ((x : ℝ) - r) * (θ 0 - θ 1) := by
  simp only [Environment.welfare, Environment.value_def, Fin.sum_univ_two, env_q_zero, env_q_one,
    env_c]
  ring

/-- No final share has larger welfare than the first-best gain. -/
theorem welfare_le_netGain (x : unitInterval) (θ : Fin 2 → ℝ) :
    (env r L₀ L₁).welfare x θ ≤ netGain r (θ 0) (θ 1) := by
  rw [welfare_eq, netGain_def]
  have h0 := mul_le_mul_of_nonneg_left (le_max_left (θ 0) (θ 1)) x.2.1
  have h1 := mul_le_mul_of_nonneg_left (le_max_right (θ 0) (θ 1)) (sub_nonneg.2 x.2.2)
  nlinarith

/-- The efficient rule attains the first-best gain at every profile. -/
theorem welfare_efficientRule (θ : Fin 2 → ℝ) :
    (env r L₀ L₁).welfare (efficientRule θ) θ = netGain r (θ 0) (θ 1) := by
  rw [welfare_eq, netGain_def, efficientRule]
  split_ifs with h
  · rw [max_eq_left h, Set.Icc.coe_one]
    ring
  · rw [max_eq_right (not_le.1 h).le, Set.Icc.coe_zero]
    ring

/-- The maximal welfare at a profile is the first-best gain. -/
theorem maxWelfare_eq (θ : Fin 2 → ℝ) :
    (env r L₀ L₁).maxWelfare θ = netGain r (θ 0) (θ 1) :=
  le_antisymm ((env r L₀ L₁).maxWelfare_le fun x => welfare_le_netGain x θ)
    ((welfare_efficientRule θ).symm.trans_le ((env r L₀ L₁).welfare_le_maxWelfare _ θ))

theorem isEfficient_efficientRule : (env r L₀ L₁).IsEfficient efficientRule :=
  fun θ _ x => (welfare_le_netGain x θ).trans_eq (welfare_efficientRule θ).symm

variable (r L₀ L₁) in
/-- The expected maximal welfare of the dissolution environment is the first best. -/
theorem expectedMaxWelfare_eq : (env r L₀ L₁).expectedMaxWelfare = firstBest r L₀ L₁ := by
  simp only [Environment.expectedMaxWelfare, maxWelfare_eq]
  rfl

/-- An efficient reallocation rule has the first-best gains.  (No measurability is needed: the
two integrands agree on the type box.)

Proof sketch.  Port of `TwoPartner.gains_eq_firstBest_of_isEfficient`.  Unfold `gains` and
`firstBest`; `integral_congr_ae` along `(env r L₀ L₁).ae_mem_typeBox`.  At `θ` in the type box
the `gains` integrand is `(env r L₀ L₁).welfare (x θ) θ` (`welfare_eq`, `ring`), which is the
maximal welfare by `Environment.IsEfficient.welfare_eq_maxWelfare`, that is
`netGain r (θ 0) (θ 1)` by `maxWelfare_eq`, the `firstBest` integrand (`netGain_def`). -/
theorem gains_eq_firstBest_of_isEfficient {x : (Fin 2 → ℝ) → unitInterval}
    (hx : (env r L₀ L₁).IsEfficient x) : gains r L₀ L₁ x = firstBest r L₀ L₁ := by
  unfold gains firstBest
  refine integral_congr_ae ((env r L₀ L₁).ae_mem_typeBox.mono fun θ hθ => ?_)
  have h := hx.welfare_eq_maxWelfare hθ
  rw [maxWelfare_eq, welfare_eq, netGain_def] at h
  simp only
  rw [← h]
  ring

/-- The interim welfare of partner `0` at the value `s` is the expected first-best gain against
partner `1`.

Proof sketch.  Port of `TwoPartner.interimWelfare_zero`.  `Environment.interimWelfare` is
`interim (env r L₀ L₁).μ maxWelfare 0 s`; apply
`interim_zero L₀ L₁ r (env r L₀ L₁).measurable_maxWelfare s`, then rewrite the integrand with
`maxWelfare_eq` (`Matrix.cons_val_zero`, `Matrix.cons_val_one`) under `integral_congr_ae`. -/
theorem interimWelfare_zero (s : ℝ) :
    (env r L₀ L₁).interimWelfare 0 s = ∫ v, netGain r s v ∂L₁.law := by
  have h := interim_zero (L₀ := L₀) (L₁ := L₁) r (env r L₀ L₁).measurable_maxWelfare s
  rw [Environment.interimWelfare]
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
  simp only [maxWelfare_eq, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The interim welfare of partner `1` at the value `s` is the expected first-best gain against
partner `0`.

Proof sketch.  As `interimWelfare_zero`, with `interim_one`. -/
theorem interimWelfare_one (s : ℝ) :
    (env r L₀ L₁).interimWelfare 1 s = ∫ v, netGain r v s ∂L₀.law := by
  have h := interim_one (L₀ := L₀) (L₁ := L₁) r (env r L₀ L₁).measurable_maxWelfare s
  rw [Environment.interimWelfare]
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
  simp only [maxWelfare_eq, Matrix.cons_val_zero, Matrix.cons_val_one]

variable (r L₀ L₁) in
/-- The VCG surplus of the dissolution environment: the two least interim welfares minus the
first best. -/
theorem vcgSurplus_eq :
    (env r L₀ L₁).vcgSurplus =
      (env r L₀ L₁).minInterimWelfare 0 + (env r L₀ L₁).minInterimWelfare 1 -
        firstBest r L₀ L₁ := by
  rw [Environment.vcgSurplus, Fin.sum_univ_two, Fintype.card_fin, expectedMaxWelfare_eq]
  push_cast
  ring

/-- If the VCG surplus of the dissolution environment is nonnegative, there is an efficient,
Bayesian incentive compatible, interim individually rational, ex post budget balanced
dissolution mechanism. -/
theorem exists_isEfficient_of_vcgSurplus_nonneg (hS : 0 ≤ (env r L₀ L₁).vcgSurplus) :
    ∃ M : Mechanism (env r L₀ L₁), M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced :=
  Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced (E := env r L₀ L₁)
    measurable_efficientRule isEfficient_efficientRule hS

/-- If the VCG surplus of the dissolution environment is nonnegative, the first-best gains are
attained by a Bayesian incentive compatible, interim individually rational, ex post budget
balanced mechanism. -/
theorem firstBest_mem_feasibleGains_of_vcgSurplus_nonneg (hS : 0 ≤ (env r L₀ L₁).vcgSurplus) :
    firstBest r L₀ L₁ ∈ feasibleGains r L₀ L₁ := by
  obtain ⟨M, hEff, hBIC, hIR, hBB⟩ := exists_isEfficient_of_vcgSurplus_nonneg hS
  exact ⟨M, hBIC, hIR, hBB, gains_eq_firstBest_of_isEfficient hEff⟩

/-- For `r ∈ [0, 1]`, if the VCG surplus of the dissolution environment is nonnegative, the
second best equals the first best. -/
theorem secondBest_eq_firstBest_of_vcgSurplus_nonneg (hr : r ∈ Icc (0 : ℝ) 1)
    (hS : 0 ≤ (env r L₀ L₁).vcgSurplus) : secondBest r L₀ L₁ = firstBest r L₀ L₁ :=
  le_antisymm (secondBest_le_firstBest L₀ L₁ hr)
    (le_csSup (bddAbove_feasibleGains L₀ L₁ hr)
      (firstBest_mem_feasibleGains_of_vcgSurplus_nonneg hS))

/-- Sanity check: at equal values every final share is efficient, with welfare `0`. -/
example (x : unitInterval) (θ : Fin 2 → ℝ) (h : θ 0 = θ 1) :
    (env r L₀ L₁).welfare x θ = 0 := by
  rw [welfare_eq, h, sub_self, mul_zero]

end LawTwoPartner

end Auctions
