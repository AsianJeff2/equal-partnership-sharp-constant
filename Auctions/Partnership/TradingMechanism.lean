/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Basic
import Auctions.Partnership.Basic

/-!
# Trading mechanisms for a partnership

This file states the dissolution problem in the terms of Cramton, Gibbons and Klemperer (1987).
A *trading mechanism* for a partnership asks every partner for a valuation and, at the reported
profile `v`, gives partner `i` the share `shares v i` of the asset and the transfer
`transfer i v`.  The shares are nonnegative and sum to one.  A partner of valuation `t` who
ends up with these gets, net of the value `t * share i` of the initial share,

`t * (shares v i - share i) + transfer i v`.

The mechanism is

* *efficient* if only partners with the highest valuation receive shares;
* *incentive compatible* if truthful reporting is a Bayesian equilibrium;
* *individually rational* if every partner, at every valuation, expects a nonnegative net
  utility;
* *budget balanced* if the transfers sum to zero at every profile.

A partnership *can be dissolved efficiently* (`Partnership.IsDissolvable`) if it has a trading
mechanism with these four properties.

Trading mechanisms are the direct mechanisms of the environment `Partnership.env`, with
payments the negatives of transfers; `Partnership.isDissolvable_iff_exists_mechanism` translates
the dissolution problem into that language.

As for `Auctions.Mechanism`, transfers are assumed measurable and integrable, also when a
partner's own report is frozen, so that interim expected utilities are well defined at every
valuation.  Efficiency and budget balance are required at the profiles with all valuations in
the interval `[lo, hi]`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Partnership

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A trading mechanism for a partnership: final shares and transfers as functions of the
reported valuations.  See the module docstring. -/
structure TradingMechanism (P : Partnership ι) where
  /-- The final shares: `shares v i` is the share of partner `i` at the reported profile `v`. -/
  shares : (ι → ℝ) → ι → ℝ
  /-- The transfers: `transfer i v` is the money received by partner `i` at the profile `v`. -/
  transfer : ι → (ι → ℝ) → ℝ
  /-- Final shares are nonnegative and sum to one. -/
  shares_mem : ∀ v, shares v ∈ shareSimplex ι
  /-- The final shares are measurable. -/
  measurable_shares : Measurable shares
  /-- Each partner's transfer is measurable. -/
  measurable_transfer : ∀ i, Measurable (transfer i)
  /-- Each partner's transfer is integrable. -/
  integrable_transfer : ∀ i, Integrable (transfer i) (Measure.pi fun _ : ι => P.dist.law)
  /-- Each partner's transfer is integrable when the partner's own report is frozen at a
  valuation of the interval. -/
  integrable_transfer_update : ∀ i, ∀ s ∈ Icc P.dist.lo P.dist.hi,
    Integrable (fun v => transfer i (update v i s)) (Measure.pi fun _ : ι => P.dist.law)

namespace TradingMechanism

variable {P : Partnership ι} (T : P.TradingMechanism)

/-- The net utility of partner `i` with valuation `t` at the reported profile `v`: the value of
the change in the share plus the transfer. -/
def netUtility (i : ι) (t : ℝ) (v : ι → ℝ) : ℝ :=
  t * (T.shares v i - P.share i) + T.transfer i v

/-- The interim expected net utility of partner `i` with valuation `t` who reports `s`, the
other partners reporting truthfully. -/
noncomputable def interimUtility (i : ι) (t s : ℝ) : ℝ :=
  ∫ v, T.netUtility i t (update v i s) ∂Measure.pi fun _ : ι => P.dist.law

/-- Ex post efficiency: at every profile, only partners with the highest valuation receive
shares. -/
def IsEfficient : Prop :=
  ∀ v : ι → ℝ, (∀ j, v j ∈ Icc P.dist.lo P.dist.hi) →
    ∀ j, T.shares v j ≠ 0 → ∀ i, v i ≤ v j

/-- Bayesian incentive compatibility: no partner, at any valuation `t`, expects to gain by
reporting another valuation `s`. -/
def IsIncentiveCompatible : Prop :=
  ∀ i, ∀ t ∈ Icc P.dist.lo P.dist.hi, ∀ s ∈ Icc P.dist.lo P.dist.hi,
    T.interimUtility i t s ≤ T.interimUtility i t t

/-- Interim individual rationality: every partner, at every valuation, expects a nonnegative
net utility, that is, expects to do at least as well as by keeping the initial share. -/
def IsIndividuallyRational : Prop :=
  ∀ i, ∀ t ∈ Icc P.dist.lo P.dist.hi, 0 ≤ T.interimUtility i t t

/-- Ex post budget balance: the transfers sum to zero at every profile. -/
def IsBudgetBalanced : Prop :=
  ∀ v : ι → ℝ, (∀ j, v j ∈ Icc P.dist.lo P.dist.hi) → ∑ i, T.transfer i v = 0

/-- A trading mechanism as a direct mechanism of the partnership environment: the alternative
is the vector of final shares and the payment is minus the transfer. -/
noncomputable def toMechanism : Mechanism P.env where
  alloc v := ⟨T.shares v, T.shares_mem v⟩
  payment i v := -T.transfer i v
  measurable_alloc := T.measurable_shares.subtype_mk
  measurable_payment i := (T.measurable_transfer i).neg
  integrable_payment i := (T.integrable_transfer i).neg
  integrable_payment_update i s hs := (T.integrable_transfer_update i s hs).neg

/-- A direct mechanism of the partnership environment as a trading mechanism. -/
noncomputable def ofMechanism (M : Mechanism P.env) : P.TradingMechanism where
  shares v := (M.alloc v).1
  transfer i v := -M.payment i v
  shares_mem v := (M.alloc v).2
  measurable_shares := measurable_subtype_coe.comp M.measurable_alloc
  measurable_transfer i := (M.measurable_payment i).neg
  integrable_transfer i := (M.integrable_payment i).neg
  integrable_transfer_update i s hs := (M.integrable_payment_update i s hs).neg

/-- Sanity check: net utility is the paper's `vᵢ (sᵢ - rᵢ) + tᵢ`. -/
example (i : ι) (t : ℝ) (v : ι → ℝ) :
    T.netUtility i t v = t * (T.shares v i - P.share i) + T.transfer i v :=
  rfl

/-- Net utility is the ex post utility in the associated direct mechanism. -/
theorem utility_toMechanism (i : ι) (t : ℝ) (v : ι → ℝ) :
    T.toMechanism.utility i t v = T.netUtility i t v := by
  simp only [Mechanism.utility, toMechanism, netUtility, env_value]
  ring

theorem interimUtility_toMechanism (i : ι) (t s : ℝ) :
    T.toMechanism.interimUtility i t s = T.interimUtility i t s := by
  simp only [Mechanism.interimUtility, interim, utility_toMechanism]
  rfl

theorem toMechanism_ofMechanism (M : Mechanism P.env) : (ofMechanism M).toMechanism = M := by
  cases M
  simp [toMechanism, ofMechanism]

theorem toMechanism_isEfficient_iff : T.toMechanism.IsEfficient ↔ T.IsEfficient :=
  P.isEfficient_env_iff

theorem toMechanism_isBIC_iff : T.toMechanism.IsBIC ↔ T.IsIncentiveCompatible := by
  simp only [Mechanism.IsBIC, Mechanism.truthfulUtility, interimUtility_toMechanism,
    IsIncentiveCompatible, env_typeSet]

theorem toMechanism_isIR_iff : T.toMechanism.IsIR ↔ T.IsIndividuallyRational := by
  simp only [Mechanism.IsIR, Mechanism.truthfulUtility, interimUtility_toMechanism,
    IsIndividuallyRational, env_typeSet]

theorem toMechanism_isBudgetBalanced_iff :
    T.toMechanism.IsBudgetBalanced ↔ T.IsBudgetBalanced := by
  simp only [Mechanism.IsBudgetBalanced, mem_typeBox_env, toMechanism, Finset.sum_neg_distrib,
    neg_eq_zero, IsBudgetBalanced]

end TradingMechanism

/-- A partnership *can be dissolved efficiently* if there is a trading mechanism that is
efficient, incentive compatible, individually rational and budget balanced. -/
def IsDissolvable (P : Partnership ι) : Prop :=
  ∃ T : P.TradingMechanism, T.IsEfficient ∧ T.IsIncentiveCompatible ∧
    T.IsIndividuallyRational ∧ T.IsBudgetBalanced

variable (P : Partnership ι)

/-- A partnership can be dissolved efficiently if and only if its environment has an efficient,
Bayesian incentive compatible, interim individually rational and ex post budget balanced
direct mechanism. -/
theorem isDissolvable_iff_exists_mechanism :
    P.IsDissolvable ↔
      ∃ M : Mechanism P.env, M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced := by
  constructor
  · rintro ⟨T, h1, h2, h3, h4⟩
    exact ⟨T.toMechanism, T.toMechanism_isEfficient_iff.mpr h1, T.toMechanism_isBIC_iff.mpr h2,
      T.toMechanism_isIR_iff.mpr h3, T.toMechanism_isBudgetBalanced_iff.mpr h4⟩
  · rintro ⟨M, h⟩
    rw [← TradingMechanism.toMechanism_ofMechanism M] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨.ofMechanism M, (TradingMechanism.toMechanism_isEfficient_iff _).mp h1,
      (TradingMechanism.toMechanism_isBIC_iff _).mp h2,
      (TradingMechanism.toMechanism_isIR_iff _).mp h3,
      (TradingMechanism.toMechanism_isBudgetBalanced_iff _).mp h4⟩

end Partnership

end Auctions
