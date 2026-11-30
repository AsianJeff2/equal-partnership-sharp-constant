/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.PostedGains
import Auctions.Partnership.Law.Quantile
import Auctions.Partnership.Law.Relabel

/-!
# Posted prices in the two-partner dissolution problem, for arbitrary value laws

At the share `r ∈ [0, 1]` and the unit price `p`, the posted-price mechanism lets partner `0`
sell his whole share to partner `1` for `r * p` when the reports satisfy `θ 0 ≤ p ≤ θ 1`, and
keeps the initial shares otherwise.  It is dominant-strategy incentive compatible, interim
individually rational and ex post budget balanced for every pair of value laws, and its gains
are `r * postedGains L₀ L₁ p`.  Hence `r * postedGains L₀ L₁ p ≤ secondBest r L₀ L₁`.  The
posted price in the other direction, at which partner `1` sells his whole share to partner `0`
when `θ 1 ≤ p ≤ θ 0`, is the same mechanism for the problem with the partners exchanged, so
`(1 - r) * postedGains L₁ L₀ p ≤ secondBest r L₀ L₁` as well.

At a common quantile `m` at the share `q` (`LawTwoPartner.IsCommonQuantile`), the price `m`
gives `(1 - q) * (r * firstBest 1) ≤ secondBest r`, and, exchanging the partners,
`q * ((1 - r) * firstBest 0) ≤ secondBest r`.

## Main definitions

* `LawTwoPartner.sellRule`, `LawTwoPartner.sellPayment`, `LawTwoPartner.postedPrice`.

## Main statements

* `LawTwoPartner.postedPrice_isDSIC`, `LawTwoPartner.postedPrice_isIR`,
  `LawTwoPartner.postedPrice_isBudgetBalanced`, `LawTwoPartner.gains_postedPrice`.
* `LawTwoPartner.mul_postedGains_le_secondBest`,
  `LawTwoPartner.mul_postedGains_swap_le_secondBest`: both posted prices give feasible gains.
* `LawTwoPartner.mul_firstBest_one_le_secondBest`,
  `LawTwoPartner.mul_firstBest_zero_le_secondBest`: the posted-price lemma at a common quantile.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable {r : ℝ}

/-! ### The mechanism -/

/-- The allocation of the posted price `p` at the share `r`: partner `0` ends with nothing when
`θ 0 ≤ p ≤ θ 1` (he sells his share to partner `1`), and keeps the share `r` otherwise. -/
noncomputable def sellRule (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) (θ : Fin 2 → ℝ) : unitInterval :=
  if θ 0 ≤ p ∧ p ≤ θ 1 then 0 else ⟨r, hr⟩

theorem coe_sellRule (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) (θ : Fin 2 → ℝ) :
    (sellRule hr p θ : ℝ) = if θ 0 ≤ p ∧ p ≤ θ 1 then 0 else r := by
  unfold sellRule
  split_ifs <;> simp

theorem measurableSet_sells (p : ℝ) : MeasurableSet {θ : Fin 2 → ℝ | θ 0 ≤ p ∧ p ≤ θ 1} := by
  rw [Set.ofPred_and]
  exact (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
    (measurableSet_le measurable_const (measurable_pi_apply 1))

theorem measurable_sellRule (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) : Measurable (sellRule hr p) :=
  Measurable.ite (measurableSet_sells p) measurable_const measurable_const

/-- The payments of the posted price `p` at the share `r`: when `θ 0 ≤ p ≤ θ 1` partner `0` pays
`-(r * p)` (receives `r * p`) and partner `1` pays `r * p`; otherwise nobody pays. -/
noncomputable def sellPayment (r p : ℝ) (i : Fin 2) (θ : Fin 2 → ℝ) : ℝ :=
  if θ 0 ≤ p ∧ p ≤ θ 1 then ![-(r * p), r * p] i else 0

theorem measurable_sellPayment (r p : ℝ) (i : Fin 2) : Measurable (sellPayment r p i) :=
  Measurable.ite (measurableSet_sells p) measurable_const measurable_const

theorem abs_sellPayment_le (r p : ℝ) (i : Fin 2) (θ : Fin 2 → ℝ) :
    |sellPayment r p i θ| ≤ |r * p| := by
  unfold sellPayment
  split_ifs
  · fin_cases i <;> simp
  · rw [abs_zero]
    exact abs_nonneg _

variable (L₀ L₁ : ValueLaw)

/-- The posted-price mechanism at the share `r` and the unit price `p`: partner `0` sells his
share to partner `1` for `r * p` exactly when `θ 0 ≤ p ≤ θ 1`. -/
noncomputable def postedPrice (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) : Mechanism (env r L₀ L₁) :=
  Mechanism.ofBounded (sellRule hr p) (sellPayment r p) (measurable_sellRule hr p)
    (measurable_sellPayment r p) fun i => ⟨|r * p|, fun θ _ => abs_sellPayment_le r p i θ⟩

@[simp] theorem alloc_postedPrice (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    (postedPrice L₀ L₁ hr p).alloc = sellRule hr p :=
  rfl

@[simp] theorem payment_postedPrice (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    (postedPrice L₀ L₁ hr p).payment = sellPayment r p :=
  rfl

/-- Partner `0` of value `t` gets `r * (p - t)` when the sale takes place and `0` otherwise.

Proof sketch.  Unfold `Mechanism.utility`, `Environment.value_def`; `alloc_postedPrice`,
`payment_postedPrice`, `env_q_zero`, `env_c`, `coe_sellRule`, `sellPayment`; `split_ifs` and
`simp` (`Matrix.cons_val_zero`), then `ring`: `(0 - r) * t + 0 - (-(r * p)) = r * (p - t)` and
`(r - r) * t + 0 - 0 = 0`. -/
theorem utility_postedPrice_zero (hr : r ∈ Icc (0 : ℝ) 1) (p t : ℝ) (θ : Fin 2 → ℝ) :
    (postedPrice L₀ L₁ hr p).utility 0 t θ = if θ 0 ≤ p ∧ p ≤ θ 1 then r * (p - t) else 0 := by
  rw [Mechanism.utility, Environment.value_def, alloc_postedPrice, payment_postedPrice, env_q_zero,
    env_c, coe_sellRule, sellPayment]
  split_ifs <;> simp
  ring

/-- Partner `1` of value `t` gets `r * (t - p)` when the sale takes place and `0` otherwise.

Proof sketch.  As `utility_postedPrice_zero`, with `env_q_one` and `Matrix.cons_val_one`:
`(r - 0) * t + 0 - r * p = r * (t - p)` and `(r - r) * t + 0 - 0 = 0`. -/
theorem utility_postedPrice_one (hr : r ∈ Icc (0 : ℝ) 1) (p t : ℝ) (θ : Fin 2 → ℝ) :
    (postedPrice L₀ L₁ hr p).utility 1 t θ = if θ 0 ≤ p ∧ p ≤ θ 1 then r * (t - p) else 0 := by
  rw [Mechanism.utility, Environment.value_def, alloc_postedPrice, payment_postedPrice, env_q_one,
    env_c, coe_sellRule, sellPayment]
  split_ifs <;> simp
  ring

/-- Truthful reporting is a dominant strategy in the posted-price mechanism.

Proof sketch.  Port of `BilateralTrade.postedPrice_isDSIC`.  `intro i θ _ s _`, `fin_cases i`.
Partner `0`: by `utility_postedPrice_zero` and `BilateralTrade.update_zero` the claim is
`(if s ≤ p ∧ p ≤ θ 1 then r * (p - θ 0) else 0) ≤ (if θ 0 ≤ p ∧ p ≤ θ 1 then r * (p - θ 0)
else 0)`.  Cases on `θ 0 ≤ p`, `p ≤ θ 1`, `s ≤ p` (`by_cases`, `simp`): if `θ 0 ≤ p` the right
side is the larger of `r * (p - θ 0) ≥ 0` and `0`; if `p < θ 0` it is `0 ≥ r * (p - θ 0)`
(`mul_nonneg`/`mul_nonpos_of_nonneg_of_nonpos` with `hr.1`; `nlinarith`).  Partner `1` is
symmetric with `utility_postedPrice_one` and `BilateralTrade.update_one`. -/
theorem postedPrice_isDSIC (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    (postedPrice L₀ L₁ hr p).IsDSIC := by
  intro i θ _ s _
  fin_cases i
  · simp only [Fin.zero_eta, utility_postedPrice_zero, BilateralTrade.update_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h0 : θ 0 ≤ p <;> by_cases h1 : p ≤ θ 1 <;> by_cases hs : s ≤ p <;>
      simp [h0, h1, hs] <;> nlinarith [hr.1]
  · simp only [Fin.mk_one, utility_postedPrice_one, BilateralTrade.update_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h0 : θ 0 ≤ p <;> by_cases h1 : p ≤ θ 1 <;> by_cases hs : p ≤ s <;>
      simp [h0, h1, hs] <;> nlinarith [hr.1]

/-- No type loses in the posted-price mechanism.

Proof sketch.  Port of `BilateralTrade.postedPrice_isIR`.  `intro i t _`;
`Mechanism.truthfulUtility` is an integral of `(postedPrice L₀ L₁ hr p).utility i t (update θ i t)`
(`Mechanism.interimUtility`, `interim_def`); `integral_nonneg`.  For partner `0`, by
`utility_postedPrice_zero` the integrand is `r * (p - t)` when `t ≤ p ∧ p ≤ θ 1` (the own
coordinate of `update θ 0 t` is `t`, `update_self`, `BilateralTrade.update_zero`) and `0`
otherwise, nonnegative by `split_ifs` and `mul_nonneg hr.1`; partner `1` is symmetric. -/
theorem postedPrice_isIR (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) : (postedPrice L₀ L₁ hr p).IsIR := by
  intro i t _
  rw [Mechanism.truthfulUtility, Mechanism.interimUtility, interim_def]
  refine integral_nonneg fun θ => ?_
  fin_cases i
  · simp only [Fin.zero_eta, utility_postedPrice_zero, BilateralTrade.update_zero]
    show (0 : ℝ) ≤ _
    split_ifs with h
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact mul_nonneg hr.1 (by linarith [h.1])
    · exact le_rfl
  · simp only [Fin.mk_one, utility_postedPrice_one, BilateralTrade.update_one]
    show (0 : ℝ) ≤ _
    split_ifs with h
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact mul_nonneg hr.1 (by linarith [h.2])
    · exact le_rfl

/-- The budget of the posted-price mechanism balances at every profile.

Proof sketch.  `intro θ _`; `Fin.sum_univ_two`, `payment_postedPrice`, unfold `sellPayment`;
`split_ifs` and `simp` (`Matrix.cons_val_zero`, `Matrix.cons_val_one`, `neg_add_cancel`). -/
theorem postedPrice_isBudgetBalanced (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    (postedPrice L₀ L₁ hr p).IsBudgetBalanced := by
  intro θ _
  rw [Fin.sum_univ_two, payment_postedPrice, sellPayment, sellPayment]
  split_ifs <;> simp

/-- The gains of the posted-price mechanism at the share `r` are `r` times the gains of the
posted price.

Proof sketch.  Unfold `gains` and `postedGains` (the prior of `env r L₀ L₁` is `prior L₀ L₁`),
move `r` inside with `MeasureTheory.integral_const_mul` (no integrability is needed) and compare
integrands with `integral_congr_ae`: by `alloc_postedPrice` and `coe_sellRule`, with
`x = if θ 0 ≤ p ∧ p ≤ θ 1 then 0 else r`,
`(x - r) * θ 0 + ((1 - x) - (1 - r)) * θ 1 = r * (if θ 0 ≤ p ∧ p ≤ θ 1 then θ 1 - θ 0 else 0)`
(`split_ifs`, `ring`). -/
theorem gains_postedPrice (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    gains r L₀ L₁ (postedPrice L₀ L₁ hr p).alloc = r * postedGains L₀ L₁ p := by
  rw [gains, postedGains, prior_eq, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [alloc_postedPrice, coe_sellRule]
  split_ifs <;> ring

/-! ### Posted prices are feasible at every share -/

/-- For `r ∈ [0, 1]` and every price, `r` times the gains of the posted price is a feasible gain
of the partnership. -/
theorem mul_postedGains_mem_feasibleGains (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    r * postedGains L₀ L₁ p ∈ feasibleGains r L₀ L₁ :=
  ⟨postedPrice L₀ L₁ hr p, (postedPrice_isDSIC L₀ L₁ hr p).isBIC, postedPrice_isIR L₀ L₁ hr p,
    postedPrice_isBudgetBalanced L₀ L₁ hr p, gains_postedPrice L₀ L₁ hr p⟩

/-- For `r ∈ [0, 1]` and every price, the second best is at least `r` times the gains of the
posted price. -/
theorem mul_postedGains_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    r * postedGains L₀ L₁ p ≤ secondBest r L₀ L₁ :=
  le_secondBest_of_mem hr (mul_postedGains_mem_feasibleGains L₀ L₁ hr p)

/-- For `r ∈ [0, 1]` and every price, `1 - r` times the gains of the price posted in the other
direction (partner `1` sells his whole share to partner `0` when `v₁ ≤ p ≤ v₀`) is a feasible
gain of the partnership: it is the posted price of the problem with the partners exchanged. -/
theorem mul_postedGains_swap_mem_feasibleGains (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    (1 - r) * postedGains L₁ L₀ p ∈ feasibleGains r L₀ L₁ := by
  have h := mul_postedGains_mem_feasibleGains L₁ L₀ (r := 1 - r)
    ⟨by linarith [hr.2], by linarith [hr.1]⟩ p
  rwa [feasibleGains_relabel] at h

/-- For `r ∈ [0, 1]` and every price, the second best is at least `1 - r` times the gains of the
price posted in the other direction (partner `1` sells his whole share to partner `0` when
`v₁ ≤ p ≤ v₀`). -/
theorem mul_postedGains_swap_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    (1 - r) * postedGains L₁ L₀ p ≤ secondBest r L₀ L₁ :=
  le_secondBest_of_mem hr (mul_postedGains_swap_mem_feasibleGains L₀ L₁ hr p)

variable {L₀ L₁}

/-! ### The posted-price lemma at a common quantile -/

/-- If `m` is a common quantile at the share `q`, then for every share `r ∈ [0, 1]` the posted
price `m` for partner `0`'s share gives
`(1 - q) * (r * firstBest 1 L₀ L₁) ≤ secondBest r L₀ L₁`. -/
theorem mul_firstBest_one_le_secondBest {m q : ℝ} (hq : IsCommonQuantile q L₀ L₁ m)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    (1 - q) * (r * firstBest 1 L₀ L₁) ≤ secondBest r L₀ L₁ := by
  have h := mul_firstBest_one_le_postedGains (L₀ := L₀) (L₁ := L₁) (c := 1 - q) (p := m)
    (by linarith [hq.mem_Icc.2]) hq.2.2.2 (by linarith [hq.1])
  have h2 := mul_postedGains_le_secondBest L₀ L₁ hr m
  nlinarith [mul_le_mul_of_nonneg_left h hr.1]

/-- If `m` is a common quantile at the share `q`, then for every share `r ∈ [0, 1]` the posted
price `m` for partner `1`'s share gives
`q * ((1 - r) * firstBest 0 L₀ L₁) ≤ secondBest r L₀ L₁`. -/
theorem mul_firstBest_zero_le_secondBest {m q : ℝ} (hq : IsCommonQuantile q L₀ L₁ m)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    q * ((1 - r) * firstBest 0 L₀ L₁) ≤ secondBest r L₀ L₁ := by
  have h := mul_firstBest_one_le_secondBest (r := 1 - r) hq.swap
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [secondBest_relabel, sub_sub_cancel] at h
  have hF : firstBest 1 L₁ L₀ = firstBest 0 L₀ L₁ := by
    simpa using firstBest_relabel 0 L₀ L₁
  rwa [hF] at h

variable (L₀ L₁)

/-- The posted-price lemma at the point `quantilePoint L₀ L₁`: for every share `r ∈ [0, 1]`,
`(1 - shareLo L₀ L₁) * (r * firstBest 1 L₀ L₁) ≤ secondBest r L₀ L₁`. -/
theorem one_sub_shareLo_mul_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1) :
    (1 - shareLo L₀ L₁) * (r * firstBest 1 L₀ L₁) ≤ secondBest r L₀ L₁ :=
  mul_firstBest_one_le_secondBest
    (isCommonQuantile_quantilePoint_iff.2 ⟨le_rfl, shareLo_le_shareHi L₀ L₁⟩) hr

/-- The posted-price lemma at the point `quantilePoint L₀ L₁`, for partner `1`'s share: for
every share `r ∈ [0, 1]`,
`shareHi L₀ L₁ * ((1 - r) * firstBest 0 L₀ L₁) ≤ secondBest r L₀ L₁`. -/
theorem shareHi_mul_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1) :
    shareHi L₀ L₁ * ((1 - r) * firstBest 0 L₀ L₁) ≤ secondBest r L₀ L₁ :=
  mul_firstBest_zero_le_secondBest
    (isCommonQuantile_quantilePoint_iff.2 ⟨shareLo_le_shareHi L₀ L₁, le_rfl⟩) hr

/-- Sanity check: at a profile with `θ 0 ≤ p ≤ θ 1` partner `0` ends with nothing and the
payments are `-(r * p)` and `r * p`. -/
example (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) (θ : Fin 2 → ℝ) (h₀ : θ 0 ≤ p) (h₁ : p ≤ θ 1) :
    ((postedPrice L₀ L₁ hr p).alloc θ : ℝ) = 0 ∧
      (postedPrice L₀ L₁ hr p).payment 0 θ = -(r * p) ∧
      (postedPrice L₀ L₁ hr p).payment 1 θ = r * p := by
  simp [coe_sellRule, sellPayment, h₀, h₁]

end LawTwoPartner

end Auctions
