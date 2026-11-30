/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Benchmarks
import Auctions.HalfEfficiency.Discretization.CellFormula
import Auctions.Probability.CdfLine

/-!
# Posted prices in bilateral trade

Fix a price `p`.  The *posted-price mechanism* `BilateralTrade.postedPrice S B p` trades exactly
when the seller's reported cost is at most `p` and the buyer's reported value is at least `p`
(`BilateralTrade.postedRule p`), and then the buyer pays `p` to the seller.  Truthful reporting
is a dominant strategy, no type loses, and the budget balances at every profile; so the gains of
the rule are at most the second best.

The gains are computed by independence:

`E[(v - s) 1{s ≤ p ≤ v}] = P(s ≤ p) * E[max (v - p) 0] + P(p ≤ v) * E[max (p - s) 0]`,

and `max (v - s) 0 ≤ max (v - p) 0 + max (p - s) 0` bounds the first best by the sum of the two
expectations.  Hence, if both `P(s ≤ p) = S.cdf p` and `P(p ≤ v) = 1 - B.cdf p` are at least `c`,
the posted price `p` secures the fraction `c` of the first best
(`BilateralTrade.mul_firstBest_le_secondBest_of_cdf`).

## Main definitions

* `BilateralTrade.postedRule`, `BilateralTrade.postedPayment`, `BilateralTrade.postedPrice`.

## Main statements

* `BilateralTrade.postedPrice_isDSIC`, `BilateralTrade.postedPrice_isIR`,
  `BilateralTrade.postedPrice_isBudgetBalanced`.
* `BilateralTrade.integral_prior_add_eval`: the integral against the prior of a function of the
  cost plus a function of the value.
* `BilateralTrade.postedRule_integrand_eq`, `BilateralTrade.integral_ite_mul_max`,
  `BilateralTrade.integral_max_mul_ite`: the pointwise split of the gain and the two product
  integrals.
* `BilateralTrade.gains_postedRule`: the formula for the gains.
* `BilateralTrade.mul_firstBest_le_secondBest_of_cdf`: the lower bound.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution) (p : ℝ)

/-- The posted-price trade rule: trade for sure when the reported cost is at most `p` and the
reported value is at least `p`, no trade otherwise. -/
noncomputable def postedRule (θ : Fin 2 → ℝ) : unitInterval :=
  if θ 0 ≤ p ∧ p ≤ θ 1 then 1 else 0

theorem coe_postedRule (θ : Fin 2 → ℝ) :
    (postedRule p θ : ℝ) = if θ 0 ≤ p ∧ p ≤ θ 1 then 1 else 0 := by
  unfold postedRule
  split_ifs <;> simp

/-- Proof sketch.  `Measurable.ite` with the measurable set
`{θ | θ 0 ≤ p} ∩ {θ | p ≤ θ 1}` (`measurableSet_le` with `measurable_pi_apply` and
`measurable_const`, `MeasurableSet.inter`; `Set.setOf_and`) and two constants. -/
theorem measurable_postedRule : Measurable (postedRule p) := by
  have h : MeasurableSet {θ : Fin 2 → ℝ | θ 0 ≤ p ∧ p ≤ θ 1} := by
    rw [Set.ofPred_and]
    exact (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_le measurable_const (measurable_pi_apply 1))
  exact Measurable.ite h measurable_const measurable_const

/-- The payments of the posted-price mechanism: under trade the seller pays `-p` (receives `p`)
and the buyer pays `p`. -/
noncomputable def postedPayment (i : Fin 2) (θ : Fin 2 → ℝ) : ℝ :=
  (postedRule p θ : ℝ) * ![-p, p] i

theorem measurable_postedPayment (i : Fin 2) : Measurable (postedPayment p i) :=
  (measurable_subtype_coe.comp (measurable_postedRule p)).mul_const _

/-- Proof sketch.  `abs_mul`, `abs_of_nonneg (postedRule p θ).2.1`; `fin_cases i` gives
`|![-p, p] i| = |p|` (`abs_neg`); conclude with
`mul_le_of_le_one_left (abs_nonneg p) (postedRule p θ).2.2`. -/
theorem abs_postedPayment_le (i : Fin 2) (θ : Fin 2 → ℝ) : |postedPayment p i θ| ≤ |p| := by
  unfold postedPayment
  rw [abs_mul, abs_of_nonneg (postedRule p θ).2.1]
  have h : |(![-p, p] : Fin 2 → ℝ) i| = |p| := by fin_cases i <;> simp
  rw [h]
  exact mul_le_of_le_one_left (abs_nonneg p) (postedRule p θ).2.2

/-- The posted-price mechanism at the price `p`: trade exactly when `θ 0 ≤ p ≤ θ 1`, and then the
buyer pays `p` to the seller. -/
noncomputable def postedPrice : Mechanism (env S B) :=
  Mechanism.ofBounded (postedRule p) (postedPayment p) (measurable_postedRule p)
    (measurable_postedPayment p) fun i => ⟨|p|, fun θ _ => abs_postedPayment_le p i θ⟩

@[simp] theorem alloc_postedPrice : (postedPrice S B p).alloc = postedRule p :=
  rfl

@[simp] theorem payment_postedPrice : (postedPrice S B p).payment = postedPayment p :=
  rfl

/-- A seller of cost `t` gets `p - t` under trade and `0` otherwise. -/
theorem utility_postedPrice_zero (t : ℝ) (θ : Fin 2 → ℝ) :
    (postedPrice S B p).utility 0 t θ = (postedRule p θ : ℝ) * (p - t) := by
  simp [Mechanism.utility, postedPayment]
  ring

/-- A buyer of value `t` gets `t - p` under trade and `0` otherwise. -/
theorem utility_postedPrice_one (t : ℝ) (θ : Fin 2 → ℝ) :
    (postedPrice S B p).utility 1 t θ = (postedRule p θ : ℝ) * (t - p) := by
  simp [Mechanism.utility, postedPayment]
  ring

/-- Truthful reporting is a dominant strategy in the posted-price mechanism.

Proof sketch.  `intro i θ hθ s hs`, `fin_cases i`.  Seller: by `utility_postedPrice_zero` the
claim is `x' * (p - θ 0) ≤ x * (p - θ 0)` with `x = postedRule p θ` and
`x' = postedRule p (update θ 0 s)` (`coe_postedRule`; `update_self`,
`update_of_ne` for the other coordinate, or `BilateralTrade.update_zero`).  If `θ 0 ≤ p` then
`p - θ 0 ≥ 0` and `x' ≤ x` because `x = 1{p ≤ θ 1}`; if `p < θ 0` then `x = 0` and
`x' * (p - θ 0) ≤ 0`.  `split_ifs` and `nlinarith`/`linarith` close the cases.  The buyer is
symmetric with `utility_postedPrice_one` and `update_one`. -/
theorem postedPrice_isDSIC : (postedPrice S B p).IsDSIC := by
  intro i θ _ s _
  fin_cases i
  · simp only [Fin.zero_eta, utility_postedPrice_zero, coe_postedRule, update_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h0 : θ 0 ≤ p <;> by_cases h1 : p ≤ θ 1 <;> by_cases hs : s ≤ p <;>
      simp [h0, h1, hs]
    linarith
  · simp only [Fin.mk_one, utility_postedPrice_one, coe_postedRule, update_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h0 : θ 0 ≤ p <;> by_cases h1 : p ≤ θ 1 <;> by_cases hs : p ≤ s <;>
      simp [h0, h1, hs]
    linarith

/-- No type loses in the posted-price mechanism.

Proof sketch.  `intro i t ht`; `Mechanism.truthfulUtility` is
`∫ θ, (postedPrice S B p).utility i t (update θ i t) ∂prior` (`Mechanism.interimUtility`,
`interim_def`); `integral_nonneg`.  Pointwise, for the seller, `utility_postedPrice_zero` and
`coe_postedRule` give `(if t ≤ p ∧ p ≤ θ 1 then 1 else 0) * (p - t)` (the own coordinate of
`update θ 0 t` is `t`), nonnegative by `split_ifs`; the buyer is symmetric. -/
theorem postedPrice_isIR : (postedPrice S B p).IsIR := by
  intro i t _
  rw [Mechanism.truthfulUtility, Mechanism.interimUtility, interim_def]
  refine integral_nonneg fun θ => ?_
  fin_cases i
  · simp only [Fin.zero_eta, utility_postedPrice_zero, coe_postedRule, update_self]
    split_ifs with h
    · simp only [one_mul]
      rw [update_zero] at h
      simpa using h.1
    · simp
  · simp only [Fin.mk_one, utility_postedPrice_one, coe_postedRule, update_self]
    split_ifs with h
    · simp only [one_mul]
      rw [update_one] at h
      simpa using h.2
    · simp

/-- The budget of the posted-price mechanism balances at every profile. -/
theorem postedPrice_isBudgetBalanced : (postedPrice S B p).IsBudgetBalanced := by
  refine (isBudgetBalanced_iff S B).2 fun θ _ => ?_
  simp [postedPayment]

/-- The gains of a posted price are attained by a Bayesian incentive compatible, interim
individually rational, ex post budget balanced mechanism. -/
theorem gains_postedRule_mem_feasibleGains : gains S B (postedRule p) ∈ feasibleGains S B :=
  ⟨postedPrice S B p, (postedPrice_isDSIC S B p).isBIC, postedPrice_isIR S B p,
    postedPrice_isBudgetBalanced S B p, rfl⟩

/-- The gains of a posted price are at most the second best. -/
theorem gains_postedRule_le_secondBest : gains S B (postedRule p) ≤ secondBest S B :=
  le_csSup (bddAbove_feasibleGains S B) (gains_postedRule_mem_feasibleGains S B p)

/-- The positive part of the buyer's value over the price is integrable.

Proof sketch.  `MeasureTheory.Integrable.of_bound` with `B.ae_mem_Icc`: the function is
measurable (`(measurable_id.sub_const p).max measurable_const`) and on `[B.lo, B.hi]` its
absolute value is at most `|B.hi| + |p|` (`abs_of_nonneg (le_max_right _ _)`, `max_le`,
`abs_sub`, `le_abs_self`). -/
theorem integrable_max_sub_price : Integrable (fun v => max (v - p) 0) B.law := by
  refine Integrable.of_bound (C := |B.hi| + |p|)
    ((measurable_id.sub_const p).max measurable_const).aestronglyMeasurable ?_
  filter_upwards [B.ae_mem_Icc] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (by positivity)
  linarith [le_abs_self B.hi, neg_abs_le p, hv.2]

/-- The positive part of the price over the seller's cost is integrable.

Proof sketch.  As `integrable_max_sub_price`, with the bound `|p| + |S.lo|`. -/
theorem integrable_max_price_sub : Integrable (fun s => max (p - s) 0) S.law := by
  refine Integrable.of_bound (C := |p| + |S.lo|)
    ((measurable_const.sub measurable_id).max measurable_const).aestronglyMeasurable ?_
  filter_upwards [S.ae_mem_Icc] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (by positivity)
  linarith [le_abs_self p, neg_abs_le S.lo, hv.1]

/-! ### Integrals against the prior -/

/-- A function of the cost plus a function of the value is integrable for the prior when the two
functions are integrable for the laws of the cost and of the value. -/
theorem integrable_prior_add_eval {f g : ℝ → ℝ} (hf : Integrable f S.law)
    (hg : Integrable g B.law) :
    Integrable (fun θ : Fin 2 → ℝ => f (θ 0) + g (θ 1)) (env S B).prior :=
  ((measurePreserving_eval (env S B).μ 0).integrable_comp_of_integrable hf).add
    ((measurePreserving_eval (env S B).μ 1).integrable_comp_of_integrable hg)

/-- The integral against the prior of a function of the cost plus a function of the value is the
sum of the two integrals against the laws of the cost and of the value. -/
theorem integral_prior_add_eval {f g : ℝ → ℝ} (hf : Integrable f S.law)
    (hg : Integrable g B.law) :
    ∫ θ, (f (θ 0) + g (θ 1)) ∂(env S B).prior = ∫ s, f s ∂S.law + ∫ v, g v ∂B.law := by
  have h0 := measurePreserving_eval (env S B).μ 0
  have h1 := measurePreserving_eval (env S B).μ 1
  have e0 : ∫ θ : Fin 2 → ℝ, f (θ 0) ∂(env S B).prior = ∫ s, f s ∂S.law := by
    have h := integral_map h0.measurable.aemeasurable (f := f)
      (by rw [h0.map_eq]; exact hf.aestronglyMeasurable)
    rw [h0.map_eq] at h
    exact h.symm
  have e1 : ∫ θ : Fin 2 → ℝ, g (θ 1) ∂(env S B).prior = ∫ v, g v ∂B.law := by
    have h := integral_map h1.measurable.aemeasurable (f := g)
      (by rw [h1.map_eq]; exact hg.aestronglyMeasurable)
    rw [h1.map_eq] at h
    exact h.symm
  rw [← e0, ← e1]
  exact integral_add (h0.integrable_comp_of_integrable hf) (h1.integrable_comp_of_integrable hg)

/-! ### The gains of a posted price -/

/-- The gain of the posted price `p` at a profile, split into the buyer's part above the price
and the seller's part below it:
`(v - s) 1{s ≤ p ≤ v} = 1{s ≤ p} * max (v - p) 0 + max (p - s) 0 * 1{p ≤ v}`. -/
theorem postedRule_integrand_eq (θ : Fin 2 → ℝ) :
    (θ 1 - θ 0) * (postedRule p θ : ℝ) =
      (if θ 0 ≤ p then (1 : ℝ) else 0) * max (θ 1 - p) 0 +
        max (p - θ 0) 0 * (if p ≤ θ 1 then (1 : ℝ) else 0) := by
  rw [coe_postedRule]
  by_cases h₀ : θ 0 ≤ p <;> by_cases h₁ : p ≤ θ 1 <;>
    simp only [h₀, h₁, and_self, and_false, false_and, ↓reduceIte]
  · rw [max_eq_left (sub_nonneg.2 h₁), max_eq_left (sub_nonneg.2 h₀)]
    ring
  · rw [max_eq_right (show θ 1 - p ≤ 0 by linarith [not_le.1 h₁])]
    ring
  · rw [max_eq_right (show p - θ 0 ≤ 0 by linarith [not_le.1 h₀])]
    ring
  · ring

/-- The buyer's part of the gains of the posted price `p` is integrable for the prior. -/
theorem integrable_ite_mul_max :
    Integrable (fun θ : Fin 2 → ℝ => (if θ 0 ≤ p then (1 : ℝ) else 0) * max (θ 1 - p) 0)
      (env S B).prior :=
  integrable_prior_mul S B (a := fun s => if s ≤ p then (1 : ℝ) else 0)
    (b := fun v => max (v - p) 0) (S.integrable_ite_le p) (integrable_max_sub_price B p)

/-- The seller's part of the gains of the posted price `p` is integrable for the prior. -/
theorem integrable_max_mul_ite :
    Integrable (fun θ : Fin 2 → ℝ => max (p - θ 0) 0 * (if p ≤ θ 1 then (1 : ℝ) else 0))
      (env S B).prior :=
  integrable_prior_mul S B (a := fun s => max (p - s) 0)
    (b := fun v => if p ≤ v then (1 : ℝ) else 0) (integrable_max_price_sub S p)
    (B.integrable_ite_ge p)

/-- The buyer's part of the gains of the posted price `p`, by independence:
`E[1{s ≤ p} * max (v - p) 0] = P(s ≤ p) * E[max (v - p) 0]`. -/
theorem integral_ite_mul_max :
    ∫ θ, (if θ 0 ≤ p then (1 : ℝ) else 0) * max (θ 1 - p) 0 ∂(env S B).prior =
      S.cdf p * ∫ v, max (v - p) 0 ∂B.law := by
  rw [integral_prior_mul S B (fun s => if s ≤ p then (1 : ℝ) else 0) fun v => max (v - p) 0,
    S.integral_ite_le p]

/-- The seller's part of the gains of the posted price `p`, by independence:
`E[max (p - s) 0 * 1{p ≤ v}] = P(p ≤ v) * E[max (p - s) 0]`. -/
theorem integral_max_mul_ite :
    ∫ θ, max (p - θ 0) 0 * (if p ≤ θ 1 then (1 : ℝ) else 0) ∂(env S B).prior =
      (1 - B.cdf p) * ∫ s, max (p - s) 0 ∂S.law := by
  rw [integral_prior_mul S B (fun s => max (p - s) 0) fun v => if p ≤ v then (1 : ℝ) else 0,
    B.integral_ite_ge p, mul_comm]

/-- The gains of the posted price `p`:
`E[(v - s) 1{s ≤ p ≤ v}] = P(s ≤ p) * E[max (v - p) 0] + P(p ≤ v) * E[max (p - s) 0]`. -/
theorem gains_postedRule :
    gains S B (postedRule p) =
      S.cdf p * ∫ v, max (v - p) 0 ∂B.law + (1 - B.cdf p) * ∫ s, max (p - s) 0 ∂S.law := by
  unfold gains
  simp_rw [postedRule_integrand_eq]
  rw [integral_add (integrable_ite_mul_max S B p) (integrable_max_mul_ite S B p),
    integral_ite_mul_max, integral_max_mul_ite]

/-- The first best is at most the expected positive part of the buyer's value over `p` plus the
expected positive part of `p` over the seller's cost. -/
theorem firstBest_le_integral_add :
    firstBest S B ≤ ∫ v, max (v - p) 0 ∂B.law + ∫ s, max (p - s) 0 ∂S.law := by
  have hI := integrable_prior_add_eval S B (f := fun s => max (p - s) 0)
    (g := fun v => max (v - p) 0) (integrable_max_price_sub S p) (integrable_max_sub_price B p)
  have hE := integral_prior_add_eval S B (f := fun s => max (p - s) 0)
    (g := fun v => max (v - p) 0) (integrable_max_price_sub S p) (integrable_max_sub_price B p)
  rw [add_comm, ← hE]
  refine integral_mono (integrable_max_sub S B) hI fun θ => ?_
  show max (θ 1 - θ 0) 0 ≤ max (p - θ 0) 0 + max (θ 1 - p) 0
  have h₁ := le_max_left (θ 1 - p) 0
  have h₂ := le_max_right (θ 1 - p) 0
  have h₃ := le_max_left (p - θ 0) 0
  have h₄ := le_max_right (p - θ 0) 0
  exact max_le (by linarith) (by linarith)

variable {S B p}

/-- If the seller's cost is at most `p` with probability at least `c ≥ 0` and the buyer's value is
at least `p` with probability at least `c`, the posted price `p` has gains at least `c` times the
first best.

Proof sketch.  Let `A = ∫ v, max (v - p) 0 ∂B.law ≥ 0` and `A' = ∫ s, max (p - s) 0 ∂S.law ≥ 0`
(`integral_nonneg`, `le_max_right`).  By `gains_postedRule` the gains are
`S.cdf p * A + (1 - B.cdf p) * A' ≥ c * A + c * A'` (`mul_le_mul_of_nonneg_right`), and
`c * (A + A') ≥ c * firstBest S B` by `firstBest_le_integral_add` and
`mul_le_mul_of_nonneg_left`. -/
theorem mul_firstBest_le_gains_postedRule {c : ℝ} (hc : 0 ≤ c) (hS : c ≤ S.cdf p)
    (hB : c ≤ 1 - B.cdf p) : c * firstBest S B ≤ gains S B (postedRule p) := by
  have hA : 0 ≤ ∫ v, max (v - p) 0 ∂B.law := integral_nonneg fun v => le_max_right _ _
  have hA' : 0 ≤ ∫ s, max (p - s) 0 ∂S.law := integral_nonneg fun s => le_max_right _ _
  have h1 := mul_le_mul_of_nonneg_right hS hA
  have h2 := mul_le_mul_of_nonneg_right hB hA'
  have h3 := mul_le_mul_of_nonneg_left (firstBest_le_integral_add S B p) hc
  rw [gains_postedRule]
  linarith

/-- **A posted-price bound.**  If, for some price `p` and some `c ≥ 0`, the seller's cost is at
most `p` with probability at least `c` (`c ≤ S.cdf p`) and the buyer's value is at least `p` with
probability at least `c` (`c ≤ 1 - B.cdf p`), then the second-best gains from trade are at least
`c` times the first-best gains. -/
theorem mul_firstBest_le_secondBest_of_cdf {c : ℝ} (hc : 0 ≤ c) (hS : c ≤ S.cdf p)
    (hB : c ≤ 1 - B.cdf p) : c * firstBest S B ≤ secondBest S B :=
  (mul_firstBest_le_gains_postedRule hc hS hB).trans (gains_postedRule_le_secondBest S B p)

/-- Sanity check: the posted rule trades exactly when the price is between cost and value. -/
example (θ : Fin 2 → ℝ) (h₀ : θ 0 ≤ p) (h₁ : p ≤ θ 1) : postedRule p θ = 1 := by
  simp [postedRule, h₀, h₁]

example (θ : Fin 2 → ℝ) (h : p < θ 0) : postedRule p θ = 0 := by
  simp [postedRule, h]

/-- Sanity check: under trade the buyer pays `p` and the seller receives `p`. -/
example (θ : Fin 2 → ℝ) (h₀ : θ 0 ≤ p) (h₁ : p ≤ θ 1) :
    postedPayment p 0 θ = -p ∧ postedPayment p 1 θ = p := by
  simp [postedPayment, postedRule, h₀, h₁]

end BilateralTrade

end Auctions
