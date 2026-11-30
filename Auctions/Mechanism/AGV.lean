/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Basic
import Auctions.Mechanism.InterimWelfare

/-!
# The expected-externality (AGV) mechanism

The mechanism of Arrow and of d'Aspremont and Gérard-Varet pays each agent the *expected
externality* of the agent's report, `Environment.expectedExternality E k i s`: the interim
expectation of the others' welfare under the allocation rule `k` when agent `i` reports `s`.
To balance the budget, each agent also pays an equal share `1 / (card ι - 1)` of the expected
externalities of the other agents:

`agvPayment k i θ = (∑ j ≠ i, expectedExternality k j (θ j)) / (card ι - 1)
    - expectedExternality k i (θ i)`.

This file contains the definitions, their regularity, ex post budget balance (for at least two
agents) and the expectations needed later.  Incentive compatibility is in
`Auctions.Mechanism.Balanced`.

## Main definitions

* `Environment.expectedExternality`, `Environment.agvPayment`, `Environment.agvMechanism`.
* `Environment.agvConstant`: the expected share that agent `i` pays for the others'
  externalities; it does not depend on agent `i`'s report.

## Main statements

* `Environment.sum_agvPayment`, `Environment.agvMechanism_isBudgetBalanced`.
* `Environment.interim_agvPayment`: the interim expected AGV payment.
* `Environment.sum_agvConstant`: the constants add up to `(card ι - 1) * expectedMaxWelfare`
  for an efficient rule.
-/

open MeasureTheory Function Set

namespace Auctions

/-- If every agent is charged the sum of `f` over the *other* agents divided by `card ι - 1`,
the total charge is the sum of `f`.  Requires at least two agents.

Proof sketch. `Finset.sum_erase_eq_sub (Finset.mem_univ i)` turns the inner sum into
`∑ j, f j - f i`; then `← Finset.sum_div`, `Finset.sum_sub_distrib`, `Finset.sum_const`,
`Finset.card_univ`, `nsmul_eq_mul`, and `(n * S - S) / (n - 1) = S` by `field_simp` with
`(Fintype.card ι : ℝ) - 1 ≠ 0` from `Fintype.one_lt_card`. -/
theorem sum_sum_erase_div_card_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (f : ι → ℝ) :
    ∑ i, (∑ j ∈ Finset.univ.erase i, f j) / ((Fintype.card ι : ℝ) - 1) = ∑ j, f j := by
  have hn : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
    linarith
  rw [← Finset.sum_div]
  simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_iff hn]
  ring

namespace Environment

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A] (E : Environment ι A)

/-- The expected externality of agent `i`'s report `s` under the allocation rule `k`: the
interim expectation of the welfare of the other agents. -/
noncomputable def expectedExternality (k : (ι → ℝ) → A) (i : ι) (s : ℝ) : ℝ :=
  interim E.μ (fun θ => E.othersWelfare i (k θ) θ) i s

/-- The AGV payment of agent `i` at the reported profile `θ`. -/
noncomputable def agvPayment (k : (ι → ℝ) → A) (i : ι) (θ : ι → ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, E.expectedExternality k j (θ j)) / ((Fintype.card ι : ℝ) - 1)
    - E.expectedExternality k i (θ i)

/-- The expected share that agent `i` pays for the other agents' expected externalities. -/
noncomputable def agvConstant (k : (ι → ℝ) → A) (i : ι) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, ∫ θ, E.othersWelfare j (k θ) θ ∂E.prior)
    / ((Fintype.card ι : ℝ) - 1)

variable {k : (ι → ℝ) → A}

theorem measurable_expectedExternality (hk : Measurable k) (i : ι) :
    Measurable (E.expectedExternality k i) :=
  measurable_interim E.μ (E.measurable_othersWelfare_comp hk i) i

/-- Expected externalities are bounded on the type interval.

Proof sketch. With `B` from `exists_abs_othersWelfare_le i`, for `s` in the interval the
integrand is bounded by `B` almost everywhere (`ae_update_mem_typeBox hs`), so
`MeasureTheory.norm_integral_le_of_norm_le_const` gives `|...| ≤ B * 1`
(the prior is a probability measure). -/
theorem exists_abs_expectedExternality_le (k : (ι → ℝ) → A) (i : ι) :
    ∃ B, ∀ s ∈ E.typeSet i, |E.expectedExternality k i s| ≤ B := by
  obtain ⟨B, hB⟩ := E.exists_abs_othersWelfare_le i
  refine ⟨B, fun s hs => ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := E.prior) (C := B)
    (f := fun θ => E.othersWelfare i (k (update θ i s)) (update θ i s))
    ((E.ae_update_mem_typeBox hs).mono fun θ hθ => by
      simpa only [Real.norm_eq_abs] using hB _ _ hθ)
  simp only [Real.norm_eq_abs, probReal_univ, mul_one] at h
  exact h

/-- AGV payments are measurable.

Proof sketch. `Finset.measurable_sum` of
`(E.measurable_expectedExternality hk j).comp (measurable_pi_apply j)`, `Measurable.div_const`,
`Measurable.sub`. -/
theorem measurable_agvPayment (hk : Measurable k) (i : ι) : Measurable (E.agvPayment k i) := by
  unfold agvPayment
  exact ((Finset.measurable_sum _ fun j _ =>
    (E.measurable_expectedExternality hk j).comp (measurable_pi_apply j)).div_const _).sub
      ((E.measurable_expectedExternality hk i).comp (measurable_pi_apply i))

/-- AGV payments are bounded on the type box.

Proof sketch. Choose bounds `B j` from `exists_abs_expectedExternality_le`; on the type box
every `θ j` is in its interval, so `abs_sub`, `abs_div`, `Finset.abs_sum_le_sum_abs` give the
bound `(∑ j, B j) / |card ι - 1| + B i`. -/
theorem exists_abs_agvPayment_le (k : (ι → ℝ) → A) (i : ι) :
    ∃ B, ∀ θ ∈ E.typeBox, |E.agvPayment k i θ| ≤ B := by
  choose B hB using fun j => E.exists_abs_expectedExternality_le k j
  refine ⟨(∑ j, |B j|) / |(Fintype.card ι : ℝ) - 1| + B i, fun θ hθ => ?_⟩
  rw [mem_typeBox] at hθ
  have hsum : |∑ j ∈ Finset.univ.erase i, E.expectedExternality k j (θ j)| ≤ ∑ j, |B j| :=
    calc |∑ j ∈ Finset.univ.erase i, E.expectedExternality k j (θ j)|
        ≤ ∑ j ∈ Finset.univ.erase i, |E.expectedExternality k j (θ j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, |B j| :=
          Finset.sum_le_sum fun j _ => (hB j _ (hθ j)).trans (le_abs_self _)
      _ ≤ ∑ j, |B j| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun j _ _ => abs_nonneg _
  unfold agvPayment
  calc _ ≤ |(∑ j ∈ Finset.univ.erase i, E.expectedExternality k j (θ j))
          / ((Fintype.card ι : ℝ) - 1)| + |E.expectedExternality k i (θ i)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_div]
      exact add_le_add (div_le_div_of_nonneg_right hsum (abs_nonneg _)) (hB i _ (hθ i))

/-- The expected-externality (AGV) mechanism of the allocation rule `k`. -/
noncomputable def agvMechanism (k : (ι → ℝ) → A) (hk : Measurable k) : Mechanism E :=
  Mechanism.ofBounded k (E.agvPayment k) hk (E.measurable_agvPayment hk)
    (E.exists_abs_agvPayment_le k)

@[simp]
theorem alloc_agvMechanism (hk : Measurable k) : (E.agvMechanism k hk).alloc = k :=
  rfl

@[simp]
theorem payment_agvMechanism (hk : Measurable k) :
    (E.agvMechanism k hk).payment = E.agvPayment k :=
  rfl

/-- With at least two agents, AGV payments sum to zero at every profile.

Proof sketch. Unfold `agvPayment`, `Finset.sum_sub_distrib`, and
`sum_sum_erase_div_card_sub_one` with `f j = E.expectedExternality k j (θ j)`. -/
theorem sum_agvPayment [Nontrivial ι] (k : (ι → ℝ) → A) (θ : ι → ℝ) :
    ∑ i, E.agvPayment k i θ = 0 := by
  unfold agvPayment
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (sum_sum_erase_div_card_sub_one fun j => E.expectedExternality k j (θ j))

theorem agvMechanism_isBudgetBalanced [Nontrivial ι] (hk : Measurable k) :
    (E.agvMechanism k hk).IsBudgetBalanced :=
  fun θ _ => E.sum_agvPayment k θ

/-- The ex ante expectation of an agent's expected externality is the expected welfare of the
others.

Proof sketch. `integral_eval_prior` (with `measurable_expectedExternality`) reduces the left
side to `∫ s, E.expectedExternality k j s ∂E.μ j`, which is the right side by the tower
property `integral_interim`; integrability from `integrable_of_abs_le_on_typeBox` with
`measurable_othersWelfare_comp`, `exists_abs_othersWelfare_le`. -/
theorem integral_expectedExternality_eval (hk : Measurable k) (j : ι) :
    ∫ θ, E.expectedExternality k j (θ j) ∂E.prior =
      ∫ θ, E.othersWelfare j (k θ) θ ∂E.prior := by
  rw [E.integral_eval_prior j (E.measurable_expectedExternality hk j)]
  obtain ⟨B, hB⟩ := E.exists_abs_othersWelfare_le j
  exact integral_interim E.μ
    (E.integrable_of_abs_le_on_typeBox (E.measurable_othersWelfare_comp hk j)
      fun θ hθ => hB _ θ hθ) j

/-- The interim expected AGV payment of agent `i` who reports `s`: a constant minus the
expected externality of the report.

Proof sketch. For `j ≠ i`, `(update θ i s) j = θ j` (`Function.update_of_ne`) and
`(update θ i s) i = s`, so the integrand is
`(∑ j ∈ univ.erase i, E.expectedExternality k j (θ j)) / (card ι - 1)
  - E.expectedExternality k i s`.
Use `MeasureTheory.integral_sub`, `MeasureTheory.integral_div`,
`MeasureTheory.integral_finsetSum`, `integral_expectedExternality_eval` and
`MeasureTheory.integral_const`; each `θ ↦ E.expectedExternality k j (θ j)` is integrable by
`integrable_of_abs_le_on_typeBox` and `exists_abs_expectedExternality_le`. -/
theorem interim_agvPayment (hk : Measurable k) (i : ι) (s : ℝ) :
    interim E.μ (E.agvPayment k i) i s = E.agvConstant k i - E.expectedExternality k i s := by
  have hint : ∀ j, Integrable (fun θ : ι → ℝ => E.expectedExternality k j (θ j)) E.prior := by
    intro j
    obtain ⟨B, hB⟩ := E.exists_abs_expectedExternality_le k j
    exact E.integrable_of_abs_le_on_typeBox
      ((E.measurable_expectedExternality hk j).comp (measurable_pi_apply j))
      fun θ hθ => hB _ (E.mem_typeBox.mp hθ j)
  have hfun : (fun θ => E.agvPayment k i (update θ i s)) = fun θ =>
      (∑ j ∈ Finset.univ.erase i, E.expectedExternality k j (θ j)) / ((Fintype.card ι : ℝ) - 1)
        - E.expectedExternality k i s := by
    funext θ
    simp only [agvPayment, update_self]
    congr 2
    exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  change ∫ θ, E.agvPayment k i (update θ i s) ∂E.prior = _
  rw [hfun, integral_sub ((integrable_finsetSum _ fun j _ => hint j).div_const _)
    (integrable_const _), integral_div, integral_finsetSum _ fun j _ => hint j, integral_const,
    probReal_univ, one_smul]
  simp only [agvConstant, E.integral_expectedExternality_eval hk]

variable {E} in
/-- With at least two agents and an efficient rule, the AGV constants add up to `card ι - 1`
times expected maximal welfare.

Proof sketch. `sum_sum_erase_div_card_sub_one` reduces the left side to
`∑ j, ∫ θ, E.othersWelfare j (k θ) θ ∂E.prior`; by `integral_othersWelfare_of_isEfficient`,
`Finset.sum_sub_distrib`, `Finset.sum_const`, `Finset.card_univ`, `nsmul_eq_mul` and
`sum_integral_value_of_isEfficient` this is `card ι * W - W` with
`W = E.expectedMaxWelfare`. -/
theorem sum_agvConstant [Nontrivial ι] (hk : Measurable k) (hkeff : E.IsEfficient k) :
    ∑ i, E.agvConstant k i = ((Fintype.card ι : ℝ) - 1) * E.expectedMaxWelfare := by
  have h := sum_sum_erase_div_card_sub_one fun j => ∫ θ, E.othersWelfare j (k θ) θ ∂E.prior
  simp only [agvConstant]
  rw [h]
  simp_rw [E.integral_othersWelfare_of_isEfficient hk hkeff]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    E.sum_integral_value_of_isEfficient hk hkeff]
  ring

end Environment

end Auctions
