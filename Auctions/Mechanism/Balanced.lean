/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.AGV
import Auctions.Mechanism.PayoffEquivalence

/-!
# A budget balanced efficient mechanism

The AGV mechanism of an efficient allocation rule is Bayesian incentive compatible, and each
agent's truthful interim utility is interim welfare minus the constant
`Environment.agvConstant` (`Environment.truthfulUtility_agvMechanism`).  Shifting agent `i`'s
payment by the constant

`agvShift k i = minInterimWelfare i - agvConstant k i - vcgSurplus / card ι`

gives the mechanism `Environment.balancedMechanism`.  The shifts sum to zero, so the budget
stays balanced, and each agent's truthful interim utility becomes
`interimWelfare i t - minInterimWelfare i + vcgSurplus / card ι`, which is nonnegative exactly
when the VCG surplus is.

## Main statements

* `Environment.agvMechanism_isBIC`.
* `Environment.sum_agvShift`, `Environment.truthfulUtility_balancedMechanism`.
* `Environment.balancedMechanism_isIR`: individual rationality when the VCG surplus is
  nonnegative.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Environment

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A] {E : Environment ι A}
  {k : (ι → ℝ) → A} (hk : Measurable k)

include hk in
/-- In the AGV mechanism, the value of the chosen alternative at a fixed type `t` is integrable
when agent `i`'s report is frozen at a type `s` of the interval. -/
private theorem integrable_value_agv (i : ι) (t : ℝ) {s : ℝ} (hs : s ∈ E.typeSet i) :
    Integrable (fun θ => E.value i (k (update θ i s)) t) E.prior := by
  have h := ((E.agvMechanism k hk).integrable_utility_update i t hs).add
    ((E.agvMechanism k hk).integrable_payment_update i s hs)
  convert h using 1
  ext θ
  simp [Mechanism.utility]

include hk in
/-- The others' welfare along `k` is integrable when agent `i`'s report is frozen at a type of
the interval. -/
private theorem integrable_othersWelfare_update (i : ι) {s : ℝ} (hs : s ∈ E.typeSet i) :
    Integrable (fun θ => E.othersWelfare i (k (update θ i s)) (update θ i s)) E.prior := by
  obtain ⟨B, hB⟩ := E.exists_abs_othersWelfare_le i
  exact E.integrable_comp_update_of_abs_le_on_typeBox (f := fun θ => E.othersWelfare i (k θ) θ)
    (E.measurable_othersWelfare_comp hk i) (fun θ hθ => hB (k θ) θ hθ) hs

/-- The welfare of the alternative chosen at the report `s`, evaluated at the profile with own
type `t`, splits into agent `i`'s value and the others' welfare. -/
private theorem welfare_update_update (i : ι) (t s : ℝ) (θ : ι → ℝ) :
    E.welfare (k (update θ i s)) (update (update θ i s) i t) =
      E.value i (k (update θ i s)) t + E.othersWelfare i (k (update θ i s)) (update θ i s) :=
  (E.value_add_othersWelfare_eq_welfare_update i _ _ t).symm

include hk in
private theorem integrable_welfare_update (i : ι) (t : ℝ) {s : ℝ} (hs : s ∈ E.typeSet i) :
    Integrable (fun θ => E.welfare (k (update θ i s)) (update (update θ i s) i t)) E.prior := by
  simp_rw [welfare_update_update]
  exact (integrable_value_agv hk i t hs).add (integrable_othersWelfare_update hk i hs)

/-- Interim utility in the AGV mechanism: the interim expectation of the welfare of the chosen
alternative, evaluated at the agent's true type, minus a constant.

Proof sketch. The integrand of the left side at `update θ i s` is
`E.value i (k (update θ i s)) t - E.agvPayment k i (update θ i s)`.  Split with
`MeasureTheory.integral_sub`, rewrite the payment part with `interim_agvPayment`, and write
`E.expectedExternality k i s` as an integral; then
`E.value i x t + E.othersWelfare i x (update θ i s) = E.welfare x (update (update θ i s) i t)`
by `value_add_othersWelfare_eq_welfare_update`, and recombine with
`MeasureTheory.integral_add`.  Integrability: the value part is bounded
(`E.bounded_q`, `E.bounded_c`), the others' welfare by
`integrable_comp_update_of_abs_le_on_typeBox` (this is where `hs` is used), the payment by
`Mechanism.integrable_payment_update`. -/
theorem interimUtility_agvMechanism (i : ι) (t : ℝ) {s : ℝ} (hs : s ∈ E.typeSet i) :
    (E.agvMechanism k hk).interimUtility i t s =
      interim E.μ (fun θ => E.welfare (k θ) (update θ i t)) i s - E.agvConstant k i := by
  rw [Mechanism.interimUtility_def]
  simp only [alloc_agvMechanism, payment_agvMechanism]
  have hP := (E.agvMechanism k hk).integrable_payment_update i s hs
  simp only [payment_agvMechanism] at hP
  rw [integral_sub (integrable_value_agv hk i t hs) hP]
  have hPint : ∫ θ, E.agvPayment k i (update θ i s) ∂E.prior =
      E.agvConstant k i - E.expectedExternality k i s := E.interim_agvPayment hk i s
  have hO : E.expectedExternality k i s =
      ∫ θ, E.othersWelfare i (k (update θ i s)) (update θ i s) ∂E.prior := rfl
  have hW : interim E.μ (fun θ => E.welfare (k θ) (update θ i t)) i s =
      ∫ θ, E.value i (k (update θ i s)) t ∂E.prior +
        ∫ θ, E.othersWelfare i (k (update θ i s)) (update θ i s) ∂E.prior := by
    rw [interim_def]
    change ∫ θ, _ ∂E.prior = _
    rw [← integral_add (integrable_value_agv hk i t hs) (integrable_othersWelfare_update hk i hs)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ => welfare_update_update i t s θ)
  rw [hPint, hW, hO]
  ring

/-- Truthful interim utility in the AGV mechanism of an efficient rule: interim welfare minus
the AGV constant.

Proof sketch. `interimUtility_agvMechanism` at `s = t`; by `interim_congr` and
`Function.update_idem` the interim expectation is that of `fun θ => E.welfare (k θ) θ`, which
is `E.interimWelfare i t` by `IsEfficient.interimWelfare_eq`. -/
theorem truthfulUtility_agvMechanism (hkeff : E.IsEfficient k) (i : ι) {t : ℝ}
    (ht : t ∈ E.typeSet i) :
    (E.agvMechanism k hk).truthfulUtility i t = E.interimWelfare i t - E.agvConstant k i := by
  rw [Mechanism.truthfulUtility, interimUtility_agvMechanism hk i t ht,
    hkeff.interimWelfare_eq ht]
  congr 1
  exact interim_congr E.μ fun θ => by simp only [update_idem]

/-- The AGV mechanism of an efficient allocation rule is Bayesian incentive compatible.

Proof sketch. By `interimUtility_agvMechanism` and `truthfulUtility_agvMechanism` the claim is
`interim E.μ (fun θ => E.welfare (k θ) (update θ i t)) i s ≤ E.interimWelfare i t`.  The
integrand on the left at `update θ i s` is `E.welfare _ (update θ i t)`
(`Function.update_idem`), at most `E.maxWelfare (update θ i t)` by `welfare_le_maxWelfare`.
Use `MeasureTheory.integral_mono_ae`; the left integrand is integrable because it is measurable
and bounded on `update θ i t ∈ E.typeBox` (`exists_abs_welfare_le`, `ae_update_mem_typeBox`),
the right one by `integrable_maxWelfare_update`. -/
theorem agvMechanism_isBIC (hkeff : E.IsEfficient k) : (E.agvMechanism k hk).IsBIC := by
  intro i t ht s hs
  rw [interimUtility_agvMechanism hk i t hs, truthfulUtility_agvMechanism hk hkeff i ht]
  refine sub_le_sub_right ?_ _
  rw [interimWelfare, interim_def, interim_def]
  change ∫ θ, _ ∂E.prior ≤ ∫ θ, _ ∂E.prior
  refine integral_mono (integrable_welfare_update hk i t hs) (E.integrable_maxWelfare_update i t)
    fun θ => ?_
  simp only [update_idem]
  exact E.welfare_le_maxWelfare _ _

variable (E) in
/-- The lump-sum adjustment of agent `i`'s AGV payment that spreads the VCG surplus equally
while keeping the budget balanced. -/
noncomputable def agvShift (k : (ι → ℝ) → A) (i : ι) : ℝ :=
  E.minInterimWelfare i - E.agvConstant k i - E.vcgSurplus / Fintype.card ι

include hk in
/-- With at least two agents and an efficient rule, the adjustments sum to zero.

Proof sketch. Unfold `agvShift`; `Finset.sum_sub_distrib`, `sum_agvConstant`,
`Finset.sum_const`, `Finset.card_univ`, `nsmul_eq_mul`,
`mul_div_cancel₀` with `(Fintype.card ι : ℝ) ≠ 0`, and the definition of `vcgSurplus`. -/
theorem sum_agvShift [Nontrivial ι] (hkeff : E.IsEfficient k) : ∑ i, E.agvShift k i = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [agvShift]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_agvConstant hk hkeff, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard, vcgSurplus]
  ring

variable (E) in
/-- The AGV mechanism with payments adjusted by `agvShift`. -/
noncomputable def balancedMechanism (k : (ι → ℝ) → A) (hk : Measurable k) : Mechanism E :=
  (E.agvMechanism k hk).addPayment (E.agvShift k)

theorem balancedMechanism_isEfficient (hkeff : E.IsEfficient k) :
    (E.balancedMechanism k hk).IsEfficient :=
  hkeff

theorem balancedMechanism_isBIC (hkeff : E.IsEfficient k) : (E.balancedMechanism k hk).IsBIC :=
  (agvMechanism_isBIC hk hkeff).addPayment _

theorem balancedMechanism_isBudgetBalanced [Nontrivial ι] (hkeff : E.IsEfficient k) :
    (E.balancedMechanism k hk).IsBudgetBalanced :=
  (E.agvMechanism_isBudgetBalanced hk).addPayment (sum_agvShift hk hkeff)

/-- Truthful interim utility in the adjusted AGV mechanism of an efficient rule.

Proof sketch. `Mechanism.truthfulUtility_addPayment`, `truthfulUtility_agvMechanism`, unfold
`agvShift`, `ring`. -/
theorem truthfulUtility_balancedMechanism (hkeff : E.IsEfficient k) (i : ι) {t : ℝ}
    (ht : t ∈ E.typeSet i) :
    (E.balancedMechanism k hk).truthfulUtility i t =
      E.interimWelfare i t - E.minInterimWelfare i + E.vcgSurplus / Fintype.card ι := by
  rw [balancedMechanism, Mechanism.truthfulUtility_addPayment _ _ _ ht,
    truthfulUtility_agvMechanism hk hkeff i ht, agvShift]
  ring

/-- If the VCG surplus is nonnegative, the adjusted AGV mechanism of an efficient rule is
interim individually rational.

Proof sketch. `truthfulUtility_balancedMechanism`, `minInterimWelfare_le ht`, and
`div_nonneg hS (Nat.cast_nonneg _)`. -/
theorem balancedMechanism_isIR (hkeff : E.IsEfficient k) (hS : 0 ≤ E.vcgSurplus) :
    (E.balancedMechanism k hk).IsIR := by
  intro i t ht
  rw [truthfulUtility_balancedMechanism hk hkeff i ht]
  have h1 := minInterimWelfare_le ht
  have h2 : 0 ≤ E.vcgSurplus / Fintype.card ι := div_nonneg hS (Nat.cast_nonneg _)
  linarith

end Environment

end Auctions
