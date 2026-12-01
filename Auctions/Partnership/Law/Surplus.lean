/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Rent
import Auctions.Partnership.Law.SurplusMix

/-!
# Feasible gains and the budget surplus with the cheapest transfers

For a share `r`, value laws `L₀`, `L₁` and a reallocation rule `y`, the surplus
`surplus r L₀ L₁ y` of `Auctions.Partnership.Law.SurplusDefs` is the gains of `y` minus the two
least rents.  This file relates it to mechanisms whose incentive and participation constraints
hold at every value of the two intervals.

* Sufficiency.  If `y` is measurable, its interim slopes are monotone and its surplus is
  nonnegative, the gains of `y` are feasible.  Each partner pays the envelope payment shifted
  by a constant so that the truthful utility is the envelope measured from its infimum over the
  type interval (`worstOff`); the expected payments of this mechanism sum to the surplus, and
  the ex ante budget lemma of `Auctions.Mechanism.ExAnteBudget` gives ex post balance.
* Necessity.  The expected payments of a Bayesian incentive compatible, interim individually
  rational mechanism sum to at most the surplus of its allocation rule.  Hence the rule of a
  feasible mechanism is measurable, has monotone interim slopes and a nonnegative surplus.

The statements on mixtures of rules are in `Auctions.Partnership.Law.SurplusMix`, which this
file imports.

## Main definitions

* `LawTwoPartner.worstOff`.

## Main statements

* `LawTwoPartner.gains_mem_feasibleGains_of_surplus_nonneg`.
* `LawTwoPartner.sum_expectedPayment_le_surplus`.
* `LawTwoPartner.exists_surplus_nonneg_of_mem_feasibleGains`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (r : ℝ) (L₀ L₁ : ValueLaw) (y y' z : (Fin 2 → ℝ) → unitInterval)

/-! ### Expected payments and expected utilities -/

variable {r L₀ L₁} in
/-- The expected payments of a mechanism sum to the gains of its allocation rule minus the two
ex ante expected utilities.

Proof sketch.  As `gains_eq_integral_truthfulUtility`, without budget balance:
`Mechanism.integral_truthfulUtility M i` for `i = 0, 1` (the measure `(env r L₀ L₁).μ i` is
`Lᵢ.law` by `rfl`; use `change`) gives
`∫ t, M.truthfulUtility i t = ∫ θ, value i (M.alloc θ) (θ i) ∂prior - M.expectedPayment i`, and
`sum_integral_value r L₀ L₁ M.measurable_alloc` with `Fin.sum_univ_two` says that the two value
integrals add up to the gains; `Fin.sum_univ_two` and `linarith`. -/
theorem sum_expectedPayment_eq_gains_sub (M : Mechanism (env r L₀ L₁)) :
    ∑ i, M.expectedPayment i =
      gains r L₀ L₁ M.alloc -
        (∫ t, M.truthfulUtility 0 t ∂L₀.law + ∫ t, M.truthfulUtility 1 t ∂L₁.law) := by
  have h0 := M.integral_truthfulUtility 0
  have h1 := M.integral_truthfulUtility 1
  change ∫ t, M.truthfulUtility 0 t ∂L₀.law =
    ∫ θ, (env r L₀ L₁).value 0 (M.alloc θ) (θ 0) ∂prior L₀ L₁ - M.expectedPayment 0 at h0
  change ∫ t, M.truthfulUtility 1 t ∂L₁.law =
    ∫ θ, (env r L₀ L₁).value 1 (M.alloc θ) (θ 1) ∂prior L₀ L₁ - M.expectedPayment 1 at h1
  have hsum := sum_integral_value r L₀ L₁ M.measurable_alloc
  rw [Fin.sum_univ_two] at hsum
  rw [Fin.sum_univ_two, h0, h1]
  linarith

/-! ### Sufficiency: the mechanism of the worst-off types -/

variable {y} (hy : Measurable y)

/-- The mechanism of the worst-off types of the rule `y`: the anchored mechanism (with the
anchor `0`), each partner's payment being shifted by the constant that makes the truthful
utility equal to the envelope measured from its infimum over the type interval. -/
noncomputable def worstOff : Mechanism (env r L₀ L₁) :=
  (anchored r L₀ L₁ hy 0).addPayment fun i =>
    sInf (envelope r L₀ L₁ y i '' (env r L₀ L₁).typeSet i) - envelope r L₀ L₁ y i 0

@[simp] theorem alloc_worstOff : (worstOff r L₀ L₁ hy).alloc = y :=
  rfl

/-- The truthful utility in the mechanism of the worst-off types is the envelope measured from
its infimum over the type interval.

Proof sketch.  `Mechanism.truthfulUtility_addPayment _ _ i ht` and
`truthfulUtility_anchored r L₀ L₁ hy 0 i ht` give
`(∫ u in 0..t, Q u) - (sInf _ - envelope r L₀ L₁ y i 0)`; and
`∫ u in 0..t, Q u = envelope r L₀ L₁ y i t - envelope r L₀ L₁ y i 0` by
`intervalIntegral.integral_interval_sub_left` with
`Environment.intervalIntegrable_interimSlope hy i` (unfold `envelope`); `ring`. -/
theorem truthfulUtility_worstOff (i : Fin 2) {t : ℝ} (ht : t ∈ (env r L₀ L₁).typeSet i) :
    (worstOff r L₀ L₁ hy).truthfulUtility i t =
      envelope r L₀ L₁ y i t - sInf (envelope r L₀ L₁ y i '' (env r L₀ L₁).typeSet i) := by
  rw [worstOff, Mechanism.truthfulUtility_addPayment _ _ i ht, truthfulUtility_anchored r L₀ L₁ hy 0 i ht]
  have h := intervalIntegral.integral_interval_sub_left
    ((env r L₀ L₁).intervalIntegrable_interimSlope hy i ((env r L₀ L₁).lo i) t)
    ((env r L₀ L₁).intervalIntegrable_interimSlope hy i ((env r L₀ L₁).lo i) 0)
  unfold envelope
  rw [← h]
  ring

/-- Monotone interim slopes make the mechanism of the worst-off types Bayesian incentive
compatible. -/
theorem worstOff_isBIC (hm : IsInterimMonotone r L₀ L₁ y) : (worstOff r L₀ L₁ hy).IsBIC :=
  (anchored_isBIC r L₀ L₁ hy 0 hm).addPayment _

/-- The mechanism of the worst-off types is interim individually rational. -/
theorem worstOff_isIR : (worstOff r L₀ L₁ hy).IsIR := by
  intro i t ht
  rw [truthfulUtility_worstOff r L₀ L₁ hy i ht]
  exact sub_nonneg.2 (sInf_envelope_le ht)

/-- The ex ante expected utility of partner `i` in the mechanism of the worst-off types is the
least rent.

Proof sketch.  `minRent_eq_integral r L₀ L₁ hy i` and `integral_congr_ae`: for almost every `t`
(`Environment.ae_mem_typeSet (env r L₀ L₁) i`, whose measure is `(laws L₀ L₁ i).law` by `rfl`)
the two integrands agree by `truthfulUtility_worstOff`. -/
theorem integral_truthfulUtility_worstOff (i : Fin 2) :
    ∫ t, (worstOff r L₀ L₁ hy).truthfulUtility i t ∂(laws L₀ L₁ i).law =
      minRent r L₀ L₁ y i := by
  rw [minRent_eq_integral r L₀ L₁ hy i]
  refine integral_congr_ae ?_
  filter_upwards [(env r L₀ L₁).ae_mem_typeSet i] with t ht
  exact truthfulUtility_worstOff r L₀ L₁ hy i ht

/-- The expected payments of the mechanism of the worst-off types sum to the surplus. -/
theorem sum_expectedPayment_worstOff :
    ∑ i, (worstOff r L₀ L₁ hy).expectedPayment i = surplus r L₀ L₁ y := by
  have h0 := integral_truthfulUtility_worstOff r L₀ L₁ hy 0
  have h1 := integral_truthfulUtility_worstOff r L₀ L₁ hy 1
  rw [laws_zero] at h0
  rw [laws_one] at h1
  rw [sum_expectedPayment_eq_gains_sub, h0, h1, alloc_worstOff, surplus]

variable (y) in
include hy in
/-- **Headline.**  Let `y` be a measurable reallocation rule whose interim slopes are monotone
on the type intervals.  If the budget surplus of `y` with the cheapest transfers is nonnegative,
the gains of `y` are attained by a Bayesian incentive compatible, interim individually rational,
ex post budget balanced mechanism.  The constraints of the mechanism hold at every value of the
two intervals. -/
theorem gains_mem_feasibleGains_of_surplus_nonneg (hm : IsInterimMonotone r L₀ L₁ y)
    (hS : 0 ≤ surplus r L₀ L₁ y) : gains r L₀ L₁ y ∈ feasibleGains r L₀ L₁ := by
  obtain ⟨M', hal, hBIC, hIR, hBB⟩ :=
    Mechanism.exists_isBIC_isIR_isBudgetBalanced_of_sum_expectedPayment_nonneg
      (worstOff_isBIC r L₀ L₁ hy hm) (worstOff_isIR r L₀ L₁ hy)
      (by rw [sum_expectedPayment_worstOff]; exact hS)
  exact ⟨M', hBIC, hIR, hBB, by rw [hal]; rfl⟩

/-! ### Necessity -/

variable {r L₀ L₁} in
/-- In a Bayesian incentive compatible, interim individually rational mechanism, the ex ante
expected utility of partner `i` is at least the least rent of the allocation rule.

Proof sketch.  Let `U := M.truthfulUtility i` and `lo := (env r L₀ L₁).lo i`.  For `t` in the
type interval, `hBIC.truthfulUtility_eq_add_integral (Environment.lo_mem_typeSet _ i) ht` gives
`U t = U lo + envelope r L₀ L₁ M.alloc i t` (the integral is the envelope by `rfl`), and
`hIR i t ht` gives `0 ≤ U t`.  So `-U lo` is a lower bound of the image of the envelope and
`-U lo ≤ sInf _` (`le_csInf`, the image being nonempty by `Environment.typeSet_nonempty`).
Integrate: `∫ t, U t = ∫ t, (U lo + envelope t)` by `integral_congr_ae` and
`Environment.ae_mem_typeSet`; `integral_add (integrable_const _)
(integrable_envelope r L₀ L₁ M.measurable_alloc i)`, `integral_const`, `probReal_univ`,
`one_smul`.  Unfold `minRent` and conclude with `linarith`. -/
theorem minRent_le_integral_truthfulUtility (M : Mechanism (env r L₀ L₁)) (hBIC : M.IsBIC)
    (hIR : M.IsIR) (i : Fin 2) :
    minRent r L₀ L₁ M.alloc i ≤ ∫ t, M.truthfulUtility i t ∂(laws L₀ L₁ i).law := by
  set U := M.truthfulUtility i
  set lo := (env r L₀ L₁).lo i
  have hU : ∀ t ∈ (env r L₀ L₁).typeSet i, U t = U lo + envelope r L₀ L₁ M.alloc i t :=
    fun t ht => hBIC.truthfulUtility_eq_add_integral ((env r L₀ L₁).lo_mem_typeSet i) ht
  have hlb : -U lo ≤ sInf (envelope r L₀ L₁ M.alloc i '' (env r L₀ L₁).typeSet i) := by
    refine le_csInf (((env r L₀ L₁).typeSet_nonempty i).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hU t ht
    have h2 := hIR i t ht
    linarith
  have hae : (fun t => U t) =ᵐ[(laws L₀ L₁ i).law]
      fun t => U lo + envelope r L₀ L₁ M.alloc i t := by
    filter_upwards [(env r L₀ L₁).ae_mem_typeSet i] with t ht
    exact hU t ht
  rw [integral_congr_ae hae,
    integral_add (integrable_const _) (integrable_envelope r L₀ L₁ M.measurable_alloc i),
    integral_const, probReal_univ, one_smul]
  unfold minRent
  linarith

variable {r L₀ L₁} in
/-- The expected payments of a Bayesian incentive compatible, interim individually rational
mechanism sum to at most the budget surplus of its allocation rule with the cheapest
transfers. -/
theorem sum_expectedPayment_le_surplus (M : Mechanism (env r L₀ L₁)) (hBIC : M.IsBIC)
    (hIR : M.IsIR) : ∑ i, M.expectedPayment i ≤ surplus r L₀ L₁ M.alloc := by
  have h0 := minRent_le_integral_truthfulUtility M hBIC hIR 0
  have h1 := minRent_le_integral_truthfulUtility M hBIC hIR 1
  rw [laws_zero] at h0
  rw [laws_one] at h1
  rw [sum_expectedPayment_eq_gains_sub, surplus]
  linarith

omit hy in
/-- **Headline.**  Every feasible gain is the gain of a measurable reallocation rule with
monotone interim slopes and a nonnegative budget surplus with the cheapest transfers: the
allocation rule of a Bayesian incentive compatible, interim individually rational, ex post
budget balanced mechanism has these properties. -/
theorem exists_surplus_nonneg_of_mem_feasibleGains {g : ℝ} (hg : g ∈ feasibleGains r L₀ L₁) :
    ∃ y : (Fin 2 → ℝ) → unitInterval, Measurable y ∧ IsInterimMonotone r L₀ L₁ y ∧
      0 ≤ surplus r L₀ L₁ y ∧ gains r L₀ L₁ y = g := by
  obtain ⟨M, hBIC, hIR, hBB, hgains⟩ := hg
  refine ⟨M.alloc, M.measurable_alloc, fun i => hBIC.monotoneOn_interimSlope i, ?_, hgains⟩
  have h := sum_expectedPayment_le_surplus M hBIC hIR
  rwa [hBB.sum_expectedPayment] at h

omit hy in
/-- A real number is a feasible gain exactly when it is the gain of a measurable rule with
monotone interim slopes and a nonnegative surplus. -/
theorem mem_feasibleGains_iff {g : ℝ} :
    g ∈ feasibleGains r L₀ L₁ ↔
      ∃ y : (Fin 2 → ℝ) → unitInterval, Measurable y ∧ IsInterimMonotone r L₀ L₁ y ∧
        0 ≤ surplus r L₀ L₁ y ∧ gains r L₀ L₁ y = g := by
  refine ⟨exists_surplus_nonneg_of_mem_feasibleGains r L₀ L₁, ?_⟩
  rintro ⟨y, hy, hm, hS, rfl⟩
  exact gains_mem_feasibleGains_of_surplus_nonneg r L₀ L₁ y hy hm hS

/-- Sanity check: the mechanism of the worst-off types has the rule `y`, and partner `i`'s
payment depends on the own report only. -/
example (i : Fin 2) (θ : Fin 2 → ℝ) :
    (worstOff r L₀ L₁ hy).alloc = y ∧
      (worstOff r L₀ L₁ hy).payment i θ =
        (env r L₀ L₁).envelopePayment y i 0 (θ i) +
          (sInf (envelope r L₀ L₁ y i '' (env r L₀ L₁).typeSet i) - envelope r L₀ L₁ y i 0) :=
  ⟨rfl, rfl⟩

end LawTwoPartner

end Auctions
