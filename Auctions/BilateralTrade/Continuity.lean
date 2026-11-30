/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.TradeRule

/-!
# Continuity in `α` of the gains and the virtual surplus of `tradeRule S B α`

Two facts about the dependence of `E[g θ * tradeRule S B α θ]` on `α`, for a bounded measurable
weight `g`:

* it is always left continuous (`continuousWithinAt_integral_mul_tradeRule`): as `α` increases
  to `α₀` the trade sets decrease to the trade set at `α₀`, which is closed;
* it is continuous at every `α₀ ∈ [0, 1)` when the seller's virtual cost at `1` is monotone
  (`continuousAt_integral_mul_tradeRule`): then the *tie set* `{θ | virtualGain S B α₀ θ = 0}`
  has probability zero, because the seller's virtual cost at `α₀` is strictly monotone and the
  seller's law has no atoms.

Hence `α ↦ virtualSurplus S B (tradeRule S B α)` is continuous on `[0, 1]`
(`continuousOn_virtualSurplus_tradeRule`), which is what the intermediate value theorem needs.
Both facts are dominated convergence.
-/

open MeasureTheory Function Set Filter Topology

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution)

/-- At every profile, the virtual gain is continuous in `α`. -/
theorem continuous_virtualGain_left (θ : Fin 2 → ℝ) :
    Continuous fun α : ℝ => virtualGain S B α θ := by
  have h := (continuous_virtualGain S B).comp (Continuous.prodMk_left (X := ℝ) θ)
  exact h

/-- At every profile, `α ↦ tradeRule S B α θ` is left continuous.

Proof sketch. If `0 ≤ virtualGain S B α₀ θ` then for `α ≤ α₀`, `virtualGain_anti` gives
`0 ≤ virtualGain S B α θ`, so the function is `1` on `Iic α₀` (`coe_tradeRule`, `if_pos`):
`continuousWithinAt_const.congr`.  Otherwise `virtualGain S B α₀ θ < 0`; `α ↦ virtualGain S B α θ`
is continuous (`(continuous_virtualGain S B).comp (Continuous.prodMk_left θ)`), so it is negative
on a neighbourhood of `α₀` (`ContinuousAt.eventually_lt`), where the function is `0`:
`(continuousAt_const.congr _).continuousWithinAt`. -/
theorem continuousWithinAt_tradeRule (α₀ : ℝ) (θ : Fin 2 → ℝ) :
    ContinuousWithinAt (fun α => (tradeRule S B α θ : ℝ)) (Iic α₀) α₀ := by
  have hc := continuous_virtualGain_left S B θ
  by_cases h : 0 ≤ virtualGain S B α₀ θ
  · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun α hα => ?_) ?_
    · rw [coe_tradeRule, ite_eq_left (h.trans (virtualGain_anti S B hα θ))]
    · rw [coe_tradeRule, ite_eq_left h]
  · rw [not_le] at h
    refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with α hα
    rw [coe_tradeRule, ite_eq_right hα.not_ge]

/-- A weight bounded by `C` on the type box, times the trade rule, is bounded by `C` there. -/
theorem norm_mul_tradeRule_le {g : (Fin 2 → ℝ) → ℝ} {C : ℝ}
    (hC : ∀ θ ∈ (env S B).typeBox, |g θ| ≤ C) (α : ℝ) {θ : Fin 2 → ℝ}
    (hθ : θ ∈ (env S B).typeBox) : ‖g θ * (tradeRule S B α θ : ℝ)‖ ≤ C := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tradeRule S B α θ).2.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (tradeRule S B α θ).2.2).trans (hC θ hθ)

/-- **Left continuity.**  For a measurable weight `g` that is bounded on the type box,
`α ↦ E[g θ * tradeRule S B α θ]` is left continuous at every `α₀`.

Proof sketch. `continuousWithinAt_of_dominated` with the constant bound `C`: measurability from
`hg.mul (measurable_coe_comp (measurable_tradeRule S B α))`; the bound holds for
`θ ∈ typeBox` (`(env S B).ae_mem_typeBox`) as in `integrable_mul_coe`; `integrable_const`; and
pointwise continuity is `continuousWithinAt_const.mul (continuousWithinAt_tradeRule S B α₀ θ)`. -/
theorem continuousWithinAt_integral_mul_tradeRule {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ θ ∈ (env S B).typeBox, |g θ| ≤ C) (α₀ : ℝ) :
    ContinuousWithinAt
      (fun α => ∫ θ, g θ * (tradeRule S B α θ : ℝ) ∂(env S B).prior) (Iic α₀) α₀ := by
  refine continuousWithinAt_of_dominated (bound := fun _ => C)
    (Eventually.of_forall fun α => ?_) (Eventually.of_forall fun α => ?_) (integrable_const C)
    (Eventually.of_forall fun θ => ?_)
  · exact (hg.mul (measurable_coe_comp (measurable_tradeRule S B α))).aestronglyMeasurable
  · exact (env S B).ae_mem_typeBox.mono fun θ hθ => norm_mul_tradeRule_le S B hC α hθ
  · exact continuousWithinAt_const.mul (continuousWithinAt_tradeRule S B α₀ θ)

/-- The gains from trade of `tradeRule S B α` are left continuous in `α`. -/
theorem continuousWithinAt_gains_tradeRule (α₀ : ℝ) :
    ContinuousWithinAt (fun α => gains S B (tradeRule S B α)) (Iic α₀) α₀ := by
  obtain ⟨C, hC⟩ := exists_abs_sub_le S B
  exact continuousWithinAt_integral_mul_tradeRule S B
    ((measurable_pi_apply 1).sub (measurable_pi_apply 0)) hC α₀

/-- The virtual surplus of `tradeRule S B α` is left continuous in `α`. -/
theorem continuousWithinAt_virtualSurplus_tradeRule (α₀ : ℝ) :
    ContinuousWithinAt (fun α => virtualSurplus S B (tradeRule S B α)) (Iic α₀) α₀ := by
  obtain ⟨C, hC⟩ := exists_abs_virtualGain_le S B
  exact continuousWithinAt_integral_mul_tradeRule S B (measurable_virtualGain S B 1)
    (hC 1 ⟨zero_le_one, le_rfl⟩) α₀

/-- The set of profiles at which the virtual gain at `α` vanishes. -/
def tieSet (α : ℝ) : Set (Fin 2 → ℝ) :=
  {θ | virtualGain S B α θ = 0}

theorem measurableSet_tieSet (α : ℝ) : MeasurableSet (tieSet S B α) :=
  measurableSet_eq_fun (measurable_virtualGain S B α) measurable_const

variable {S} in
/-- If the seller's virtual cost at `1` is monotone on the interval and `α ∈ [0, 1)`, every
level set of the seller's virtual cost at `α` has probability zero.

Proof sketch. The level set is contained in `(Icc S.lo S.hi)ᶜ ∪ L` with
`L = {v ∈ Icc S.lo S.hi | S.virtualCost α v = c}`.  The complement is null by `S.law_Icc`
(`prob_compl_eq_zero_iff measurableSet_Icc`).  `L` is a subsingleton because
`ValueDistribution.strictMonoOn_virtualCost hS hα` is injective on the interval
(`StrictMonoOn.injOn`), so it is null (`Set.Subsingleton.measure_zero`, using
`ValueDistribution.noAtoms_law`).  `measure_mono_null` and `measure_union_null`. -/
theorem law_virtualCost_eq (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi)) {α : ℝ}
    (hα : α ∈ Ico (0 : ℝ) 1) (c : ℝ) : S.law {v | S.virtualCost α v = c} = 0 := by
  have hsub : {v | S.virtualCost α v = c} ⊆
      (Icc S.lo S.hi)ᶜ ∪ {v | v ∈ Icc S.lo S.hi ∧ S.virtualCost α v = c} := by
    intro v hv
    by_cases hv' : v ∈ Icc S.lo S.hi
    · exact Or.inr ⟨hv', hv⟩
    · exact Or.inl hv'
  have hsing : Set.Subsingleton {v | v ∈ Icc S.lo S.hi ∧ S.virtualCost α v = c} :=
    fun x hx y hy => (ValueDistribution.strictMonoOn_virtualCost hS hα).injOn hx.1 hy.1
      (hx.2.trans hy.2.symm)
  have : NullSingletonClass S.law := ⟨fun x => by
    have h := NoAtoms.not_isAtom (μ := S.law) {x}
    rw [Measure.isAtom_singleton_iff] at h
    simpa using h⟩
  refine measure_mono_null hsub (measure_union_null ?_ (hsing.measure_zero S.law))
  exact (prob_compl_eq_zero_iff measurableSet_Icc).mpr S.law_Icc

/-- For every value of the buyer, the seller's interim probability of a tie is zero.

Proof sketch. `interim_one` (the indicator of a measurable set is measurable:
`measurable_const.indicator (measurableSet_tieSet S B α)`) gives
`∫ v, (tieSet S B α).indicator 1 ![v, s] ∂S.law`.  The integrand is the indicator of
`{v | S.virtualCost α v = B.virtualValue α s}` (unfold `tieSet`, `virtualGain`; `sub_eq_zero`,
`eq_comm`), which is null by `law_virtualCost_eq`; so the integrand vanishes almost everywhere
(`measure_eq_zero_iff_ae_notMem`) and `integral_eq_zero_of_ae` applies. -/
theorem interim_indicator_tieSet (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi)) {α : ℝ}
    (hα : α ∈ Ico (0 : ℝ) 1) (s : ℝ) :
    interim (env S B).μ ((tieSet S B α).indicator fun _ => (1 : ℝ)) 1 s = 0 := by
  rw [interim_one S B (measurable_const.indicator (measurableSet_tieSet S B α))]
  have hnull := measure_eq_zero_iff_ae_notMem.mp
    (law_virtualCost_eq hS hα (B.virtualValue α s))
  refine integral_eq_zero_of_ae (hnull.mono fun v hv => indicator_of_notMem ?_ _)
  intro hmem
  apply hv
  simp only [tieSet, virtualGain, mem_ofPred_eq, sub_eq_zero] at hmem ⊢
  simpa using hmem.symm

/-- **Ties have probability zero** when the seller's virtual cost at `1` is monotone and
`α ∈ [0, 1)`.

Proof sketch. With `f = (tieSet S B α).indicator fun _ => (1 : ℝ)`, the tower property
`integral_interim (env S B).μ _ 1` (integrable: bounded indicator of a measurable set,
`(integrable_const 1).indicator (measurableSet_tieSet S B α)`) and `interim_indicator_tieSet`
give `∫ θ, f θ ∂prior = 0` (`prior` is `Measure.pi (env S B).μ` by `rfl`).  The left side is
`prior.real (tieSet S B α)` (`integral_indicator_one`), and a finite measure with zero real
value is zero (`measureReal_eq_zero_iff`). -/
theorem prior_tieSet (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi)) {α : ℝ}
    (hα : α ∈ Ico (0 : ℝ) 1) : (env S B).prior (tieSet S B α) = 0 := by
  have hint : Integrable ((tieSet S B α).indicator fun _ => (1 : ℝ))
      (Measure.pi (env S B).μ) :=
    (integrable_const 1).indicator (measurableSet_tieSet S B α)
  have h := integral_interim (env S B).μ hint 1
  simp_rw [interim_indicator_tieSet S B hS hα, integral_zero] at h
  rw [integral_indicator_const _ (measurableSet_tieSet S B α), smul_eq_mul, mul_one] at h
  exact (measureReal_eq_zero_iff).mp h.symm

variable {S B} in
/-- Off the tie set, `α ↦ tradeRule S B α θ` is continuous at `α₀`.

Proof sketch. `virtualGain S B α₀ θ ≠ 0`, so it is positive or negative.  By continuity of
`α ↦ virtualGain S B α θ` the same strict inequality holds on a neighbourhood of `α₀`
(`ContinuousAt.eventually_lt` with `continuousAt_const`), where `coe_tradeRule` is constantly
`1`, respectively `0`; `continuousAt_const.congr`. -/
theorem continuousAt_tradeRule {α₀ : ℝ} {θ : Fin 2 → ℝ} (h : θ ∉ tieSet S B α₀) :
    ContinuousAt (fun α => (tradeRule S B α θ : ℝ)) α₀ := by
  have hc := continuous_virtualGain_left S B θ
  rcases lt_or_gt_of_ne (show virtualGain S B α₀ θ ≠ 0 from h) with hneg | hpos
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hneg] with α hα
    rw [coe_tradeRule, ite_eq_right hα.not_ge]
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hpos] with α hα
    rw [coe_tradeRule, ite_eq_left hα.le]

/-- **Continuity.**  When the seller's virtual cost at `1` is monotone, for a measurable weight
`g` that is bounded on the type box, `α ↦ E[g θ * tradeRule S B α θ]` is continuous at every
`α₀ ∈ [0, 1)`.

Proof sketch. `continuousAt_of_dominated` with the constant bound `C`, as in
`continuousWithinAt_integral_mul_tradeRule`.  Pointwise continuity holds for almost every `θ`:
`prior_tieSet S B hS hα₀` and `measure_eq_zero_iff_ae_notMem` give `θ ∉ tieSet S B α₀` almost
everywhere, then `continuousAt_const.mul (continuousAt_tradeRule _)`. -/
theorem continuousAt_integral_mul_tradeRule (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi))
    {α₀ : ℝ} (hα₀ : α₀ ∈ Ico (0 : ℝ) 1) {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ θ ∈ (env S B).typeBox, |g θ| ≤ C) :
    ContinuousAt (fun α => ∫ θ, g θ * (tradeRule S B α θ : ℝ) ∂(env S B).prior) α₀ := by
  refine continuousAt_of_dominated (bound := fun _ => C)
    (Eventually.of_forall fun α => ?_) (Eventually.of_forall fun α => ?_) (integrable_const C) ?_
  · exact (hg.mul (measurable_coe_comp (measurable_tradeRule S B α))).aestronglyMeasurable
  · exact (env S B).ae_mem_typeBox.mono fun θ hθ => norm_mul_tradeRule_le S B hC α hθ
  · exact (measure_eq_zero_iff_ae_notMem.mp (prior_tieSet S B hS hα₀)).mono
      fun θ hθ => continuousAt_const.mul (continuousAt_tradeRule hθ)

/-- **The virtual surplus of `tradeRule S B α` is continuous in `α` on `[0, 1]`** when the
seller's virtual cost at `1` is monotone.

Proof sketch. Let `α₀ ∈ Icc 0 1`.  If `α₀ < 1`, `continuousAt_integral_mul_tradeRule` with
`g = virtualGain S B 1` (`measurable_virtualGain`, `exists_abs_virtualGain_le` at `α = 1`) gives
`ContinuousAt`, hence `ContinuousWithinAt`.  If `α₀ = 1`,
`(continuousWithinAt_virtualSurplus_tradeRule S B 1).mono Icc_subset_Iic_self`. -/
theorem continuousOn_virtualSurplus_tradeRule
    (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi)) :
    ContinuousOn (fun α => virtualSurplus S B (tradeRule S B α)) (Icc 0 1) := by
  intro α₀ hα₀
  rcases hα₀.2.lt_or_eq with h | rfl
  · obtain ⟨C, hC⟩ := exists_abs_virtualGain_le S B
    exact (continuousAt_integral_mul_tradeRule S B hS ⟨hα₀.1, h⟩ (measurable_virtualGain S B 1)
      (hC 1 ⟨zero_le_one, le_rfl⟩)).continuousWithinAt
  · exact (continuousWithinAt_virtualSurplus_tradeRule S B 1).mono Icc_subset_Iic_self

end BilateralTrade

end Auctions
