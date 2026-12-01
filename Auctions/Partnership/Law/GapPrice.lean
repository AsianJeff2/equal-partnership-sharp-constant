/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.PostedPrice

/-!
# Two posted prices with a gap

Fix a share `r ∈ [0, 1]` and two prices `pL`, `pH`.  In the mechanism `gapPrice`, partner `0`
sells the share `r` to partner `1` exactly when partner `0`'s value is at most `pL` and partner
`1`'s value is at least `pH`; partner `0` then receives `r * pL` and partner `1` pays `r * pH`.
Each partner faces a fixed price, so truthful reporting is a dominant strategy and no type
loses, at every value.  The payments sum to `r * (pH - pL)` whenever the sale takes place, so
for `pL < pH` the mechanism runs a budget surplus.

If `E[(v₁ - v₀)⁺] > 0`, there are prices `pL < pH` such that the sale has positive probability;
for `r > 0` the mechanism is then Bayesian incentive compatible and interim individually
rational with expected payments of positive sum.

## Main definitions

* `LawTwoPartner.gapRule`, `LawTwoPartner.gapPayment`, `LawTwoPartner.gapPrice`.

## Main statements

* `LawTwoPartner.gapPrice_isDSIC`, `LawTwoPartner.gapPrice_isIR`,
  `LawTwoPartner.sum_expectedPayment_gapPrice`.
* `LawTwoPartner.exists_rat_prices_of_prior_lt_pos`,
  `LawTwoPartner.exists_prices_of_firstBest_one_pos`,
  `LawTwoPartner.exists_mechanism_of_firstBest_one_pos`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable {r : ℝ}

/-! ### The mechanism -/

/-- The allocation of the prices `pL`, `pH` at the share `r`: partner `0` ends with nothing when
`θ 0 ≤ pL` and `pH ≤ θ 1` (the share is sold to partner `1`), and keeps the share `r`
otherwise. -/
noncomputable def gapRule (hr : r ∈ Icc (0 : ℝ) 1) (pL pH : ℝ) (θ : Fin 2 → ℝ) : unitInterval :=
  if θ 0 ≤ pL ∧ pH ≤ θ 1 then 0 else ⟨r, hr⟩

theorem coe_gapRule (hr : r ∈ Icc (0 : ℝ) 1) (pL pH : ℝ) (θ : Fin 2 → ℝ) :
    (gapRule hr pL pH θ : ℝ) = if θ 0 ≤ pL ∧ pH ≤ θ 1 then 0 else r := by
  unfold gapRule
  split_ifs <;> simp

theorem measurableSet_gap (pL pH : ℝ) :
    MeasurableSet {θ : Fin 2 → ℝ | θ 0 ≤ pL ∧ pH ≤ θ 1} := by
  rw [Set.ofPred_and]
  exact (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
    (measurableSet_le measurable_const (measurable_pi_apply 1))

theorem measurable_gapRule (hr : r ∈ Icc (0 : ℝ) 1) (pL pH : ℝ) :
    Measurable (gapRule hr pL pH) :=
  Measurable.ite (measurableSet_gap pL pH) measurable_const measurable_const

/-- The payments of the prices `pL`, `pH` at the share `r`: when `θ 0 ≤ pL` and `pH ≤ θ 1`
partner `0` pays `-(r * pL)` (receives `r * pL`) and partner `1` pays `r * pH`; otherwise nobody
pays. -/
noncomputable def gapPayment (r pL pH : ℝ) (i : Fin 2) (θ : Fin 2 → ℝ) : ℝ :=
  if θ 0 ≤ pL ∧ pH ≤ θ 1 then ![-(r * pL), r * pH] i else 0

theorem measurable_gapPayment (r pL pH : ℝ) (i : Fin 2) : Measurable (gapPayment r pL pH i) :=
  Measurable.ite (measurableSet_gap pL pH) measurable_const measurable_const

theorem abs_gapPayment_le (r pL pH : ℝ) (i : Fin 2) (θ : Fin 2 → ℝ) :
    |gapPayment r pL pH i θ| ≤ |r * pL| + |r * pH| := by
  unfold gapPayment
  split_ifs
  · fin_cases i
    · simpa using abs_nonneg (r * pH)
    · simpa using abs_nonneg (r * pL)
  · rw [abs_zero]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)

variable (L₀ L₁ : ValueLaw)

/-- The mechanism of the two prices `pL`, `pH` at the share `r`: partner `0` sells the share `r`
to partner `1` exactly when `θ 0 ≤ pL` and `pH ≤ θ 1`; partner `0` receives `r * pL` and partner
`1` pays `r * pH`. -/
noncomputable def gapPrice (hr : r ∈ Icc (0 : ℝ) 1) (pL pH : ℝ) : Mechanism (env r L₀ L₁) :=
  Mechanism.ofBounded (gapRule hr pL pH) (gapPayment r pL pH) (measurable_gapRule hr pL pH)
    (measurable_gapPayment r pL pH)
    fun i => ⟨|r * pL| + |r * pH|, fun θ _ => abs_gapPayment_le r pL pH i θ⟩

@[simp] theorem alloc_gapPrice (hr : r ∈ Icc (0 : ℝ) 1) (pL pH : ℝ) :
    (gapPrice L₀ L₁ hr pL pH).alloc = gapRule hr pL pH :=
  rfl

@[simp] theorem payment_gapPrice (hr : r ∈ Icc (0 : ℝ) 1) (pL pH : ℝ) :
    (gapPrice L₀ L₁ hr pL pH).payment = gapPayment r pL pH :=
  rfl

/-- Partner `0` of value `t` gets `r * (pL - t)` when the sale takes place and `0` otherwise.

Proof sketch.  As `utility_postedPrice_zero`: `rw [Mechanism.utility, Environment.value_def,
alloc_gapPrice, payment_gapPrice, env_q_zero, env_c, coe_gapRule, gapPayment]`, then
`split_ifs <;> simp` and `ring`: `(0 - r) * t + 0 - (-(r * pL)) = r * (pL - t)` and
`(r - r) * t + 0 - 0 = 0`. -/
theorem utility_gapPrice_zero (hr : r ∈ Icc (0 : ℝ) 1) (pL pH t : ℝ) (θ : Fin 2 → ℝ) :
    (gapPrice L₀ L₁ hr pL pH).utility 0 t θ =
      if θ 0 ≤ pL ∧ pH ≤ θ 1 then r * (pL - t) else 0 := by
  rw [Mechanism.utility, Environment.value_def, alloc_gapPrice, payment_gapPrice, env_q_zero,
    env_c, coe_gapRule, gapPayment]
  split_ifs <;> simp
  ring

/-- Partner `1` of value `t` gets `r * (t - pH)` when the sale takes place and `0` otherwise.

Proof sketch.  As `utility_postedPrice_one`, with `env_q_one` and `Matrix.cons_val_one`:
`(r - 0) * t + 0 - r * pH = r * (t - pH)` and `(r - r) * t + 0 - 0 = 0`. -/
theorem utility_gapPrice_one (hr : r ∈ Icc (0 : ℝ) 1) (pL pH t : ℝ) (θ : Fin 2 → ℝ) :
    (gapPrice L₀ L₁ hr pL pH).utility 1 t θ =
      if θ 0 ≤ pL ∧ pH ≤ θ 1 then r * (t - pH) else 0 := by
  rw [Mechanism.utility, Environment.value_def, alloc_gapPrice, payment_gapPrice, env_q_one,
    env_c, coe_gapRule, gapPayment]
  split_ifs <;> simp
  ring

/-- Truthful reporting is a dominant strategy in the mechanism of two prices, for every pair of
prices.

Proof sketch.  As `postedPrice_isDSIC`.  `intro i θ _ s _`, `fin_cases i`.  Partner `0`: by
`utility_gapPrice_zero` and `BilateralTrade.update_zero` the claim is
`(if s ≤ pL ∧ pH ≤ θ 1 then r * (pL - θ 0) else 0) ≤
  (if θ 0 ≤ pL ∧ pH ≤ θ 1 then r * (pL - θ 0) else 0)`; cases on `θ 0 ≤ pL`, `pH ≤ θ 1`,
`s ≤ pL` (`by_cases`, `simp`), closed by `nlinarith [hr.1]`.  Partner `1`: with
`utility_gapPrice_one` and `BilateralTrade.update_one`, cases on `θ 0 ≤ pL`, `pH ≤ θ 1`,
`pH ≤ s`. -/
theorem gapPrice_isDSIC (hr : r ∈ Icc (0 : ℝ) 1) (pL pH : ℝ) :
    (gapPrice L₀ L₁ hr pL pH).IsDSIC := by
  intro i θ _ s _
  fin_cases i
  · simp only [Fin.zero_eta, utility_gapPrice_zero, BilateralTrade.update_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h0 : θ 0 ≤ pL <;> by_cases h1 : pH ≤ θ 1 <;> by_cases hs : s ≤ pL <;>
      simp [h0, h1, hs] <;> nlinarith [hr.1]
  · simp only [Fin.mk_one, utility_gapPrice_one, BilateralTrade.update_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h0 : θ 0 ≤ pL <;> by_cases h1 : pH ≤ θ 1 <;> by_cases hs : pH ≤ s <;>
      simp [h0, h1, hs] <;> nlinarith [hr.1]

/-- No type loses in the mechanism of two prices.

Proof sketch.  As `postedPrice_isIR`.  `intro i t _`; unfold `Mechanism.truthfulUtility`,
`Mechanism.interimUtility`, `interim_def`; `integral_nonneg`.  For partner `0`, by
`utility_gapPrice_zero` and `BilateralTrade.update_zero` the integrand is `r * (pL - t)` when
`t ≤ pL ∧ pH ≤ θ 1` and `0` otherwise, nonnegative by `split_ifs` and `mul_nonneg hr.1`; partner
`1` is symmetric with `r * (t - pH)` when `θ 0 ≤ pL ∧ pH ≤ t`. -/
theorem gapPrice_isIR (hr : r ∈ Icc (0 : ℝ) 1) (pL pH : ℝ) :
    (gapPrice L₀ L₁ hr pL pH).IsIR := by
  intro i t _
  rw [Mechanism.truthfulUtility, Mechanism.interimUtility, interim_def]
  refine integral_nonneg fun θ => ?_
  fin_cases i
  · simp only [Fin.zero_eta, utility_gapPrice_zero, BilateralTrade.update_zero]
    show (0 : ℝ) ≤ _
    split_ifs with h
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact mul_nonneg hr.1 (by linarith [h.1])
    · exact le_rfl
  · simp only [Fin.mk_one, utility_gapPrice_one, BilateralTrade.update_one]
    show (0 : ℝ) ≤ _
    split_ifs with h
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact mul_nonneg hr.1 (by linarith [h.2])
    · exact le_rfl

/-- The expected payments of the mechanism of two prices sum to `r * (pH - pL)` times the
probability of the sale.

Proof sketch.  `Fin.sum_univ_two`, `Mechanism.expectedPayment`, `payment_gapPrice`.  For each
`i`, `gapPayment r pL pH i` is the indicator of the measurable set
`{θ | θ 0 ≤ pL ∧ pH ≤ θ 1}` (`measurableSet_gap`) of a constant (`funext`, `Set.indicator`),
so `integral_indicator_const` gives `(prior L₀ L₁).real _ • c` with `c = -(r * pL)` and
`c = r * pH` (`Matrix.cons_val_zero`, `Matrix.cons_val_one`; the prior of `env r L₀ L₁` is
`prior L₀ L₁` by `rfl`).  `smul_eq_mul` and `ring`. -/
theorem sum_expectedPayment_gapPrice (hr : r ∈ Icc (0 : ℝ) 1) (pL pH : ℝ) :
    ∑ i, (gapPrice L₀ L₁ hr pL pH).expectedPayment i =
      r * (pH - pL) * (prior L₀ L₁).real {θ | θ 0 ≤ pL ∧ pH ≤ θ 1} := by
  have key : ∀ i : Fin 2, gapPayment r pL pH i =
      {θ : Fin 2 → ℝ | θ 0 ≤ pL ∧ pH ≤ θ 1}.indicator
        (fun _ => (![-(r * pL), r * pH] : Fin 2 → ℝ) i) := by
    intro i
    funext θ
    simp only [gapPayment, Set.indicator, Set.mem_ofPred_eq]
  rw [Fin.sum_univ_two, Mechanism.expectedPayment, Mechanism.expectedPayment, payment_gapPrice,
    key 0, key 1, integral_indicator_const _ (measurableSet_gap pL pH),
    integral_indicator_const _ (measurableSet_gap pL pH), prior_eq]
  simp only [smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### Prices at which the sale has positive probability -/

/-- If `E[(v₁ - v₀)⁺] > 0`, partner `1`'s value exceeds partner `0`'s with positive probability.

Proof sketch.  By contradiction (`pos_iff_ne_zero`): if the set `{θ | θ 0 < θ 1}` is null, then
almost every `θ` has `θ 1 ≤ θ 0` (`measure_eq_zero_iff_ae_notMem`, `not_lt`), so
`max (θ 1 - θ 0) 0 = 0` almost everywhere (`max_eq_right`, `sub_nonpos`) and the integral in
`firstBest_one` vanishes (`integral_eq_zero_of_ae`), against the hypothesis. -/
theorem prior_lt_pos_of_firstBest_one_pos (h : 0 < firstBest 1 L₀ L₁) :
    0 < prior L₀ L₁ {θ | θ 0 < θ 1} := by
  rw [pos_iff_ne_zero]
  intro h0
  rw [measure_eq_zero_iff_ae_notMem] at h0
  refine h.ne' (integral_eq_zero_of_ae ?_)
  filter_upwards [h0] with θ hθ
  simp only [not_lt] at hθ
  rw [max_eq_left hθ, Pi.zero_apply]
  ring

/-- The profiles at which partner `1`'s value exceeds partner `0`'s are covered by the sets of
profiles at which partner `0`'s value is at most `p` and partner `1`'s value is at least `q`,
over the pairs of rationals `p < q`.

Proof sketch.  If `θ 0 < θ 1`, `exists_rat_btwn` twice gives rationals `θ 0 < p < q < θ 1`
(`Set.mem_iUnion`, `Rat.cast_lt`). -/
theorem setOf_lt_subset_iUnion_rat :
    {θ : Fin 2 → ℝ | θ 0 < θ 1} ⊆
      ⋃ (p : ℚ) (q : ℚ) (_ : p < q), {θ : Fin 2 → ℝ | θ 0 ≤ (p : ℝ) ∧ (q : ℝ) ≤ θ 1} := by
  intro θ hθ
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show θ 0 < θ 1 from hθ)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
  simp only [mem_iUnion]
  exact ⟨p, q, by exact_mod_cast hq1, hp1.le, hq2.le⟩

/-- If partner `1`'s value exceeds partner `0`'s with positive probability, there are rational
prices `p < q` such that the event that partner `0`'s value is at most `p` and partner `1`'s
value is at least `q` is not null.

Proof sketch.  By contradiction: otherwise the event `θ 0 < θ 1` is contained in a countable
union of null sets (`setOf_lt_subset_iUnion_rat`, `measure_mono_null`, `measure_iUnion_null`
three times: over `p`, over `q` and over the proofs of `p < q`). -/
theorem exists_rat_prices_of_prior_lt_pos (h : 0 < prior L₀ L₁ {θ | θ 0 < θ 1}) :
    ∃ p q : ℚ, p < q ∧ prior L₀ L₁ {θ | θ 0 ≤ (p : ℝ) ∧ (q : ℝ) ≤ θ 1} ≠ 0 := by
  by_contra hne
  refine h.ne' (measure_mono_null setOf_lt_subset_iUnion_rat
    (measure_iUnion_null fun p => measure_iUnion_null fun q =>
      measure_iUnion_null fun hpq => ?_))
  by_contra h0
  exact hne ⟨p, q, hpq, h0⟩

/-- If `E[(v₁ - v₀)⁺] > 0`, there are prices `pL < pH` such that, with positive probability,
partner `0`'s value is at most `pL` and partner `1`'s value is at least `pH`.

Proof sketch.  `prior_lt_pos_of_firstBest_one_pos` and `exists_rat_prices_of_prior_lt_pos` give
rationals `p < q` whose event is not null; its real measure is positive by
`ENNReal.toReal_pos` and `measure_ne_top`. -/
theorem exists_prices_of_firstBest_one_pos (h : 0 < firstBest 1 L₀ L₁) :
    ∃ pL pH : ℝ, pL < pH ∧ 0 < (prior L₀ L₁).real {θ | θ 0 ≤ pL ∧ pH ≤ θ 1} := by
  obtain ⟨p, q, hpq, hne⟩ :=
    exists_rat_prices_of_prior_lt_pos L₀ L₁ (prior_lt_pos_of_firstBest_one_pos L₀ L₁ h)
  exact ⟨p, q, by exact_mod_cast hpq, ENNReal.toReal_pos hne (measure_ne_top _ _)⟩

/-- If `E[(v₁ - v₀)⁺] > 0` and `r ∈ (0, 1]`, some Bayesian incentive compatible, interim
individually rational mechanism has expected payments of positive sum. -/
theorem exists_mechanism_of_firstBest_one_pos (hr : r ∈ Ioc (0 : ℝ) 1)
    (h : 0 < firstBest 1 L₀ L₁) :
    ∃ M : Mechanism (env r L₀ L₁), M.IsBIC ∧ M.IsIR ∧ 0 < ∑ i, M.expectedPayment i := by
  obtain ⟨pL, pH, hlt, hpos⟩ := exists_prices_of_firstBest_one_pos L₀ L₁ h
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  refine ⟨gapPrice L₀ L₁ hr' pL pH, (gapPrice_isDSIC L₀ L₁ hr' pL pH).isBIC,
    gapPrice_isIR L₀ L₁ hr' pL pH, ?_⟩
  rw [sum_expectedPayment_gapPrice]
  exact mul_pos (mul_pos hr.1 (sub_pos.2 hlt)) hpos

/-- Sanity check: when the sale takes place the two payments sum to `r * (pH - pL)`. -/
example (hr : r ∈ Icc (0 : ℝ) 1) (pL pH : ℝ) (θ : Fin 2 → ℝ) (h : θ 0 ≤ pL ∧ pH ≤ θ 1) :
    ∑ i, (gapPrice L₀ L₁ hr pL pH).payment i θ = r * (pH - pL) := by
  rw [Fin.sum_univ_two, payment_gapPrice, gapPayment, gapPayment, ite_eq_left h, ite_eq_left h]
  simp
  ring

/-- Sanity check: when the sale does not take place partner `0` keeps the share `r`. -/
example (hr : r ∈ Icc (0 : ℝ) 1) (pL pH : ℝ) (θ : Fin 2 → ℝ) (h : ¬(θ 0 ≤ pL ∧ pH ≤ θ 1)) :
    ((gapPrice L₀ L₁ hr pL pH).alloc θ : ℝ) = r := by
  rw [alloc_gapPrice, coe_gapRule, ite_eq_right h]

end LawTwoPartner

end Auctions
