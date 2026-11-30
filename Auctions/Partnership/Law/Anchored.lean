/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Envelope
import Auctions.Mechanism.ExAnteBudget
import Auctions.MeasureTheory.PrimitiveExpectation
import Auctions.Partnership.Law.Prior
import Auctions.Probability.CdfLeft

/-!
# Anchored envelope payments in the two-partner dissolution problem

Fix a measurable reallocation rule `y`, a share `r` and an anchor `m : ℝ`.  The anchored
mechanism charges each partner the envelope payment with base point `m`, a function of the own
report, so that the truthful utility of a partner of value `t` is the integral of the interim
slope from `m` to `t`.  If the interim slopes are monotone, nonpositive below `m` and
nonnegative above `m`, the anchored mechanism is Bayesian incentive compatible and interim
individually rational; its expected payments sum to the gains of `y` minus the two expected
rents.  With `Mechanism.exists_isBIC_isIR_isBudgetBalanced_of_sum_expectedPayment_nonneg`, the
gains of `y` are feasible as soon as the rents sum to at most the gains.  The anchor need not
lie in a type interval.

## Main definitions

* `LawTwoPartner.anchored`, `LawTwoPartner.rent`.

## Main statements

* `LawTwoPartner.truthfulUtility_anchored`, `LawTwoPartner.anchored_isBIC`,
  `LawTwoPartner.anchored_isIR`, `LawTwoPartner.sum_expectedPayment_anchored`.
* `LawTwoPartner.gains_mem_feasibleGains_of_anchored`.
* `LawTwoPartner.rent_eq_intervalIntegral`, `LawTwoPartner.rent_eq_intervalIntegral_ite`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (r : ℝ) (L₀ L₁ : ValueLaw) {y : (Fin 2 → ℝ) → unitInterval} (hy : Measurable y)
  (m : ℝ)

/-- The anchored mechanism of the rule `y` with anchor `m`: partner `i` pays the envelope
payment with base point `m` at the own report. -/
noncomputable def anchored : Mechanism (env r L₀ L₁) :=
  Mechanism.ofBounded y (fun i θ => (env r L₀ L₁).envelopePayment y i m (θ i)) hy
    (fun i => ((env r L₀ L₁).measurable_envelopePayment hy i m).comp (measurable_pi_apply i))
    (fun i => by
      obtain ⟨B, hB⟩ := (env r L₀ L₁).exists_abs_envelopePayment_le y i m
      exact ⟨B, fun θ hθ => hB _ (Environment.mem_typeBox.1 hθ i)⟩)

@[simp] theorem alloc_anchored : (anchored r L₀ L₁ hy m).alloc = y :=
  rfl

/-- The truthful utility in the anchored mechanism is the integral of the interim slope from
the anchor.

Proof sketch.  `Mechanism.truthfulUtility_eq_of_interim_payment` with `c := m`, `d := 0`
(`sub_zero`, `add_zero`).  Its hypothesis: the payment of partner `i` is
`fun θ => h (θ i)` with `h := (env r L₀ L₁).envelopePayment y i m`, and
`interim_eval (env r L₀ L₁).μ h t` evaluates the interim expectation of a function of the own
coordinate. -/
theorem truthfulUtility_anchored (i : Fin 2) {t : ℝ} (ht : t ∈ (env r L₀ L₁).typeSet i) :
    (anchored r L₀ L₁ hy m).truthfulUtility i t =
      ∫ u in m..t, (env r L₀ L₁).interimSlope y i u := by
  have h := Mechanism.truthfulUtility_eq_of_interim_payment (anchored r L₀ L₁ hy m) i (c := m)
    (d := 0) ht (by
      rw [sub_zero]
      exact interim_eval (env r L₀ L₁).μ ((env r L₀ L₁).envelopePayment y i m) t)
  rw [h, add_zero]
  rfl

/-- Monotone interim slopes on the type intervals make the anchored mechanism Bayesian incentive
compatible.

Proof sketch.  `Mechanism.isBIC_of_truthfulUtility_eq` with `c i := (env r L₀ L₁).lo i`
(`Environment.lo_mem_typeSet`) and `d i := ∫ u in m..(env r L₀ L₁).lo i, interimSlope y i u`.
By `truthfulUtility_anchored` it remains to split `∫ u in m..t` at `lo i`:
`intervalIntegral.integral_add_adjacent_intervals` with
`Environment.intervalIntegrable_interimSlope hy i _ _`; `add_comm`. -/
theorem anchored_isBIC
    (hmono : ∀ i, MonotoneOn ((env r L₀ L₁).interimSlope y i) ((env r L₀ L₁).typeSet i)) :
    (anchored r L₀ L₁ hy m).IsBIC := by
  refine Mechanism.isBIC_of_truthfulUtility_eq _ hmono (fun i => (env r L₀ L₁).lo i)
    (fun i => ∫ u in m..(env r L₀ L₁).lo i, (env r L₀ L₁).interimSlope y i u)
    (fun i => (env r L₀ L₁).lo_mem_typeSet i) fun i t ht => ?_
  rw [truthfulUtility_anchored r L₀ L₁ hy m i ht, alloc_anchored,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((env r L₀ L₁).intervalIntegrable_interimSlope hy i m ((env r L₀ L₁).lo i))
      ((env r L₀ L₁).intervalIntegrable_interimSlope hy i ((env r L₀ L₁).lo i) t), add_comm]

/-- If the interim slopes are nonpositive below the anchor and nonnegative above it, the
anchored mechanism is interim individually rational.

Proof sketch.  `truthfulUtility_anchored`.  If `m ≤ t`:
`intervalIntegral.integral_nonneg_of_ae_restrict`, the integrand being nonnegative at every
`u ∈ Icc m t` other than `m` (a null set: `Measure.restrict`, `measure_singleton`), or
`intervalIntegral.integral_of_le` and `setIntegral_nonneg measurableSet_Ioc`.  If `t ≤ m`:
`intervalIntegral.integral_symm` and the same argument for the negative of the slope on
`Ioc t m` minus the point `m`. -/
theorem anchored_isIR
    (hneg : ∀ i u, u < m → (env r L₀ L₁).interimSlope y i u ≤ 0)
    (hpos : ∀ i u, m < u → 0 ≤ (env r L₀ L₁).interimSlope y i u) :
    (anchored r L₀ L₁ hy m).IsIR := by
  intro i t ht
  rw [truthfulUtility_anchored r L₀ L₁ hy m i ht]
  rcases le_total m t with hmt | htm
  · rw [intervalIntegral.integral_of_le hmt]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu => hpos i u hu.1
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le htm,
      integral_Ioc_eq_integral_Ioo, neg_nonneg]
    exact setIntegral_nonpos measurableSet_Ioo fun u hu => hneg i u hu.2

variable (y) in
/-- The expected rent of partner `i` in the anchored mechanism: the expectation of the integral
of the interim slope from the anchor to the partner's value. -/
noncomputable def rent (i : Fin 2) : ℝ :=
  ∫ t, (∫ u in m..t, (env r L₀ L₁).interimSlope y i u) ∂(laws L₀ L₁ i).law

include hy in
/-- The expected values of the two partners sum to the gains.

Proof sketch.  `Fin.sum_univ_two`; both integrands are integrable
(`Environment.integrable_of_abs_le_on_typeBox` with `Environment.measurable_value_comp hy i` and
`Environment.exists_abs_value_le i`), so `integral_add` applies; pointwise
`(x - r) * θ 0 + (r - x) * θ 1` is the integrand of `gains` (`Environment.value_def`,
`env_q_zero`, `env_q_one`, `env_c`, `ring`). -/
theorem sum_integral_value :
    ∑ i, ∫ θ, (env r L₀ L₁).value i (y θ) (θ i) ∂prior L₀ L₁ = gains r L₀ L₁ y := by
  have hint : ∀ i, Integrable (fun θ => (env r L₀ L₁).value i (y θ) (θ i)) (prior L₀ L₁) := by
    intro i
    obtain ⟨B, hB⟩ := (env r L₀ L₁).exists_abs_value_le i
    exact (env r L₀ L₁).integrable_of_abs_le_on_typeBox ((env r L₀ L₁).measurable_value_comp hy i)
      fun θ hθ => hB (y θ) (θ i) (Environment.mem_typeBox.1 hθ i)
  rw [Fin.sum_univ_two, ← integral_add (hint 0) (hint 1), gains]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [Environment.value_def, env_q_zero, env_q_one, env_c]
  ring

/-- The expected payment of partner `i` in the anchored mechanism is the expected value minus
the rent.

Proof sketch.  The payment is `envelopePayment y i m (θ i)`, that is
`interim μ (fun θ => value i (y θ) (θ i)) i (θ i) - ∫ u in m..θ i, interimSlope y i u`.  Both
terms are integrable for the prior (the first by `integrable_interim` composed with the
coordinate map, the second is measurable and bounded on the type box by
`Environment.exists_abs_integral_interimSlope_le`), so `integral_sub` applies.  The first
integral is `∫ θ, value i (y θ) (θ i)` by `Environment.integral_eval_prior` and
`integral_interim`; the second is `rent` by `Environment.integral_eval_prior`
(`(env r L₀ L₁).μ i = (laws L₀ L₁ i).law` by `rfl`). -/
theorem expectedPayment_anchored (i : Fin 2) :
    (anchored r L₀ L₁ hy m).expectedPayment i =
      ∫ θ, (env r L₀ L₁).value i (y θ) (θ i) ∂prior L₀ L₁ - rent r L₀ L₁ y m i := by
  set E := env r L₀ L₁
  have hf : Measurable fun θ => E.value i (y θ) (θ i) := E.measurable_value_comp hy i
  have hI : Measurable (interim E.μ (fun θ => E.value i (y θ) (θ i)) i) :=
    measurable_interim E.μ hf i
  have hP : Measurable fun t => ∫ u in m..t, E.interimSlope y i u :=
    (intervalIntegral.continuous_primitive (E.intervalIntegrable_interimSlope hy i) m).measurable
  have hfi : Integrable (fun θ => E.value i (y θ) (θ i)) E.prior := by
    obtain ⟨B, hB⟩ := E.exists_abs_value_le i
    exact E.integrable_of_abs_le_on_typeBox hf
      fun θ hθ => hB (y θ) (θ i) (Environment.mem_typeBox.1 hθ i)
  have h₁ : Integrable (fun θ => interim E.μ (fun θ => E.value i (y θ) (θ i)) i (θ i)) E.prior := by
    obtain ⟨B, hB⟩ := E.exists_abs_interim_value_le y i
    exact E.integrable_of_abs_le_on_typeBox (hI.comp (measurable_pi_apply i))
      fun θ hθ => hB (θ i) (Environment.mem_typeBox.1 hθ i)
  have h₂ : Integrable (fun θ => ∫ u in m..θ i, E.interimSlope y i u) E.prior := by
    obtain ⟨B, hB⟩ := E.exists_abs_integral_interimSlope_le y i m
    exact E.integrable_of_abs_le_on_typeBox (hP.comp (measurable_pi_apply i))
      fun θ hθ => hB (θ i) (Environment.mem_typeBox.1 hθ i)
  change ∫ θ, E.envelopePayment y i m (θ i) ∂E.prior = _
  simp only [Environment.envelopePayment]
  rw [integral_sub h₁ h₂, E.integral_eval_prior i hI,
    integral_interim (μ := E.μ) (show Integrable _ (Measure.pi E.μ) from hfi) i,
    E.integral_eval_prior i hP]
  rfl

/-- The expected payments of the anchored mechanism sum to the gains minus the two rents. -/
theorem sum_expectedPayment_anchored :
    ∑ i, (anchored r L₀ L₁ hy m).expectedPayment i =
      gains r L₀ L₁ y - (rent r L₀ L₁ y m 0 + rent r L₀ L₁ y m 1) := by
  rw [← sum_integral_value r L₀ L₁ hy, Fin.sum_univ_two, Fin.sum_univ_two,
    expectedPayment_anchored, expectedPayment_anchored]
  ring

include hy in
/-- **Headline.**  Let `y` be a measurable reallocation rule whose interim slopes are monotone
on the type intervals, nonpositive below a point `m` and nonnegative above it.  If the two
expected rents with anchor `m` sum to at most the gains of `y`, the gains of `y` are attained by
a Bayesian incentive compatible, interim individually rational, ex post budget balanced
mechanism. -/
theorem gains_mem_feasibleGains_of_anchored
    (hmono : ∀ i, MonotoneOn ((env r L₀ L₁).interimSlope y i) ((env r L₀ L₁).typeSet i))
    (hneg : ∀ i u, u < m → (env r L₀ L₁).interimSlope y i u ≤ 0)
    (hpos : ∀ i u, m < u → 0 ≤ (env r L₀ L₁).interimSlope y i u)
    (hrent : rent r L₀ L₁ y m 0 + rent r L₀ L₁ y m 1 ≤ gains r L₀ L₁ y) :
    gains r L₀ L₁ y ∈ feasibleGains r L₀ L₁ := by
  obtain ⟨M', hal, hBIC, hIR, hBB⟩ :=
    Mechanism.exists_isBIC_isIR_isBudgetBalanced_of_sum_expectedPayment_nonneg
      (anchored_isBIC r L₀ L₁ hy m hmono) (anchored_isIR r L₀ L₁ hy m hneg hpos)
      (by rw [sum_expectedPayment_anchored]; linarith)
  exact ⟨M', hBIC, hIR, hBB, by rw [hal]; rfl⟩

include hy in
/-- The rent as a Lebesgue integral: if the law of partner `i` is carried by `[c, d]`, the rent
is `∫ z in c..d, Q z * (1 - cdfLeft z) - ∫ z in c..m, Q z` with `Q` the interim slope.

Proof sketch.  For every `t`, `∫ u in m..t, Q u = (∫ u in c..t, Q u) - ∫ u in c..m, Q u`
(`intervalIntegral.integral_interval_sub_left` with
`Environment.intervalIntegrable_interimSlope hy i`).  Integrate in `t`: `integral_sub` with
`MeasureTheory.integrable_primitive_left hcd (Environment.measurable_interimSlope hy i) hC`
(`hC` from `Environment.exists_abs_interimSlope_le`) and `integrable_const`; then
`MeasureTheory.integral_primitive_left`, `integral_const`, `probReal_univ`.  Finally
`law.real (Ici z) = 1 - cdfLeft z` (`MeasureTheory.measureReal_Iio_eq_one_sub`,
`ValueLaw.cdfLeft`). -/
theorem rent_eq_intervalIntegral (i : Fin 2) {c d : ℝ}
    (hcd : (laws L₀ L₁ i).law (Icc c d) = 1) :
    rent r L₀ L₁ y m i =
      (∫ z in c..d, (env r L₀ L₁).interimSlope y i z * (1 - (laws L₀ L₁ i).cdfLeft z)) -
        ∫ z in c..m, (env r L₀ L₁).interimSlope y i z := by
  unfold rent
  set Q := (env r L₀ L₁).interimSlope y i with hQdef
  obtain ⟨C, hC⟩ := (env r L₀ L₁).exists_abs_interimSlope_le y i
  have hQ : Measurable Q := (env r L₀ L₁).measurable_interimSlope hy i
  have hint := (env r L₀ L₁).intervalIntegrable_interimSlope hy i
  have h₁ : ∀ t, ∫ u in m..t, Q u = (∫ u in c..t, Q u) - ∫ u in c..m, Q u := fun t =>
    (intervalIntegral.integral_interval_sub_left (hint c t) (hint c m)).symm
  have hprim : Integrable (fun t => ∫ u in c..t, Q u) (laws L₀ L₁ i).law :=
    integrable_primitive_left hcd hQ (fun s _ => hC s)
  simp_rw [h₁]
  rw [integral_sub hprim (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_primitive_left hcd hQ (fun s _ => hC s)]
  congr 1
  refine intervalIntegral.integral_congr fun z _ => ?_
  rw [ValueLaw.cdfLeft, measureReal_Iio_eq_one_sub]
  ring

include hy in
/-- The rent as one Lebesgue integral over an interval `[c, d]` that carries the law of partner
`i` and contains the anchor.

Proof sketch.  `rent_eq_intervalIntegral`.  Since `c ≤ m ≤ d`,
`∫ z in c..m, Q z = ∫ z in c..d, Q z * (if m < z then 0 else 1)`
(`intervalIntegral.integral_add_adjacent_intervals` at `m`, with the integrand equal to `Q` on
`Ioc c m` and to `0` on `Ioc m d`: `intervalIntegral.integral_congr_ae` or
`intervalIntegral.integral_of_le` and `setIntegral_congr_fun measurableSet_Ioc`).  Combine with
`intervalIntegral.integral_sub` (integrability: products of the bounded measurable slope with
bounded monotone or indicator functions) and compare integrands by `split_ifs` and `ring`. -/
theorem rent_eq_intervalIntegral_ite (i : Fin 2) {c d : ℝ}
    (hcd : (laws L₀ L₁ i).law (Icc c d) = 1) (hm : m ∈ Icc c d) :
    rent r L₀ L₁ y m i =
      ∫ z in c..d, (env r L₀ L₁).interimSlope y i z *
        ((if m < z then (1 : ℝ) else 0) - (laws L₀ L₁ i).cdfLeft z) := by
  rw [rent_eq_intervalIntegral r L₀ L₁ hy m i hcd]
  set Q := (env r L₀ L₁).interimSlope y i with hQdef
  set F := (laws L₀ L₁ i).cdfLeft with hFdef
  obtain ⟨C, hC⟩ := (env r L₀ L₁).exists_abs_interimSlope_le y i
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hQ : Measurable Q := (env r L₀ L₁).measurable_interimSlope hy i
  have hF : Measurable F := (ValueLaw.monotone_cdfLeft _).measurable
  have hb : ∀ g : ℝ → ℝ, Measurable g → (∀ z, |g z| ≤ 1) → ∀ a b, a ≤ b →
      IntervalIntegrable (fun z => Q z * g z) volume a b := by
    intro g hg hg1 a b hab
    refine intervalIntegrable_of_abs_le (C := C * 1) hab (hQ.mul hg) fun z _ => ?_
    rw [abs_mul]
    exact mul_le_mul (hC z) (hg1 z) (abs_nonneg _) hC0
  have hmi : Measurable fun z : ℝ => if m < z then (0 : ℝ) else 1 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  have hmi1 : ∀ z : ℝ, |(if m < z then (0 : ℝ) else 1)| ≤ 1 := fun z => by
    split_ifs <;> simp
  have hF1 : ∀ z, |1 - F z| ≤ 1 := fun z => by
    have h0 := (laws L₀ L₁ i).cdfLeft_nonneg z
    have h1 := (laws L₀ L₁ i).cdfLeft_le_one z
    rw [abs_le]
    constructor <;> linarith
  have hind : ∫ z in c..d, Q z * (if m < z then 0 else 1) = ∫ z in c..m, Q z := by
    have e₁ : ∫ z in c..m, Q z * (if m < z then 0 else 1) = ∫ z in c..m, Q z := by
      rw [intervalIntegral.integral_of_le hm.1, intervalIntegral.integral_of_le hm.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun z hz => by simp [not_lt.2 hz.2]
    have e₂ : ∫ z in m..d, Q z * (if m < z then 0 else 1) = 0 := by
      rw [intervalIntegral.integral_of_le hm.2]
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ))
        fun z hz => by simp [hz.1], integral_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (hb _ hmi hmi1 _ _ hm.1)
      (hb _ hmi hmi1 _ _ hm.2), e₁, e₂, add_zero]
  rw [← hind, ← intervalIntegral.integral_sub
    (hb (fun z => 1 - F z) (measurable_const.sub hF) hF1 _ _ (hm.1.trans hm.2))
    (hb _ hmi hmi1 _ _ (hm.1.trans hm.2))]
  refine intervalIntegral.integral_congr fun z _ => ?_
  split_ifs <;> ring

/-- Sanity check: the anchored mechanism has the allocation rule `y`, and partner `i`'s payment
depends on the own report only. -/
example (i : Fin 2) (θ : Fin 2 → ℝ) :
    (anchored r L₀ L₁ hy m).alloc = y ∧
      (anchored r L₀ L₁ hy m).payment i θ = (env r L₀ L₁).envelopePayment y i m (θ i) :=
  ⟨rfl, rfl⟩

end LawTwoPartner

end Auctions
