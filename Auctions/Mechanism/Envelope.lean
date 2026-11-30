/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.MonotonePrimitive
import Auctions.MeasureTheory.PrimitiveExpectation
import Auctions.Mechanism.PayoffEquivalence

/-!
# The envelope formula and envelope payments

For an incentive compatible mechanism in any `Environment`, agent `i`'s interim slope
`Q = E.interimSlope M.alloc i` is monotone on the type interval and the truthful utility is its
primitive, at *every* type:

`M.truthfulUtility i t = M.truthfulUtility i c + ∫ u in c..t, Q u`.

Conversely, a mechanism whose interim slopes are monotone and whose truthful utilities are
primitives of the slopes is incentive compatible.  This is the characterization of Bayesian
incentive compatibility by monotonicity and the envelope formula (Myerson 1981), with no
almost-everywhere qualifier.

## Main definitions

* `Environment.envelopePayment k i c s`: the interim payment of a type `s` that makes the
  truthful utility equal to the primitive of the interim slope from the base point `c`.

## Main statements

* `Mechanism.IsBIC.monotoneOn_interimSlope`, `Mechanism.IsBIC.truthfulUtility_eq_add_integral`:
  necessity.
* `Mechanism.isBIC_of_truthfulUtility_eq`: sufficiency.
* `Mechanism.IsBIC.integral_truthfulUtility_eq_lo`, `…_eq_hi`: the ex ante expected utility is
  the utility of an extreme type plus the integral of the slope weighted by a tail probability
  of the type law.
-/

open MeasureTheory Function Set

namespace Auctions

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A]

namespace Environment

variable (E : Environment ι A) {k : (ι → ℝ) → A}

/-- The interim slope of a measurable allocation rule is measurable in the report.

Proof sketch. `measurable_interim E.μ ((E.measurable_q i).comp hk) i`. -/
theorem measurable_interimSlope (hk : Measurable k) (i : ι) :
    Measurable (E.interimSlope k i) :=
  measurable_interim E.μ ((E.measurable_q i).comp hk) i

/-- Interim slopes are bounded, uniformly in the report.  No assumption on `k`.

Proof sketch. With `B` from `E.bounded_q i`, `norm_integral_le_of_norm_le_const` applied to
`fun θ => E.q i (k (update θ i s))` gives `|interimSlope k i s| ≤ B * (prior).real univ = B`
(`probReal_univ`; `prior` unfolds to `Measure.pi E.μ`). -/
theorem exists_abs_interimSlope_le (k : (ι → ℝ) → A) (i : ι) :
    ∃ B, ∀ s, |E.interimSlope k i s| ≤ B := by
  obtain ⟨B, hB⟩ := E.bounded_q i
  refine ⟨B, fun s => ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi E.μ)
    (f := fun θ => E.q i (k (update θ i s))) (C := B)
    (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact hB _)
  simpa [interimSlope, interim, Real.norm_eq_abs] using h

/-- The interim slope of a measurable allocation rule is interval integrable on every interval.

Proof sketch. Measurable (`measurable_interimSlope`) and bounded
(`exists_abs_interimSlope_le`): `intervalIntegrable_iff`, `Measure.integrableOn_of_bounded` on
`uIoc a b` (finite Lebesgue measure). -/
theorem intervalIntegrable_interimSlope (hk : Measurable k) (i : ι) (a b : ℝ) :
    IntervalIntegrable (E.interimSlope k i) volume a b := by
  obtain ⟨B, hB⟩ := E.exists_abs_interimSlope_le k i
  have h : ∀ a b : ℝ, a ≤ b → IntervalIntegrable (E.interimSlope k i) volume a b :=
    fun a b hab => intervalIntegrable_of_abs_le hab (E.measurable_interimSlope hk i)
      fun s _ => hB s
  rcases le_total a b with hab | hab
  · exact h a b hab
  · exact (h b a hab).symm

/-- The *envelope payment*: the interim expected value of a type `s` minus the primitive of the
interim slope from the base point `c`.  If agent `i`'s interim expected payment at the report
`s` is `envelopePayment k i c s - d`, the truthful utility of type `s` is
`∫ u in c..s, E.interimSlope k i u + d`
(`Mechanism.truthfulUtility_eq_of_interim_payment`). -/
noncomputable def envelopePayment (k : (ι → ℝ) → A) (i : ι) (c s : ℝ) : ℝ :=
  interim E.μ (fun θ => E.value i (k θ) (θ i)) i s - ∫ u in c..s, E.interimSlope k i u

/-- The envelope payment is measurable in the report.

Proof sketch. The first term is `measurable_interim E.μ (E.measurable_value_comp hk i) i`.  The
primitive is continuous by `intervalIntegral.continuous_primitive` (with
`intervalIntegrable_interimSlope`), hence measurable; `Measurable.sub`. -/
theorem measurable_envelopePayment (hk : Measurable k) (i : ι) (c : ℝ) :
    Measurable (E.envelopePayment k i c) := by
  have h₁ := measurable_interim E.μ (E.measurable_value_comp hk i) i
  have h₂ : Continuous fun s => ∫ u in c..s, E.interimSlope k i u :=
    intervalIntegral.continuous_primitive (E.intervalIntegrable_interimSlope hk i) c
  exact h₁.sub h₂.measurable

/-- The interim expected value of a type is bounded on the type interval.  No assumption on
`k`.

Proof sketch. With `Bv` from `E.exists_abs_value_le i`: for `s ∈ E.typeSet i` the integrand at
`θ` is `E.value i (k (update θ i s)) s` (`Function.update_self`), of absolute value at most
`Bv`; `norm_integral_le_of_norm_le_const` and `probReal_univ` (`interim` unfolds to an integral
against `Measure.pi E.μ`). -/
theorem exists_abs_interim_value_le (k : (ι → ℝ) → A) (i : ι) :
    ∃ B, ∀ s ∈ E.typeSet i, |interim E.μ (fun θ => E.value i (k θ) (θ i)) i s| ≤ B := by
  obtain ⟨Bv, hBv⟩ := E.exists_abs_value_le i
  refine ⟨Bv, fun s hs => ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi E.μ)
    (f := fun θ => E.value i (k (update θ i s)) s) (C := Bv)
    (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact hBv _ s hs)
  simpa [interim, Real.norm_eq_abs] using h

/-- The primitive of the interim slope from a base point `c` is bounded on the type interval.
No assumption on `k`.

Proof sketch. With `Bq` from `exists_abs_interimSlope_le` (note `0 ≤ Bq` from the bound
itself), `intervalIntegral.norm_integral_le_of_norm_le_const` bounds the primitive at `s` by
`Bq * |s - c|`, and `|s - c| ≤ |E.lo i - c| + |E.hi i - c|` for `s ∈ E.typeSet i`
(`abs_le_max_abs_abs` applied to `E.lo i - c ≤ s - c ≤ E.hi i - c`, then
`max_le_add_of_nonneg`). -/
theorem exists_abs_integral_interimSlope_le (k : (ι → ℝ) → A) (i : ι) (c : ℝ) :
    ∃ B, ∀ s ∈ E.typeSet i, |∫ u in c..s, E.interimSlope k i u| ≤ B := by
  obtain ⟨Bq, hBq⟩ := E.exists_abs_interimSlope_le k i
  refine ⟨Bq * (|E.lo i - c| + |E.hi i - c|), fun s hs => ?_⟩
  have h₀ : 0 ≤ Bq := (abs_nonneg _).trans (hBq 0)
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := s) (C := Bq)
    (f := E.interimSlope k i) fun x _ => by rw [Real.norm_eq_abs]; exact hBq x
  rw [Real.norm_eq_abs] at h₁
  obtain ⟨hlo, hhi⟩ := E.mem_typeSet.1 hs
  have h₂ : |s - c| ≤ |E.lo i - c| + |E.hi i - c| :=
    (abs_le_max_abs_abs (by linarith) (by linarith)).trans
      (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ h₀)

/-- The envelope payment is bounded on the type interval. -/
theorem exists_abs_envelopePayment_le (k : (ι → ℝ) → A) (i : ι) (c : ℝ) :
    ∃ B, ∀ s ∈ E.typeSet i, |E.envelopePayment k i c s| ≤ B := by
  obtain ⟨B₁, h₁⟩ := E.exists_abs_interim_value_le k i
  obtain ⟨B₂, h₂⟩ := E.exists_abs_integral_interimSlope_le k i c
  exact ⟨B₁ + B₂, fun s hs => (abs_sub _ _).trans (add_le_add (h₁ s hs) (h₂ s hs))⟩

end Environment

namespace Mechanism

variable {E : Environment ι A} {M : Mechanism E}

/-- Under incentive compatibility every interim slope is monotone on the type interval.

Proof sketch. `monotoneOn_of_subgradient` applied to `U = M.truthfulUtility i` with the
subgradient inequality `IsBIC.truthfulUtility_add_le`. -/
theorem IsBIC.monotoneOn_interimSlope (h : M.IsBIC) (i : ι) :
    MonotoneOn (E.interimSlope M.alloc i) (E.typeSet i) :=
  monotoneOn_of_subgradient (U := M.truthfulUtility i) fun _ hs _ ht =>
    h.truthfulUtility_add_le hs ht

/-- **Envelope formula.**  Under incentive compatibility, at every type of the interval the
truthful utility is the primitive of the interim slope.

Proof sketch. `eq_add_integral_of_subgradient (E.ordConnected_typeSet i)` with the subgradient
inequality `IsBIC.truthfulUtility_add_le`. -/
theorem IsBIC.truthfulUtility_eq_add_integral (h : M.IsBIC) {i : ι} {c t : ℝ}
    (hc : c ∈ E.typeSet i) (ht : t ∈ E.typeSet i) :
    M.truthfulUtility i t =
      M.truthfulUtility i c + ∫ u in c..t, E.interimSlope M.alloc i u :=
  eq_add_integral_of_subgradient (E.ordConnected_typeSet i)
    (fun _ hs _ ht => h.truthfulUtility_add_le hs ht) hc ht

/-- **Ex ante expected utility, from the lowest type.**

Proof sketch. By `IsBIC.truthfulUtility_eq_add_integral` (base point `E.lo i`) and
`E.ae_mem_typeSet i`, `integral_congr_ae` rewrites the integrand as the constant
`M.truthfulUtility i (E.lo i)` plus the primitive.  `integral_add` (`integrable_const`,
`integrable_primitive_left`), `integral_const`, `probReal_univ`, and `integral_primitive_left`
with `E.μ_Icc i`, `E.measurable_interimSlope M.measurable_alloc i` and the bound of
`E.exists_abs_interimSlope_le`. -/
theorem IsBIC.integral_truthfulUtility_eq_lo (h : M.IsBIC) (i : ι) :
    ∫ t, M.truthfulUtility i t ∂E.μ i =
      M.truthfulUtility i (E.lo i) +
        ∫ s in E.lo i..E.hi i, E.interimSlope M.alloc i s * (E.μ i).real (Ici s) := by
  obtain ⟨B, hB⟩ := E.exists_abs_interimSlope_le M.alloc i
  have hQ := E.measurable_interimSlope M.measurable_alloc i
  have hae : (fun t => M.truthfulUtility i t) =ᵐ[E.μ i]
      fun t => M.truthfulUtility i (E.lo i) + ∫ u in E.lo i..t, E.interimSlope M.alloc i u := by
    filter_upwards [E.ae_mem_typeSet i] with t ht
    exact h.truthfulUtility_eq_add_integral (E.lo_mem_typeSet i) ht
  rw [integral_congr_ae hae,
    integral_add (integrable_const _) (integrable_primitive_left (E.μ_Icc i) hQ fun s _ => hB s),
    integral_const, probReal_univ, one_smul,
    integral_primitive_left (E.μ_Icc i) hQ fun s _ => hB s]

/-- **Ex ante expected utility, from the highest type.**

Proof sketch. As `IsBIC.integral_truthfulUtility_eq_lo` with base point `E.hi i`:
`∫ u in E.hi i..t, Q u = -∫ u in t..E.hi i, Q u` (`intervalIntegral.integral_symm`), then
`integral_sub`, `integrable_primitive_right` and `integral_primitive_right`. -/
theorem IsBIC.integral_truthfulUtility_eq_hi (h : M.IsBIC) (i : ι) :
    ∫ t, M.truthfulUtility i t ∂E.μ i =
      M.truthfulUtility i (E.hi i) -
        ∫ s in E.lo i..E.hi i, E.interimSlope M.alloc i s * (E.μ i).real (Iio s) := by
  obtain ⟨B, hB⟩ := E.exists_abs_interimSlope_le M.alloc i
  have hQ := E.measurable_interimSlope M.measurable_alloc i
  have hae : (fun t => M.truthfulUtility i t) =ᵐ[E.μ i]
      fun t => M.truthfulUtility i (E.hi i) - ∫ u in t..E.hi i, E.interimSlope M.alloc i u := by
    filter_upwards [E.ae_mem_typeSet i] with t ht
    rw [h.truthfulUtility_eq_add_integral (E.hi_mem_typeSet i) ht,
      intervalIntegral.integral_symm, sub_eq_add_neg]
  rw [integral_congr_ae hae,
    integral_sub (integrable_const _) (integrable_primitive_right (E.μ_Icc i) hQ fun s _ => hB s),
    integral_const, probReal_univ, one_smul,
    integral_primitive_right (E.μ_Icc i) hQ fun s _ => hB s]

variable (M) in
/-- The truthful utility is the interim expected value minus the interim expected payment.

Proof sketch. `truthfulUtility_eq_interim`, then `interim_sub` (unfold `utility`).  The value
term is integrable with the own report frozen: it is measurable
(`E.measurable_value_comp M.measurable_alloc i` composed with `measurable_update_left`) and its
integrand at `θ` is `E.value i (M.alloc (update θ i t)) t` (`Function.update_self`), bounded by
`E.exists_abs_value_le i`; the payment term by `M.integrable_payment_update i t ht`. -/
theorem truthfulUtility_eq_interim_sub_interim (i : ι) {t : ℝ} (ht : t ∈ E.typeSet i) :
    M.truthfulUtility i t =
      interim E.μ (fun θ => E.value i (M.alloc θ) (θ i)) i t - interim E.μ (M.payment i) i t := by
  obtain ⟨B, hB⟩ := E.exists_abs_value_le i
  have hv : Integrable (fun θ => E.value i (M.alloc (update θ i t)) (update θ i t i)) E.prior :=
    E.integrable_comp_update_of_abs_le_on_typeBox (f := fun θ => E.value i (M.alloc θ) (θ i))
      (E.measurable_value_comp M.measurable_alloc i)
      (fun θ hθ => hB _ _ (E.mem_typeBox.1 hθ i)) ht
  rw [truthfulUtility_eq_interim]
  exact interim_sub E.μ (f := fun θ => E.value i (M.alloc θ) (θ i)) (g := M.payment i) hv
    (M.integrable_payment_update i t ht)

variable (M) in
/-- If the interim expected payment of type `t` is the envelope payment minus `d`, the truthful
utility of type `t` is the primitive of the interim slope plus `d`.

Proof sketch. `truthfulUtility_eq_interim_sub_interim`, `hpay`, unfold
`Environment.envelopePayment`; `ring`. -/
theorem truthfulUtility_eq_of_interim_payment (i : ι) {c d t : ℝ} (ht : t ∈ E.typeSet i)
    (hpay : interim E.μ (M.payment i) i t = E.envelopePayment M.alloc i c t - d) :
    M.truthfulUtility i t = (∫ u in c..t, E.interimSlope M.alloc i u) + d := by
  rw [M.truthfulUtility_eq_interim_sub_interim i ht, hpay, Environment.envelopePayment]
  ring

variable (M) in
/-- **Monotone slopes and the envelope formula give incentive compatibility.**

Proof sketch. Fix `i` and `t s ∈ E.typeSet i`.  By `interimUtility_eq_add i t s hs`,
`M.interimUtility i t s = M.truthfulUtility i s + Q s * (t - s)` with
`Q = E.interimSlope M.alloc i`.  Rewrite both truthful utilities with `hU` and apply
`primitive_add_le_of_monotoneOn (hmono i) (E.ordConnected_typeSet i) (hc i) hs ht`. -/
theorem isBIC_of_truthfulUtility_eq
    (hmono : ∀ i, MonotoneOn (E.interimSlope M.alloc i) (E.typeSet i)) (c d : ι → ℝ)
    (hc : ∀ i, c i ∈ E.typeSet i)
    (hU : ∀ i, ∀ t ∈ E.typeSet i,
      M.truthfulUtility i t = (∫ u in c i..t, E.interimSlope M.alloc i u) + d i) :
    M.IsBIC := by
  intro i t ht s hs
  rw [M.interimUtility_eq_add i t s hs]
  change M.truthfulUtility i s + _ ≤ M.truthfulUtility i t
  rw [hU i s hs, hU i t ht]
  have := primitive_add_le_of_monotoneOn (hmono i) (E.ordConnected_typeSet i) (hc i) hs ht
  linarith

end Mechanism

end Auctions
