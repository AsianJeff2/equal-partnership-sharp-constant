/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# The expectation of a primitive

Let `μ` be a probability measure on `ℝ` concentrated on `[a, b]` and `Q` a bounded measurable
function.  Exchanging the order of integration gives

* `∫ t, (∫ s in a..t, Q s) ∂μ = ∫ s in a..b, Q s * μ.real (Set.Ici s)`
  (`MeasureTheory.integral_primitive_left`);
* `∫ t, (∫ s in t..b, Q s) ∂μ = ∫ s in a..b, Q s * μ.real (Set.Iio s)`
  (`MeasureTheory.integral_primitive_right`).

No density and no integration by parts is used; `μ` may have atoms, which is why the first
formula has the closed ray `Ici s` and the second the open ray `Iio s`.

In mechanism design these turn the expectation of an envelope integral into the expectation of
the slope weighted by a tail probability.
-/

open MeasureTheory Set

namespace MeasureTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b C : ℝ} {Q : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
/-- A measurable function that is bounded on `[a, b]` is interval integrable there.

Proof sketch. `intervalIntegrable_iff_integrableOn_Ioc_of_le hab`, then
`Measure.integrableOn_of_bounded` (or `IntegrableOn.of_bound`) on `Ioc a b` with the bound `C`
almost everywhere from `ae_restrict_mem measurableSet_Ioc` and `Ioc_subset_Icc_self`. -/
theorem intervalIntegrable_of_abs_le (hab : a ≤ b) (hQ : Measurable Q)
    (hC : ∀ s ∈ Icc a b, |Q s| ≤ C) : IntervalIntegrable Q volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hQ.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hC s (Ioc_subset_Icc_self hs)

omit [IsProbabilityMeasure μ] in
/-- If `[a, b]` has measure one then `a ≤ b`: otherwise the interval is empty. -/
theorem le_of_Icc_measure_eq_one (hμ : μ (Icc a b) = 1) : a ≤ b := by
  by_contra h
  rw [Icc_eq_empty h, measure_empty] at hμ
  exact zero_ne_one hμ

/-- The truncated kernel `(t, s) ↦ if s ≤ t then Q s else 0` is integrable for the product of
`μ` and Lebesgue measure on `(a, b]`.

Proof sketch. The kernel is measurable (`Measurable.ite` with
`measurableSet_le measurable_snd measurable_fst`, `hQ.comp measurable_snd`).  It is bounded by
`C` in norm at almost every point: `s ∈ Ioc a b` holds almost everywhere for the product measure
(pull `ae_restrict_mem measurableSet_Ioc` back along `Prod.snd` with
`Measure.quasiMeasurePreserving_snd`), and there `|Q s| ≤ C` by `Ioc_subset_Icc_self`.  The
product measure is finite, so `Integrable.of_bound` applies. -/
theorem integrable_prod_ite_le (hQ : Measurable Q) (hC : ∀ s ∈ Icc a b, |Q s| ≤ C) :
    Integrable (fun z : ℝ × ℝ => if z.2 ≤ z.1 then Q z.2 else 0)
      (μ.prod (volume.restrict (Ioc a b))) := by
  have hmeas : Measurable (fun z : ℝ × ℝ => if z.2 ≤ z.1 then Q z.2 else 0) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst) (hQ.comp measurable_snd)
      measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
  have hae : ∀ᵐ z ∂(μ.prod (volume.restrict (Ioc a b))), z.2 ∈ Ioc a b :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hae] with z hz
  have h := hC z.2 (Ioc_subset_Icc_self hz)
  split_ifs
  · exact h
  · simpa using (abs_nonneg _).trans h

omit [IsProbabilityMeasure μ] in
/-- For `t ∈ [a, b]`, integrating the truncated kernel in `s` over `(a, b]` gives the primitive
at `t`.  No assumption on `Q`.

Proof sketch. The integrand is `(Iic t).indicator Q s`; `setIntegral_indicator measurableSet_Iic`
turns the left side into the integral of `Q` over `Ioc a b ∩ Iic t = Ioc a t` (`ht.2`), which is
`intervalIntegral.integral_of_le ht.1`. -/
theorem setIntegral_Ioc_ite_le {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ s in Ioc a b, (if s ≤ t then Q s else 0) = ∫ s in a..t, Q s := by
  have h : (fun s => if s ≤ t then Q s else 0) = (Iic t).indicator Q := by
    ext s; simp [Set.indicator, mem_Iic]
  rw [h, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.2 ht.2,
    intervalIntegral.integral_of_le ht.1]

omit [IsProbabilityMeasure μ] in
/-- Integrating the truncated kernel in `t` gives `Q s` times the probability of `[s, ∞)`.

Proof sketch. The integrand is `(Ici s).indicator (fun _ => Q s) t`;
`integral_indicator measurableSet_Ici`, `setIntegral_const`, `smul_eq_mul`, `mul_comm`. -/
theorem integral_ite_le_eq_mul_measureReal_Ici (s : ℝ) :
    ∫ t, (if s ≤ t then Q s else 0) ∂μ = Q s * μ.real (Ici s) := by
  have h : (fun t => if s ≤ t then Q s else 0) = (Ici s).indicator (fun _ => Q s) := by
    ext t; simp [Set.indicator, mem_Ici]
  rw [h, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]

/-- The primitive `t ↦ ∫ s in a..t, Q s` is integrable for `μ`.

Proof sketch. `(integrable_prod_ite_le hQ hC).integral_prod_left` is the integrability of
`t ↦ ∫ s in Ioc a b, (if s ≤ t then Q s else 0)`; it agrees with the primitive at every
`t ∈ [a, b]` (`setIntegral_Ioc_ite_le`), hence `μ`-almost everywhere
(`mem_ae_iff_prob_eq_one measurableSet_Icc` and `hμ`); conclude with `Integrable.congr`. -/
theorem integrable_primitive_left (hμ : μ (Icc a b) = 1) (hQ : Measurable Q)
    (hC : ∀ s ∈ Icc a b, |Q s| ≤ C) : Integrable (fun t => ∫ s in a..t, Q s) μ := by
  have hae : ∀ᵐ t ∂μ, t ∈ Icc a b := (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ
  refine (integrable_prod_ite_le hQ hC).integral_prod_left.congr ?_
  filter_upwards [hae] with t ht using setIntegral_Ioc_ite_le ht

/-- **The expectation of a primitive taken from the left end.**

Proof sketch. `μ`-almost every `t` lies in `[a, b]` (`mem_ae_iff_prob_eq_one measurableSet_Icc`
and `hμ`), so by `integral_congr_ae` and `setIntegral_Ioc_ite_le` the left side is
`∫ t, ∫ s in Ioc a b, (if s ≤ t then Q s else 0) ∂μ`.  Swap with
`MeasureTheory.integral_integral_swap` and `integrable_prod_ite_le`; evaluate the inner integral
with `integral_ite_le_eq_mul_measureReal_Ici`; finally `intervalIntegral.integral_of_le`
(`a ≤ b` because `Icc a b` has positive measure). -/
theorem integral_primitive_left (hμ : μ (Icc a b) = 1) (hQ : Measurable Q)
    (hC : ∀ s ∈ Icc a b, |Q s| ≤ C) :
    ∫ t, (∫ s in a..t, Q s) ∂μ = ∫ s in a..b, Q s * μ.real (Ici s) := by
  have hab : a ≤ b := le_of_Icc_measure_eq_one hμ
  have hae : ∀ᵐ t ∂μ, t ∈ Icc a b := (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ
  calc ∫ t, (∫ s in a..t, Q s) ∂μ
      = ∫ t, (∫ s in Ioc a b, (if s ≤ t then Q s else 0)) ∂μ :=
        integral_congr_ae (by
          filter_upwards [hae] with t ht using (setIntegral_Ioc_ite_le (Q := Q) ht).symm)
    _ = ∫ s in Ioc a b, (∫ t, (if s ≤ t then Q s else 0) ∂μ) :=
        integral_integral_swap (f := fun t s => if s ≤ t then Q s else 0)
          (integrable_prod_ite_le (μ := μ) hQ hC)
    _ = ∫ s in Ioc a b, Q s * μ.real (Ici s) := by
        simp_rw [integral_ite_le_eq_mul_measureReal_Ici]
    _ = _ := (intervalIntegral.integral_of_le hab).symm

/-- The function `s ↦ Q s * μ.real (Ici s)` is interval integrable on `[a, b]`.

Proof sketch. `s ↦ μ.real (Ici s)` is antitone (`measureReal_mono` with `Ici_subset_Ici`), hence
measurable (`Antitone.measurable`), and takes values in `[0, 1]` (`measureReal_nonneg`,
`measureReal_le_one`).  So the product is measurable and bounded by `C` on `[a, b]`
(`abs_mul`, `mul_le_of_le_one_right`); apply `intervalIntegrable_of_abs_le`. -/
theorem intervalIntegrable_mul_measureReal_Ici (hab : a ≤ b) (hQ : Measurable Q)
    (hC : ∀ s ∈ Icc a b, |Q s| ≤ C) :
    IntervalIntegrable (fun s => Q s * μ.real (Ici s)) volume a b := by
  have hmono : Antitone (fun s => μ.real (Ici s)) := fun x y hxy =>
    measureReal_mono (Ici_subset_Ici.2 hxy)
  refine intervalIntegrable_of_abs_le (C := C) hab (hQ.mul hmono.measurable) fun s hs => ?_
  rw [abs_mul, abs_of_nonneg measureReal_nonneg]
  exact (mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one).trans (hC s hs)

omit [IsProbabilityMeasure μ] in
/-- For `t ∈ [a, b]`, the integral from `t` to the right end is the integral over `[a, b]` minus
the primitive at `t`.

Proof sketch. `Q` is interval integrable on `a..b` and on `a..t`
(`intervalIntegrable_of_abs_le`, the bound on `Icc a t` from `Icc_subset_Icc_right ht.2`);
`(intervalIntegral.integral_interval_sub_left _ _).symm`. -/
theorem integral_right_eq_sub (hQ : Measurable Q) (hC : ∀ s ∈ Icc a b, |Q s| ≤ C) {t : ℝ}
    (ht : t ∈ Icc a b) : ∫ s in t..b, Q s = (∫ s in a..b, Q s) - ∫ s in a..t, Q s :=
  (intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_of_abs_le (ht.1.trans ht.2) hQ hC)
    (intervalIntegrable_of_abs_le ht.1 hQ fun s hs => hC s (Icc_subset_Icc_right ht.2 hs))).symm

/-- For a probability measure, `μ (-∞, s) = 1 - μ [s, ∞)`.

Proof sketch. `Iio s = (Ici s)ᶜ` (`compl_Ici`), `measureReal_compl measurableSet_Ici` and
`probReal_univ`. -/
theorem measureReal_Iio_eq_one_sub (s : ℝ) : μ.real (Iio s) = 1 - μ.real (Ici s) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]

/-- **The expectation of a primitive taken up to the right end.**

Proof sketch. `μ`-almost every `t` lies in `[a, b]` (`mem_ae_iff_prob_eq_one measurableSet_Icc`
and `hμ`), so by `integral_congr_ae` and `integral_right_eq_sub` the left side is the integral
of a constant minus the primitive: `integral_sub` (`integrable_const`,
`integrable_primitive_left`), `integral_const`, `probReal_univ`, `integral_primitive_left`.  On
the right, rewrite `μ.real (Iio s)` with `measureReal_Iio_eq_one_sub`, `mul_sub`, `mul_one`, and
split with `intervalIntegral.integral_sub` (`intervalIntegrable_of_abs_le` and
`intervalIntegrable_mul_measureReal_Ici`; `a ≤ b` because `Icc a b` has positive measure). -/
theorem integral_primitive_right (hμ : μ (Icc a b) = 1) (hQ : Measurable Q)
    (hC : ∀ s ∈ Icc a b, |Q s| ≤ C) :
    ∫ t, (∫ s in t..b, Q s) ∂μ = ∫ s in a..b, Q s * μ.real (Iio s) := by
  have hab : a ≤ b := le_of_Icc_measure_eq_one hμ
  have hae : ∀ᵐ t ∂μ, t ∈ Icc a b := (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ
  calc ∫ t, (∫ s in t..b, Q s) ∂μ
      = ∫ t, ((∫ s in a..b, Q s) - ∫ s in a..t, Q s) ∂μ :=
        integral_congr_ae (by
          filter_upwards [hae] with t ht using integral_right_eq_sub hQ hC ht)
    _ = (∫ s in a..b, Q s) - ∫ s in a..b, Q s * μ.real (Ici s) := by
        rw [integral_sub (integrable_const _) (integrable_primitive_left hμ hQ hC),
          integral_const, probReal_univ, one_smul, integral_primitive_left hμ hQ hC]
    _ = _ := by
        simp_rw [measureReal_Iio_eq_one_sub (μ := μ), mul_sub, mul_one]
        rw [intervalIntegral.integral_sub (intervalIntegrable_of_abs_le hab hQ hC)
          (intervalIntegrable_mul_measureReal_Ici hab hQ hC)]

/-- The primitive `t ↦ ∫ s in t..b, Q s` is integrable for `μ`.

Proof sketch. For `t ∈ [a, b]` it is `(∫ s in a..b, Q s) - ∫ s in a..t, Q s`
(`integral_right_eq_sub`); so it is `μ`-almost everywhere equal to a constant minus the function
of `integrable_primitive_left` (`Integrable.congr`, `integrable_const`). -/
theorem integrable_primitive_right (hμ : μ (Icc a b) = 1) (hQ : Measurable Q)
    (hC : ∀ s ∈ Icc a b, |Q s| ≤ C) : Integrable (fun t => ∫ s in t..b, Q s) μ := by
  have hae : ∀ᵐ t ∂μ, t ∈ Icc a b := (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ
  refine ((integrable_const (∫ s in a..b, Q s)).sub (integrable_primitive_left hμ hQ hC)).congr ?_
  filter_upwards [hae] with t ht using (integral_right_eq_sub hQ hC ht).symm

end MeasureTheory
