/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.MeasureTheory.SecondMoment

/-!
# One-sided Chebyshev bounds, and sums of independent variables with bounded variances

`Auctions.MeasureTheory.SecondMoment` has Chebyshev's inequality for the event `{X < a}` below
the mean.  This file adds the closed events `{X ≤ a}` below the mean and `{a ≤ X}` above it,
and the form used for large economies: for independent `Y i` under a product measure, with
variances at most `s` and a sum of means at distance at least `card ι * δ` from `a`, the
probability that the sum is on the other side of `a` is at most `s / (card ι * δ ^ 2)`.
Nothing but the variance bound is uniform: no bound on the means or on the supports is used.

## Main statements

* `ProbabilityTheory.measureReal_le_le_variance_div_sq`,
  `ProbabilityTheory.measureReal_ge_le_variance_div_sq`: Chebyshev below and above the mean.
* `ProbabilityTheory.measureReal_sum_le_le_of_variance_le`,
  `ProbabilityTheory.measureReal_sum_ge_le_of_variance_le`: the two tails of a sum of
  independent variables with variances at most `s`.
-/

open MeasureTheory

namespace ProbabilityTheory

section OneSided

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}

/-- **Chebyshev's inequality below the mean**, closed event.  If `a` is below the mean of a
square-integrable `X`, the measure of `{X ≤ a}` is at most the variance divided by the square
of the distance from `a` to the mean.

Proof sketch. As `measureReal_lt_le_variance_div_sq`: with `k = ∫ X - a > 0`,
`{ω | X ω ≤ a} ⊆ {ω | k ≤ |X ω - ∫ X|}` (`neg_le_abs`), then `measure_mono`,
`ProbabilityTheory.meas_ge_le_variance_div_sq` and `ENNReal.toReal_mono`. -/
theorem measureReal_le_le_variance_div_sq (hX : MemLp X 2 μ) {a : ℝ}
    (ha : a < ∫ ω, X ω ∂μ) :
    μ.real {ω | X ω ≤ a} ≤ Var[X; μ] / (∫ ω, X ω ∂μ - a) ^ 2 := by
  have hk : 0 < ∫ ω, X ω ∂μ - a := sub_pos.2 ha
  have hsub : {ω | X ω ≤ a} ⊆ {ω | ∫ ω, X ω ∂μ - a ≤ |X ω - ∫ ω, X ω ∂μ|} := fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have := neg_le_abs (X ω - ∫ ω, X ω ∂μ)
    linarith
  have h1 := (measure_mono hsub).trans (meas_ge_le_variance_div_sq hX hk)
  calc μ.real {ω | X ω ≤ a} ≤ (ENNReal.ofReal (Var[X; μ] / (∫ ω, X ω ∂μ - a) ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = _ := ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))

/-- **Chebyshev's inequality above the mean**, closed event.  If `a` is above the mean of a
square-integrable `X`, the measure of `{a ≤ X}` is at most the variance divided by the square
of the distance from `a` to the mean.

Proof sketch. With `k = a - ∫ X > 0`, `{ω | a ≤ X ω} ⊆ {ω | k ≤ |X ω - ∫ X|}`
(`le_abs_self`), then `measure_mono`, `ProbabilityTheory.meas_ge_le_variance_div_sq` and
`ENNReal.toReal_mono`. -/
theorem measureReal_ge_le_variance_div_sq (hX : MemLp X 2 μ) {a : ℝ}
    (ha : ∫ ω, X ω ∂μ < a) :
    μ.real {ω | a ≤ X ω} ≤ Var[X; μ] / (a - ∫ ω, X ω ∂μ) ^ 2 := by
  have hk : 0 < a - ∫ ω, X ω ∂μ := sub_pos.2 ha
  have hsub : {ω | a ≤ X ω} ⊆ {ω | a - ∫ ω, X ω ∂μ ≤ |X ω - ∫ ω, X ω ∂μ|} := fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have := le_abs_self (X ω - ∫ ω, X ω ∂μ)
    linarith
  have h1 := (measure_mono hsub).trans (meas_ge_le_variance_div_sq hX hk)
  calc μ.real {ω | a ≤ X ω} ≤ (ENNReal.ofReal (Var[X; μ] / (a - ∫ ω, X ω ∂μ) ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = _ := ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))

end OneSided

section Pi

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {ν : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (ν i)] {Y : ∀ i, Ω i → ℝ}

omit [∀ i, IsProbabilityMeasure (ν i)] in
/-- A ratio estimate shared by the two tails: if the variances are at most `s` and
`card ι * δ ≤ D`, then `(∑ i, Var (Y i)) / D ^ 2 ≤ s / (card ι * δ ^ 2)`.

Proof sketch. `∑ Var ≤ card ι * s` (`Finset.sum_le_card_nsmul`) and
`(card ι * δ) ^ 2 ≤ D ^ 2` (`pow_le_pow_left₀`); then `div_le_div_of_nonneg_left`, `gcongr`
and `field_simp`. -/
theorem sum_variance_div_sq_le [Nonempty ι] {D s δ : ℝ} (hs : ∀ i, Var[Y i; ν i] ≤ s)
    (hδ : 0 < δ) (hD : Fintype.card ι * δ ≤ D) :
    (∑ i, Var[Y i; ν i]) / D ^ 2 ≤ s / (Fintype.card ι * δ ^ 2) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hS0 : 0 ≤ ∑ i, Var[Y i; ν i] := Finset.sum_nonneg fun i _ => variance_nonneg _ _
  have hSV : ∑ i, Var[Y i; ν i] ≤ Fintype.card ι * s := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => Var[Y i; ν i]) s fun i _ => hs i
    simpa [nsmul_eq_mul] using this
  have hsq : (Fintype.card ι * δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (mul_pos hN hδ).le hD 2
  calc (∑ i, Var[Y i; ν i]) / D ^ 2
      ≤ (∑ i, Var[Y i; ν i]) / (Fintype.card ι * δ) ^ 2 :=
        div_le_div_of_nonneg_left hS0 (pow_pos (mul_pos hN hδ) 2) hsq
    _ ≤ (Fintype.card ι * s) / (Fintype.card ι * δ) ^ 2 := by gcongr
    _ = s / (Fintype.card ι * δ ^ 2) := by field_simp

/-- **The lower tail of a sum of independent variables.**  Under a product of probability
measures, if every `Y i` has variance at most `s` and the sum of the means exceeds `a` by at
least `card ι * δ`, the probability that `∑ i, Y i (θ i) ≤ a` is at most
`s / (card ι * δ ^ 2)`.

Proof sketch. `measureReal_le_le_variance_div_sq` for the sum
(`MeasureTheory.memLp_sum_comp_eval_pi`), whose mean is the sum of the means
(`MeasureTheory.integral_sum_comp_eval_pi`) and whose variance is the sum of the variances
(`variance_sum_comp_eval_pi`); then `sum_variance_div_sq_le`. -/
theorem measureReal_sum_le_le_of_variance_le [Nonempty ι] {a s δ : ℝ}
    (hY : ∀ i, MemLp (Y i) 2 (ν i)) (hs : ∀ i, Var[Y i; ν i] ≤ s) (hδ : 0 < δ)
    (hgap : Fintype.card ι * δ ≤ ∑ i, ∫ x, Y i x ∂ν i - a) :
    (Measure.pi ν).real {θ | ∑ i, Y i (θ i) ≤ a} ≤ s / (Fintype.card ι * δ ^ 2) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hD : 0 < ∑ i, ∫ x, Y i x ∂ν i - a := lt_of_lt_of_le (mul_pos hN hδ) hgap
  have hmean := MeasureTheory.integral_sum_comp_eval_pi (μ := ν) (X := Y)
    fun i => (hY i).integrable one_le_two
  have h := measureReal_le_le_variance_div_sq (MeasureTheory.memLp_sum_comp_eval_pi hY)
    (a := a) (by rw [hmean]; exact sub_pos.1 hD)
  rw [variance_sum_comp_eval_pi hY, hmean] at h
  exact h.trans (sum_variance_div_sq_le hs hδ hgap)

/-- **The upper tail of a sum of independent variables.**  Under a product of probability
measures, if every `Y i` has variance at most `s` and `a` exceeds the sum of the means by at
least `card ι * δ`, the probability that `a ≤ ∑ i, Y i (θ i)` is at most
`s / (card ι * δ ^ 2)`.

Proof sketch. As `measureReal_sum_le_le_of_variance_le`, with
`measureReal_ge_le_variance_div_sq`. -/
theorem measureReal_sum_ge_le_of_variance_le [Nonempty ι] {a s δ : ℝ}
    (hY : ∀ i, MemLp (Y i) 2 (ν i)) (hs : ∀ i, Var[Y i; ν i] ≤ s) (hδ : 0 < δ)
    (hgap : Fintype.card ι * δ ≤ a - ∑ i, ∫ x, Y i x ∂ν i) :
    (Measure.pi ν).real {θ | a ≤ ∑ i, Y i (θ i)} ≤ s / (Fintype.card ι * δ ^ 2) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hD : 0 < a - ∑ i, ∫ x, Y i x ∂ν i := lt_of_lt_of_le (mul_pos hN hδ) hgap
  have hmean := MeasureTheory.integral_sum_comp_eval_pi (μ := ν) (X := Y)
    fun i => (hY i).integrable one_le_two
  have h := measureReal_ge_le_variance_div_sq (MeasureTheory.memLp_sum_comp_eval_pi hY)
    (a := a) (by rw [hmean]; exact sub_pos.1 hD)
  rw [variance_sum_comp_eval_pi hY, hmean] at h
  exact h.trans (sum_variance_div_sq_le hs hδ hgap)

end Pi

end ProbabilityTheory
