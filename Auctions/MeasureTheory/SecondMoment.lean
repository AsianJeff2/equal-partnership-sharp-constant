/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Second-moment bounds for a weight in `[0, 1]`, and sums of independent coordinates

Three general facts, independent of economics.

*A weight against a square-integrable variable.*  Let `ρ` take values in `[0, 1]` and let `Z` be
square integrable.  Pointwise, `0 ≤ (D * ρ - Z) ^ 2` and `ρ ^ 2 ≤ ρ` give
`2 * D * (ρ * Z) ≤ D ^ 2 * ρ + Z ^ 2` for every real `D`.  Integrating: if
`D * ∫ ρ ≤ ∫ ρ * Z` for some `D > 0`, then `∫ ρ ≤ (∫ Z ^ 2) / D ^ 2`
(`MeasureTheory.integral_le_integral_sq_div_sq`); and, optimizing over `D`, the Cauchy-Schwarz
inequality `(∫ ρ * Z) ^ 2 ≤ (∫ ρ) * ∫ Z ^ 2`
(`MeasureTheory.sq_integral_mul_le_integral_mul_integral_sq`).  No square roots and no `L²`
norms are needed.

*Sums of functions of independent coordinates.*  On a finite product of probability spaces, the
sum `θ ↦ ∑ i, X i (θ i)` has mean `∑ i, ∫ X i ∂μ i`
(`MeasureTheory.integral_sum_comp_eval_pi`), variance `∑ i, Var[X i; μ i]`
(`ProbabilityTheory.variance_sum_comp_eval_pi`, a pointwise restatement of mathlib's
`ProbabilityTheory.variance_sum_pi`) and, when every `X i` is centred, second moment
`∑ i, ∫ X i ^ 2 ∂μ i` (`MeasureTheory.integral_sq_sum_comp_eval_pi`).

*A one-sided Chebyshev inequality for real measures.*  If `a` is below the mean of a square
integrable `X`, then `μ.real {ω | X ω < a} ≤ Var[X; μ] / (∫ X - a) ^ 2`
(`ProbabilityTheory.measureReal_lt_le_variance_div_sq`).
-/

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

section Weight

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ρ Z : Ω → ℝ}

/-- Integrated form of `2 * x * (ρ * Z) ≤ x ^ 2 * ρ + Z ^ 2`, for a weight `ρ` in `[0, 1]`. -/
private theorem integral_two_mul_le (hρ0 : ∀ ω, 0 ≤ ρ ω) (hρ1 : ∀ ω, ρ ω ≤ 1)
    (hρ : Integrable ρ μ) (hZ : Integrable (fun ω => Z ω ^ 2) μ)
    (hρZ : Integrable (fun ω => ρ ω * Z ω) μ) (x : ℝ) :
    2 * x * ∫ ω, ρ ω * Z ω ∂μ ≤ x ^ 2 * ∫ ω, ρ ω ∂μ + ∫ ω, Z ω ^ 2 ∂μ := by
  have hpt : ∀ ω, 2 * x * (ρ ω * Z ω) ≤ x ^ 2 * ρ ω + Z ω ^ 2 := fun ω => by
    have h1 : 0 ≤ ρ ω - ρ ω ^ 2 := by nlinarith [hρ0 ω, hρ1 ω]
    nlinarith [sq_nonneg (x * ρ ω - Z ω), mul_nonneg (sq_nonneg x) h1]
  have h : ∫ ω, 2 * x * (ρ ω * Z ω) ∂μ ≤ ∫ ω, (x ^ 2 * ρ ω + Z ω ^ 2) ∂μ :=
    integral_mono (hρZ.const_mul (2 * x)) ((hρ.const_mul (x ^ 2)).add hZ) hpt
  rwa [integral_const_mul, integral_add (hρ.const_mul (x ^ 2)) hZ, integral_const_mul] at h

/-- **A bound on the mass of a weight in `[0, 1]`.**  If `D > 0` and
`D * ∫ ρ ≤ ∫ ρ * Z`, then `∫ ρ ≤ (∫ Z ^ 2) / D ^ 2`.

Proof sketch. For every `ω`, `sq_nonneg (D * ρ ω - Z ω)` and `ρ ω ^ 2 ≤ ρ ω` give
`2 * D * (ρ ω * Z ω) ≤ D ^ 2 * ρ ω + Z ω ^ 2` (`nlinarith`).  Integrate with `integral_mono`
(`Integrable.const_mul`, `Integrable.add`), split with `integral_const_mul` and `integral_add`,
insert the hypothesis, and finish with `le_div_iff₀` and `nlinarith`:
`2 * D ^ 2 * ∫ ρ ≤ D ^ 2 * ∫ ρ + ∫ Z ^ 2`. -/
theorem integral_le_integral_sq_div_sq {D : ℝ} (hD : 0 < D) (hρ0 : ∀ ω, 0 ≤ ρ ω)
    (hρ1 : ∀ ω, ρ ω ≤ 1) (hρ : Integrable ρ μ) (hZ : Integrable (fun ω => Z ω ^ 2) μ)
    (hρZ : Integrable (fun ω => ρ ω * Z ω) μ) (h : D * ∫ ω, ρ ω ∂μ ≤ ∫ ω, ρ ω * Z ω ∂μ) :
    ∫ ω, ρ ω ∂μ ≤ (∫ ω, Z ω ^ 2 ∂μ) / D ^ 2 := by
  have h2 := integral_two_mul_le hρ0 hρ1 hρ hZ hρZ D
  have hD2 : 0 < D ^ 2 := by positivity
  rw [le_div_iff₀ hD2]
  nlinarith

/-- **The Cauchy-Schwarz inequality for a weight in `[0, 1]`.**
`(∫ ρ * Z) ^ 2 ≤ (∫ ρ) * ∫ Z ^ 2`.

Proof sketch. For every real `x`, integrating `2 * x * (ρ ω * Z ω) ≤ x ^ 2 * ρ ω + Z ω ^ 2`
(as in `integral_le_integral_sq_div_sq`) gives
`0 ≤ (∫ ρ) * (x * x) + (-2 * ∫ ρ * Z) * x + ∫ Z ^ 2`.  By `discrim_le_zero` the discriminant
`(2 * ∫ ρ * Z) ^ 2 - 4 * (∫ ρ) * ∫ Z ^ 2` is nonpositive (`discrim`, `nlinarith`). -/
theorem sq_integral_mul_le_integral_mul_integral_sq (hρ0 : ∀ ω, 0 ≤ ρ ω) (hρ1 : ∀ ω, ρ ω ≤ 1)
    (hρ : Integrable ρ μ) (hZ : Integrable (fun ω => Z ω ^ 2) μ)
    (hρZ : Integrable (fun ω => ρ ω * Z ω) μ) :
    (∫ ω, ρ ω * Z ω ∂μ) ^ 2 ≤ (∫ ω, ρ ω ∂μ) * ∫ ω, Z ω ^ 2 ∂μ := by
  have hq : ∀ x : ℝ, 0 ≤ (∫ ω, ρ ω ∂μ) * (x * x) + (-2 * ∫ ω, ρ ω * Z ω ∂μ) * x +
      ∫ ω, Z ω ^ 2 ∂μ := fun x => by
    nlinarith [integral_two_mul_le hρ0 hρ1 hρ hZ hρZ x]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith

end Weight

section Pi

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω i → ℝ}

/-- A function of one coordinate is integrable for the product measure when it is integrable
for the law of that coordinate.

Proof sketch. `MeasureTheory.measurePreserving_eval μ i` and
`MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`. -/
theorem integrable_comp_eval_pi {i : ι} (hX : Integrable (X i) (μ i)) :
    Integrable (fun θ : ∀ i, Ω i => X i (θ i)) (Measure.pi μ) := by
  exact (measurePreserving_eval μ i).integrable_comp_of_integrable hX

/-- The mean of a sum of functions of the coordinates.

Proof sketch. `integral_finsetSum` with `integrable_comp_eval_pi`, then
`MeasureTheory.integral_comp_eval` for each term (`(hX i).aestronglyMeasurable`). -/
theorem integral_sum_comp_eval_pi (hX : ∀ i, Integrable (X i) (μ i)) :
    ∫ θ, ∑ i, X i (θ i) ∂Measure.pi μ = ∑ i, ∫ x, X i x ∂μ i := by
  rw [integral_finsetSum _ fun i _ => integrable_comp_eval_pi (hX i)]
  exact Finset.sum_congr rfl fun i _ => integral_comp_eval (hX i).aestronglyMeasurable

/-- A sum of square-integrable functions of the coordinates is square integrable.

Proof sketch. `memLp_finsetSum` with
`(hX i).comp_measurePreserving (measurePreserving_eval μ i)`
(`MeasureTheory.MemLp.comp_measurePreserving`). -/
theorem memLp_sum_comp_eval_pi (hX : ∀ i, MemLp (X i) 2 (μ i)) :
    MemLp (fun θ : ∀ i, Ω i => ∑ i, X i (θ i)) 2 (Measure.pi μ) := by
  exact memLp_finsetSum _ fun i _ => (hX i).comp_measurePreserving (measurePreserving_eval μ i)

end Pi

end MeasureTheory

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω i → ℝ}

/-- **The variance of a sum of functions of independent coordinates** is the sum of the
variances.  This is mathlib's `ProbabilityTheory.variance_sum_pi` with the sum written
pointwise.

Proof sketch. `variance_sum_pi hX` is the statement for `∑ i, fun ω ↦ X i (ω i)`, a sum in the
function space; the two functions are equal by `funext` and `Finset.sum_apply`. -/
theorem variance_sum_comp_eval_pi (hX : ∀ i, MemLp (X i) 2 (μ i)) :
    Var[fun θ : ∀ i, Ω i => ∑ i, X i (θ i); Measure.pi μ] = ∑ i, Var[X i; μ i] := by
  rw [← variance_sum_pi hX]
  congr 1
  funext θ
  simp [Finset.sum_apply]

end ProbabilityTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}

/-- **Chebyshev's inequality below the mean**, for real-valued measures.  If `a` is below the
mean of a square-integrable `X`, the measure of `{X < a}` is at most the variance divided by
the square of the distance from `a` to the mean.

Proof sketch. With `k = ∫ X - a > 0`, `{ω | X ω < a} ⊆ {ω | k ≤ |X ω - ∫ X|}` (`neg_le_abs`,
`linarith`).  Apply `measure_mono` and `ProbabilityTheory.meas_ge_le_variance_div_sq hX`, and
pass to real numbers: `ENNReal.toReal_mono ENNReal.ofReal_ne_top` and `ENNReal.toReal_ofReal`
(`div_nonneg`, `ProbabilityTheory.variance_nonneg`, `sq_nonneg`). -/
theorem measureReal_lt_le_variance_div_sq (hX : MemLp X 2 μ) {a : ℝ}
    (ha : a < ∫ ω, X ω ∂μ) :
    μ.real {ω | X ω < a} ≤ Var[X; μ] / (∫ ω, X ω ∂μ - a) ^ 2 := by
  have hk : 0 < ∫ ω, X ω ∂μ - a := sub_pos.2 ha
  have hsub : {ω | X ω < a} ⊆ {ω | ∫ ω, X ω ∂μ - a ≤ |X ω - ∫ ω, X ω ∂μ|} := fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have := neg_le_abs (X ω - ∫ ω, X ω ∂μ)
    linarith
  have h1 := (measure_mono hsub).trans (meas_ge_le_variance_div_sq hX hk)
  calc μ.real {ω | X ω < a} ≤ (ENNReal.ofReal (Var[X; μ] / (∫ ω, X ω ∂μ - a) ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = _ := ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))

end ProbabilityTheory

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω i → ℝ}

/-- **The second moment of a sum of independent centred variables.**  If every `X i` is square
integrable with mean zero, then `∫ (∑ i, X i (θ i)) ^ 2 = ∑ i, ∫ X i ^ 2`.

Proof sketch. `ProbabilityTheory.variance_sum_comp_eval_pi` gives the variance of the sum.
The sum has mean zero by `integral_sum_comp_eval_pi` (`MemLp.integrable` with `one_le_two`) and
`Finset.sum_eq_zero`, so `ProbabilityTheory.variance_of_integral_eq_zero` turns both sides
into second moments (`MemLp.aestronglyMeasurable`, `AEStronglyMeasurable.aemeasurable`). -/
theorem integral_sq_sum_comp_eval_pi (hX : ∀ i, MemLp (X i) 2 (μ i))
    (h0 : ∀ i, ∫ x, X i x ∂μ i = 0) :
    ∫ θ, (∑ i, X i (θ i)) ^ 2 ∂Measure.pi μ = ∑ i, ∫ x, X i x ^ 2 ∂μ i := by
  have hint : ∀ i, Integrable (X i) (μ i) := fun i => (hX i).integrable one_le_two
  have hmean : ∫ θ, ∑ i, X i (θ i) ∂Measure.pi μ = 0 := by
    rw [integral_sum_comp_eval_pi hint]
    exact Finset.sum_eq_zero fun i _ => h0 i
  have hvar := ProbabilityTheory.variance_sum_comp_eval_pi hX
  rw [variance_of_integral_eq_zero
    (memLp_sum_comp_eval_pi hX).aestronglyMeasurable.aemeasurable hmean] at hvar
  rw [hvar]
  exact Finset.sum_congr rfl fun i _ =>
    variance_of_integral_eq_zero (hX i).aestronglyMeasurable.aemeasurable (h0 i)

end MeasureTheory
