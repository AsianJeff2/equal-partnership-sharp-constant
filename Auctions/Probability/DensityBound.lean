/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.VirtualMoments

/-!
# Distributions whose density is bounded below

Condition (ii) of Theorem 2 of Mailath and Postlewaite (1990, p. 357) asks that the densities
be bounded below by a constant `κ > 0` on their intervals.  This file turns that condition
into the hypotheses of the library's theorems on public goods: for `κ ≤ F.pdf` on
`[F.lo, F.hi]`,

* the interval has length at most `1 / κ`;
* the virtual value `ψ v = v - (1 - F v) / f v` stays within `1 / κ` of its mean `F.lo`, so
  its variance is at most `1 / κ ^ 2`;
* the value itself has variance at most `1 / (4 * κ ^ 2)`.

No monotonicity of the virtual value and no common bound on the values is used (conditions
(i) and (iii) of that theorem).  The constant `1 / κ ^ 2` is not sharp: the uniform
distribution on `[0, 1 / κ]` has `Var ψ = 1 / (3 * κ ^ 2)`.

## Main statements

* `ValueDistribution.mul_sub_lo_le_cdf`: `κ * (v - F.lo) ≤ F.cdf v`.
* `ValueDistribution.hi_sub_lo_le_of_le_pdf`: `F.hi - F.lo ≤ 1 / κ`.
* `ValueDistribution.abs_virtualValue_one_sub_lo_le`: `|ψ v - F.lo| ≤ 1 / κ` on the interval.
* `ValueDistribution.variance_virtualValue_one_le_of_le_pdf`: `Var ψ ≤ 1 / κ ^ 2`.
* `ValueDistribution.variance_id_le`, `ValueDistribution.variance_id_le_of_le_pdf`: the
  variance of the value is at most `((F.hi - F.lo) / 2) ^ 2`, hence at most `1 / (4 * κ ^ 2)`.
-/

open MeasureTheory Set
open scoped ProbabilityTheory

namespace Auctions

namespace ValueDistribution

variable (F : ValueDistribution) {κ : ℝ}

/-- If the density is at least `κ` on the interval, the distribution function grows at least
at the rate `κ`.

Proof sketch. `cdf_eq_integral` writes `F.cdf v` as `∫ x in F.lo..v, F.pdf x`, and
`κ * (v - F.lo)` is the integral of the constant `κ` (`intervalIntegral.integral_const`);
compare with `intervalIntegral.integral_mono_on`. -/
theorem mul_sub_lo_le_cdf (h : ∀ v ∈ Icc F.lo F.hi, κ ≤ F.pdf v) {v : ℝ}
    (hv : v ∈ Icc F.lo F.hi) : κ * (v - F.lo) ≤ F.cdf v := by
  rw [F.cdf_eq_integral hv]
  have h1 : ∫ _x in F.lo..v, κ = κ * (v - F.lo) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [← h1]
  refine intervalIntegral.integral_mono_on hv.1 intervalIntegrable_const
    (F.intervalIntegrable_pdf F.lo_mem_Icc hv) fun x hx => h x ⟨hx.1, hx.2.trans hv.2⟩

/-- If the density is at least `κ > 0` on the interval, the interval has length at most
`1 / κ`.

Proof sketch. `mul_sub_lo_le_cdf` at `v = F.hi` (`F.hi_mem_Icc`) and `cdf_hi` give
`κ * (F.hi - F.lo) ≤ 1`; divide with `le_div_iff₀'`. -/
theorem hi_sub_lo_le_of_le_pdf (hκ : 0 < κ) (h : ∀ v ∈ Icc F.lo F.hi, κ ≤ F.pdf v) :
    F.hi - F.lo ≤ 1 / κ := by
  have h1 := F.mul_sub_lo_le_cdf h F.hi_mem_Icc
  rw [F.cdf_hi] at h1
  rw [le_div_iff₀' hκ]
  exact h1

/-- If the density is at least `κ > 0` on the interval, the virtual value
`v - (1 - F v) / f v` is within `1 / κ` of the lowest value, at every value of the interval:
`-(1 - F v) / κ ≤ ψ v - F.lo ≤ F v / κ`.

Proof sketch. `v - F.lo ≤ F.cdf v / κ` by `mul_sub_lo_le_cdf`, and
`0 ≤ F.upperHazard v ≤ (1 - F.cdf v) / κ` by `upperHazard_nonneg`, `upperHazard_of_mem` and
`div_le_div_of_nonneg_left`; both bounds are at most `1 / κ` since `0 ≤ F.cdf v ≤ 1`. -/
theorem abs_virtualValue_one_sub_lo_le (hκ : 0 < κ) (h : ∀ v ∈ Icc F.lo F.hi, κ ≤ F.pdf v)
    {v : ℝ} (hv : v ∈ Icc F.lo F.hi) : |F.virtualValue 1 v - F.lo| ≤ 1 / κ := by
  have h1 := F.mul_sub_lo_le_cdf h hv
  have h0 : 0 ≤ F.upperHazard v := F.upperHazard_nonneg v
  have hc1 : F.cdf v ≤ 1 := F.cdf_le_one v
  have hc0 : 0 ≤ F.cdf v := F.cdf_nonneg v
  have h2 : F.upperHazard v ≤ (1 - F.cdf v) / κ := by
    rw [F.upperHazard_of_mem hv]
    exact div_le_div_of_nonneg_left (by linarith) hκ (h v hv)
  have h3 : v - F.lo ≤ F.cdf v / κ := by
    rw [le_div_iff₀ hκ]; linarith
  have h4 : (1 - F.cdf v) / κ ≤ 1 / κ := by gcongr; linarith
  have h5 : F.cdf v / κ ≤ 1 / κ := by gcongr
  rw [virtualValue_def, one_mul, abs_le]
  constructor <;> linarith [hv.1]

/-- **Condition (ii) of Mailath and Postlewaite gives the variance bound.**  If the density is
at least `κ > 0` on the interval, the variance of the virtual value `v - (1 - F v) / f v` is at
most `1 / κ ^ 2`.  Neither monotonicity of the virtual value nor a bound on the values is
needed.

Proof sketch. `variance_virtualValue_one` writes the variance as `∫ (ψ v - F.lo) ^ 2 ∂F.law`;
the integrand is at most `1 / κ ^ 2` on the interval by `abs_virtualValue_one_sub_lo_le`
(`sq_abs`), so `integral_mono_ae` with `ae_mem_Icc` and `integral_const` conclude. -/
theorem variance_virtualValue_one_le_of_le_pdf (hκ : 0 < κ)
    (h : ∀ v ∈ Icc F.lo F.hi, κ ≤ F.pdf v) : Var[F.virtualValue 1; F.law] ≤ 1 / κ ^ 2 := by
  rw [F.variance_virtualValue_one]
  have hb : ∀ᵐ v ∂F.law, (F.virtualValue 1 v - F.lo) ^ 2 ≤ 1 / κ ^ 2 := by
    filter_upwards [F.ae_mem_Icc] with v hv
    have := F.abs_virtualValue_one_sub_lo_le hκ h hv
    rw [← one_div_pow, ← sq_abs]
    gcongr
  calc ∫ v, (F.virtualValue 1 v - F.lo) ^ 2 ∂F.law ≤ ∫ _v, 1 / κ ^ 2 ∂F.law :=
        integral_mono_ae F.memLp_virtualValue_one_sub_lo.integrable_sq (integrable_const _) hb
    _ = 1 / κ ^ 2 := by simp

/-- The variance of a value is at most the square of half the length of its interval
(Popoviciu's inequality, `ProbabilityTheory.variance_le_sq_of_bounded`). -/
theorem variance_id_le : Var[fun v : ℝ => v; F.law] ≤ ((F.hi - F.lo) / 2) ^ 2 :=
  ProbabilityTheory.variance_le_sq_of_bounded F.ae_mem_Icc measurable_id.aemeasurable

/-- If the density is at least `κ > 0` on the interval, the variance of the value is at most
`1 / (4 * κ ^ 2)`.

Proof sketch. `variance_id_le`, then `(F.hi - F.lo) / 2 ≤ 1 / κ / 2` by
`hi_sub_lo_le_of_le_pdf`, squared with `pow_le_pow_left₀` (the left side is nonnegative by
`F.lo_le_hi`); finally `(1 / κ / 2) ^ 2 = 1 / (4 * κ ^ 2)` by `field_simp`/`ring`. -/
theorem variance_id_le_of_le_pdf (hκ : 0 < κ) (h : ∀ v ∈ Icc F.lo F.hi, κ ≤ F.pdf v) :
    Var[fun v : ℝ => v; F.law] ≤ 1 / (4 * κ ^ 2) := by
  refine F.variance_id_le.trans ?_
  have h0 : 0 ≤ (F.hi - F.lo) / 2 := div_nonneg (sub_nonneg.2 F.lo_le_hi) zero_le_two
  have h1 : (F.hi - F.lo) / 2 ≤ 1 / κ / 2 := by
    gcongr
    exact F.hi_sub_lo_le_of_le_pdf hκ h
  calc ((F.hi - F.lo) / 2) ^ 2 ≤ (1 / κ / 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 1 / (4 * κ ^ 2) := by field_simp; ring

end ValueDistribution

end Auctions
