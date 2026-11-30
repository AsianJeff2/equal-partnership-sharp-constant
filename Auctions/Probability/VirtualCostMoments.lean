/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.VirtualMoments

/-!
# Moments of the virtual cost

The mirror of `Auctions.Probability.VirtualMoments` for the virtual cost
`F.virtualCost α v = v + α * F v / f v`: it is bounded on the interval, hence has moments of
every order, and its mean is `F.mean + α * (F.hi - F.mean)`.  With `α = 1` the mean is the top
`F.hi` of the interval, which is Rob's identity `μ + λ = x̄` (1989, p. 320).  The file also
records that the mean of a distribution lies in its interval.

## Main statements

* `ValueDistribution.memLp_virtualCost`, `ValueDistribution.integrable_virtualCost`.
* `ValueDistribution.integral_lowerHazard`: `E[F v / f v] = F.hi - F.mean`.
* `ValueDistribution.integral_virtualCost_one`: `E[v + F v / f v] = F.hi`.
* `ValueDistribution.lo_le_mean`, `ValueDistribution.mean_le_hi`.
-/

open MeasureTheory Set
open scoped ProbabilityTheory ENNReal

namespace Auctions

namespace ValueDistribution

variable (F : ValueDistribution)

/-- The lower hazard term `F v / f v` is bounded.

Proof sketch. As for `exists_abs_upperHazard_le`: by `exists_lowerHazard_eq` every value of
`F.lowerHazard` is attained on the compact interval `Icc F.lo F.hi`, where the continuous
function `F.lowerHazard` (`continuous_lowerHazard`) is bounded
(`isCompact_Icc.exists_bound_of_continuousOn`). -/
theorem exists_abs_lowerHazard_le : ∃ B, ∀ v, |F.lowerHazard v| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (F.continuous_lowerHazard.continuousOn (s := Icc F.lo F.hi))
  refine ⟨B, fun v => ?_⟩
  obtain ⟨u, hu, h⟩ := F.exists_lowerHazard_eq v
  rw [h, ← lowerHazard_of_mem hu, ← Real.norm_eq_abs]
  exact hB u hu

/-- The virtual cost is bounded on the interval.

Proof sketch. With `B` from `exists_abs_lowerHazard_le` take `max |F.lo| |F.hi| + |α| * B`:
`virtualCost_def`, `abs_add_le`, `abs_mul`, `abs_le_max_abs_abs hv.1 hv.2`, as in
`exists_abs_virtualValue_le`. -/
theorem exists_abs_virtualCost_le (α : ℝ) :
    ∃ B, ∀ v ∈ Icc F.lo F.hi, |F.virtualCost α v| ≤ B := by
  obtain ⟨B, hB⟩ := F.exists_abs_lowerHazard_le
  refine ⟨max |F.lo| |F.hi| + |α| * B, fun v hv => ?_⟩
  rw [virtualCost_def]
  calc |v + α * F.lowerHazard v| ≤ |v| + |α * F.lowerHazard v| := abs_add_le _ _
    _ ≤ max |F.lo| |F.hi| + |α| * B := by
      rw [abs_mul]
      gcongr
      · exact abs_le_max_abs_abs hv.1 hv.2
      · exact hB v

theorem measurable_virtualCost (α : ℝ) : Measurable (F.virtualCost α) :=
  (F.continuous_virtualCost.comp (Continuous.prodMk_right α)).measurable

/-- The virtual cost has moments of every order.

Proof sketch. `MemLp.of_bound` with `(F.measurable_virtualCost α).aestronglyMeasurable`, the
bound of `exists_abs_virtualCost_le` and `F.ae_mem_Icc` (`Real.norm_eq_abs`), as in
`memLp_virtualValue`. -/
theorem memLp_virtualCost (α : ℝ) (p : ℝ≥0∞) : MemLp (F.virtualCost α) p F.law := by
  obtain ⟨B, hB⟩ := F.exists_abs_virtualCost_le α
  refine MemLp.of_bound (F.measurable_virtualCost α).aestronglyMeasurable B ?_
  filter_upwards [F.ae_mem_Icc] with v hv
  rw [Real.norm_eq_abs]
  exact hB v hv

theorem integrable_virtualCost (α : ℝ) : Integrable (F.virtualCost α) F.law :=
  memLp_one_iff_integrable.1 (F.memLp_virtualCost α 1)

/-- The lower hazard term is integrable for the law.

Proof sketch. `F.lowerHazard v = F.virtualCost 1 v - v` (`virtualCost_def`, `one_mul`), so
`(F.integrable_virtualCost 1).sub F.integrable_id_law` after `funext`/`congr`. -/
theorem integrable_lowerHazard : Integrable F.lowerHazard F.law := by
  have h : F.lowerHazard = fun v => F.virtualCost 1 v - v := by
    funext v
    rw [virtualCost_def, one_mul, add_sub_cancel_left]
  rw [h]
  exact (F.integrable_virtualCost 1).sub F.integrable_id_law

/-- The expected lower hazard term: `E[F v / f v] = ∫ F = F.hi - F.mean`.

Proof sketch. `integral_mul_cdf` with `h = fun _ => 1` gives
`∫ s in F.lo..F.hi, 1 * F.cdf s = ∫ s, 1 * F.lowerHazard s ∂F.law`; simplify with `one_mul`
and use `mean_eq_sub_integral_cdf` (`linarith`). -/
theorem integral_lowerHazard : ∫ v, F.lowerHazard v ∂F.law = F.hi - F.mean := by
  have h := F.integral_mul_cdf fun _ => 1
  simp only [one_mul] at h
  rw [← h, F.mean_eq_sub_integral_cdf]
  ring

/-- The mean of the virtual cost.

Proof sketch. `virtualCost_def`, `integral_add F.integrable_id_law
(F.integrable_lowerHazard.const_mul α)`, `integral_const_mul`, `integral_lowerHazard`, and
`mean` is `∫ u, u ∂F.law` by definition. -/
theorem integral_virtualCost (α : ℝ) :
    ∫ v, F.virtualCost α v ∂F.law = F.mean + α * (F.hi - F.mean) := by
  simp only [virtualCost_def]
  rw [integral_add F.integrable_id_law (F.integrable_lowerHazard.const_mul α),
    integral_const_mul, integral_lowerHazard]
  rfl

/-- The virtual cost `v + F v / f v` has mean `F.hi` (Rob 1989, p. 320: `μ + λ = x̄`).

Proof sketch. `integral_virtualCost` with `α = 1` and `ring`. -/
theorem integral_virtualCost_one : ∫ v, F.virtualCost 1 v ∂F.law = F.hi := by
  rw [integral_virtualCost]; ring

/-- The mean is at least the bottom of the interval.

Proof sketch. `integral_upperHazard` says `∫ F.upperHazard ∂F.law = F.mean - F.lo`, and the
left side is nonnegative by `integral_nonneg F.upperHazard_nonneg`. -/
theorem lo_le_mean : F.lo ≤ F.mean := by
  have h := F.integral_upperHazard
  have h0 : 0 ≤ ∫ v, F.upperHazard v ∂F.law := integral_nonneg F.upperHazard_nonneg
  linarith

/-- The mean is at most the top of the interval.

Proof sketch. `integral_lowerHazard` says `∫ F.lowerHazard ∂F.law = F.hi - F.mean`, and the
left side is nonnegative by `integral_nonneg F.lowerHazard_nonneg`. -/
theorem mean_le_hi : F.mean ≤ F.hi := by
  have h := F.integral_lowerHazard
  have h0 : 0 ≤ ∫ v, F.lowerHazard v ∂F.law := integral_nonneg F.lowerHazard_nonneg
  linarith

end ValueDistribution

end Auctions
