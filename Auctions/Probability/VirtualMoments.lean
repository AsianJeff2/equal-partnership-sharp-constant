/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.VirtualType

/-!
# Moments of the virtual value

Let `F : ValueDistribution` have distribution function `F` and density `f` on `[lo, hi]`.  The
virtual value `ψ v = v - (1 - F v) / f v` (`F.virtualValue 1`) is bounded on the interval, so it
has moments of every order, and its mean is the lowest valuation:

`E[ψ(v)] = lo`.

Indeed `E[(1 - F v) / f v] = ∫_lo^hi (1 - F) = E[v] - lo` by the library's
`integral_mul_one_sub_cdf` and `mean_eq_sub_integral_cdf`; no integration by parts is needed
here.  In an optimal auction or a public-good problem this says that the expected virtual value
of an agent, the most a designer can collect per unit of allocation probability from an agent
who is always served, is the value of the lowest type.

## Main statements

* `ValueDistribution.exists_abs_upperHazard_le`: the upper hazard term is bounded.
* `ValueDistribution.memLp_virtualValue`: the virtual value is in every `L^p` of the law.
* `ValueDistribution.integral_upperHazard`: `E[(1 - F v) / f v] = E[v] - lo`.
* `ValueDistribution.integral_virtualValue`: `E[v - α (1 - F v) / f v] = E[v] - α (E[v] - lo)`.
* `ValueDistribution.integral_virtualValue_one`: `E[ψ(v)] = lo`.
* `ValueDistribution.variance_virtualValue_one`: `Var[ψ(v)] = E[(ψ(v) - lo) ^ 2]`.
-/

open MeasureTheory Set
open scoped ProbabilityTheory ENNReal

namespace Auctions

namespace ValueDistribution

variable (F : ValueDistribution)

/-- The upper hazard term `(1 - cdf) / pdf` is bounded.

Proof sketch. The image of the compact `Icc F.lo F.hi` under the continuous `F.upperHazard`
is compact (`IsCompact.image_of_continuousOn`, `F.continuous_upperHazard.continuousOn`), hence
bounded: `IsCompact.isBounded`, `Bornology.IsBounded.exists_norm_le`.  Every value of
`F.upperHazard` is attained on the interval: `F.exists_upperHazard_eq v` and
`upperHazard_of_mem`.  `Real.norm_eq_abs`. -/
theorem exists_abs_upperHazard_le : ∃ B, ∀ v, |F.upperHazard v| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (F.continuous_upperHazard.continuousOn (s := Icc F.lo F.hi))
  refine ⟨B, fun v => ?_⟩
  obtain ⟨u, hu, h⟩ := F.exists_upperHazard_eq v
  rw [h, ← upperHazard_of_mem hu, ← Real.norm_eq_abs]
  exact hB u hu

/-- The virtual value is bounded on the interval of valuations.

Proof sketch. With `B` from `exists_abs_upperHazard_le` take `max |F.lo| |F.hi| + |α| * B`:
`virtualValue_def`, `abs_sub` (the triangle inequality for a difference), `abs_mul`,
`abs_le_max_abs_abs hv.1 hv.2` and `mul_le_mul_of_nonneg_left`. -/
theorem exists_abs_virtualValue_le (α : ℝ) :
    ∃ B, ∀ v ∈ Icc F.lo F.hi, |F.virtualValue α v| ≤ B := by
  obtain ⟨B, hB⟩ := F.exists_abs_upperHazard_le
  refine ⟨max |F.lo| |F.hi| + |α| * B, fun v hv => ?_⟩
  rw [virtualValue_def]
  calc |v - α * F.upperHazard v| ≤ |v| + |α * F.upperHazard v| := abs_sub _ _
    _ ≤ max |F.lo| |F.hi| + |α| * B := by
      rw [abs_mul]
      gcongr
      · exact abs_le_max_abs_abs hv.1 hv.2
      · exact hB v

theorem measurable_virtualValue (α : ℝ) : Measurable (F.virtualValue α) :=
  (F.continuous_virtualValue.comp (Continuous.prodMk_right α)).measurable

/-- The valuation has moments of every order.

Proof sketch. `MemLp.of_bound` with `measurable_id.aestronglyMeasurable`, the bound
`max |F.lo| |F.hi|` and `F.ae_mem_Icc` (`abs_le_max_abs_abs`, `Real.norm_eq_abs`). -/
theorem memLp_id_law (p : ℝ≥0∞) : MemLp (fun v : ℝ => v) p F.law := by
  refine MemLp.of_bound measurable_id.aestronglyMeasurable (max |F.lo| |F.hi|) ?_
  filter_upwards [F.ae_mem_Icc] with v hv
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs hv.1 hv.2

theorem integrable_id_law : Integrable (fun v : ℝ => v) F.law :=
  memLp_one_iff_integrable.1 (F.memLp_id_law 1)

/-- The upper hazard term is integrable for the law.

Proof sketch. `Integrable.of_bound` with `F.continuous_upperHazard.measurable` and the bound
of `exists_abs_upperHazard_le` (`Filter.Eventually.of_forall`, `Real.norm_eq_abs`). -/
theorem integrable_upperHazard : Integrable F.upperHazard F.law := by
  obtain ⟨B, hB⟩ := F.exists_abs_upperHazard_le
  exact Integrable.of_bound F.continuous_upperHazard.measurable.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun v => (Real.norm_eq_abs _).trans_le (hB v))

/-- The virtual value has moments of every order.

Proof sketch. `MemLp.of_bound` with `(F.measurable_virtualValue α).aestronglyMeasurable`, the
bound of `exists_abs_virtualValue_le α` and `F.ae_mem_Icc` (`Filter.Eventually.mono`,
`Real.norm_eq_abs`). -/
theorem memLp_virtualValue (α : ℝ) (p : ℝ≥0∞) : MemLp (F.virtualValue α) p F.law := by
  obtain ⟨B, hB⟩ := F.exists_abs_virtualValue_le α
  refine MemLp.of_bound (F.measurable_virtualValue α).aestronglyMeasurable B ?_
  filter_upwards [F.ae_mem_Icc] with v hv
  rw [Real.norm_eq_abs]
  exact hB v hv

theorem integrable_virtualValue (α : ℝ) : Integrable (F.virtualValue α) F.law :=
  memLp_one_iff_integrable.1 (F.memLp_virtualValue α 1)

/-- **The expected upper hazard term** is the mean minus the lowest valuation:
`E[(1 - F v) / f v] = ∫_lo^hi (1 - F) = E[v] - lo`.

Proof sketch. `F.integral_mul_one_sub_cdf fun _ => 1` (with `one_mul`) gives
`∫ s in F.lo..F.hi, (1 - F.cdf s) = ∫ s, F.upperHazard s ∂F.law`.  Split the left side with
`intervalIntegral.integral_sub` (`intervalIntegrable_const`; `F.continuousOn_cdf` on
`uIcc F.lo F.hi = Icc F.lo F.hi` gives `ContinuousOn.intervalIntegrable`),
`intervalIntegral.integral_const`, `smul_eq_mul`, and conclude with
`F.mean_eq_sub_integral_cdf` by `linarith`. -/
theorem integral_upperHazard : ∫ v, F.upperHazard v ∂F.law = F.mean - F.lo := by
  have h := F.integral_mul_one_sub_cdf fun _ => 1
  simp only [one_mul] at h
  have hc : ContinuousOn F.cdf (uIcc F.lo F.hi) := by
    rw [uIcc_of_le F.lo_le_hi]; exact F.continuousOn_cdf
  rw [← h, intervalIntegral.integral_sub intervalIntegrable_const hc.intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, F.mean_eq_sub_integral_cdf]
  ring

/-- The expected virtual value: `E[v - α (1 - F v) / f v] = E[v] - α (E[v] - lo)`.

Proof sketch. `virtualValue_def` under the integral (`simp only`), then `integral_sub`
(`integrable_id_law`, `F.integrable_upperHazard.const_mul α`), `integral_const_mul`,
`integral_upperHazard`, and `mean` unfolds to `∫ u, u ∂F.law` by `rfl`. -/
theorem integral_virtualValue (α : ℝ) :
    ∫ v, F.virtualValue α v ∂F.law = F.mean - α * (F.mean - F.lo) := by
  simp only [virtualValue_def]
  rw [integral_sub F.integrable_id_law (F.integrable_upperHazard.const_mul α),
    integral_const_mul, integral_upperHazard]
  rfl

/-- **The expected virtual value is the lowest valuation**: `E[v - (1 - F v) / f v] = lo`. -/
theorem integral_virtualValue_one : ∫ v, F.virtualValue 1 v ∂F.law = F.lo := by
  rw [integral_virtualValue]; ring

/-- The virtual value centred at the lowest valuation has mean zero. -/
theorem integral_virtualValue_one_sub_lo : ∫ v, (F.virtualValue 1 v - F.lo) ∂F.law = 0 := by
  rw [integral_sub (F.integrable_virtualValue 1) (integrable_const _), integral_virtualValue_one,
    integral_const, probReal_univ, one_smul, sub_self]

/-- The virtual value centred at the lowest valuation is square integrable. -/
theorem memLp_virtualValue_one_sub_lo :
    MemLp (fun v => F.virtualValue 1 v - F.lo) 2 F.law :=
  (F.memLp_virtualValue 1 2).sub (memLp_const _)

/-- **The variance of the virtual value** is its second moment about the lowest valuation.

Proof sketch. `ProbabilityTheory.variance_eq_integral`
(`(F.measurable_virtualValue 1).aemeasurable`) and `integral_virtualValue_one`. -/
theorem variance_virtualValue_one :
    Var[F.virtualValue 1; F.law] = ∫ v, (F.virtualValue 1 v - F.lo) ^ 2 ∂F.law := by
  rw [ProbabilityTheory.variance_eq_integral (F.measurable_virtualValue 1).aemeasurable,
    integral_virtualValue_one]

end ValueDistribution

end Auctions
