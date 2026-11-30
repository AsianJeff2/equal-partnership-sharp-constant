/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# The expectation of a bounded random variable through its distribution function

For a real random variable `X` on a probability space that is almost surely at most `b`, and a
level `s ≤ b`,

`∫ ω, max s (X ω) ∂μ = b - ∫ u in s..b, μ.real {ω | X ω ≤ u}`.

This is the layer-cake formula for the nonnegative bounded variable `b - max s X`.  It expresses
expectations of maxima through distribution functions alone, without densities.

## Main statements

* `Auctions.integral_max_eq_sub_intervalIntegral_measureReal`: the formula above.
* `Auctions.integral_eq_sub_intervalIntegral_measureReal`: the case `a ≤ X ≤ b` almost surely,
  `∫ ω, X ω ∂μ = b - ∫ u in a..b, μ.real {ω | X ω ≤ u}`.
-/

open MeasureTheory Set

namespace Auctions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The expectation of `max s X`, for a random variable `X ≤ b` almost surely and a level
`s ≤ b`, is `b` minus the integral over `[s, b]` of the distribution function of `X`.

Proof sketch. Let `f ω = b - max s (X ω)`.  It is measurable, and almost surely
`0 ≤ f ω ≤ b - s`, so it is integrable (`MeasureTheory.Integrable.of_bound`) and
`MeasureTheory.Integrable.integral_eq_integral_Ioc_meas_le` gives
`∫ ω, f ω ∂μ = ∫ t in Ioc 0 (b - s), μ.real {ω | t ≤ f ω}`.  For `t ∈ Ioc 0 (b - s)` the set
`{ω | t ≤ f ω}` is `{ω | X ω ≤ b - t}`, because `s ≤ b - t` (`max_le_iff`).  Turn the set
integral into an interval integral (`intervalIntegral.integral_of_le`) and substitute
`u = b - t` with `intervalIntegral.integral_comp_sub_left`.  The left side is
`b - ∫ ω, max s (X ω) ∂μ` by `MeasureTheory.integral_sub` and `MeasureTheory.integral_const`. -/
theorem integral_max_eq_sub_intervalIntegral_measureReal (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {s b : ℝ} (hsb : s ≤ b) (hXb : ∀ᵐ ω ∂μ, X ω ≤ b) :
    ∫ ω, max s (X ω) ∂μ = b - ∫ u in s..b, μ.real {ω | X ω ≤ u} := by
  have hmeas : Measurable fun ω => max s (X ω) := measurable_const.max hX
  have hbound : ∀ᵐ ω ∂μ, ‖max s (X ω)‖ ≤ max |s| |b| := by
    filter_upwards [hXb] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := neg_abs_le s
      have := le_max_left |s| |b|
      have := le_max_left s (X ω)
      linarith
    · have := le_abs_self b
      have := le_max_right |s| |b|
      have := max_le hsb hω
      linarith
  have hint : Integrable (fun ω => max s (X ω)) μ :=
    Integrable.of_bound hmeas.aestronglyMeasurable _ hbound
  have hf : Integrable (fun ω => b - max s (X ω)) μ := (integrable_const b).sub hint
  have hnn : 0 ≤ᵐ[μ] fun ω => b - max s (X ω) := by
    filter_upwards [hXb] with ω hω
    simpa using max_le hsb hω
  have hle : (fun ω => b - max s (X ω)) ≤ᵐ[μ] fun _ => b - s :=
    Filter.Eventually.of_forall fun ω => by simp only; linarith [le_max_left s (X ω)]
  have key := hf.integral_eq_integral_Ioc_meas_le hnn hle
  rw [integral_sub (integrable_const b) hint, integral_const, probReal_univ, one_smul] at key
  have hset : ∫ t in Ioc 0 (b - s), μ.real {ω | t ≤ b - max s (X ω)} =
      ∫ t in Ioc 0 (b - s), μ.real {ω | X ω ≤ b - t} := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    congr 1
    ext ω
    simp only [mem_ofPred_eq]
    have : s ≤ b - t := by linarith [ht.2]
    constructor
    · intro h; linarith [le_max_right s (X ω)]
    · intro h; have := max_le this h; linarith
  rw [hset, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_left (fun u => μ.real {ω | X ω ≤ u}) b] at key
  simp only [sub_sub_cancel, sub_zero] at key
  linarith

/-- The expectation of a random variable with values in `[a, b]` almost surely is `b` minus the
integral over `[a, b]` of its distribution function. -/
theorem integral_eq_sub_intervalIntegral_measureReal (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {a b : ℝ} (hXa : ∀ᵐ ω ∂μ, a ≤ X ω)
    (hXb : ∀ᵐ ω ∂μ, X ω ≤ b) :
    ∫ ω, X ω ∂μ = b - ∫ u in a..b, μ.real {ω | X ω ≤ u} := by
  obtain ⟨ω, h1, h2⟩ := (hXa.and hXb).exists
  rw [← integral_max_eq_sub_intervalIntegral_measureReal μ hX (h1.trans h2) hXb]
  refine integral_congr_ae ?_
  filter_upwards [hXa] with ω hω
  exact (max_eq_right hω).symm

end Auctions
