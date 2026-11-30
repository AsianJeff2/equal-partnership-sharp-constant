/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.LawIntegral
import Auctions.Probability.ValueLaw

/-!
# The distribution function of a value law at an atom

For a `ValueLaw` the distribution function `L.cdf u = P(v ≤ u)` may jump.  This file adds the
probability of a valuation strictly below `u`, `L.cdfLeft u = P(v < u)`, which is the left limit
of the distribution function at `u`, and the facts about the two functions that the two-partner
dissolution problem uses: the expectations of the indicators of `{v ≤ m}`, `{v < m}` and
`{m ≤ v}`, right continuity of `L.cdf`, and the left limit.

## Main definitions

* `ValueLaw.cdfLeft`: `u ↦ law (Iio u)`.

## Main statements

* `ValueLaw.integral_ite_le`, `ValueLaw.integral_ite_lt`, `ValueLaw.integral_ite_ge`: the
  expectations of the three indicators are `cdf m`, `cdfLeft m` and `1 - cdfLeft m`.
* `ValueLaw.continuousWithinAt_cdf_Ici`: the distribution function is right continuous.
* `ValueLaw.tendsto_cdf_nhdsLT`: `cdfLeft u` is the left limit of the distribution function at
  `u`.
* `ValueLaw.cdfLeft_eq_cdf`: without atoms the two functions agree.
-/

open MeasureTheory Function Set Filter Topology

namespace Auctions

namespace ValueLaw

variable (L : ValueLaw)

/-- The probability of a valuation strictly below `u`, `u ↦ law (Iio u)`: the left limit of the
distribution function at `u` (`tendsto_cdf_nhdsLT`). -/
noncomputable def cdfLeft (u : ℝ) : ℝ :=
  L.law.real (Iio u)

theorem cdfLeft_nonneg (u : ℝ) : 0 ≤ L.cdfLeft u :=
  measureReal_nonneg

theorem cdfLeft_le_one (u : ℝ) : L.cdfLeft u ≤ 1 :=
  measureReal_le_one

theorem cdfLeft_le_cdf (u : ℝ) : L.cdfLeft u ≤ L.cdf u :=
  measureReal_mono Iio_subset_Iic_self

/-- Below `u` the distribution function is at most its left limit at `u`. -/
theorem cdf_le_cdfLeft {s u : ℝ} (h : s < u) : L.cdf s ≤ L.cdfLeft u :=
  measureReal_mono (Iic_subset_Iio.2 h)

theorem monotone_cdfLeft : Monotone L.cdfLeft := fun _ _ h =>
  measureReal_mono (Iio_subset_Iio h)

/-- Without atoms the probability of a valuation strictly below `u` is the distribution function
at `u`. -/
theorem cdfLeft_eq_cdf [NoAtoms L.law] (u : ℝ) : L.cdfLeft u = L.cdf u :=
  measureReal_congr (Iio_ae_eq_Iic' (L.law_singleton u))

/-! ### Indicators -/

theorem integrable_ite_le (m : ℝ) : Integrable (fun v => if v ≤ m then (1 : ℝ) else 0) L.law :=
  Integrable.of_bound
    (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun v => by split_ifs <;> simp)

theorem integrable_ite_lt (m : ℝ) : Integrable (fun v => if v < m then (1 : ℝ) else 0) L.law :=
  Integrable.of_bound
    (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun v => by split_ifs <;> simp)

theorem integrable_ite_ge (m : ℝ) : Integrable (fun v => if m ≤ v then (1 : ℝ) else 0) L.law :=
  Integrable.of_bound
    (Measurable.ite measurableSet_Ici measurable_const measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun v => by split_ifs <;> simp)

/-- The probability of a valuation at most `m` is the distribution function at `m`.

Proof sketch.  The integrand is `(Iic m).indicator 1`: rewrite it with `Set.indicator_apply`
(`funext`, `simp [Set.indicator_apply]`), then `MeasureTheory.integral_indicator_one`
(`measurableSet_Iic`) gives `L.law.real (Iic m)`, which is `L.cdf m` by definition. -/
theorem integral_ite_le (m : ℝ) :
    ∫ v, (if v ≤ m then (1 : ℝ) else 0) ∂L.law = L.cdf m := by
  have h : (fun v : ℝ => if v ≤ m then (1 : ℝ) else 0) = (Iic m).indicator 1 := by
    funext v; simp [Set.indicator_apply]
  rw [h, integral_indicator_one measurableSet_Iic]
  rfl

/-- The probability of a valuation strictly below `m` is `cdfLeft m`.

Proof sketch.  As `integral_ite_le` with the set `Iio m` (`measurableSet_Iio`); the result is
`L.law.real (Iio m)`, which is `L.cdfLeft m` by definition. -/
theorem integral_ite_lt (m : ℝ) :
    ∫ v, (if v < m then (1 : ℝ) else 0) ∂L.law = L.cdfLeft m := by
  have h : (fun v : ℝ => if v < m then (1 : ℝ) else 0) = (Iio m).indicator 1 := by
    funext v; simp [Set.indicator_apply]
  rw [h, integral_indicator_one measurableSet_Iio]
  rfl

/-- The probability of a valuation at least `m` is `1 - cdfLeft m`.

Proof sketch.  Pointwise `(if m ≤ v then 1 else 0) = 1 - (if v < m then 1 else 0)` (`not_lt`).
Integrate: `MeasureTheory.integral_sub` with `integrable_const` and `integrable_ite_lt`,
`MeasureTheory.integral_const` with `probReal_univ` (the law is a probability measure), and
`integral_ite_lt`. -/
theorem integral_ite_ge (m : ℝ) :
    ∫ v, (if m ≤ v then (1 : ℝ) else 0) ∂L.law = 1 - L.cdfLeft m := by
  have h : (fun v : ℝ => if m ≤ v then (1 : ℝ) else 0) =
      fun v => 1 - (if v < m then (1 : ℝ) else 0) := by
    funext v; by_cases hv : v < m
    · simp [hv, not_le.2 hv]
    · simp [hv, not_lt.1 hv]
  rw [h, integral_sub (integrable_const _) (L.integrable_ite_lt m), integral_const,
    L.integral_ite_lt m]
  simp

/-! ### One-sided limits -/

/-- The distribution function is right continuous. -/
theorem continuousWithinAt_cdf_Ici (u : ℝ) : ContinuousWithinAt L.cdf (Ici u) u := by
  have hfun : L.cdf = ProbabilityTheory.cdf L.law := funext L.cdf_eq_cdf
  rw [hfun]
  exact (ProbabilityTheory.cdf L.law).right_continuous u

/-- `cdfLeft u` is the left limit of the distribution function at `u`.

Proof sketch.  Put `f := ProbabilityTheory.cdf L.law`; `L.cdf = f` by `cdf_eq_cdf`.  By
`Monotone.tendsto_leftLim` (for `f.mono`) the function tends to `Function.leftLim f u` along
`𝓝[<] u`, so it suffices to show `Function.leftLim f u = L.cdfLeft u`.  From
`StieltjesFunction.measure_singleton` and `ProbabilityTheory.measure_cdf`,
`L.law {u} = ENNReal.ofReal (f u - leftLim f u)`, hence `L.law.real {u} = f u - leftLim f u`
(`ENNReal.toReal_ofReal` with `Monotone.leftLim_le`).  Since `Iic u = Iio u ∪ {u}` is a disjoint
union (`Set.Iio_union_right`, `measureReal_union`), `L.cdf u = L.cdfLeft u + L.law.real {u}`.
Combine.  (Alternatively: `Iio u = ⋃ n, Iic (u - 1 / (n + 1))` and continuity of the measure
from below, `MeasureTheory.tendsto_measure_iUnion_atTop`.) -/
theorem tendsto_cdf_nhdsLT (u : ℝ) : Tendsto L.cdf (𝓝[<] u) (𝓝 (L.cdfLeft u)) := by
  have hfun : L.cdf = ProbabilityTheory.cdf L.law := funext L.cdf_eq_cdf
  set f := ProbabilityTheory.cdf L.law
  have hlim : Function.leftLim f u = L.cdfLeft u := by
    have hs : L.law {u} = ENNReal.ofReal (f u - Function.leftLim f u) := by
      rw [← StieltjesFunction.measure_singleton, ProbabilityTheory.measure_cdf]
    have hs' : L.law.real {u} = f u - Function.leftLim f u := by
      rw [Measure.real, hs, ENNReal.toReal_ofReal
        (sub_nonneg.2 (f.mono.leftLim_le le_rfl))]
    have hu : L.cdf u = L.cdfLeft u + L.law.real {u} := by
      rw [ValueLaw.cdf, cdfLeft, ← Iio_union_right,
        measureReal_union (by simp) (measurableSet_singleton u)]
    rw [hfun] at hu
    linarith
  rw [hfun, ← hlim]
  exact f.mono.tendsto_leftLim u

end ValueLaw

/-- A value distribution with a density has no atoms, so the left limit of its distribution
function is the distribution function. -/
@[simp]
theorem ValueDistribution.toValueLaw_cdfLeft (F : ValueDistribution) (u : ℝ) :
    F.toValueLaw.cdfLeft u = F.cdf u :=
  haveI : NoAtoms F.toValueLaw.law := inferInstanceAs (NoAtoms F.law)
  F.toValueLaw.cdfLeft_eq_cdf u

/-- Sanity check: for a point mass at `0` the distribution function jumps from `0` to `1` at
`0`: `cdfLeft 0 = 0` and `cdf 0 = 1`. -/
example :
    let L : ValueLaw := { lo := 0, hi := 0, law := Measure.dirac 0, law_Icc := by simp }
    L.cdfLeft 0 = 0 ∧ L.cdf 0 = 1 := by
  simp [ValueLaw.cdfLeft, ValueLaw.cdf, Measure.real]

end Auctions
