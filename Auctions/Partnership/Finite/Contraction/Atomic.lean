/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Finitely supported measures on the line

`atomicMeasure s c x` is the measure with the atoms `x i`, `i ∈ s`, of masses `c i ≥ 0`.  Every
real function is integrable for it and its integral is the finite sum `∑ i ∈ s, c i * f (x i)`
(`integral_atomicMeasure`).  `exists_measure_of_atoms` packages the form used for the mixing
measures of this folder: a probability measure on `[0, 1]` with an atom at `0`, an atom at `1`
and finitely many further atoms.
-/

open MeasureTheory Set

namespace Auctions

namespace FinPartnership

variable {ι : Type*}

/-- The measure with atoms `x i` of mass `c i` (read as `0` if negative), `i ∈ s`. -/
noncomputable def atomicMeasure (s : Finset ι) (c x : ι → ℝ) : Measure ℝ :=
  ∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (x i)

/-- Every real function is integrable for a finitely supported measure.

Proof sketch.  `Finset.induction_on`: for the empty set `integrable_zero_measure`; for
`insert i s`, `Finset.sum_insert` and `Integrable.add_measure`, with
`(integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top` for the new atom. -/
theorem integrable_atomicMeasure (s : Finset ι) (c x : ι → ℝ) (f : ℝ → ℝ) :
    Integrable f (atomicMeasure s c x) := by
  sorry

/-- The integral for a finitely supported measure is the weighted sum of the values at the
atoms.

Proof sketch.  `Finset.induction_on`: `integral_zero_measure` for the empty set; for
`insert i s`, `Finset.sum_insert` on both sides, `integral_add_measure` (integrability as in
`integrable_atomicMeasure`), `integral_smul_measure`, `integral_dirac`,
`ENNReal.toReal_ofReal (hc i _)` and `smul_eq_mul`. -/
theorem integral_atomicMeasure (s : Finset ι) (c x : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (f : ℝ → ℝ) : ∫ t, f t ∂atomicMeasure s c x = ∑ i ∈ s, c i * f (x i) := by
  sorry

/-- The total mass of a finitely supported measure with nonnegative masses.

Proof sketch.  `Measure.coe_finset_sum`, `Finset.sum_apply`, `Measure.smul_apply`,
`measure_univ` for each Dirac measure, and `ENNReal.ofReal_sum_of_nonneg hc`. -/
theorem atomicMeasure_univ (s : Finset ι) (c x : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    atomicMeasure s c x univ = ENNReal.ofReal (∑ i ∈ s, c i) := by
  sorry

/-- A finitely supported measure gives no mass to the complement of a measurable set that
contains its atoms.

Proof sketch.  `Measure.coe_finset_sum`, `Finset.sum_apply`; each term is
`ENNReal.ofReal (c i) * Measure.dirac (x i) Sᶜ`, and `Measure.dirac_apply' _ hS.compl` with
`Set.indicator_of_notMem` (as `x i ∈ S`) makes it zero; `Finset.sum_eq_zero`. -/
theorem atomicMeasure_compl_eq_zero (s : Finset ι) (c x : ι → ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (hx : ∀ i ∈ s, x i ∈ S) : atomicMeasure s c x Sᶜ = 0 := by
  sorry

/-- A probability measure on `[0, 1]` with an atom of mass `c₀` at `0`, an atom of mass `c₁`
at `1` and the atoms `x i` of masses `c i`, `i ∈ s`; integrals are finite sums.

Proof sketch.  `ρ = ENNReal.ofReal c₀ • dirac 0 + ENNReal.ofReal c₁ • dirac 1 +
atomicMeasure s c x`.  Total mass: `Measure.add_apply`, `Measure.smul_apply`, `measure_univ`,
`atomicMeasure_univ`, `← ENNReal.ofReal_add`, and `h1`.  Complement of `[0, 1]`:
`Measure.dirac_apply'` for the two atoms and `atomicMeasure_compl_eq_zero measurableSet_Icc hx`.
Integrals: `integral_add_measure` twice (integrability from `integrable_dirac`,
`Integrable.smul_measure`, `Integrable.add_measure`, `integrable_atomicMeasure`),
`integral_smul_measure`, `integral_dirac`, `ENNReal.toReal_ofReal`, `integral_atomicMeasure`. -/
theorem exists_measure_of_atoms (s : Finset ι) (c x : ι → ℝ) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc₁ : 0 ≤ c₁) (hc : ∀ i ∈ s, 0 ≤ c i) (h1 : c₀ + c₁ + ∑ i ∈ s, c i = 1)
    (hx : ∀ i ∈ s, x i ∈ Icc (0 : ℝ) 1) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ f : ℝ → ℝ, ∫ t, f t ∂ρ = c₀ * f 0 + c₁ * f 1 + ∑ i ∈ s, c i * f (x i) := by
  sorry

/-! ### Sanity checks -/

/-- With no atoms the measure is zero. -/
example (c x : ι → ℝ) : atomicMeasure (∅ : Finset ι) c x = 0 := by
  simp [atomicMeasure]

/-- One atom of mass one is the Dirac measure. -/
example (a : ℝ) : atomicMeasure ({0} : Finset ℕ) (fun _ => 1) (fun _ => a) = Measure.dirac a := by
  simp [atomicMeasure]

end FinPartnership

end Auctions
