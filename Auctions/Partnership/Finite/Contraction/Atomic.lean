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
(`integral_atomicMeasure`).  The proofs are inductions on `s` whose step adds one atom to a
measure (`integrable_smul_dirac_add`, `integral_smul_dirac_add`, `smul_dirac_add_univ`,
`smul_dirac_add_compl_eq_zero`).  `exists_measure_of_atoms` packages the form used for the
mixing measures of this folder: for masses `c₀`, `c₁`, `c i ≥ 0` with sum one and points
`x i ∈ [0, 1]` there is a probability measure `ρ` on `[0, 1]` with
`∫ f ∂ρ = c₀ * f 0 + c₁ * f 1 + ∑ i ∈ s, c i * f (x i)` for every `f`.
-/

open MeasureTheory Set

namespace Auctions

namespace FinPartnership

variable {ι : Type*}

/-- The measure with atoms `x i` of mass `c i` (read as `0` if negative), `i ∈ s`. -/
noncomputable def atomicMeasure (s : Finset ι) (c x : ι → ℝ) : Measure ℝ :=
  ∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (x i)

/-! ### One more atom -/

/-- A function that is integrable for `μ` is integrable for `μ` with one more atom. -/
theorem integrable_smul_dirac_add {μ : Measure ℝ} (c a : ℝ) {f : ℝ → ℝ} (hf : Integrable f μ) :
    Integrable f (ENNReal.ofReal c • Measure.dirac a + μ) :=
  ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure hf

/-- The integral for a measure with one more atom, of mass `c ≥ 0` at `a`. -/
theorem integral_smul_dirac_add {μ : Measure ℝ} {c : ℝ} (hc : 0 ≤ c) (a : ℝ) {f : ℝ → ℝ}
    (hf : Integrable f μ) :
    ∫ t, f t ∂(ENNReal.ofReal c • Measure.dirac a + μ) = c * f a + ∫ t, f t ∂μ := by
  rw [integral_add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top) hf,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc, smul_eq_mul]

/-- The total mass of a measure with one more atom. -/
theorem smul_dirac_add_univ (μ : Measure ℝ) (c a : ℝ) :
    (ENNReal.ofReal c • Measure.dirac a + μ) univ = ENNReal.ofReal c + μ univ := by
  simp

/-- One more atom inside a measurable set `S` gives no mass to the complement of `S`. -/
theorem smul_dirac_add_compl_eq_zero {μ : Measure ℝ} (c : ℝ) {a : ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (ha : a ∈ S) (hμ : μ Sᶜ = 0) :
    (ENNReal.ofReal c • Measure.dirac a + μ) Sᶜ = 0 := by
  have h : a ∉ Sᶜ := fun h => h ha
  simp [Measure.dirac_apply' _ hS.compl, h, hμ]

/-! ### Finitely many atoms -/

/-- Every real function is integrable for a finitely supported measure. -/
theorem integrable_atomicMeasure (s : Finset ι) (c x : ι → ℝ) (f : ℝ → ℝ) :
    Integrable f (atomicMeasure s c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [atomicMeasure]
  | insert i s hi ih =>
    unfold atomicMeasure at ih ⊢
    rw [Finset.sum_insert hi]
    exact integrable_smul_dirac_add (c i) (x i) ih

/-- The integral for a finitely supported measure is the weighted sum of the values at the
atoms. -/
theorem integral_atomicMeasure (s : Finset ι) (c x : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (f : ℝ → ℝ) : ∫ t, f t ∂atomicMeasure s c x = ∑ i ∈ s, c i * f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [atomicMeasure]
  | insert i s hi ih =>
    have ih' := ih fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hint := integrable_atomicMeasure s c x f
    unfold atomicMeasure at ih' hint ⊢
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      integral_smul_dirac_add (hc i (Finset.mem_insert_self i s)) (x i) hint, ih']

/-- The total mass of a finitely supported measure with nonnegative masses. -/
theorem atomicMeasure_univ (s : Finset ι) (c x : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    atomicMeasure s c x univ = ENNReal.ofReal (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [atomicMeasure]
  | insert i s hi ih =>
    have hc' : ∀ j ∈ s, 0 ≤ c j := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have ih' := ih hc'
    unfold atomicMeasure at ih' ⊢
    rw [Finset.sum_insert hi, Finset.sum_insert hi, smul_dirac_add_univ, ih',
      ENNReal.ofReal_add (hc i (Finset.mem_insert_self i s)) (Finset.sum_nonneg hc')]

/-- A finitely supported measure gives no mass to the complement of a measurable set that
contains its atoms. -/
theorem atomicMeasure_compl_eq_zero (s : Finset ι) (c x : ι → ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (hx : ∀ i ∈ s, x i ∈ S) : atomicMeasure s c x Sᶜ = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [atomicMeasure]
  | insert i s hi ih =>
    have ih' := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    unfold atomicMeasure at ih' ⊢
    rw [Finset.sum_insert hi]
    exact smul_dirac_add_compl_eq_zero (c i) hS (hx i (Finset.mem_insert_self i s)) ih'

/-- A probability measure on `[0, 1]` with an atom of mass `c₀` at `0`, an atom of mass `c₁`
at `1` and the atoms `x i` of masses `c i`, `i ∈ s`; integrals are finite sums.  The measure
is `c₀ δ_0 + c₁ δ_1 + atomicMeasure s c x`. -/
theorem exists_measure_of_atoms (s : Finset ι) (c x : ι → ℝ) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc₁ : 0 ≤ c₁) (hc : ∀ i ∈ s, 0 ≤ c i) (h1 : c₀ + c₁ + ∑ i ∈ s, c i = 1)
    (hx : ∀ i ∈ s, x i ∈ Icc (0 : ℝ) 1) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ f : ℝ → ℝ, ∫ t, f t ∂ρ = c₀ * f 0 + c₁ * f 1 + ∑ i ∈ s, c i * f (x i) := by
  have hsum : 0 ≤ ∑ i ∈ s, c i := Finset.sum_nonneg hc
  refine ⟨ENNReal.ofReal c₀ • Measure.dirac 0 +
    (ENNReal.ofReal c₁ • Measure.dirac 1 + atomicMeasure s c x), ⟨?_⟩, ?_, fun f => ?_⟩
  · rw [smul_dirac_add_univ, smul_dirac_add_univ, atomicMeasure_univ s c x hc,
      ← ENNReal.ofReal_add hc₁ hsum, ← ENNReal.ofReal_add hc₀ (add_nonneg hc₁ hsum),
      ← add_assoc, h1, ENNReal.ofReal_one]
  · exact smul_dirac_add_compl_eq_zero c₀ measurableSet_Icc ⟨le_rfl, zero_le_one⟩
      (smul_dirac_add_compl_eq_zero c₁ measurableSet_Icc ⟨zero_le_one, le_rfl⟩
        (atomicMeasure_compl_eq_zero s c x measurableSet_Icc hx))
  · have hint := integrable_atomicMeasure s c x f
    rw [integral_smul_dirac_add hc₀ 0 (integrable_smul_dirac_add c₁ 1 hint),
      integral_smul_dirac_add hc₁ 1 hint, integral_atomicMeasure s c x hc f, add_assoc]

/-! ### Sanity checks -/

/-- With no atoms the measure is zero. -/
example (c x : ι → ℝ) : atomicMeasure (∅ : Finset ι) c x = 0 := by
  simp [atomicMeasure]

/-- One atom of mass one is the Dirac measure. -/
example (a : ℝ) : atomicMeasure ({0} : Finset ℕ) (fun _ => 1) (fun _ => a) = Measure.dirac a := by
  simp [atomicMeasure]

end FinPartnership

end Auctions
