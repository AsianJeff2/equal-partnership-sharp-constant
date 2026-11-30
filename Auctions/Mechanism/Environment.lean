/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.MeasureTheory.PiUpdate

/-!
# Environments with independent one-dimensional types and affine values

An `Auctions.Environment ι A` describes a collective-choice problem with quasilinear utilities:

* agents `i : ι`; agent `i` has a real type in the interval `Set.Icc (lo i) (hi i)`
  (`Environment.typeSet`), drawn from a probability measure `μ i` that gives the interval
  measure one.  No density and no full-support assumption is made, so atoms are allowed.
  Types are independent: the prior on type profiles is the product measure
  `Environment.prior = Measure.pi μ`.
* a measurable space `A` of alternatives, not assumed finite.  Agent `i` of type `t` values
  alternative `x` at `q i x * t + c i x` (`Environment.value`), affine in the type, with `q i`
  and `c i` measurable and bounded.  Values are net of the status quo, so not participating is
  worth `0`.

Type profiles are plain functions `θ : ι → ℝ`; the *type box* `Environment.typeBox` is the set
of profiles with every coordinate in its interval, and it has prior probability one.
Statements about "every type profile" are quantified over the type box.

## Main definitions

* `Auctions.Environment`: the structure described above.
* `Environment.typeSet`, `Environment.typeBox`, `Environment.prior`.

## Main statements

* `Environment.ae_mem_typeBox`, `Environment.ae_update_mem_typeBox`: almost every profile is
  in the type box, also after one coordinate is replaced by a type in its interval.
* `Environment.integrable_of_abs_le_on_typeBox`: a measurable function that is bounded on the
  type box is integrable for the prior.
-/

open MeasureTheory Function Set

namespace Auctions

/-- A collective-choice environment with agents `ι`, alternatives `A`, independent real types
and values that are affine in the own type.  See the module docstring. -/
structure Environment (ι : Type*) (A : Type*) [MeasurableSpace A] where
  /-- The lowest type of each agent. -/
  lo : ι → ℝ
  /-- The highest type of each agent. -/
  hi : ι → ℝ
  /-- The law of each agent's type. -/
  μ : ι → Measure ℝ
  /-- Each type law is a probability measure. -/
  isProbabilityMeasure_μ : ∀ i, IsProbabilityMeasure (μ i)
  /-- Each type law is concentrated on the type interval. -/
  μ_Icc : ∀ i, μ i (Icc (lo i) (hi i)) = 1
  /-- The slope of agent `i`'s value from alternative `x` as a function of the own type. -/
  q : ι → A → ℝ
  /-- The type-independent part of agent `i`'s value from alternative `x`. -/
  c : ι → A → ℝ
  /-- The slopes are measurable in the alternative. -/
  measurable_q : ∀ i, Measurable (q i)
  /-- The intercepts are measurable in the alternative. -/
  measurable_c : ∀ i, Measurable (c i)
  /-- The slopes are bounded. -/
  bounded_q : ∀ i, ∃ B, ∀ x, |q i x| ≤ B
  /-- The intercepts are bounded. -/
  bounded_c : ∀ i, ∃ B, ∀ x, |c i x| ≤ B

attribute [instance] Environment.isProbabilityMeasure_μ

namespace Environment

variable {ι A : Type*} [MeasurableSpace A] (E : Environment ι A)

/-- The set of types of agent `i`: the interval `[lo i, hi i]`. -/
def typeSet (i : ι) : Set ℝ :=
  Icc (E.lo i) (E.hi i)

/-- The set of type profiles: every agent's type lies in its interval. -/
def typeBox : Set (ι → ℝ) :=
  Set.univ.pi E.typeSet

variable {E}

@[simp]
theorem mem_typeSet {i : ι} {t : ℝ} : t ∈ E.typeSet i ↔ E.lo i ≤ t ∧ t ≤ E.hi i :=
  Iff.rfl

@[simp]
theorem mem_typeBox {θ : ι → ℝ} : θ ∈ E.typeBox ↔ ∀ i, θ i ∈ E.typeSet i := by
  simp [typeBox]

variable (E)

theorem ordConnected_typeSet (i : ι) : (E.typeSet i).OrdConnected :=
  ordConnected_Icc

theorem isCompact_typeSet (i : ι) : IsCompact (E.typeSet i) :=
  isCompact_Icc

theorem measurableSet_typeSet (i : ι) : MeasurableSet (E.typeSet i) :=
  measurableSet_Icc

theorem measurableSet_typeBox [Countable ι] : MeasurableSet E.typeBox :=
  MeasurableSet.univ_pi fun i => E.measurableSet_typeSet i

@[simp]
theorem μ_typeSet (i : ι) : E.μ i (E.typeSet i) = 1 :=
  E.μ_Icc i

/-- The type interval is nonempty, because it carries a probability measure.

Proof sketch. Otherwise `E.typeSet i = ∅` and `E.μ_typeSet i` reads `0 = 1`
(`measure_empty`). -/
theorem typeSet_nonempty (i : ι) : (E.typeSet i).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro h
  have h1 := E.μ_typeSet i
  rw [h, measure_empty] at h1
  exact zero_ne_one h1

theorem lo_le_hi (i : ι) : E.lo i ≤ E.hi i :=
  nonempty_Icc.mp (E.typeSet_nonempty i)

theorem lo_mem_typeSet (i : ι) : E.lo i ∈ E.typeSet i :=
  left_mem_Icc.mpr (E.lo_le_hi i)

theorem hi_mem_typeSet (i : ι) : E.hi i ∈ E.typeSet i :=
  right_mem_Icc.mpr (E.lo_le_hi i)

/-- Almost every type of agent `i` lies in the type interval.

Proof sketch. `MeasureTheory.mem_ae_iff_prob_eq_one` with `measurableSet_typeSet` and
`μ_typeSet`. -/
theorem ae_mem_typeSet (i : ι) : ∀ᵐ t ∂E.μ i, t ∈ E.typeSet i :=
  (mem_ae_iff_prob_eq_one (E.measurableSet_typeSet i)).mpr (E.μ_typeSet i)

variable {E} in
/-- Replacing one coordinate of a profile in the type box by a type in the interval stays in
the type box.

Proof sketch. `intro j _`; split on `j = i` with `Function.update_apply`. -/
theorem update_mem_typeBox [DecidableEq ι] {θ : ι → ℝ} {i : ι} {s : ℝ} (hθ : θ ∈ E.typeBox)
    (hs : s ∈ E.typeSet i) : update θ i s ∈ E.typeBox := by
  rw [mem_typeBox] at hθ ⊢
  intro j
  rcases eq_or_ne j i with rfl | h
  · simpa using hs
  · simpa [update_of_ne h] using hθ j

variable [Fintype ι]

/-- The prior on type profiles: types are independent with laws `E.μ i`. -/
noncomputable def prior : Measure (ι → ℝ) :=
  Measure.pi E.μ

instance : IsProbabilityMeasure E.prior := by
  unfold prior; infer_instance

/-- The type box has prior probability one.

Proof sketch. `E.typeBox = Set.univ.pi E.typeSet`, so `MeasureTheory.Measure.pi_pi` gives
`∏ i, E.μ i (E.typeSet i) = 1` by `μ_typeSet` and `Finset.prod_const_one`. -/
theorem prior_typeBox : E.prior E.typeBox = 1 := by
  simp [prior, typeBox, Measure.pi_pi]

/-- Almost every type profile lies in the type box.

Proof sketch. `MeasureTheory.mem_ae_iff_prob_eq_one` with `measurableSet_typeBox` and
`prior_typeBox`. -/
theorem ae_mem_typeBox : ∀ᵐ θ ∂E.prior, θ ∈ E.typeBox :=
  (mem_ae_iff_prob_eq_one E.measurableSet_typeBox).mpr E.prior_typeBox

/-- For a type `s` of agent `i`, almost every profile lies in the type box after its `i`-th
coordinate is replaced by `s`.

Proof sketch. `ae_mem_typeBox` and `update_mem_typeBox` (`Filter.Eventually.mono`). -/
theorem ae_update_mem_typeBox [DecidableEq ι] {i : ι} {s : ℝ} (hs : s ∈ E.typeSet i) :
    ∀ᵐ θ ∂E.prior, update θ i s ∈ E.typeBox :=
  E.ae_mem_typeBox.mono fun _ hθ => update_mem_typeBox hθ hs

/-- A measurable function that is bounded on the type box is integrable for the prior.

Proof sketch. `MeasureTheory.Integrable.of_bound` (the prior is a finite measure) with
`hf.aestronglyMeasurable` and the almost-everywhere bound from `ae_mem_typeBox`;
`Real.norm_eq_abs`. -/
theorem integrable_of_abs_le_on_typeBox {f : (ι → ℝ) → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ θ ∈ E.typeBox, |f θ| ≤ B) : Integrable f E.prior :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (E.ae_mem_typeBox.mono fun θ hθ => by rw [Real.norm_eq_abs]; exact hB θ hθ)

/-- A measurable function that is bounded on the type box stays integrable when one coordinate
is frozen at a type in the interval.

Proof sketch. As `integrable_of_abs_le_on_typeBox`, with measurability from
`measurable_update_left` and the bound from `ae_update_mem_typeBox`. -/
theorem integrable_comp_update_of_abs_le_on_typeBox [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ θ ∈ E.typeBox, |f θ| ≤ B) {i : ι} {s : ℝ}
    (hs : s ∈ E.typeSet i) : Integrable (fun θ => f (update θ i s)) E.prior := by
  have hm : Measurable fun θ : ι → ℝ => update θ i s := measurable_update_left
  exact Integrable.of_bound (hf.comp hm).aestronglyMeasurable B
    ((E.ae_update_mem_typeBox hs).mono fun θ hθ => by
      rw [Real.norm_eq_abs]; exact hB _ hθ)

/-- The law of the `i`-th coordinate under the prior is `E.μ i`: integrating a function of the
`i`-th type against the prior is integrating it against `E.μ i`.

Proof sketch. `MeasureTheory.measurePreserving_eval` gives that `Function.eval i` is measure
preserving from `Measure.pi E.μ` to `E.μ i` (probability measures); conclude with
`MeasureTheory.MeasurePreserving.integral_comp'` or with `MeasureTheory.integral_map`
(`hh.aestronglyMeasurable`). -/
theorem integral_eval_prior (i : ι) {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ θ, h (θ i) ∂E.prior = ∫ t, h t ∂E.μ i := by
  rw [← (measurePreserving_eval E.μ i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable hh.aestronglyMeasurable]
  rfl

end Environment

end Auctions
