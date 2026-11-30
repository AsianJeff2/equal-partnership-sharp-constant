/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.PublicGood.Basic

/-!
# Constant mechanisms for a public good

The simplest mechanisms ignore the reports: the good is provided with a fixed probability `x`
and agent `i` pays a fixed amount `d i`.  Such a mechanism is incentive compatible; it is
individually rational when `d i ≤ x * (F i).lo`, and it covers the cost `C` when
`C * x ≤ ∑ i, d i`.

Two instances matter for the free-rider theorem.

* *Never providing the good* (`PublicGood.nullMechanism`) is incentive compatible, individually
  rational and covers every cost.  So the hypotheses of the theorem are satisfiable for every
  family of distributions and every cost.
* *Always providing the good and charging every agent the lowest value*
  (`constantMechanism F 1 fun i => (F i).lo`) is incentive compatible and individually rational,
  and covers the cost `C` as soon as `C ≤ ∑ i, (F i).lo`.  So the hypothesis
  `∑ i, (F i).lo < C` of the bound on the provision probability cannot be dropped
  (`exists_isBIC_isIR_coversCost_provisionProb_eq_one`): in the per-capita form, the cost per
  agent must exceed the lowest value.
-/

open MeasureTheory Function Set

namespace Auctions

namespace PublicGood

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → ValueDistribution)

/-- The mechanism that provides the good with probability `x` and charges agent `i` the
amount `d i`, whatever the reports. -/
noncomputable def constantMechanism (x : unitInterval) (d : ι → ℝ) : Mechanism (env F) :=
  Mechanism.ofBounded (fun _ => x) (fun i _ => d i) measurable_const (fun _ => measurable_const)
    fun i => ⟨|d i|, fun _ _ => le_rfl⟩

variable (x : unitInterval) (d : ι → ℝ)

@[simp]
theorem alloc_constantMechanism (θ : ι → ℝ) : (constantMechanism F x d).alloc θ = x := rfl

@[simp]
theorem payment_constantMechanism (i : ι) (θ : ι → ℝ) :
    (constantMechanism F x d).payment i θ = d i := rfl

/-- Under a constant mechanism the report does not matter.

Proof sketch. `Mechanism.interimUtility_def` (or unfold `Mechanism.interimUtility`), then
`utility_eq`, `alloc_constantMechanism`, `payment_constantMechanism` make the integrand
constant; `interim_const`. -/
@[simp]
theorem interimUtility_constantMechanism (i : ι) (t s : ℝ) :
    (constantMechanism F x d).interimUtility i t s = x * t - d i := by
  have h : (constantMechanism F x d).utility i t = fun _ => (x : ℝ) * t - d i := by
    ext θ
    rw [utility_eq, alloc_constantMechanism, payment_constantMechanism]
  rw [Mechanism.interimUtility, h, interim_const]

@[simp]
theorem truthfulUtility_constantMechanism (i : ι) (t : ℝ) :
    (constantMechanism F x d).truthfulUtility i t = x * t - d i :=
  interimUtility_constantMechanism F x d i t t

/-- A constant mechanism is incentive compatible. -/
theorem isBIC_constantMechanism : (constantMechanism F x d).IsBIC := fun i t _ s _ => by
  rw [interimUtility_constantMechanism, truthfulUtility_constantMechanism]

/-- A constant mechanism is individually rational when every payment is at most the value of
the lowest type.

Proof sketch. `truthfulUtility_constantMechanism`; for `t ∈ Icc (F i).lo (F i).hi`,
`x * (F i).lo ≤ x * t` by `mul_le_mul_of_nonneg_left ht.1 x.2.1`; `linarith [h i]`. -/
theorem isIR_constantMechanism (h : ∀ i, d i ≤ x * (F i).lo) :
    (constantMechanism F x d).IsIR := by
  intro i t ht
  rw [truthfulUtility_constantMechanism]
  have : (x : ℝ) * (F i).lo ≤ x * t := mul_le_mul_of_nonneg_left ht.1 x.2.1
  linarith [h i]

@[simp]
theorem expectedPayment_constantMechanism (i : ι) :
    (constantMechanism F x d).expectedPayment i = d i := by
  simp [Mechanism.expectedPayment]

@[simp]
theorem provisionProb_constantMechanism :
    provisionProb F (constantMechanism F x d).alloc = x :=
  provisionProb_const F x

/-- A constant mechanism covers the cost `C` exactly when the payments cover `C * x`. -/
theorem coversCost_constantMechanism_iff {C : ℝ} :
    CoversCost (constantMechanism F x d) C ↔ C * x ≤ ∑ i, d i := by
  simp [coversCost_iff]

/-- The mechanism that never provides the good and charges nothing. -/
noncomputable def nullMechanism : Mechanism (env F) :=
  constantMechanism F 0 0

theorem isBIC_nullMechanism : (nullMechanism F).IsBIC :=
  isBIC_constantMechanism F 0 0

theorem isIR_nullMechanism : (nullMechanism F).IsIR :=
  isIR_constantMechanism F 0 0 fun i => by simp

/-- Never providing the good covers every cost. -/
theorem coversCost_nullMechanism (C : ℝ) : CoversCost (nullMechanism F) C :=
  (coversCost_constantMechanism_iff F 0 0).2 (by simp)

@[simp]
theorem provisionProb_nullMechanism : provisionProb F (nullMechanism F).alloc = 0 := by
  simp [nullMechanism]

/-- **The hypotheses of the free-rider theorem are satisfiable**, for every family of
distributions and every cost. -/
theorem exists_isBIC_isIR_coversCost (C : ℝ) :
    ∃ M : Mechanism (env F), M.IsBIC ∧ M.IsIR ∧ CoversCost M C :=
  ⟨nullMechanism F, isBIC_nullMechanism F, isIR_nullMechanism F, coversCost_nullMechanism F C⟩

/-- **The cost must exceed the sum of the lowest values.**  If `C ≤ ∑ i, (F i).lo`, the good
can be provided with probability one by an incentive compatible, individually rational
mechanism that covers the cost: charge every agent the lowest value.

Proof sketch. Take `constantMechanism F 1 fun i => (F i).lo`: `isBIC_constantMechanism`,
`isIR_constantMechanism` (the hypothesis is `le_of_eq` after `Set.Icc.coe_one`, `one_mul`),
`coversCost_constantMechanism_iff` and `provisionProb_constantMechanism`. -/
theorem exists_isBIC_isIR_coversCost_provisionProb_eq_one {C : ℝ} (hC : C ≤ ∑ i, (F i).lo) :
    ∃ M : Mechanism (env F), M.IsBIC ∧ M.IsIR ∧ CoversCost M C ∧
      provisionProb F M.alloc = 1 :=
  ⟨constantMechanism F 1 fun i => (F i).lo, isBIC_constantMechanism F _ _,
    isIR_constantMechanism F _ _ fun i => by simp,
    (coversCost_constantMechanism_iff F _ _).2 (by simpa using hC),
    by simp⟩

end PublicGood

end Auctions
