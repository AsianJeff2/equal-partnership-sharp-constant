/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Basic

/-!
# Weak budget balance

A mechanism is *weakly budget balanced* when it never runs a deficit: at every profile of the type
box the payments of the agents sum to a nonnegative amount.  Ex post budget balance
(`Mechanism.IsBudgetBalanced`) is the special case in which the sum is zero.

## Main definitions

* `Mechanism.IsWeaklyBudgetBalanced`: ex post weak budget balance on the type box.

## Main statements

* `Mechanism.IsBudgetBalanced.isWeaklyBudgetBalanced`: budget balance implies weak budget
  balance.
* `Mechanism.IsWeaklyBudgetBalanced.sum_expectedPayment_nonneg`: a weakly budget balanced
  mechanism collects a nonnegative amount in expectation.
-/

open MeasureTheory Function Set

namespace Auctions

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A]

namespace Mechanism

variable {E : Environment ι A} {M : Mechanism E}

variable (M) in
/-- Ex post weak budget balance: payments sum to a nonnegative amount at every profile of the
type box, so the mechanism never needs an outside subsidy. -/
def IsWeaklyBudgetBalanced : Prop :=
  ∀ θ ∈ E.typeBox, 0 ≤ ∑ i, M.payment i θ

/-- Ex post budget balance implies weak budget balance. -/
theorem IsBudgetBalanced.isWeaklyBudgetBalanced (h : M.IsBudgetBalanced) :
    M.IsWeaklyBudgetBalanced :=
  fun θ hθ => (h θ hθ).ge

/-- A weakly budget balanced mechanism collects a nonnegative amount in expectation. -/
theorem IsWeaklyBudgetBalanced.sum_expectedPayment_nonneg (h : M.IsWeaklyBudgetBalanced) :
    0 ≤ ∑ i, M.expectedPayment i := by
  simp only [expectedPayment]
  rw [← integral_finsetSum _ fun i _ => M.integrable_payment i]
  exact integral_nonneg_of_ae (E.ae_mem_typeBox.mono fun θ hθ => h θ hθ)

end Mechanism

end Auctions
