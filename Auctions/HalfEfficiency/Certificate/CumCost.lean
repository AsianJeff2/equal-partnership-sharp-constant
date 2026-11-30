/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.ThresholdRow

/-!
# The cumulative virtual cost of a seller

For seller masses `f : ℕ → ℝ` and a multiplier `α`, `Discrete.cumCost α f s` is the sum of
`Discrete.costMass α f t` over the indices `t < s`: the virtual cost of serving every seller
index below `s` in full, holes of the support included (a hole `t` contributes its rent term
`α * cum f t`).  The points `(cum f s, cumCost α f s)` are the vertices of the polygon whose
lower hull is built in `Auctions.HalfEfficiency.Certificate.Envelope`.

No regularity of `f` is assumed anywhere in this file.

## Main results

* `Discrete.cumCost_succ_eq`: `cumCost α f (s + 1) = (1 + α) * s * cum f (s + 1) - cumArea f s`.
* `Discrete.sum_mul_eq`: `∑ t < b, t * f t = b * cum f b - cumArea f b`.
* `Discrete.rowCost_eq_cumCost`: a threshold row that serves every seller below `k` in full
  costs `cumCost α f k`, if those sellers all have positive mass.
* `Discrete.cum_eq_of_gap`, `Discrete.cumArea_eq_of_gap`: the cumulative mass and the sum of
  the cumulative masses across a stretch of indices with zero mass.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {f : ℕ → ℝ} {α : ℝ} {m : ℝ}

/-- The seller's cumulative virtual cost strictly below the index `s`: the sum of
`costMass α f t = (1 + α) * t * f t + α * cum f t` over `t < s`.  Indices with zero mass
contribute their rent term `α * cum f t`. -/
def cumCost (α : ℝ) (f : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ t ∈ range s, costMass α f t

@[simp] theorem cumCost_zero (α : ℝ) (f : ℕ → ℝ) : cumCost α f 0 = 0 := by
  simp [cumCost]

theorem cumCost_succ (α : ℝ) (f : ℕ → ℝ) (s : ℕ) :
    cumCost α f (s + 1) = cumCost α f s + costMass α f s :=
  sum_range_succ _ _

@[simp] theorem cumCost_one (α : ℝ) (f : ℕ → ℝ) : cumCost α f 1 = 0 := by
  simp [cumCost]

theorem cumCost_mono (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) : Monotone (cumCost α f) :=
  monotone_nat_of_le_succ fun s => by
    rw [cumCost_succ]
    linarith [costMass_nonneg hα hf s]

theorem cumCost_nonneg (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (s : ℕ) : 0 ≤ cumCost α f s :=
  sum_nonneg fun t _ => costMass_nonneg hα hf t

/-- The cumulative virtual cost in closed form: serving every index up to `s` costs
`(1 + α) * s` per unit of the mass `cum f (s + 1)`, minus the sum `cumArea f s` of the
cumulative masses.  No hypothesis on `f` or `α`. -/
theorem cumCost_succ_eq (α : ℝ) (f : ℕ → ℝ) (s : ℕ) :
    cumCost α f (s + 1) = (1 + α) * s * cum f (s + 1) - cumArea f s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [cumCost_succ, ih, cumArea_succ, cum_succ f (s + 1), costMass]
    push_cast
    ring

/-- The first moment of the masses below `b` in terms of `cum` and `cumArea`. -/
theorem sum_mul_eq (f : ℕ → ℝ) (b : ℕ) :
    ∑ t ∈ range b, (t : ℝ) * f t = b * cum f b - cumArea f b := by
  rw [← sum_mul_sub_eq_cumArea, cum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun t _ => by ring

/-- A threshold row whose mass covers all sellers below `k`, each of positive mass, costs
`cumCost α f k` on those sellers. -/
theorem rowCost_eq_cumCost (hf : ∀ s, 0 ≤ f s) {k : ℕ} (hpos : ∀ s < k, 0 < f s)
    (hm : cum f k ≤ m) : rowCost α f k m = cumCost α f k := by
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.1 hs
  rw [thresholdRow_eq_one (hpos s hs') ((cum_mono hf (Nat.succ_le_of_lt hs')).trans hm), one_mul]

/-- The cumulative mass does not change across indices with zero mass. -/
theorem cum_eq_of_gap {a b : ℕ} (hab : a ≤ b) (h : ∀ t, a ≤ t → t < b → f t = 0) :
    cum f b = cum f a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [cum_succ, h b hab (Nat.lt_succ_self b), add_zero]
    exact ih fun t h1 h2 => h t h1 (Nat.lt_succ_of_lt h2)

/-- Across indices with zero mass, `cumArea` grows linearly at the rate `cum f a`. -/
theorem cumArea_eq_of_gap {a b : ℕ} (hab : a ≤ b) (h : ∀ t, a ≤ t → t < b → f t = 0) :
    cumArea f b = cumArea f a + ((b : ℝ) - a) * cum f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [cumArea_succ, ih fun t h1 h2 => h t h1 (Nat.lt_succ_of_lt h2),
      cum_eq_of_gap (Nat.le_succ_of_le hab) h]
    push_cast
    ring

/-- With unit masses and `α = 1`, the cumulative virtual cost below index `3` is
`costMass 1 f 1 + costMass 1 f 2 = 3 + 6`. -/
example : cumCost 1 (fun _ => (1 : ℝ)) 3 = 9 := by
  norm_num [cumCost, costMass, cum, sum_range_succ]

end Discrete

end BilateralTrade

end Auctions
