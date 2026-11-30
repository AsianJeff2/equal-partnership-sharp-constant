/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Discrete.Identity

/-!
# Threshold rows of a discrete trade rule

In the discrete model of `Auctions.HalfEfficiency.Discrete.Model` a *threshold row* serves the
sellers from the lowest index upwards until a given mass `m` is used up: every seller below
the threshold trades with probability one, one seller trades with a fractional probability,
and the sellers above do not trade.  Such a row is determined by the single number `m`.

This file shows that for a rule all of whose rows are threshold rows, with served masses
`m b ≤ cum f b`, the row function `Discrete.H` is an explicit expression in the sequence `m`
(`H_thresholdRow`).  This turns the search for a certificate into a question about one real
sequence.

## Main definitions

* `Discrete.thresholdRow f m s`: the probability with which seller `s` trades when the mass
  `m` is served from the bottom.  Where `f s = 0` it is `0`, by `x / 0 = 0`.
* `Discrete.costMass α f s`: the seller's `α`-virtual cost at `s` times the mass `f s`, namely
  `(1 + α) * s * f s + α * cum f s`.  `IsWeaklyRegular α f` says that the quotient
  `costMass α f s / f s` is nondecreasing, cross-multiplied (`isWeaklyRegular_iff`).
* `Discrete.rowCost α f b m`: the virtual cost of the threshold row with mass `m`, summed over
  the sellers below `b`.
* `Discrete.cumArea f b`: the sum of `cum f (t + 1)` over `t < b`; it equals
  `∑ s < b, f s * (b - s)`, twice the first-best term of `H` at `β = 1 / 2`.

## Main results

* `Discrete.sum_mul_thresholdRow`: a threshold row with mass `m ≥ 0` serves the mass
  `min m (cum f k)` among the sellers below `k`.
* `Discrete.thresholdRow_antitone`: a threshold row is nonincreasing in the seller's index if
  the support of `f` has no holes.
* `Discrete.H_thresholdRow`: the row identity.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {f : ℕ → ℝ} {α : ℝ} {m : ℝ} {s : ℕ}

/-! ### Cumulative masses -/

@[simp] theorem cum_one (f : ℕ → ℝ) : cum f 1 = f 0 := by
  simp [cum]

theorem cum_mono (hf : ∀ s, 0 ≤ f s) : Monotone (cum f) :=
  monotone_nat_of_le_succ fun s => by rw [cum_succ]; linarith [hf s]

/-- Above index `0` the cumulative mass is at least the lowest mass. -/
theorem le_cum_of_pos (hf : ∀ s, 0 ≤ f s) (hs : 0 < s) : f 0 ≤ cum f s := by
  simpa using cum_mono hf (Nat.succ_le_of_lt hs)

/-- The sum of the cumulative masses `cum f (t + 1)` over `t < b`. -/
def cumArea (f : ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ t ∈ range b, cum f (t + 1)

@[simp] theorem cumArea_zero (f : ℕ → ℝ) : cumArea f 0 = 0 := by
  simp [cumArea]

theorem cumArea_succ (f : ℕ → ℝ) (b : ℕ) : cumArea f (b + 1) = cumArea f b + cum f (b + 1) :=
  sum_range_succ _ _

theorem cumArea_nonneg (hf : ∀ s, 0 ≤ f s) (b : ℕ) : 0 ≤ cumArea f b :=
  sum_nonneg fun _ _ => cum_nonneg hf _

/-- The first-best term of the row function: `∑ s < b, f s * (b - s)` is the sum of the
cumulative masses. -/
theorem sum_mul_sub_eq_cumArea (f : ℕ → ℝ) (b : ℕ) :
    ∑ s ∈ range b, f s * ((b : ℝ) - s) = cumArea f b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have e : ∑ s ∈ range b, f s * (((b + 1 : ℕ) : ℝ) - s)
        = ∑ s ∈ range b, f s * ((b : ℝ) - s) + cum f b := by
      rw [cum, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by push_cast; ring
    rw [sum_range_succ, e, ih, cumArea_succ, cum_succ]
    push_cast
    ring

/-! ### The virtual cost, multiplied by the mass -/

/-- The seller's `α`-virtual cost `(1 + α) s + α * cum f s / f s` at the index `s`, multiplied
by the mass `f s`.  No division occurs. -/
def costMass (α : ℝ) (f : ℕ → ℝ) (s : ℕ) : ℝ :=
  (1 + α) * s * f s + α * cum f s

@[simp] theorem costMass_zero (α : ℝ) (f : ℕ → ℝ) : costMass α f 0 = 0 := by
  simp [costMass]

theorem costMass_nonneg (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (s : ℕ) : 0 ≤ costMass α f s :=
  add_nonneg (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg s)) (hf s))
    (mul_nonneg hα (cum_nonneg hf s))

/-- Weak regularity in terms of `costMass`: the quotient `costMass α f s / f s` is
nondecreasing, cross-multiplied. -/
theorem isWeaklyRegular_iff (α : ℝ) (f : ℕ → ℝ) :
    IsWeaklyRegular α f ↔ ∀ s, costMass α f s * f (s + 1) ≤ costMass α f (s + 1) * f s :=
  Iff.rfl

/-! ### Threshold rows -/

/-- The probability with which seller `s` trades in the threshold row of mass `m`: the part of
`m` that is left after the sellers below `s` have been served, as a fraction of `f s`, clamped
to `[0, 1]`.  Where `f s = 0` the value is `0`. -/
noncomputable def thresholdRow (f : ℕ → ℝ) (m : ℝ) (s : ℕ) : ℝ :=
  max 0 (min 1 ((m - cum f s) / f s))

theorem thresholdRow_nonneg (f : ℕ → ℝ) (m : ℝ) (s : ℕ) : 0 ≤ thresholdRow f m s :=
  le_max_left _ _

theorem thresholdRow_le_one (f : ℕ → ℝ) (m : ℝ) (s : ℕ) : thresholdRow f m s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem thresholdRow_mem_Icc (f : ℕ → ℝ) (m : ℝ) (s : ℕ) :
    thresholdRow f m s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨thresholdRow_nonneg f m s, thresholdRow_le_one f m s⟩

/-- A threshold row is nondecreasing in the served mass. -/
theorem thresholdRow_mono (hf : ∀ s, 0 ≤ f s) (s : ℕ) : Monotone fun m => thresholdRow f m s :=
  fun _ _ h => max_le_max le_rfl
    (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (hf s)))

/-- A seller at or above the served mass does not trade. -/
theorem thresholdRow_eq_zero (hf : ∀ s, 0 ≤ f s) (h : m ≤ cum f s) : thresholdRow f m s = 0 :=
  max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (hf s)))

/-- A seller with positive mass that lies entirely below the served mass trades for sure. -/
theorem thresholdRow_eq_one (h0 : 0 < f s) (h : cum f (s + 1) ≤ m) : thresholdRow f m s = 1 := by
  rw [cum_succ] at h
  have h1 : 1 ≤ (m - cum f s) / f s := by rw [le_div_iff₀ h0]; linarith
  rw [thresholdRow, min_eq_left h1, max_eq_right zero_le_one]

/-- A seller without mass does not trade (by `x / 0 = 0`). -/
theorem thresholdRow_of_eq_zero (h : f s = 0) (m : ℝ) : thresholdRow f m s = 0 := by
  simp [thresholdRow, h]

/-- If the support of `f` has no hole, a threshold row is nonincreasing in the seller's index:
a seller trades with positive probability only if the seller just below trades for sure. -/
theorem thresholdRow_antitone (hf : ∀ s, 0 ≤ f s) (hd : ∀ s, 0 < f (s + 1) → 0 < f s) (m : ℝ) :
    Antitone (thresholdRow f m) := by
  refine antitone_nat_of_succ_le fun s => ?_
  rcases (hf (s + 1)).eq_or_lt with h | h
  · rw [thresholdRow_of_eq_zero h.symm]
    exact thresholdRow_nonneg f m s
  · rcases le_or_gt m (cum f (s + 1)) with hm | hm
    · rw [thresholdRow_eq_zero hf hm]
      exact thresholdRow_nonneg f m s
    · rw [thresholdRow_eq_one (hd s h) hm.le]
      exact thresholdRow_le_one f m (s + 1)

/-- The mass served at seller `s` by the threshold row of mass `m`. -/
theorem mul_thresholdRow (hf : ∀ s, 0 ≤ f s) (m : ℝ) (s : ℕ) :
    f s * thresholdRow f m s = max 0 (min (f s) (m - cum f s)) := by
  rcases (hf s).eq_or_lt with h | h
  · simp [thresholdRow, ← h]
  · rw [thresholdRow, mul_max_of_nonneg _ _ h.le, mul_min_of_nonneg _ _ h.le, mul_zero, mul_one,
      mul_div_cancel₀ _ h.ne']

/-- The threshold row of mass `m ≥ 0` serves the mass `min m (cum f k)` among the sellers
below `k`. -/
theorem sum_mul_thresholdRow (hf : ∀ s, 0 ≤ f s) (hm : 0 ≤ m) (k : ℕ) :
    ∑ s ∈ range k, f s * thresholdRow f m s = min m (cum f k) := by
  induction k with
  | zero => simp [min_eq_right hm]
  | succ k ih =>
    rw [sum_range_succ, ih, mul_thresholdRow hf, cum_succ]
    have := hf k
    rcases le_total m (cum f k) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith : m - cum f k ≤ f k),
        max_eq_left (by linarith : m - cum f k ≤ 0), min_eq_left (by linarith : m ≤ cum f k + f k),
        add_zero]
    · rcases le_total m (cum f k + f k) with h' | h'
      · rw [min_eq_right h, min_eq_right (by linarith : m - cum f k ≤ f k),
          max_eq_right (by linarith : 0 ≤ m - cum f k), min_eq_left h']
        ring
      · rw [min_eq_right h, min_eq_left (by linarith : f k ≤ m - cum f k), max_eq_right this,
          min_eq_right h']

/-- With unit masses, the row of mass `3 / 2` serves seller `0` fully, seller `1` by half and
no seller above. -/
example : thresholdRow (fun _ => (1 : ℝ)) (3 / 2) 0 = 1 ∧
    thresholdRow (fun _ => (1 : ℝ)) (3 / 2) 1 = 1 / 2 ∧
    thresholdRow (fun _ => (1 : ℝ)) (3 / 2) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [thresholdRow, cum]

/-! ### The cost of a threshold row and the row identity -/

/-- The virtual cost of the threshold row of mass `m`, summed over the sellers below `b`:
each seller contributes the probability of trade times `costMass`. -/
noncomputable def rowCost (α : ℝ) (f : ℕ → ℝ) (b : ℕ) (m : ℝ) : ℝ :=
  ∑ s ∈ range b, thresholdRow f m s * costMass α f s

theorem rowCost_nonneg (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (b : ℕ) (m : ℝ) :
    0 ≤ rowCost α f b m :=
  sum_nonneg fun s _ => mul_nonneg (thresholdRow_nonneg f m s) (costMass_nonneg hα hf s)

/-- A row that is served by the lowest seller alone costs nothing: the virtual cost of seller
`0` is zero. -/
theorem rowCost_eq_zero (α : ℝ) (hf : ∀ s, 0 ≤ f s) (h : m ≤ f 0) (b : ℕ) :
    rowCost α f b m = 0 := by
  refine sum_eq_zero fun s _ => ?_
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [costMass_zero, mul_zero]
  · rw [thresholdRow_eq_zero hf (h.trans (le_cum_of_pos hf hs)), zero_mul]

/-- **The row identity.**  For a rule whose row `b` is the threshold row of mass `m b`, with
`0 ≤ m b ≤ cum f b`, the row function is an explicit expression in the masses: the served mass
is valued at `(1 + α) * b`, minus the virtual cost of the row, minus `α` times the masses
served to the lower buyers, minus the first-best term.  No regularity of `f` and no
monotonicity of `m` is needed. -/
theorem H_thresholdRow (hf : ∀ s, 0 ≤ f s) {m : ℕ → ℝ} (hm0 : ∀ b, 0 ≤ m b)
    (hm : ∀ b, m b ≤ cum f b) (α β : ℝ) (b : ℕ) :
    H f α β b (fun s b => thresholdRow f (m b) s)
      = (1 + α) * b * m b - rowCost α f b (m b) - α * ∑ j ∈ range b, m j - β * cumArea f b := by
  have h2 : ∑ b' ∈ range b, ∑ s ∈ range b', f s * thresholdRow f (m b') s
      = ∑ j ∈ range b, m j :=
    sum_congr rfl fun t _ => by rw [sum_mul_thresholdRow hf (hm0 t), min_eq_left (hm t)]
  have h3 := sum_mul_thresholdRow hf (hm0 b) b
  rw [min_eq_left (hm b)] at h3
  have key : (1 + α) * ∑ s ∈ range b, thresholdRow f (m b) s * (f s * ((b : ℝ) - s))
      - α * ∑ s ∈ range b, thresholdRow f (m b) s * cum f s
      = (1 + α) * b * ∑ s ∈ range b, f s * thresholdRow f (m b) s - rowCost α f b (m b) := by
    rw [rowCost, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by simp only [costMass]; ring
  have h := H_eq f α β b (fun s b => thresholdRow f (m b) s)
  beta_reduce at h
  rw [h, h2, sum_mul_sub_eq_cumArea]
  rw [h3] at key
  linarith

end Discrete

end BilateralTrade

end Auctions
