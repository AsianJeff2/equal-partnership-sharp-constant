/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.ThresholdRow

/-!
# The convex polygon through a chain of points

Let `V C : ℕ → ℝ` and `r : ℕ`.  When `V 0 < V 1 < ⋯ < V r`, `C 0 = 0` and the slopes
`(C (i + 1) - C i) / (V (i + 1) - V i)` are nonnegative and nondecreasing, the function
`Discrete.chainCost V C r` is the convex polygon that vanishes up to `V 0` and passes through
the points `(V i, C i)`, `i ≤ r`.  It is defined by the formula

`chainCost V C r m = ∑ i < r, (slope (i + 1) - slope i) * max (m - V i) 0`, `slope 0 = 0`,

which is convex, continuous and nonnegative by inspection.  The file also relates it to
threshold rows: with the masses `chainMass V = (V 0, V 1 - V 0, V 2 - V 1, …)`, the threshold
row of mass `m ≤ V r` served at the slopes of the polygon costs `chainCost V C r m`
(`Discrete.sum_thresholdRow_chainMass`).

## Main definitions

* `Discrete.chainSlope V C i`: the slope of the piece ending at the vertex `i` (`0` for
  `i = 0`).
* `Discrete.chainCost V C r`: the polygon.
* `Discrete.chainMass V`: the increments of `V`.

## Main results

* `Discrete.convexOn_chainCost`, `Discrete.continuous_chainCost`, `Discrete.chainCost_nonneg`,
  `Discrete.chainCost_eq_zero`.
* `Discrete.chainCost_eq_of_mem`: the value on the piece between the vertices `j` and `j + 1`.
* `Discrete.chainCost_apply`: the value `C j` at the vertex `j`.
* `Discrete.sum_thresholdRow_chainMass`: the cost of a threshold row of the increments.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {V C : ℕ → ℝ} {r i j : ℕ} {m : ℝ}

/-- The slope of the piece of the polygon that ends at the vertex `i`; `0` for `i = 0`. -/
noncomputable def chainSlope (V C : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => (C (i + 1) - C i) / (V (i + 1) - V i)

@[simp] theorem chainSlope_zero (V C : ℕ → ℝ) : chainSlope V C 0 = 0 :=
  rfl

theorem chainSlope_succ (V C : ℕ → ℝ) (i : ℕ) :
    chainSlope V C (i + 1) = (C (i + 1) - C i) / (V (i + 1) - V i) :=
  rfl

/-- The polygon through the points `(V i, C i)`, `i ≤ r`, extended by `0` to the left of `V 0`
and linearly to the right of `V r`, written as a sum of hinge functions. -/
noncomputable def chainCost (V C : ℕ → ℝ) (r : ℕ) (m : ℝ) : ℝ :=
  ∑ i ∈ range r, (chainSlope V C (i + 1) - chainSlope V C i) * max (m - V i) 0

/-- The increments of `V`: `V 0`, then `V (i + 1) - V i`. -/
def chainMass (V : ℕ → ℝ) : ℕ → ℝ
  | 0 => V 0
  | i + 1 => V (i + 1) - V i

@[simp] theorem chainMass_zero (V : ℕ → ℝ) : chainMass V 0 = V 0 :=
  rfl

theorem chainMass_succ (V : ℕ → ℝ) (i : ℕ) : chainMass V (i + 1) = V (i + 1) - V i :=
  rfl

/-- The cumulative sums of the increments return `V`. -/
theorem cum_chainMass (V : ℕ → ℝ) (i : ℕ) : cum (chainMass V) (i + 1) = V i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [cum_succ, ih, chainMass_succ]
    ring

theorem chainCost_nonneg (hσ : ∀ i < r, chainSlope V C i ≤ chainSlope V C (i + 1)) (m : ℝ) :
    0 ≤ chainCost V C r m :=
  sum_nonneg fun i hi => mul_nonneg (sub_nonneg.2 (hσ i (mem_range.1 hi))) (le_max_right _ _)

/-- The polygon vanishes to the left of `V 0`. -/
theorem chainCost_eq_zero (hV : ∀ i < r, V 0 ≤ V i) (hm : m ≤ V 0) : chainCost V C r m = 0 :=
  sum_eq_zero fun i hi => by
    rw [max_eq_right (by linarith [hV i (mem_range.1 hi)]), mul_zero]

theorem continuous_chainCost (V C : ℕ → ℝ) (r : ℕ) : Continuous (chainCost V C r) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)

/-- With nondecreasing slopes the polygon is convex on the whole line.

Proof sketch: induction on `r` with `Finset.sum_range_succ`.  Each summand
`m ↦ c * max (m - V i) 0` with `c ≥ 0` is convex: `m ↦ m - V i` is affine
(`(convexOn_id convex_univ).add_const`), the maximum with the constant `0` is convex
(`ConvexOn.sup`, `convexOn_const`), and a nonnegative multiple of a convex function is convex
(`ConvexOn.smul`); sums of convex functions are convex (`ConvexOn.add`). -/
theorem convexOn_chainCost (hσ : ∀ i < r, chainSlope V C i ≤ chainSlope V C (i + 1)) :
    ConvexOn ℝ Set.univ (chainCost V C r) := by
  induction r with
  | zero =>
    convert (convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := ℝ))) using 1
    funext m
    simp [chainCost]
  | succ r ih =>
    have h1 := ih fun i hi => hσ i (Nat.lt_succ_of_lt hi)
    have hc : 0 ≤ chainSlope V C (r + 1) - chainSlope V C r :=
      sub_nonneg.2 (hσ r (Nat.lt_succ_self r))
    have hh : ConvexOn ℝ Set.univ fun m : ℝ => max (m - V r) 0 :=
      ((convexOn_id convex_univ).sub (concaveOn_const _ convex_univ)).sup
        (convexOn_const _ convex_univ)
    have h2 := h1.add (hh.smul hc)
    convert h2 using 1
    funext m
    simp [chainCost, sum_range_succ, smul_eq_mul]

/-- The partial sums of the defining formula with the hinges replaced by their linear
branches. -/
theorem sum_chainSlope_mul_sub (hV : ∀ i < j, V i ≠ V (i + 1)) (m : ℝ) :
    ∑ i ∈ range (j + 1), (chainSlope V C (i + 1) - chainSlope V C i) * (m - V i)
      = C j - C 0 + chainSlope V C (j + 1) * (m - V j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih fun i hi => hV i (Nat.lt_succ_of_lt hi)]
    have h := hV j (Nat.lt_succ_self j)
    have e : chainSlope V C (j + 1) * (V (j + 1) - V j) = C (j + 1) - C j := by
      rw [chainSlope_succ, div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm h))]
    linear_combination e

/-- A chain that increases step by step up to `r` is nondecreasing on `{0, …, r}`. -/
theorem chain_mono (hV : ∀ i < r, V i < V (i + 1)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ r) :
    V a ≤ V b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (ih (by omega) (by omega)).trans (hV (a + k) (by omega)).le

/-- The value of the polygon on the piece between the vertices `j` and `j + 1`.

Proof sketch: `V` is nondecreasing on `{0, …, r}` by `hV`.  Split `range r` at `j + 1`
(`Finset.sum_range_add_sum_Ico` with `j + 1 ≤ r`, or `Finset.range_eq_Ico` and
`Finset.sum_Ico_consecutive`).  For `i ≤ j`, `V i ≤ V j ≤ m`, so `max (m - V i) 0 = m - V i`;
for `j + 1 ≤ i < r`, `m ≤ V (j + 1) ≤ V i`, so the hinge vanishes.  Conclude with
`sum_chainSlope_mul_sub` and `C 0 = 0`. -/
theorem chainCost_eq_of_mem (hV : ∀ i < r, V i < V (i + 1)) (hC : C 0 = 0) (hj : j < r)
    (h1 : V j ≤ m) (h2 : m ≤ V (j + 1)) :
    chainCost V C r m = C j + chainSlope V C (j + 1) * (m - V j) := by
  have hmono : ∀ a b, a ≤ b → b ≤ r → V a ≤ V b := fun _ _ => chain_mono hV
  rw [chainCost, ← sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj)]
  have e1 : ∑ i ∈ range (j + 1), (chainSlope V C (i + 1) - chainSlope V C i) * max (m - V i) 0
      = ∑ i ∈ range (j + 1), (chainSlope V C (i + 1) - chainSlope V C i) * (m - V i) := by
    refine sum_congr rfl fun i hi => ?_
    have := hmono i j (Nat.lt_succ_iff.1 (mem_range.1 hi)) hj.le
    rw [max_eq_left (by linarith)]
  have e2 : ∑ i ∈ Ico (j + 1) r, (chainSlope V C (i + 1) - chainSlope V C i) * max (m - V i) 0
      = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_Ico.1 hi
    have := hmono (j + 1) i hi'.1 hi'.2.le
    rw [max_eq_right (by linarith), mul_zero]
  rw [e1, e2, add_zero, sum_chainSlope_mul_sub (fun i hi => (hV i (by omega)).ne) m, hC, sub_zero]

/-- The polygon passes through the vertices.

Proof sketch: for `j < r` use `chainCost_eq_of_mem` at `m = V j` (left end of the piece
`j`).  For `j = r` with `r = k + 1` use it on the piece `k` at its right end `m = V (k + 1)`
and `chainSlope_succ` with `V k ≠ V (k + 1)`.  For `j = r = 0` the sum is empty and
`C 0 = 0`. -/
theorem chainCost_apply (hV : ∀ i < r, V i < V (i + 1)) (hC : C 0 = 0) (hj : j ≤ r) :
    chainCost V C r (V j) = C j := by
  rcases hj.lt_or_eq with hj | rfl
  · rw [chainCost_eq_of_mem hV hC hj le_rfl (hV j hj).le, sub_self, mul_zero, add_zero]
  · cases j with
    | zero => simp [chainCost, hC]
    | succ k =>
      have h := hV k (Nat.lt_succ_self k)
      rw [chainCost_eq_of_mem hV hC (Nat.lt_succ_self k) h.le le_rfl, chainSlope_succ,
        div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')]
      ring

/-- One block of a threshold row of the increments, at the cost increment of the block: the
slope times the part of the mass that falls into the block.

Proof sketch: by `cum_chainMass` and `chainMass_succ` the threshold row is
`max 0 (min 1 ((m - V i) / (V (i + 1) - V i)))`, and `C (i + 1) - C i` is
`chainSlope V C (i + 1) * (V (i + 1) - V i)`.  Use `mul_thresholdRow` (the mass served is
`max 0 (min (V (i + 1) - V i) (m - V i))`) and split into the cases `m ≤ V i`,
`V i ≤ m ≤ V (i + 1)` and `V (i + 1) ≤ m`. -/
theorem thresholdRow_chainMass_mul (h : V i < V (i + 1)) (m : ℝ) :
    thresholdRow (chainMass V) m (i + 1) * (C (i + 1) - C i)
      = chainSlope V C (i + 1) * (max (m - V i) 0 - max (m - V (i + 1)) 0) := by
  have hd : 0 < V (i + 1) - V i := sub_pos.2 h
  have key : max 0 (min 1 ((m - V i) / (V (i + 1) - V i))) * (V (i + 1) - V i)
      = max (m - V i) 0 - max (m - V (i + 1)) 0 := by
    rcases le_or_gt m (V i) with h1 | h1
    · have : (m - V i) / (V (i + 1) - V i) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
      rw [min_eq_right (this.trans zero_le_one), max_eq_left this, max_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
    rcases le_or_gt m (V (i + 1)) with h2 | h2
    · have a0 : 0 ≤ (m - V i) / (V (i + 1) - V i) := div_nonneg (by linarith) hd.le
      have a1 : (m - V i) / (V (i + 1) - V i) ≤ 1 := (div_le_one hd).2 (by linarith)
      rw [min_eq_right a1, max_eq_right a0, max_eq_left (by linarith), max_eq_right (by linarith),
        div_mul_cancel₀ _ hd.ne']
      ring
    · have a1 : 1 ≤ (m - V i) / (V (i + 1) - V i) := (one_le_div hd).2 (by linarith)
      rw [min_eq_left a1, max_eq_right zero_le_one, max_eq_left (by linarith),
        max_eq_left (by linarith)]
      ring
  rw [thresholdRow, cum_chainMass, chainMass_succ, chainSlope_succ, ← key]
  field_simp

/-- The threshold row of mass `m ≤ V r` of the increments, with block `i + 1` charged at the
cost increment `C (i + 1) - C i`, costs `chainCost V C r m`.

Proof sketch: rewrite each term by `thresholdRow_chainMass_mul`.  Writing
`p i = max (m - V i) 0` and `σ = chainSlope V C`, prove by induction on `r` (for all `r`,
without the hypotheses) that
`∑ i < r, σ (i + 1) * (p i - p (i + 1)) + σ r * p r = ∑ i < r, (σ (i + 1) - σ i) * p i`
(`Finset.sum_range_succ`, `chainSlope_zero`, `ring`); finally `p r = 0` because `m ≤ V r`. -/
theorem sum_thresholdRow_chainMass (hV : ∀ i < r, V i < V (i + 1)) (hm : m ≤ V r) :
    ∑ i ∈ range r, thresholdRow (chainMass V) m (i + 1) * (C (i + 1) - C i)
      = chainCost V C r m := by
  rw [sum_congr rfl fun i hi => thresholdRow_chainMass_mul (C := C) (hV i (mem_range.1 hi)) m]
  have tel : ∀ n : ℕ, ∑ i ∈ range n, chainSlope V C (i + 1)
        * (max (m - V i) 0 - max (m - V (i + 1)) 0) + chainSlope V C n * max (m - V n) 0
      = chainCost V C n m := by
    intro n
    induction n with
    | zero => simp [chainCost]
    | succ n ih =>
      rw [chainCost, sum_range_succ, sum_range_succ, ← chainCost, ← ih]
      ring
  rw [← tel r, max_eq_right (by linarith), mul_zero, add_zero]

/-- For the vertices `(1, 0)`, `(2, 1)`, `(3, 4)` the slopes are `1` and `3`, and the polygon
takes the value `1 + 3 * (5 / 2 - 2) = 5 / 2` at `5 / 2`. -/
example : chainCost (fun i => (i : ℝ) + 1) (fun i => (i : ℝ) ^ 2) 2 (5 / 2) = 5 / 2 := by
  norm_num [chainCost, chainSlope, sum_range_succ]

end Discrete

end BilateralTrade

end Auctions
