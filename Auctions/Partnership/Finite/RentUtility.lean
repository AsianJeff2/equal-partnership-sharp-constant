/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Finite.SideRent

/-!
# The cheapest utilities of a nondecreasing sequence of net shares

For one side of a finite instance with values `v` and nondecreasing interim net shares `X`,
this file writes down the interim utilities that attain the least expected rent:

* `slopeChoice X h` is the point of `[X h, X (h + 1)]` nearest to zero, the slope of the
  utility between the types `h` and `h + 1`;
* `rentUtility v X i` adds the positive parts of the increments below `i` and the negative
  parts of the increments from `i` on, so that it is nonnegative by construction and its
  increments are `(v (h + 1) - v h) * slopeChoice X h` (`rentUtility_succ_sub`).

`rentUtility_nonneg` and `rentUtility_ic` say that it is a feasible utility vector, and
`sum_mul_rentUtility` computes its expectation.
-/

open Finset

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- The slope chosen between the types `h` and `h + 1`: the point of `[X h, X (h + 1)]` nearest
to zero (for nondecreasing `X`; at the last type the missing neighbour counts as zero). -/
noncomputable def slopeChoice (X : Fin N → ℝ) (h : ℕ) : ℝ :=
  max (ext X h) (min (ext X (h + 1)) 0)

/-- The utility vector with the increments `(v (h + 1) - v h) * slopeChoice X h`, normalized
so that it vanishes where the chosen slopes change sign: the positive parts of the increments
below `i` plus the negative parts of the increments from `i` on. -/
noncomputable def rentUtility (v X : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ h ∈ range (N - 1), (ext v (h + 1) - ext v h) *
    (if h < (i : ℕ) then max (slopeChoice X h) 0 else max (-slopeChoice X h) 0)

/-- The chosen slope is at least the lower net share. -/
theorem ext_le_slopeChoice (X : Fin N → ℝ) (h : ℕ) : ext X h ≤ slopeChoice X h :=
  le_max_left _ _

/-- The chosen slope is at most the upper net share.

Proof sketch. Unfold `slopeChoice`; `max_le` with `ext X h ≤ ext X (h + 1)`
(`ext_le_ext_succ hX hh`) and `min_le_left`. -/
theorem slopeChoice_le {X : Fin N → ℝ} (hX : Monotone X) {h : ℕ} (hh : h + 1 < N) :
    slopeChoice X h ≤ ext X (h + 1) := by
  exact max_le (ext_le_ext_succ hX hh) (min_le_left _ _)

/-- The chosen slopes are nondecreasing along the types.

Proof sketch. If `h = h'` this is `le_rfl`.  Otherwise `h + 1 ≤ h'` and
`slopeChoice X h ≤ ext X (h + 1)` (`slopeChoice_le`), `ext X (h + 1) ≤ ext X h'` (`hX` with
`ext_of_lt`), `ext X h' ≤ slopeChoice X h'` (`ext_le_slopeChoice`). -/
theorem slopeChoice_mono {X : Fin N → ℝ} (hX : Monotone X) {h h' : ℕ} (hle : h ≤ h')
    (hh' : h' < N) : slopeChoice X h ≤ slopeChoice X h' := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h1 : slopeChoice X h ≤ ext X (h + 1) := slopeChoice_le hX (by omega)
    have h2 : ext X (h + 1) ≤ ext X h' := by
      rw [ext_of_lt X (by omega : h + 1 < N), ext_of_lt X hh']
      exact hX (Fin.mk_le_mk.2 hlt)
    exact h1.trans (h2.trans (ext_le_slopeChoice X h'))

/-- The utility `rentUtility` is nonnegative.

Proof sketch. `Finset.sum_nonneg`: for `h ∈ range (N - 1)` both `h` and `h + 1` are below `N`,
so `0 ≤ ext v (h + 1) - ext v h` by `hv` (`ext_of_lt`, `sub_nonneg`); the second factor is
`max _ 0` in both branches (`split_ifs`, `le_max_right`); `mul_nonneg`. -/
theorem rentUtility_nonneg {v : Fin N → ℝ} (hv : Monotone v) (X : Fin N → ℝ) (i : Fin N) :
    0 ≤ rentUtility v X i := by
  unfold rentUtility
  refine Finset.sum_nonneg fun h hh => ?_
  have hh' : h + 1 < N := by simp at hh; omega
  have hd : 0 ≤ ext v (h + 1) - ext v h := by
    rw [ext_of_lt v hh', ext_of_lt v (by omega : h < N), sub_nonneg]
    exact hv (Fin.mk_le_mk.2 (Nat.le_succ h))
  refine mul_nonneg hd ?_
  split_ifs <;> exact le_max_right _ _

/-- The increments of `rentUtility`.

Proof sketch. Rewrite both values with `ext_of_lt`, unfold `rentUtility` and combine the two
sums with `← Finset.sum_sub_distrib`, `← mul_sub`.  For `k ≠ h` the two indicators
`k < h + 1` and `k < h` agree, so the term vanishes; for `k = h` (which is in `range (N - 1)`
because `h + 1 < N`) the bracket is `max θ 0 - max (-θ) 0 = θ` with `θ = slopeChoice X h`
(`max_zero_sub_max_neg_zero_eq_self`).  Use `Finset.sum_eq_single h`. -/
theorem rentUtility_succ_sub (v X : Fin N → ℝ) {h : ℕ} (hh : h + 1 < N) :
    ext (rentUtility v X) (h + 1) - ext (rentUtility v X) h =
      (ext v (h + 1) - ext v h) * slopeChoice X h := by
  rw [ext_of_lt _ hh, ext_of_lt _ (by omega : h < N)]
  unfold rentUtility
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single h]
  · simp only [lt_add_iff_pos_right, ite_true, lt_irrefl, ite_false, ← mul_sub,
      max_zero_sub_max_neg_zero_eq_self, zero_lt_one]
  · intro k _ hk
    have hiff : (k < h + 1) ↔ (k < h) := by omega
    simp only [hiff, sub_self]
  · intro hmem
    exact absurd (Finset.mem_range.2 (by omega)) hmem

/-- The utility `rentUtility` satisfies the incentive constraints between every pair of types.

Proof sketch. `ic_of_adjacent hv hX` applied to `u = rentUtility v X`: for `h + 1 < N` rewrite
the increment with `rentUtility_succ_sub v X hh`; with `d = ext v (h + 1) - ext v h ≥ 0`
(`hv`, `ext_of_lt`) the two bounds are `mul_le_mul_of_nonneg_left` applied to
`ext_le_slopeChoice X h` and `slopeChoice_le hX hh`, up to `mul_comm`. -/
theorem rentUtility_ic {v X : Fin N → ℝ} (hv : Monotone v) (hX : Monotone X) (i i' : Fin N) :
    rentUtility v X i' + X i' * (v i - v i') ≤ rentUtility v X i := by
  refine ic_of_adjacent hv hX (fun h hh => ?_) i i'
  rw [rentUtility_succ_sub v X hh]
  have hd : 0 ≤ ext v (h + 1) - ext v h := by
    rw [ext_of_lt v hh, ext_of_lt v (by omega : h < N), sub_nonneg]
    exact hv (Fin.mk_le_mk.2 (Nat.le_succ h))
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (ext_le_slopeChoice X h) hd
  · rw [mul_comm (ext X (h + 1))]
    exact mul_le_mul_of_nonneg_left (slopeChoice_le hX hh) hd

/-- The expectation of `rentUtility` under weights with sum one: each increment is paid by the
types above it on its positive part and by the types up to it on its negative part.

Proof sketch. Unfold `rentUtility`, push `w i` inside (`Finset.mul_sum`) and exchange the two
sums (`Finset.sum_comm`).  For fixed `h < N - 1`, split the sum over `i` according to
`h < i`: `∑ i, w i * (if h < i then P else Q) = P * ∑ i with h < i, w i + Q * ∑ i with i ≤ h, w i`
(`Finset.sum_ite`, `← Finset.mul_sum`, `not_lt`, `mul_comm`).  The first sum is
`1 - ext (cum w) h` by `sum_filter_lt_eq w hw1` and the second is `ext (cum w) h` by
`sum_filter_le_eq_ext_cum w` (both at `h < N`). -/
theorem sum_mul_rentUtility (v w X : Fin N → ℝ) (hw1 : ∑ i, w i = 1) :
    ∑ i, w i * rentUtility v X i =
      ∑ h ∈ range (N - 1), (ext v (h + 1) - ext v h) *
        (max (slopeChoice X h) 0 * (1 - ext (cum w) h) +
          max (-slopeChoice X h) 0 * ext (cum w) h) := by
  unfold rentUtility
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hhN : h < N := by simp at hh; omega
  have key : ∀ i : Fin N, w i * ((ext v (h + 1) - ext v h) *
      (if h < (i : ℕ) then max (slopeChoice X h) 0 else max (-slopeChoice X h) 0)) =
      (ext v (h + 1) - ext v h) * (if h < (i : ℕ) then w i * max (slopeChoice X h) 0
        else w i * max (-slopeChoice X h) 0) := by
    intro i; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, Finset.sum_ite,
    ← Finset.sum_mul, ← Finset.sum_mul, sum_filter_lt_eq w hw1 hhN]
  have hle : ∑ i ∈ univ.filter (fun i : Fin N => ¬ h < (i : ℕ)), w i = ext (cum w) h := by
    rw [← sum_filter_le_eq_ext_cum w hhN]
    simp only [not_lt]
  rw [hle]
  ring

/-- Net shares of opposite signs at two types: the chosen slope is zero. -/
example : slopeChoice ![-1 / 10, 1 / 5] 0 = 0 := by
  simp [slopeChoice, ext]
  norm_num

/-- At the last type the missing neighbour counts as zero. -/
example : slopeChoice ![-1 / 10, 1 / 5] 1 = 1 / 5 := by
  simp [slopeChoice, ext]

/-- With net shares `-2, -1, 2` the chosen slopes are `-1` and `0`, and the utility vanishes at
the middle type. -/
example : rentUtility ![0, 1, 3] ![-2, -1, 2] (1 : Fin 3) = 0 := by
  simp [rentUtility, slopeChoice, ext, Finset.sum_range_succ]

example : rentUtility ![0, 1, 3] ![-2, -1, 2] (0 : Fin 3) = 1 := by
  simp [rentUtility, slopeChoice, ext, Finset.sum_range_succ]

end FinPartnership

end Auctions
