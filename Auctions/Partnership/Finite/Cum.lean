/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Finite.Model

/-!
# Cumulative sums and gaps of finite sequences

Elementary facts about the extension by zero `ext`, the cumulative sums `cum` and the gap
`gap w M = cum M - cum w` of `Auctions.FinPartnership`:

* `ext_le_ext_succ`, `sum_univ_eq_sum_range_ext`: the extension by zero of a nondecreasing
  sequence, and a sum over the types as a sum over an initial segment of `ℕ`;
* `ext_cum`, `ext_cum_pred`: cumulative sums as sums over an initial segment of `ℕ`;
* `sum_filter_le_eq_ext_cum`, `sum_filter_lt_eq`: the total weight of the types up to an index
  is the cumulative sum there, and the total weight of the types above it is the rest;
* `sum_sub_mul_eq_sum_gap`: summation by parts, `∑ (w i - M i) * u i` as a sum over the gaps
  between consecutive types, for two sequences with the same total;
* `cum_mono`, `cum_mem_Icc`: cumulative sums of nonnegative weights are nondecreasing, and those
  of anchor weights lie in `[0, 1]`;
* `cum_diff`: a sequence is the sequence of cumulative sums of its increments;
* `gap_combo`: the gap is affine in the anchor weights.
-/

open Finset

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- Below `N` the extension by zero is the sequence itself. -/
theorem ext_of_lt (f : Fin N → ℝ) {h : ℕ} (hh : h < N) : ext f h = f ⟨h, hh⟩ := by
  simp [ext, hh]

/-- From `N` on the extension by zero vanishes. -/
theorem ext_of_le (f : Fin N → ℝ) {h : ℕ} (hh : N ≤ h) : ext f h = 0 := by
  simp [ext, not_lt.2 hh]

/-- The extension by zero at an index of `Fin N`. -/
@[simp]
theorem ext_val (f : Fin N → ℝ) (i : Fin N) : ext f (i : ℕ) = f i :=
  ext_of_lt f i.2

/-- The extension by zero of a nondecreasing sequence is nondecreasing between two consecutive
indices below `N`. -/
theorem ext_le_ext_succ {X : Fin N → ℝ} (hX : Monotone X) {h : ℕ} (hh : h + 1 < N) :
    ext X h ≤ ext X (h + 1) := by
  rw [ext_of_lt X (Nat.lt_of_succ_lt hh), ext_of_lt X hh]
  exact hX (Fin.mk_le_mk.2 (Nat.le_succ h))

/-- A sum over the types is the sum of the extension by zero over `range N`. -/
theorem sum_univ_eq_sum_range_ext (f : Fin N → ℝ) : ∑ i, f i = ∑ i ∈ range N, ext f i := by
  rw [← Fin.sum_univ_eq_sum_range (ext f) N]
  simp

/-- The cumulative sum at `h < N` is the sum of the first `h + 1` terms.

Proof sketch. `rw [ext_of_lt _ hh]`, unfold `cum`; the map `Fin.val` is injective and sends
`univ.filter (· ≤ ⟨h, hh⟩)` onto `range (h + 1)`: use `Finset.sum_bij` (or `Finset.sum_nbij`)
with `fun j _ => (j : ℕ)`, `ext_val` for the summands, and `Fin.le_def`, `Finset.mem_range`,
`Nat.lt_succ_iff` for the membership conditions; surjectivity uses `⟨j, by omega⟩`. -/
theorem ext_cum (w : Fin N → ℝ) {h : ℕ} (hh : h < N) :
    ext (cum w) h = ∑ j ∈ range (h + 1), ext w j := by
  rw [ext_of_lt _ hh]
  unfold cum
  rw [Finset.sum_filter]
  have h1 := Fin.sum_univ_eq_sum_range (fun j => if j ≤ h then ext w j else 0) N
  simp only [ext_val] at h1
  have h2 : (∑ i : Fin N, if i ≤ (⟨h, hh⟩ : Fin N) then w i else 0) =
      ∑ i : Fin N, if (i : ℕ) ≤ h then w i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.le_def]
  rw [h2, h1, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The total weight of the types up to the index `h < N` is the cumulative sum at `h`. -/
theorem sum_filter_le_eq_ext_cum (w : Fin N → ℝ) {h : ℕ} (hh : h < N) :
    ∑ i ∈ univ.filter (fun i : Fin N => (i : ℕ) ≤ h), w i = ext (cum w) h := by
  rw [ext_of_lt _ hh]
  simp [cum, Fin.le_def]

/-- For weights with sum one, the total weight of the types above the index `h < N` is one
minus the cumulative sum at `h`. -/
theorem sum_filter_lt_eq (w : Fin N → ℝ) (hw1 : ∑ i, w i = 1) {h : ℕ} (hh : h < N) :
    ∑ i ∈ univ.filter (fun i : Fin N => h < (i : ℕ)), w i = 1 - ext (cum w) h := by
  have h2 := Finset.sum_filter_add_sum_filter_not univ (fun i : Fin N => (i : ℕ) ≤ h) w
  simp only [not_le] at h2
  rw [sum_filter_le_eq_ext_cum w hh, hw1] at h2
  linarith

/-- The last cumulative sum is the total (both sides vanish when `N = 0`).

Proof sketch. Cases on `N`.  For `N = 0` both sides are `0` (`ext_of_le`, `Finset.univ_eq_empty`).
For `N = k + 1` rewrite the left side with `ext_cum w (Nat.lt_succ_self k)` and the right side
with `sum_univ_eq_sum_range_ext w`. -/
theorem ext_cum_pred (w : Fin N → ℝ) : ext (cum w) (N - 1) = ∑ i, w i := by
  cases N with
  | zero => simp [ext_of_le]
  | succ k =>
    rw [Nat.add_sub_cancel, ext_cum w (Nat.lt_succ_self k), sum_univ_eq_sum_range_ext w]

/-- **Summation by parts.**  For two sequences with the same total,
`∑ i, (w i - M i) * u i = ∑ h < N - 1, gap w M h * (u (h + 1) - u h)`.

Proof sketch. Write the left side as `∑ i ∈ range N, ext u i • ext c i` with `c = w - M`
(`sum_univ_eq_sum_range_ext`, then `Finset.sum_congr` with `ext_of_lt` for `i ∈ range N`) and
apply `Finset.sum_range_by_parts`
(`∑ i ∈ range n, f i • g i = f (n - 1) • ∑ i ∈ range n, g i
  - ∑ i ∈ range (n - 1), (f (i + 1) - f i) • ∑ j ∈ range (i + 1), g j`).
The first term vanishes because `∑ c = 0`.  In the second, for `i < N - 1`,
`∑ j ∈ range (i + 1), ext c j = ext (cum w) i - ext (cum M) i = -ext (gap w M) i`: the summand
is `ext w j - ext M j` for `j < N` (`ext_of_lt`), then `Finset.sum_sub_distrib`, `ext_cum`
(twice, from right to left) and `ext_of_lt` with the definition of `gap`; conclude with
`Finset.sum_congr` and `ring`.  The total `∑ i ∈ range N, ext c i` is `∑ i, (w i - M i)`
by `sum_univ_eq_sum_range_ext`.  The case `N = 0` is trivial. -/
theorem sum_sub_mul_eq_sum_gap {w M : Fin N → ℝ} (h : ∑ i, w i = ∑ i, M i) (u : Fin N → ℝ) :
    ∑ i, (w i - M i) * u i =
      ∑ h ∈ range (N - 1), ext (gap w M) h * (ext u (h + 1) - ext u h) := by
  have hc : ∀ j, ext (fun i => w i - M i) j = ext w j - ext M j := by
    intro j
    unfold ext
    split_ifs <;> simp
  have hL : ∑ i, (w i - M i) * u i =
      ∑ i ∈ range N, ext (fun i => w i - M i) i • ext u i := by
    rw [sum_univ_eq_sum_range_ext]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < N := Finset.mem_range.1 hi
    simp [ext_of_lt _ hi', smul_eq_mul]
  rw [hL, Finset.sum_range_by_parts']
  have h0 : ∑ i ∈ range N, ext (fun i => w i - M i) i = 0 := by
    rw [← sum_univ_eq_sum_range_ext, Finset.sum_sub_distrib, h, sub_self]
  rw [h0, zero_smul, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < N := by
    have := Finset.mem_range.1 hi
    omega
  have hs : ∑ j ∈ range (i + 1), ext (fun i => w i - M i) j =
      ext (cum w) i - ext (cum M) i := by
    simp only [hc, Finset.sum_sub_distrib, ext_cum _ hi']
  rw [hs, smul_eq_mul, ext_of_lt (cum w) hi', ext_of_lt (cum M) hi', ext_of_lt (gap w M) hi',
    gap]
  ring

/-- Cumulative sums of nonnegative weights are nondecreasing.

Proof sketch. For `i ≤ j`, `univ.filter (· ≤ i) ⊆ univ.filter (· ≤ j)`
(`Finset.monotone_filter_right` or `Finset.filter_subset_filter` with `le_trans`), then
`Finset.sum_le_sum_of_subset_of_nonneg`. -/
theorem cum_mono {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) : Monotone (cum w) := by
  intro i j hij
  unfold cum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hw k
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact le_trans hk hij

/-- Cumulative sums of anchor weights lie in `[0, 1]`.

Proof sketch. Lower bound: `Finset.sum_nonneg`.  Upper bound:
`Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)` gives `cum M i ≤ ∑ j, M j`,
which is `1` by `hM.2`. -/
theorem cum_mem_Icc {M : Fin N → ℝ} (hM : M ∈ anchors N) (i : Fin N) :
    cum M i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun j _ => hM.1 j, ?_⟩
  rw [← hM.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun j _ _ => hM.1 j

/-- A sequence is the sequence of cumulative sums of its increments.

Proof sketch. `funext i`; by `ext_val` and `ext_cum` it suffices to show, for every `h < N`,
`∑ j ∈ range (h + 1), ext (fun i => C i - if (i : ℕ) = 0 then 0 else ext C (i - 1)) j = ext C h`.
Induction on `h` with `Finset.sum_range_succ`: the base case is `C 0 - 0`, and the step adds
`ext C (h + 1) - ext C h` (`ext_of_lt`, `Nat.succ_ne_zero`, `Nat.add_sub_cancel`). -/
theorem cum_diff (C : Fin N → ℝ) :
    cum (fun i => C i - if (i : ℕ) = 0 then 0 else ext C (i - 1)) = C := by
  funext i
  have key : ∀ h, h < N →
      ∑ j ∈ range (h + 1),
        ext (fun i : Fin N => C i - if (i : ℕ) = 0 then 0 else ext C (i - 1)) j = ext C h := by
    intro h hh
    induction h with
    | zero => simp [ext_of_lt _ hh]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (Nat.lt_of_succ_lt hh), ext_of_lt _ hh, ext_of_lt _ hh]
      simp
  have := ext_cum (fun i : Fin N => C i - if (i : ℕ) = 0 then 0 else ext C (i - 1)) i.2
  rw [ext_val, key _ i.2, ext_val] at this
  exact this

/-- The gap is affine in the anchor weights.

Proof sketch. Unfold `gap`, `cum`; `Finset.sum_add_distrib`, `Finset.mul_sum`,
`Pi.add_apply`, `Pi.smul_apply`, `smul_eq_mul`; the remaining identity
`s * A + t * A' - F = s * (A - F) + t * (A' - F)` follows from `hst` (`linear_combination`). -/
theorem gap_combo (w M M' : Fin N → ℝ) {s t : ℝ} (hst : s + t = 1) (i : Fin N) :
    gap w (s • M + t • M') i = s * gap w M i + t * gap w M' i := by
  unfold gap cum
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  linear_combination (∑ j ∈ univ.filter (· ≤ i), w j) * hst

/-- The cumulative sums of `(1, 2, 3)` at the middle index. -/
example : cum ![1, 2, 3] (1 : Fin 3) = 3 := by
  simp [cum, Finset.sum_filter, Fin.sum_univ_succ]
  norm_num

end FinPartnership

end Auctions
