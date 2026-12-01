/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Finite.Model

/-!
# Extension by zero, cumulative sums and gaps: basic lemmas

Bookkeeping for one side of a finite instance (`N` types): the values of `ext`, sums over
`Fin N` written as sums over `Finset.range`, the cumulative sums `cum` as range sums, the step
of `cum` and of `gap` from one type to the next, the last gap, summation by parts against the
gaps, products over intervals of `Fin N` as products over intervals of natural numbers, and
monotonicity of a finite sequence from its consecutive steps.

All statements are elementary; the later files of the folder use them to do index arithmetic in
`ℕ` instead of `Fin N`.

Further facts about the extension by zero `ext`, the cumulative sums `cum` and the gap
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

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-! ### Extension by zero -/

/-- Inside the range, `ext f` is `f`. -/
theorem ext_of_lt (f : Fin N → ℝ) {h : ℕ} (hh : h < N) : ext f h = f ⟨h, hh⟩ := by
  simp [ext, hh]

/-- Outside the range, `ext f` is zero. -/
theorem ext_of_le (f : Fin N → ℝ) {h : ℕ} (hh : N ≤ h) : ext f h = 0 := by
  simp [ext, Nat.not_lt.mpr hh]

/-- `ext f` at (the value of) an index of `Fin N`. -/
@[simp]
theorem ext_val (f : Fin N → ℝ) (i : Fin N) : ext f (i : ℕ) = f i := by
  simp [ext]

/-- `ext` of the restriction of a sequence on `ℕ`. -/
theorem ext_restrict (g : ℕ → ℝ) {h : ℕ} (hh : h < N) : ext (fun i : Fin N => g i) h = g h := by
  simp [ext, hh]

/-- `ext` is additive. -/
theorem ext_add (f g : Fin N → ℝ) (h : ℕ) : ext (f + g) h = ext f h + ext g h := by
  unfold ext; split_ifs <;> simp

/-- `ext` commutes with multiplication by a constant. -/
theorem ext_smul (c : ℝ) (f : Fin N → ℝ) (h : ℕ) : ext (c • f) h = c * ext f h := by
  unfold ext; split_ifs <;> simp

/-- `ext` of a difference. -/
theorem ext_sub (f g : Fin N → ℝ) (h : ℕ) : ext (f - g) h = ext f h - ext g h := by
  unfold ext; split_ifs <;> simp

/-- `ext f` at the successor of an index, when the successor is an index. -/
theorem ext_succ_of_eq (f : Fin N → ℝ) {i j : Fin N} (h : (i : ℕ) + 1 = j) :
    ext f ((i : ℕ) + 1) = f j := by
  rw [h, ext_val]

/-- `ext f` at the predecessor of an index, when the predecessor is an index. -/
theorem ext_pred_of_eq (f : Fin N → ℝ) {i j : Fin N} (h : (i : ℕ) + 1 = j) :
    ext f ((j : ℕ) - 1) = f i := by
  rw [← h, Nat.add_sub_cancel, ext_val]

/-! ### Sums and products over `Fin N` as sums and products over natural numbers -/

/-- A sum over `Fin N` is the sum of the extension over `Finset.range N`. -/
theorem sum_eq_sum_range_ext (f : Fin N → ℝ) : ∑ i, f i = ∑ h ∈ Finset.range N, ext f h := by
  rw [← Fin.sum_univ_eq_sum_range (fun h => ext f h) N]
  simp

/-- The terms guarded by `i + 1 < N` are the terms with index in `Finset.range (N - 1)`. -/
theorem sum_ite_succ_lt (A : ℕ → ℝ) :
    ∑ i : Fin N, (if (i : ℕ) + 1 < N then A i else 0) = ∑ h ∈ Finset.range (N - 1), A h := by
  rw [Fin.sum_univ_eq_sum_range (fun h => if h + 1 < N then A h else 0) N]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
    simp only [lt_irrefl, ite_false, add_zero]
    exact Finset.sum_congr rfl fun h hh => by simp [Finset.mem_range.mp hh]

/-- The terms guarded by `0 < i` are the shifted terms with index in `Finset.range (N - 1)`. -/
theorem sum_ite_pos (B : ℕ → ℝ) :
    ∑ i : Fin N, (if 0 < (i : ℕ) then B i else 0) = ∑ h ∈ Finset.range (N - 1), B (h + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun h => if 0 < h then B h else 0) N]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ', Nat.add_sub_cancel]
    simp

/-- A product over a closed interval of `Fin N` is the product over the interval of the
values. -/
theorem prod_Icc_fin (g : ℕ → ℝ) (i j : Fin N) :
    ∏ h ∈ Finset.Icc i j, g h = ∏ h ∈ Finset.Icc (i : ℕ) j, g h := by
  rw [← Fin.map_valEmbedding_Icc, Finset.prod_map]
  rfl

/-- A product over a half-open interval of `Fin N` is the product over the interval of the
values. -/
theorem prod_Ioc_fin (g : ℕ → ℝ) (i j : Fin N) :
    ∏ h ∈ Finset.Ioc i j, g h = ∏ h ∈ Finset.Ioc (i : ℕ) j, g h := by
  rw [← Fin.map_valEmbedding_Ioc, Finset.prod_map]
  rfl

/-! ### Cumulative sums -/

/-- The cumulative sum at `i` is the sum of the first `i + 1` terms. -/
theorem cum_eq_sum_range (w : Fin N → ℝ) (i : Fin N) :
    cum w i = ∑ h ∈ Finset.range ((i : ℕ) + 1), ext w h := by
  unfold cum
  have h1 : ∀ a : Fin N, (if a ≤ i then w a else 0) =
      (fun h : ℕ => if h ≤ (i : ℕ) then ext w h else 0) a := fun a => by
    simp only [ext_val, ← Fin.val_fin_le]
  rw [Finset.sum_filter, Finset.sum_congr rfl fun a _ => h1 a,
    Fin.sum_univ_eq_sum_range (fun h => if h ≤ (i : ℕ) then ext w h else 0) N, ← Finset.sum_filter]
  congr 1
  ext h
  have := i.2
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The step of the cumulative sums from a type to the next. -/
theorem cum_succ (w : Fin N → ℝ) {i j : Fin N} (h : (i : ℕ) + 1 = j) :
    cum w j = cum w i + w j := by
  rw [cum_eq_sum_range, cum_eq_sum_range, ← h, Finset.sum_range_succ, h, ext_val]

/-- The cumulative sum at the first type. -/
theorem cum_zero (w : Fin N → ℝ) {i : Fin N} (h : (i : ℕ) = 0) : cum w i = w i := by
  rw [cum_eq_sum_range, h, Finset.sum_range_one, ← h, ext_val]

/-- The cumulative sum at the last type is the total. -/
theorem cum_last (w : Fin N → ℝ) {i : Fin N} (h : (i : ℕ) + 1 = N) : cum w i = ∑ l, w l := by
  rw [cum_eq_sum_range, h, sum_eq_sum_range_ext]

/-- Cumulative sums of nonnegative weights are nonnegative. -/
theorem cum_nonneg {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin N) : 0 ≤ cum w i :=
  Finset.sum_nonneg fun j _ => hw j

/-- Cumulative sums of nonnegative weights are nondecreasing. -/
theorem cum_mono {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) : Monotone (cum w) := by
  intro i j hij
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => hw l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact hl.trans hij

/-- Cumulative sums of nonnegative weights are at most the total. -/
theorem cum_le_sum {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin N) : cum w i ≤ ∑ l, w l :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ => hw l

/-! ### Gaps -/

/-- The step of the gap from a type to the next. -/
theorem gap_succ (w M : Fin N → ℝ) {i j : Fin N} (h : (i : ℕ) + 1 = j) :
    gap w M j = gap w M i + (M j - w j) := by
  unfold gap
  rw [cum_succ M h, cum_succ w h]
  ring

/-- The gap at the first type. -/
theorem gap_zero (w M : Fin N → ℝ) {i : Fin N} (h : (i : ℕ) = 0) : gap w M i = M i - w i := by
  unfold gap
  rw [cum_zero M h, cum_zero w h]

/-- The gap at the last type vanishes when the two sequences have the same total. -/
theorem gap_last {w M : Fin N → ℝ} (hsum : ∑ i, M i = ∑ i, w i) {i : Fin N}
    (h : (i : ℕ) + 1 = N) : gap w M i = 0 := by
  unfold gap
  rw [cum_last M h, cum_last w h, hsum, sub_self]

/-- The gap at the first type, on natural indices. -/
theorem ext_gap_zero (w M : Fin N → ℝ) : ext (gap w M) 0 = ext M 0 - ext w 0 := by
  by_cases hN : 0 < N
  · rw [ext_of_lt _ hN, ext_of_lt _ hN, ext_of_lt _ hN, gap_zero w M rfl]
  · rw [ext_of_le _ (by omega), ext_of_le _ (by omega), ext_of_le _ (by omega), sub_zero]

/-- The step of the gap, on natural indices. -/
theorem ext_gap_succ (w M : Fin N → ℝ) {h : ℕ} (hh : h + 1 < N) :
    ext (gap w M) (h + 1) = ext (gap w M) h + (ext M (h + 1) - ext w (h + 1)) := by
  rw [ext_of_lt _ hh, ext_of_lt _ (Nat.lt_of_succ_lt hh), ext_of_lt _ hh, ext_of_lt _ hh]
  exact gap_succ w M rfl

/-- Summation by parts against the gaps up to the type `n`:
`∑_{h < n} D_h * (v_{h + 1} - v_h) = D_n * v_n - ∑_{h ≤ n} (M_h - w_h) * v_h`, where
`D = gap w M`. -/
theorem sum_range_gap_mul_sub (w M v : Fin N → ℝ) {n : ℕ} (hn : n < N) :
    ∑ h ∈ Finset.range n, ext (gap w M) h * (ext v (h + 1) - ext v h) =
      ext (gap w M) n * ext v n -
        ∑ h ∈ Finset.range (n + 1), (ext M h - ext w h) * ext v h := by
  induction n with
  | zero => simp [ext_gap_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (Nat.lt_of_succ_lt hn), Finset.sum_range_succ _ (n + 1),
      ext_gap_succ w M hn]
    ring

/-- Summation by parts against the gaps: if `M` and `w` have the same total then
`∑_{h < N - 1} D_h * (v_{h + 1} - v_h) = ∑ i, (w i - M i) * v i`, where `D = gap w M`. -/
theorem sum_gap_mul_sub {w M : Fin N → ℝ} (hsum : ∑ i, M i = ∑ i, w i) (v : Fin N → ℝ) :
    ∑ h ∈ Finset.range (N - 1), ext (gap w M) h * (ext v (h + 1) - ext v h) =
      ∑ i, (w i - M i) * v i := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN1 : N - 1 < N := by omega
    have hlast : ext (gap w M) (N - 1) = 0 := by
      rw [ext_of_lt _ hN1]
      exact gap_last hsum (Nat.sub_add_cancel hN)
    rw [sum_range_gap_mul_sub w M v hN1, hlast, Nat.sub_add_cancel hN, zero_mul, zero_sub,
      sum_eq_sum_range_ext, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hh' := Finset.mem_range.mp hh
    simp only [ext_of_lt _ hh']
    ring

/-! ### Monotone sequences -/

/-- A finite sequence that does not decrease from each type to the next is nondecreasing. -/
theorem monotone_of_forall_succ_le {f : Fin N → ℝ}
    (h : ∀ i j : Fin N, (i : ℕ) + 1 = j → f i ≤ f j) : Monotone f := by
  intro i j hij
  obtain ⟨d, hd⟩ : ∃ d, (j : ℕ) = i + d := ⟨j - i, by have := Fin.le_def.mp hij; omega⟩
  induction d generalizing j with
  | zero =>
    have hji : i = j := Fin.ext (by omega)
    rw [hji]
  | succ d ih =>
    have hl : (i : ℕ) + d < N := by have := j.2; omega
    exact (ih (j := ⟨i + d, hl⟩) (Fin.le_def.mpr (Nat.le_add_right _ _)) rfl).trans
      (h ⟨i + d, hl⟩ j (by simp only; omega))

/-! ### Initial segments of `ℕ`, summation by parts and the anchor weights -/

section

open Finset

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
end

end FinPartnership

end Auctions
