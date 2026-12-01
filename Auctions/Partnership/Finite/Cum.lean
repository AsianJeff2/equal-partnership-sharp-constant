/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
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

end FinPartnership

end Auctions
