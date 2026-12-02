/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Summation by parts against a nondecreasing sequence on `Fin N`

Elementary facts about finite sums `∑ i, a i * x i` with `x : Fin N → ℝ` nondecreasing, in terms
of the partial sums `∑ j ∈ Finset.univ.filter (· ≤ i), a j`.  They are the two halves of the
summation by parts `∑ i, a i * x i = x_last * A_last - ∑ i, (x (i + 1) - x i) * A i`, stated
without successors and proved by induction on `N`, and two facts about perturbations of a
nondecreasing sequence.  Nothing here depends on the ironing.

## Main results

* `FinPartnership.sum_mul_le_mul_sum_of_cum_nonneg`: if the partial sums of `a` are nonnegative,
  `x` is nondecreasing and `x ≤ c`, then `∑ i, a i * x i ≤ c * ∑ i, a i`.
* `FinPartnership.sum_mul_eq_mul_sum_of_cum_eq_zero`: if `g` is nondecreasing, `g ≤ c`, and the
  partial sum of `a` vanishes at every index where `g` increases strictly (the last index counts
  if `g` is below `c` there), then `∑ i, a i * g i = c * ∑ i, a i`.
* `FinPartnership.exists_pos_monotone_add_mul`: a nondecreasing `g` stays nondecreasing after
  adding `± ε * G`, for some `ε > 0`, if `G` is constant on the level sets of `g`.
* `FinPartnership.monotone_sub_indicator`: subtracting the indicator of an initial segment
  keeps a sequence nondecreasing.
-/

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-! ### Partial sums -/

/-- The partial sums of a sequence on `Fin (N + 1)` at the indices below the last one are the
partial sums of its restriction to `Fin N`. -/
theorem sum_filter_le_castSucc (a : Fin (N + 1) → ℝ) (i : Fin N) :
    ∑ j ∈ Finset.univ.filter (· ≤ i.castSucc), a j =
      ∑ j ∈ Finset.univ.filter (· ≤ i), a j.castSucc := by
  have h : Finset.univ.filter (· ≤ i.castSucc) =
      (Finset.univ.filter (· ≤ i)).map Fin.castSuccEmb := by
    ext j
    induction j using Fin.lastCases with
    | last => simp [Fin.castSucc_ne_last]
    | cast k => simp
  rw [h, Finset.sum_map]
  rfl

/-- At a greatest index the partial sum is the whole sum. -/
theorem sum_filter_le_eq_sum (a : Fin N → ℝ) (i : Fin N) (hi : ∀ j, j ≤ i) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), a j = ∑ j, a j := by
  rw [Finset.filter_true_of_mem fun j _ => hi j]

/-- If the partial sum of `a` vanishes at every greatest index, the sum of `a` is zero (there
is a greatest index unless `N = 0`). -/
theorem sum_eq_zero_of_cum_eq_zero (a : Fin N → ℝ)
    (ha : ∀ i, (∀ j, j ≤ i) → ∑ j ∈ Finset.univ.filter (· ≤ i), a j = 0) : ∑ i, a i = 0 := by
  cases N with
  | zero => simp
  | succ M =>
    rw [← sum_filter_le_eq_sum a (Fin.last M) Fin.le_last]
    exact ha _ Fin.le_last

/-! ### Summation by parts, inequality -/

/-- If the partial sums of `a` are nonnegative, `x` is nondecreasing and `x ≤ c`, then
`∑ i, a i * x i ≤ c * ∑ i, a i`.  The proof is by induction on `N`: the restrictions to the
indices below the last one satisfy the hypotheses with the bound `x (Fin.last N)`. -/
theorem sum_mul_le_mul_sum_of_cum_nonneg (a x : Fin N → ℝ) (c : ℝ) (hx : Monotone x)
    (hc : ∀ i, x i ≤ c) (ha : ∀ i, 0 ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), a j) :
    ∑ i, a i * x i ≤ c * ∑ i, a i := by
  induction N generalizing c with
  | zero => simp
  | succ M ih =>
    have h1 := ih (fun i => a i.castSucc) (fun i => x i.castSucc) (x (Fin.last M))
      (hx.comp Fin.strictMono_castSucc.monotone) (fun i => hx (Fin.le_last _))
      (fun i => by rw [← sum_filter_le_castSucc a i]; exact ha _)
    have h2 : 0 ≤ ∑ i, a i := by
      have h := ha (Fin.last M)
      rwa [Finset.filter_true_of_mem fun j _ => Fin.le_last j] at h
    rw [Fin.sum_univ_castSucc] at h2
    have h3 := mul_le_mul_of_nonneg_right (hc (Fin.last M)) h2
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := a)]
    linarith

/-- If the partial sums of `a` are nonnegative and the whole sum is zero, then
`∑ i, a i * x i ≤ 0` for every nondecreasing `x`. -/
theorem sum_mul_nonpos_of_cum_nonneg (a x : Fin N → ℝ) (hx : Monotone x)
    (ha : ∀ i, 0 ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), a j) (hsum : ∑ i, a i = 0) :
    ∑ i, a i * x i ≤ 0 := by
  have h := sum_mul_le_mul_sum_of_cum_nonneg a x (∑ i, |x i|) hx
    (fun i => (le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i))) ha
  rwa [hsum, mul_zero] at h

/-! ### Summation by parts, equality -/

/-- Let `g` be nondecreasing with `g ≤ c`, and let the partial sum of `a` vanish at every index
`i` such that `g i < g j` for all `j > i` and `g i < c`.  Then `∑ i, a i * g i = c * ∑ i, a i`.
The proof is by induction on `N`: the restrictions to the indices below the last one satisfy the
hypotheses with the bound `g (Fin.last N)`, and if `g (Fin.last N) < c` the sum of `a` is zero. -/
theorem sum_mul_eq_mul_sum_of_cum_eq_zero (a g : Fin N → ℝ) (c : ℝ) (hg : Monotone g)
    (hc : ∀ i, g i ≤ c)
    (ha : ∀ i, (∀ j, i < j → g i < g j) → g i < c →
      ∑ j ∈ Finset.univ.filter (· ≤ i), a j = 0) :
    ∑ i, a i * g i = c * ∑ i, a i := by
  induction N generalizing c with
  | zero => simp
  | succ M ih =>
    have h1 := ih (fun i => a i.castSucc) (fun i => g i.castSucc) (g (Fin.last M))
      (hg.comp Fin.strictMono_castSucc.monotone) (fun i => hg (Fin.le_last _))
      (fun i hi hlt => by
        rw [← sum_filter_le_castSucc a i]
        refine ha _ (fun j hj => ?_) (hlt.trans_le (hc _))
        induction j using Fin.lastCases with
        | last => exact hlt
        | cast k => exact hi k (Fin.castSucc_lt_castSucc_iff.1 hj))
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := a), h1]
    rcases (hc (Fin.last M)).eq_or_lt with h | h
    · rw [h]
      ring
    · have h0 := ha (Fin.last M) (fun j hj => absurd (Fin.le_last j) (not_le.2 hj)) h
      rw [Finset.filter_true_of_mem fun j _ => Fin.le_last j, Fin.sum_univ_castSucc] at h0
      rw [h0, mul_zero]
      have h4 : g (Fin.last M) * (∑ i : Fin M, a i.castSucc + a (Fin.last M)) = 0 := by
        rw [h0, mul_zero]
      linarith

/-- If `g` is nondecreasing and the partial sum of `a` vanishes at every index `i` such that
`g i < g j` for all `j > i` (the last index is one), then `∑ i, a i * g i = 0`. -/
theorem sum_mul_eq_zero_of_cum_eq_zero (a g : Fin N → ℝ) (hg : Monotone g)
    (ha : ∀ i, (∀ j, i < j → g i < g j) → ∑ j ∈ Finset.univ.filter (· ≤ i), a j = 0) :
    ∑ i, a i * g i = 0 := by
  cases N with
  | zero => simp
  | succ M =>
    have h0 := ha (Fin.last M) (fun j hj => absurd (Fin.le_last j) (not_le.2 hj))
    rw [Finset.filter_true_of_mem fun j _ => Fin.le_last j] at h0
    rw [sum_mul_eq_mul_sum_of_cum_eq_zero a g (g (Fin.last M)) hg (fun i => hg (Fin.le_last i))
      (fun i hi _ => ha i hi), h0, mul_zero]

/-! ### Perturbations of a nondecreasing sequence -/

/-- If `g` is nondecreasing and `G` is constant on the level sets of `g`, then for some `ε > 0`
both `g + ε * G` and `g - ε * G` are nondecreasing: each of the finitely many inequalities
`g i + t * G i ≤ g j + t * G j`, `i ≤ j`, holds for all `t` if `g i = g j` and for `t` near `0`
if `g i < g j`. -/
theorem exists_pos_monotone_add_mul (g G : Fin N → ℝ) (hg : Monotone g)
    (hG : ∀ i j, g i = g j → G i = G j) :
    ∃ ε : ℝ, 0 < ε ∧ Monotone (fun i => g i + ε * G i) ∧ Monotone (fun i => g i - ε * G i) := by
  have key : ∀ᶠ t in nhds (0 : ℝ), ∀ i j, i ≤ j → g i + t * G i ≤ g j + t * G j := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i ≤ j
    · rcases (hg hij).eq_or_lt with h | h
      · refine Filter.Eventually.of_forall fun t _ => ?_
        rw [h, hG i j h]
      · have hc : ContinuousAt (fun t : ℝ => g i + t * G i) 0 := by fun_prop
        have hc' : ContinuousAt (fun t : ℝ => g j + t * G j) 0 := by fun_prop
        have hlt := hc.eventually_lt hc' (by simpa using h)
        exact hlt.mono fun t ht _ => ht.le
    · exact Filter.Eventually.of_forall fun t h => absurd h hij
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 key
  have hd : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  have hd' : dist (-(δ / 2)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  refine ⟨δ / 2, half_pos hδ, fun i j hij => hball hd i j hij, fun i j hij => ?_⟩
  have h := hball hd' i j hij
  dsimp only
  linarith

/-- Subtracting the indicator of an initial segment from a nondecreasing sequence gives a
nondecreasing sequence. -/
theorem monotone_sub_indicator (g : Fin N → ℝ) (hg : Monotone g) (i : Fin N) :
    Monotone fun j => g j - if j ≤ i then 1 else 0 := by
  intro j k hjk
  have h := hg hjk
  dsimp only
  by_cases hk : k ≤ i
  · rw [ite_eq_left hk, ite_eq_left (hjk.trans hk)]
    linarith
  · rw [ite_eq_right hk]
    split_ifs <;> linarith

/-! ### Sanity checks -/

/-- The hypothesis on the partial sums cannot be dropped in `sum_mul_nonpos_of_cum_nonneg`:
for `a = (-1, 1)` and `x = (0, 1)` the sum is `1`. -/
example : ∑ i, (![-1, 1] : Fin 2 → ℝ) i * (![0, 1] : Fin 2 → ℝ) i = 1 := by
  simp [Fin.sum_univ_two]

end FinPartnership

end Auctions
