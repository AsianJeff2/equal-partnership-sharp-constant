/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Ironing.Abel
import Auctions.Partnership.Finite.Ironing.Projection

/-!
# Consequences of the variational inequality of an ironing

Let `g` be an ironing of `f` with the weights `w` (`IsIroning w f g`).  Each result below is the
variational inequality `∑ i, w i * (f i - g i) * (x i - g i) ≤ 0` at suitable nondecreasing test
sequences `x`: perturbations `g ± ε * G` with `G` constant on the level sets of `g`, and `g` minus
the indicator of an initial segment.  Positivity of the weights is used only for the bounds.

## Main results

* `FinPartnership.IsIroning.sum_mul_eq`: `∑ i, w i * G i * g i = ∑ i, w i * G i * f i` if `G` is
  constant on the level sets of `g`.
* `FinPartnership.IsIroning.cum_le`, `FinPartnership.IsIroning.cum_eq`: the cumulative sums of
  `w * g` are below those of `w * f`, with equality at every index after which `g` increases
  strictly (the last index is one).
* `FinPartnership.IsIroning.sum_filter_eq`: on each level set, `g` is the mean of `f` with the
  weights `w`.
* `FinPartnership.IsIroning.le_apply`, `FinPartnership.IsIroning.apply_le`: bounds of `f` are
  bounds of `g`.
* `FinPartnership.IsIroning.sum_mul_le`: `∑ i, w i * x i * f i ≤ ∑ i, w i * x i * g i` for
  every nondecreasing `x`.
-/

namespace Auctions

namespace FinPartnership

variable {N : ℕ} {w f g : Fin N → ℝ}

/-- A sequence that is constant on the level sets of an ironing `g` of `f` has the same weighted
sum against `g` and against `f`. -/
theorem IsIroning.sum_mul_eq (h : IsIroning w f g) (G : Fin N → ℝ)
    (hG : ∀ i j, g i = g j → G i = G j) :
    ∑ i, w i * G i * g i = ∑ i, w i * G i * f i := by
  obtain ⟨ε, hε, hp, hm⟩ := exists_pos_monotone_add_mul g G h.monotone hG
  have h1 := h.sum_le hp
  have h2 := h.sum_le hm
  have e1 : ∑ i, w i * (f i - g i) * (g i + ε * G i - g i) =
      ε * (∑ i, w i * G i * f i - ∑ i, w i * G i * g i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, w i * (f i - g i) * (g i - ε * G i - g i) =
      -(ε * (∑ i, w i * G i * f i - ∑ i, w i * G i * g i)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1] at h1
  rw [e2] at h2
  have h3 : ε * (∑ i, w i * G i * f i - ∑ i, w i * G i * g i) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 hε.ne'
  · linarith

/-- An ironing has the same weighted sum as the sequence. -/
theorem IsIroning.sum_eq (h : IsIroning w f g) : ∑ i, w i * g i = ∑ i, w i * f i := by
  simpa using h.sum_mul_eq (fun _ => 1) (fun _ _ _ => rfl)

/-- The cumulative sums of an ironing are below those of the sequence. -/
theorem IsIroning.cum_le (h : IsIroning w f g) (i : Fin N) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), w j * g j ≤
      ∑ j ∈ Finset.univ.filter (· ≤ i), w j * f j := by
  have h1 := h.sum_le (monotone_sub_indicator g h.monotone i)
  have e : ∑ j, w j * (f j - g j) * (g j - (if j ≤ i then 1 else 0) - g j) =
      -∑ j, ((if j ≤ i then w j * f j else 0) - if j ≤ i then w j * g j else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [e] at h1
  rw [Finset.sum_filter, Finset.sum_filter, ← sub_nonneg, ← Finset.sum_sub_distrib]
  linarith

/-- The cumulative sums of an ironing and of the sequence agree at every index `i` such that
`g i < g j` for all `j > i`: the last index, and the last index of every maximal run of equal
values of `g`. -/
theorem IsIroning.cum_eq (h : IsIroning w f g) (i : Fin N) (hi : ∀ j, i < j → g i < g j) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), w j * g j =
      ∑ j ∈ Finset.univ.filter (· ≤ i), w j * f j := by
  have key : ∀ j k, g j = g k → j ≤ i → k ≤ i := by
    intro j k hjk hj
    by_contra hk
    have h1 := hi k (not_le.1 hk)
    have h2 := h.monotone hj
    linarith
  have hG : ∀ j k, g j = g k → (if j ≤ i then (1 : ℝ) else 0) = if k ≤ i then 1 else 0 := by
    intro j k hjk
    have hiff : j ≤ i ↔ k ≤ i := ⟨key j k hjk, key k j hjk.symm⟩
    simp only [hiff]
  have h1 := h.sum_mul_eq (fun j => if j ≤ i then 1 else 0) hG
  have e : ∀ x : Fin N → ℝ, ∑ j, (if j ≤ i then w j * x j else 0) =
      ∑ j, w j * (if j ≤ i then 1 else 0) * x j := fun x =>
    Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [Finset.sum_filter, Finset.sum_filter, e g, e f]
  exact h1

/-- On the level set `{i | g i = c}` of an ironing `g`, the weighted sum of `f` is `c` times the
sum of the weights: `g` is the mean of `f` over each of its level sets. -/
theorem IsIroning.sum_filter_eq (h : IsIroning w f g) (c : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => g i = c), w i * f i =
      c * ∑ i ∈ Finset.univ.filter (fun i => g i = c), w i := by
  have h1 := h.sum_mul_eq (fun i => if g i = c then 1 else 0)
    (fun i j hij => by simp only [hij])
  have e1 : ∑ i, (if g i = c then w i * f i else 0) =
      ∑ i, w i * (if g i = c then 1 else 0) * f i :=
    Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have e2 : ∑ i, (if g i = c then c * w i else 0) =
      ∑ i, w i * (if g i = c then 1 else 0) * g i :=
    Finset.sum_congr rfl fun i _ => by
      split_ifs with hc
      · rw [hc]
        ring
      · ring
  rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, e1, e2]
  exact h1.symm

/-- For positive weights a lower bound of the sequence is a lower bound of its ironing. -/
theorem IsIroning.le_apply (hw : ∀ i, 0 < w i) (h : IsIroning w f g) {c : ℝ}
    (hc : ∀ i, c ≤ f i) (i : Fin N) : c ≤ g i := by
  have h1 := h.sum_filter_eq (g i)
  have hpos : 0 < ∑ j ∈ Finset.univ.filter (fun j => g j = g i), w j :=
    Finset.sum_pos (fun j _ => hw j) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩
  have h2 : c * ∑ j ∈ Finset.univ.filter (fun j => g j = g i), w j ≤
      ∑ j ∈ Finset.univ.filter (fun j => g j = g i), w j * f j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 := mul_le_mul_of_nonneg_left (hc j) (hw j).le
    linarith
  rw [h1] at h2
  exact le_of_mul_le_mul_right h2 hpos

/-- For positive weights an upper bound of the sequence is an upper bound of its ironing. -/
theorem IsIroning.apply_le (hw : ∀ i, 0 < w i) (h : IsIroning w f g) {c : ℝ}
    (hc : ∀ i, f i ≤ c) (i : Fin N) : g i ≤ c := by
  have h1 := h.sum_filter_eq (g i)
  have hpos : 0 < ∑ j ∈ Finset.univ.filter (fun j => g j = g i), w j :=
    Finset.sum_pos (fun j _ => hw j) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩
  have h2 : ∑ j ∈ Finset.univ.filter (fun j => g j = g i), w j * f j ≤
      c * ∑ j ∈ Finset.univ.filter (fun j => g j = g i), w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 := mul_le_mul_of_nonneg_left (hc j) (hw j).le
    linarith
  rw [h1] at h2
  exact le_of_mul_le_mul_right h2 hpos

/-- Against a nondecreasing sequence, the weighted sum of `f` is at most that of its ironing. -/
theorem IsIroning.sum_mul_le (h : IsIroning w f g) {x : Fin N → ℝ} (hx : Monotone x) :
    ∑ i, w i * x i * f i ≤ ∑ i, w i * x i * g i := by
  have h1 := h.sum_mul_eq g (fun _ _ e => e)
  have h2 := h.sum_le hx
  have e : ∑ i, w i * (f i - g i) * (x i - g i) =
      (∑ i, w i * x i * f i - ∑ i, w i * x i * g i) -
        (∑ i, w i * g i * f i - ∑ i, w i * g i * g i) := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at h2
  linarith

/-! ### Sanity checks -/

/-- The cumulative sums in the example `w = (1, 1)`, `f = (3, 1)`, `g = (2, 2)`: at the first
index `2 ≤ 3`, and at the last index `4 = 4`. -/
example : ∑ j ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), (![1, 1] : Fin 2 → ℝ) j * ![2, 2] j ≤
    ∑ j ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), (![1, 1] : Fin 2 → ℝ) j * ![3, 1] j := by
  have h0 : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by decide
  rw [h0]
  norm_num

example : ∑ j ∈ Finset.univ.filter (· ≤ (1 : Fin 2)), (![1, 1] : Fin 2 → ℝ) j * ![2, 2] j =
    ∑ j ∈ Finset.univ.filter (· ≤ (1 : Fin 2)), (![1, 1] : Fin 2 → ℝ) j * ![3, 1] j := by
  have h1 : Finset.univ.filter (· ≤ (1 : Fin 2)) = Finset.univ := by decide
  rw [h1]
  norm_num [Fin.sum_univ_two]

end FinPartnership

end Auctions
