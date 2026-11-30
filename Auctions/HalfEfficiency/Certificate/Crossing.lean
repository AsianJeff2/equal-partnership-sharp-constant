/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Two single-crossing lemmas for finite sums

This file contains two elementary facts about real sequences, independent of the rest of the
library.

## Main results

* `Auctions.sum_mul_mul_nonneg_of_single_crossing`: a form of the Chebyshev sum inequality.  If
  `D` changes sign at most once, from nonnegative to nonpositive, the weights `ω` are
  nonnegative and `g` is nonnegative and nonincreasing, then `0 ≤ ∑ D t * ω t` implies
  `0 ≤ ∑ D t * ω t * g t`.
* `Auctions.le_of_lt_of_ratio`: two sequences `c`, `e` with `c 1 = e 1`, where `e` has the
  ratios `ρ j` and the set of `j` at which `c` grows at least by the ratio `ρ j` is an initial
  segment, cross at most once: once `c` is below `e` it stays weakly below.  Stated with
  multipliers, so no sign condition on `c`, `e` and no quotient is needed.
-/

open Finset

namespace Auctions

variable {k : ℕ} {D ω g c e ρ : ℕ → ℝ}

/-- **Chebyshev sum inequality, single-crossing form.**  Let `t₁` be the first index with
`D t₁ < 0` (if there is none, every term is nonnegative).  Then every term
`D t * ω t * (g t - g t₁)` is nonnegative, and the sum is their sum plus `g t₁` times
`∑ D t * ω t`. -/
theorem sum_mul_mul_nonneg_of_single_crossing
    (hω : ∀ t < k, 0 ≤ ω t) (hg : ∀ t < k, 0 ≤ g t)
    (hga : ∀ t t', t ≤ t' → t' < k → g t' ≤ g t)
    (hD : ∀ t t', t ≤ t' → t' < k → D t < 0 → D t' ≤ 0)
    (h : 0 ≤ ∑ t ∈ range k, D t * ω t) : 0 ≤ ∑ t ∈ range k, D t * ω t * g t := by
  classical
  by_cases hall : ∀ t < k, 0 ≤ D t
  · exact sum_nonneg fun t ht => mul_nonneg (mul_nonneg (hall t (mem_range.1 ht))
      (hω t (mem_range.1 ht))) (hg t (mem_range.1 ht))
  · have hex : ∃ t, t < k ∧ D t < 0 := by
      simpa only [not_forall, not_le, exists_prop] using hall
    obtain ⟨ht₁k, ht₁D⟩ := Nat.find_spec hex
    have key : ∀ t ∈ range k, 0 ≤ D t * ω t * (g t - g (Nat.find hex)) := by
      intro t ht
      have htk := mem_range.1 ht
      rcases lt_or_ge t (Nat.find hex) with hlt | hge
      · have h0 : 0 ≤ D t := by
          by_contra hneg
          exact Nat.find_min hex hlt ⟨htk, not_le.1 hneg⟩
        exact mul_nonneg (mul_nonneg h0 (hω t htk)) (sub_nonneg.2 (hga t _ hlt.le ht₁k))
      · have h0 : D t ≤ 0 := hD _ t hge htk ht₁D
        exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0 (hω t htk))
          (sub_nonpos.2 (hga _ t hge htk))
    have e : ∑ t ∈ range k, D t * ω t * g t
        = ∑ t ∈ range k, D t * ω t * (g t - g (Nat.find hex))
          + g (Nat.find hex) * ∑ t ∈ range k, D t * ω t := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by ring
    rw [e]
    exact add_nonneg (sum_nonneg key) (mul_nonneg (hg _ ht₁k) h)

/-- If `c` grows at least by the ratio `ρ i` at every index `1 ≤ i < j`, then `e j ≤ c j`.

Induction on `j` from `1` (`Nat.le_induction`): `e 1 = c 1`, and for `i < j`
`e (i + 1) = ρ i * e i ≤ ρ i * c i ≤ c (i + 1)` by `he`, the induction hypothesis with
`mul_le_mul_of_nonneg_left` (`hρ`), and `h`.  Carry the bound `j ≤ k + 1` inside the induction
statement (`i < j ≤ k + 1` gives `i ≤ k`). -/
theorem le_of_forall_ratio_le (hρ : ∀ i, 1 ≤ i → i ≤ k → 0 < ρ i)
    (he : ∀ i, 1 ≤ i → i ≤ k → e (i + 1) = ρ i * e i) (h1 : c 1 = e 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j ≤ k + 1) (h : ∀ i, 1 ≤ i → i < j → ρ i * c i ≤ c (i + 1)) : e j ≤ c j := by
  induction j, hj1 using Nat.le_induction with
  | base => exact h1.ge
  | succ i hi ih =>
    have hik : i ≤ k := by omega
    calc e (i + 1) = ρ i * e i := he i hi hik
      _ ≤ ρ i * c i :=
        mul_le_mul_of_nonneg_left (ih (by omega) fun i' hi' hi'j => h i' hi' (by omega))
          (hρ i hi hik).le
      _ ≤ c (i + 1) := h i hi (by omega)

/-- If `c j ≤ e j` and `c` grows at most by the ratio `ρ i` at every index `j ≤ i < j'`, then
`c j' ≤ e j'`.

Induction on `j'` from `j` (`Nat.le_induction`):
`c (i + 1) ≤ ρ i * c i ≤ ρ i * e i = e (i + 1)` by `h`, the induction hypothesis with
`mul_le_mul_of_nonneg_left` (`hρ`), and `he`. -/
theorem le_of_forall_le_ratio (hρ : ∀ i, 1 ≤ i → i ≤ k → 0 < ρ i)
    (he : ∀ i, 1 ≤ i → i ≤ k → e (i + 1) = ρ i * e i) {j j' : ℕ} (hj1 : 1 ≤ j) (hjj' : j ≤ j')
    (hj'k : j' ≤ k + 1) (hcj : c j ≤ e j) (h : ∀ i, j ≤ i → i < j' → c (i + 1) ≤ ρ i * c i) :
    c j' ≤ e j' := by
  induction j', hjj' using Nat.le_induction with
  | base => exact hcj
  | succ i hi ih =>
    have hik : i ≤ k := by omega
    calc c (i + 1) ≤ ρ i * c i := h i hi (by omega)
      _ ≤ ρ i * e i :=
        mul_le_mul_of_nonneg_left (ih (by omega) fun i' hi' hi'j => h i' hi' (by omega))
          (hρ i (by omega) hik).le
      _ = e (i + 1) := (he i (by omega) hik).symm

/-- If the indices at which `c` grows at least by the ratio form an initial segment (`hP`),
then a failure at `i` persists at every `i'` with `i ≤ i' ≤ k`.

Induction on `i'` from `i` (`Nat.le_induction`); the step from `i'` to `i' + 1 ≤ k` is the
contrapositive of `hP i'` (`lt_of_not_ge`, `not_le`). -/
theorem ratio_lt_of_ratio_lt
    (hP : ∀ i, 1 ≤ i → i < k → ρ (i + 1) * c (i + 1) ≤ c (i + 2) → ρ i * c i ≤ c (i + 1))
    {i i' : ℕ} (hi : 1 ≤ i) (hii' : i ≤ i') (hi'k : i' ≤ k) (h : c (i + 1) < ρ i * c i) :
    c (i' + 1) < ρ i' * c i' := by
  induction i', hii' using Nat.le_induction with
  | base => exact h
  | succ i' hi' ih =>
    have hlt := ih (by omega)
    by_contra hcon
    exact absurd (hP i' (by omega) (by omega) (not_lt.1 hcon)) (not_le.2 hlt)

/-- **Single crossing from ratios.**  Let `e` have the positive ratios `ρ` on `1, …, k + 1`,
let `c 1 = e 1`, and suppose that the set of indices at which `c` grows at least by the ratio
`ρ` is an initial segment (`hP`).  Then `c j < e j` implies `c j' ≤ e j'` for all later
`j' ≤ k + 1`.

Proof sketch.  By the contrapositive of `le_of_forall_ratio_le` (`by_contra`, `push Not`) there
is `i` with `1 ≤ i < j` and `c (i + 1) < ρ i * c i`.  By `ratio_lt_of_ratio_lt` the same holds
at every `i'` with `j ≤ i' < j'` (then `i ≤ i' ≤ k`).  Conclude with `le_of_forall_le_ratio`,
using `hcj.le`. -/
theorem le_of_lt_of_ratio (hρ : ∀ i, 1 ≤ i → i ≤ k → 0 < ρ i)
    (he : ∀ i, 1 ≤ i → i ≤ k → e (i + 1) = ρ i * e i) (h1 : c 1 = e 1)
    (hP : ∀ i, 1 ≤ i → i < k → ρ (i + 1) * c (i + 1) ≤ c (i + 2) → ρ i * c i ≤ c (i + 1))
    {j j' : ℕ} (hj1 : 1 ≤ j) (hjj' : j ≤ j') (hj'k : j' ≤ k + 1) (hcj : c j < e j) :
    c j' ≤ e j' := by
  have hex : ∃ i, 1 ≤ i ∧ i < j ∧ c (i + 1) < ρ i * c i := by
    by_contra hne
    push Not at hne
    exact absurd (le_of_forall_ratio_le hρ he h1 hj1 (by omega) hne) (not_le.2 hcj)
  obtain ⟨i, hi1, hij, hi⟩ := hex
  exact le_of_forall_le_ratio hρ he hj1 hjj' hj'k hcj.le fun i' hji' hi'j' =>
    (ratio_lt_of_ratio_lt hP hi1 (by omega) (by omega) hi).le

end Auctions
