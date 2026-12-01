/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Ironing.Abel
import Auctions.Partnership.Finite.Ironing.Variational

/-!
# Characterizations of an ironing

An ironing of `f` with the weights `w` is characterized by its cumulative sums: a nondecreasing
`g` is an ironing if and only if the cumulative sums of `w * g` are below those of `w * f`, with
equality at every index `i` such that `g i < g j` for all `j > i` (the last index, and the last
index of every maximal run of equal values of `g`).

Informal remark, not formalized here: in the classical description, the cumulative sums of
`w * g`, as a function of the cumulative weights, are the greatest convex minorant of those of
`w * f`.  Neither convexity nor a minorant property is stated in Lean; the statements proved are
`FinPartnership.isIroning_of_cum` and `FinPartnership.isIroning_iff_cum`, and for `iron` the
statement `FinPartnership.iron_eq_iff` of `Auctions.Partnership.Finite.Ironing`.

The file also records how ironings behave under adding a constant and multiplying by a
nonnegative factor, and the least-squares property.

## Main results

* `FinPartnership.isIroning_of_cum`: the cumulative conditions imply the variational inequality.
* `FinPartnership.isIroning_iff_cum`: the equivalence.
* `FinPartnership.IsIroning.add_const`, `FinPartnership.IsIroning.smul`.
* `FinPartnership.IsIroning.sum_sq_le`: an ironing minimizes `∑ i, w i * (f i - x i) ^ 2` over
  the nondecreasing `x` (nonnegative weights).
-/

namespace Auctions

namespace FinPartnership

variable {N : ℕ} {w f g : Fin N → ℝ}

/-- A nondecreasing `g` whose cumulative sums are below those of `f`, with equality at every
index `i` such that `g i < g j` for all `j > i`, is an ironing of `f`. -/
theorem isIroning_of_cum (hg : Monotone g)
    (hle : ∀ i, ∑ j ∈ Finset.univ.filter (· ≤ i), w j * g j ≤
      ∑ j ∈ Finset.univ.filter (· ≤ i), w j * f j)
    (heq : ∀ i, (∀ j, i < j → g i < g j) →
      ∑ j ∈ Finset.univ.filter (· ≤ i), w j * g j =
        ∑ j ∈ Finset.univ.filter (· ≤ i), w j * f j) :
    IsIroning w f g := by
  have hcum : ∀ i, ∑ j ∈ Finset.univ.filter (· ≤ i), w j * (f j - g j) =
      ∑ j ∈ Finset.univ.filter (· ≤ i), w j * f j -
        ∑ j ∈ Finset.univ.filter (· ≤ i), w j * g j := by
    intro i
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have ha : ∀ i, 0 ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), w j * (f j - g j) := fun i => by
    rw [hcum]
    linarith [hle i]
  have ha0 : ∀ i, (∀ j, i < j → g i < g j) →
      ∑ j ∈ Finset.univ.filter (· ≤ i), w j * (f j - g j) = 0 := fun i hi => by
    rw [hcum, heq i hi, sub_self]
  have hsum : ∑ i, w i * (f i - g i) = 0 :=
    sum_eq_zero_of_cum_eq_zero _ fun i hi => ha0 i fun j hj => absurd (hi j) (not_le.2 hj)
  refine ⟨hg, fun x hx => ?_⟩
  have h1 := sum_mul_nonpos_of_cum_nonneg (fun i => w i * (f i - g i)) x hx ha hsum
  have h2 := sum_mul_eq_zero_of_cum_eq_zero (fun i => w i * (f i - g i)) g hg ha0
  have e : ∑ i, w i * (f i - g i) * (x i - g i) =
      ∑ i, w i * (f i - g i) * x i - ∑ i, w i * (f i - g i) * g i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  linarith

/-- A sequence `g` is an ironing of `f` if and only if it is nondecreasing, its cumulative sums
are below those of `f`, and they agree at every index `i` such that `g i < g j` for all `j > i`. -/
theorem isIroning_iff_cum :
    IsIroning w f g ↔ Monotone g ∧
      (∀ i, ∑ j ∈ Finset.univ.filter (· ≤ i), w j * g j ≤
        ∑ j ∈ Finset.univ.filter (· ≤ i), w j * f j) ∧
      ∀ i, (∀ j, i < j → g i < g j) →
        ∑ j ∈ Finset.univ.filter (· ≤ i), w j * g j =
          ∑ j ∈ Finset.univ.filter (· ≤ i), w j * f j :=
  ⟨fun h => ⟨h.monotone, h.cum_le, h.cum_eq⟩, fun h => isIroning_of_cum h.1 h.2.1 h.2.2⟩

/-- Adding a constant to the sequence adds it to the ironing. -/
theorem IsIroning.add_const (h : IsIroning w f g) (c : ℝ) :
    IsIroning w (fun i => f i + c) (fun i => g i + c) := by
  refine ⟨h.monotone.add_const c, fun x hx => ?_⟩
  have h1 := h.sum_le (hx.add_const (-c))
  have e : ∑ i, w i * (f i + c - (g i + c)) * (x i - (g i + c)) =
      ∑ i, w i * (f i - g i) * (x i + -c - g i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact h1

/-- Multiplying the sequence by a nonnegative factor multiplies the ironing by it. -/
theorem IsIroning.smul (h : IsIroning w f g) {c : ℝ} (hc : 0 ≤ c) :
    IsIroning w (c • f) (c • g) := by
  refine ⟨fun i j hij => ?_, fun x hx => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h.monotone hij) hc
  · simp only [Pi.smul_apply, smul_eq_mul]
    rcases hc.eq_or_lt with rfl | hc'
    · simp
    · have hx' : Monotone fun i => x i / c := fun i j hij =>
        div_le_div_of_nonneg_right (hx hij) hc
      have h1 := h.sum_le hx'
      have e : ∑ i, w i * (c * f i - c * g i) * (x i - c * g i) =
          c ^ 2 * ∑ i, w i * (f i - g i) * (x i / c - g i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) h1

/-- For nonnegative weights an ironing of `f` is at least as near to `f` as any nondecreasing
sequence, in the weighted sum of squares. -/
theorem IsIroning.sum_sq_le (hw : ∀ i, 0 ≤ w i) (h : IsIroning w f g) {x : Fin N → ℝ}
    (hx : Monotone x) :
    ∑ i, w i * (f i - g i) ^ 2 ≤ ∑ i, w i * (f i - x i) ^ 2 := by
  have h1 := h.sum_le hx
  have h2 : 0 ≤ ∑ i, w i * (x i - g i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have e : ∑ i, w i * (f i - x i) ^ 2 = ∑ i, w i * (f i - g i) ^ 2 -
      2 * ∑ i, w i * (f i - g i) * (x i - g i) + ∑ i, w i * (x i - g i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  linarith

/-! ### Sanity checks -/

/-- The cumulative conditions in the example `w = (1, 1)`, `f = (3, 1)`: the sequence `(1, 3)`
is nondecreasing with the same total, but its first cumulative sum must agree with that of `f`
(since `1 < 3`), and `1 ≠ 3`; so it is not an ironing. -/
example : ¬IsIroning ![1, 1] ![3, 1] ![1, 3] := fun h => by
  have h0 := h.cum_eq 0 (fun j hj => by fin_cases j <;> simp_all)
  have hf : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by decide
  rw [hf] at h0
  norm_num at h0

end FinPartnership

end Auctions
