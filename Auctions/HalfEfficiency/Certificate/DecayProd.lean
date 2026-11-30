/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.VirtualSeq

/-!
# Closed forms for the virtual sequence and the splice gap

The recursion of the virtual sequence is solved by the products
`decayProd x j = ∏ i < j, (1 - x / (i + 1))`: dividing by `decayProd z` turns it into a sum.

## Main definitions

* `Discrete.decayProd x j`: the product `∏ i ∈ range j, (1 - x / (i + 1))`.
* `Discrete.invWeight z u`: the weight `((u + 1) * decayProd z (u + 1))⁻¹` of `c (u + 1)` in the
  closed form of the virtual sequence.

## Main results

* `Discrete.virtualSeq_eq_sum`: for `z < 1`,
  `virtualSeq z c b = z * decayProd z b / 2 * ∑ u < b, c (u + 1) * invWeight z u`.
* `Discrete.spliceGap_eq_sum`: the splice gap is a weighted sum of the values `c (u + 2)`,
  `u < k`, with the nonnegative weights `invWeight z (u + 1) * ((k - 1 - u) / (u + 1))`, plus a
  multiple of `c 1`.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {x z : ℝ}

/-- The product `∏ i ∈ range j, (1 - x / (i + 1))`. -/
noncomputable def decayProd (x : ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ range j, (1 - x / ((i : ℝ) + 1))

@[simp] theorem decayProd_zero (x : ℝ) : decayProd x 0 = 1 := by
  simp [decayProd]

theorem decayProd_succ (x : ℝ) (j : ℕ) :
    decayProd x (j + 1) = decayProd x j * (1 - x / ((j : ℝ) + 1)) :=
  prod_range_succ _ _

theorem succ_mul_decayProd_succ (x : ℝ) (j : ℕ) :
    ((j : ℝ) + 1) * decayProd x (j + 1) = ((j : ℝ) + 1 - x) * decayProd x j := by
  have : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [decayProd_succ]
  field_simp

theorem decayProd_pos (hx : x < 1) (j : ℕ) : 0 < decayProd x j := by
  refine prod_pos fun i _ => ?_
  have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have : x / ((i : ℝ) + 1) < 1 := by
    rw [div_lt_one h1]
    have := Nat.cast_nonneg (α := ℝ) i
    linarith
  linarith

theorem decayProd_succ_le (hx : 0 ≤ x) (hx1 : x < 1) (j : ℕ) :
    decayProd x (j + 1) ≤ decayProd x j := by
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [decayProd_succ]
  exact mul_le_of_le_one_right (decayProd_pos hx1 j).le (by linarith [div_nonneg hx h1.le])

theorem decayProd_antitone (hx : 0 ≤ x) (hx1 : x < 1) : Antitone (decayProd x) :=
  antitone_nat_of_succ_le (decayProd_succ_le hx hx1)

/-- The weight of `c (u + 1)` in the closed form of the virtual sequence. -/
noncomputable def invWeight (z : ℝ) (u : ℕ) : ℝ :=
  (((u : ℝ) + 1) * decayProd z (u + 1))⁻¹

theorem invWeight_zero (z : ℝ) : invWeight z 0 = (1 - z)⁻¹ := by
  simp [invWeight, decayProd]

theorem invWeight_pos (hz1 : z < 1) (u : ℕ) : 0 < invWeight z u :=
  inv_pos.2 (mul_pos (by positivity) (decayProd_pos hz1 _))

theorem invWeight_succ (hz1 : z < 1) (u : ℕ) :
    ((u : ℝ) + 2 - z) * invWeight z (u + 1) = ((u : ℝ) + 1) * invWeight z u := by
  have hp := (decayProd_pos hz1 (u + 1)).ne'
  have hu : (u : ℝ) + 1 ≠ 0 := by positivity
  have hz' : (u : ℝ) + 2 - z ≠ 0 := by
    have := Nat.cast_nonneg (α := ℝ) u
    linarith
  have h := succ_mul_decayProd_succ z (u + 1)
  push_cast at h
  have h' : ((u : ℝ) + 1 + 1) * decayProd z (u + 1 + 1)
      = ((u : ℝ) + 2 - z) * decayProd z (u + 1) := by
    rw [h]
    ring
  rw [invWeight, invWeight]
  push_cast
  rw [h']
  field_simp

/-- **Closed form of the virtual sequence**: divide the recursion by `decayProd z`. -/
theorem virtualSeq_eq_sum (hz1 : z < 1) (c : ℕ → ℝ) (b : ℕ) :
    virtualSeq z c b = z * decayProd z b / 2 * ∑ u ∈ range b, c (u + 1) * invWeight z u := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hp := (decayProd_pos hz1 (b + 1)).ne'
    have hb : (b : ℝ) + 1 ≠ 0 := by positivity
    have hps := decayProd_succ z b
    have hω : decayProd z (b + 1) * invWeight z b = 1 / ((b : ℝ) + 1) := by
      rw [invWeight]
      field_simp
    have e : z * c (b + 1) / (2 * ((b : ℝ) + 1)) = z * c (b + 1) / 2 * (1 / ((b : ℝ) + 1)) := by
      field_simp
    rw [virtualSeq_succ, ih, sum_range_succ, e]
    linear_combination (-(z * (∑ u ∈ range b, c (u + 1) * invWeight z u) / 2)) * hps
      - (z * c (b + 1) / 2) * hω

/-- **Closed form of the splice gap.**  The values `c (u + 2)` enter with the weights
`invWeight z (u + 1) * ((k - 1 - u) / (u + 1))`, which are nonnegative and, apart from the
factor `invWeight`, nonincreasing in `u`; the value `c 1` enters with a coefficient that is
not needed in closed form later. -/
theorem spliceGap_eq_sum (hz1 : z < 1) (c : ℕ → ℝ) (k : ℕ) :
    spliceGap z c k = z * decayProd z k * (1 - z) / 2
        * ∑ u ∈ range k, c (u + 2) * invWeight z (u + 1) * (((k : ℝ) - 1 - u) / ((u : ℝ) + 1))
      + c 1 * (z - z * decayProd z k * ((k : ℝ) + 1 - z) / (2 * (1 - z))) := by
  have hp := succ_mul_decayProd_succ z k
  have h0 := invWeight_zero z
  have hz' : (1 - z) ≠ 0 := by linarith
  have key : ∀ u : ℕ,
      (1 - z) * (c (u + 2) * invWeight z (u + 1) * (((k : ℝ) - 1 - u) / ((u : ℝ) + 1)))
        = k * (c (u + 2) * invWeight z u)
          - ((k : ℝ) + 1 - z) * (c (u + 2) * invWeight z (u + 1)) := by
    intro u
    have := invWeight_succ hz1 u
    have hu : (u : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    linear_combination ((k : ℝ) * c (u + 2)) * this
  have hsum : (1 - z) * ∑ u ∈ range k,
        c (u + 2) * invWeight z (u + 1) * (((k : ℝ) - 1 - u) / ((u : ℝ) + 1))
      = k * ∑ u ∈ range k, c (u + 2) * invWeight z u
        - ((k : ℝ) + 1 - z) * ∑ u ∈ range k, c (u + 2) * invWeight z (u + 1) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => key u
  have e2 : z * decayProd z k * ((k : ℝ) + 1 - z) / (2 * (1 - z))
      = z * decayProd z k * ((k : ℝ) + 1 - z) / 2 * (1 - z)⁻¹ := by
    field_simp
  rw [spliceGap, virtualSeq_eq_sum hz1, virtualSeq_eq_sum hz1, sum_range_succ', h0, e2]
  simp only [zero_add]
  linear_combination
    (-(z / 2) * (∑ u ∈ range k, c (u + 1 + 1) * invWeight z (u + 1) + c 1 * (1 - z)⁻¹)) * hp
      - (z * decayProd z k / 2) * hsum

/-- `decayProd (1 / 2)` starts `1, 1 / 2, 3 / 8`. -/
example : decayProd (1 / 2 : ℝ) 1 = 1 / 2 ∧ decayProd (1 / 2 : ℝ) 2 = 3 / 8 := by
  refine ⟨?_, ?_⟩ <;> norm_num [decayProd, prod_range_succ]

end Discrete

end BilateralTrade

end Auctions
