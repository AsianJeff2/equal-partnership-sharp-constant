/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Finite.Cum

/-!
# The rent as a function of the net shares and of the anchor weights

For one side of a finite instance (`Auctions.FinPartnership`):

* `max_mul_sub_max_neg_mul`, `mul_max_sub_le`: the two scalar facts behind the rent of one gap,
  `D⁺ a - D⁻ b = min (D a) (D b)` for `a ≤ b`, and `d (D⁺ a - D⁻ b) ≤ D δ` when the increment
  `δ` lies between `a d` and `b d`;
* `sideRent_combo`: the rent is linear in the net shares;
* `continuous_sideRent_anchor`, `continuous_sideRent_share`: it is continuous in the anchor
  weights and in the net shares;
* `ic_of_adjacent`: for nondecreasing values and net shares, the incentive constraints between
  neighbouring types imply those between every pair of types.
-/

open Finset

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- For `a ≤ b`, `D⁺ * a - D⁻ * b` is the smaller of `D * a` and `D * b`.

Proof sketch. `rcases le_total 0 D with h | h`.  If `0 ≤ D`: `max_eq_left h`,
`max_eq_right (neg_nonpos.2 h)`, and `min_eq_left (mul_le_mul_of_nonneg_left hab h)`.  If
`D ≤ 0`: `max_eq_right h`, `max_eq_left (neg_nonneg.2 h)`, and
`min_eq_right (mul_le_mul_of_nonpos_left hab h)`; finish with `ring`. -/
theorem max_mul_sub_max_neg_mul {a b : ℝ} (hab : a ≤ b) (D : ℝ) :
    max D 0 * a - max (-D) 0 * b = min (D * a) (D * b) := by
  sorry

/-- The rent of one gap is at most the gap times the increment of the utility, when the
increment `δ` lies between `a * d` and `b * d`.

Proof sketch. `rcases le_total 0 D with h | h`, rewrite the two maxima as in
`max_mul_sub_max_neg_mul`, and conclude with `nlinarith [mul_le_mul_of_nonneg_left h1 h]` in the
first case and `nlinarith [mul_le_mul_of_nonpos_left h2 h]` in the second. -/
theorem mul_max_sub_le {D d a b δ : ℝ} (h1 : a * d ≤ δ) (h2 : δ ≤ b * d) :
    d * (max D 0 * a - max (-D) 0 * b) ≤ D * δ := by
  sorry

/-- The rent is linear in the net shares.

Proof sketch. Unfold `sideRent`; rewrite the right side with `Finset.mul_sum` and
`← Finset.sum_add_distrib`, then `Finset.sum_congr rfl`.  For every `h`,
`ext (s • X + t • X') h = s * ext X h + t * ext X' h` (unfold `ext`, `split_ifs`,
`Pi.add_apply`, `Pi.smul_apply`, `smul_eq_mul`; the value outside the range is
`0 = s * 0 + t * 0`); finish with `ring`. -/
theorem sideRent_combo (v w M X X' : Fin N → ℝ) (s t : ℝ) :
    sideRent v w M (s • X + t • X') = s * sideRent v w M X + t * sideRent v w M X' := by
  sorry

/-- The rent is continuous in the anchor weights.

Proof sketch. Unfold `sideRent`; `continuous_finset_sum`.  For `h ∈ range (N - 1)` we have
`h < N`, so `ext (gap w M) h = cum M ⟨h, _⟩ - cum w ⟨h, _⟩` (`ext_of_lt`, `gap`); `cum M i` is a
finite sum of coordinates (`continuous_finset_sum`, `continuous_apply`), and the term is built
from it with `Continuous.max`, `continuous_const`, `Continuous.mul`, `Continuous.sub`,
`Continuous.neg`. -/
theorem continuous_sideRent_anchor (v w X : Fin N → ℝ) :
    Continuous fun M : Fin N → ℝ => sideRent v w M X := by
  sorry

/-- The rent is continuous in the net shares.

Proof sketch. Unfold `sideRent`; `continuous_finset_sum`.  The map `X ↦ ext X k` is continuous
for every `k`: unfold `ext` and split on `k < N` (`continuous_apply` or `continuous_const`).
The term is a constant times a difference of constant multiples of two such maps. -/
theorem continuous_sideRent_share (v w M : Fin N → ℝ) :
    Continuous fun X : Fin N → ℝ => sideRent v w M X := by
  sorry

/-- Upward incentive constraints from the adjacent ones: if every increment `u (h + 1) - u h`
is at least `X h * (v (h + 1) - v h)`, then `X i' * (v i - v i') ≤ u i - u i'` for `i' ≤ i`.

Proof sketch. Prove by induction on `k` the statement for the indices `i'` and `i' + k`
(`∀ k (hk : i' + k < N), X i' * (v ⟨i' + k, hk⟩ - v i') ≤ u ⟨i' + k, hk⟩ - u i'`), then take
`k = i - i'`.  Base: both sides are `0`.  Step: `h (i' + k) hk` with `ext_of_lt` gives the
increment bound at `i' + k`; `hX` gives `X i' ≤ X ⟨i' + k, _⟩` and `hv` gives
`0 ≤ v ⟨i' + k + 1, _⟩ - v ⟨i' + k, _⟩`; conclude with `nlinarith` or
`mul_le_mul_of_nonneg_right` and `linarith`. -/
theorem le_sub_of_adjacent {v X u : Fin N → ℝ} (hv : Monotone v) (hX : Monotone X)
    (h : ∀ h, h + 1 < N → ext X h * (ext v (h + 1) - ext v h) ≤ ext u (h + 1) - ext u h)
    {i i' : Fin N} (hii : i' ≤ i) : X i' * (v i - v i') ≤ u i - u i' := by
  sorry

/-- Downward incentive constraints from the adjacent ones: if every increment `u (h + 1) - u h`
is at most `X (h + 1) * (v (h + 1) - v h)`, then `u i' - u i ≤ X i' * (v i' - v i)` for
`i ≤ i'`.

Proof sketch. Induction on `k` for the indices `i` and `i + k`, keeping `i' = i + k` as the
upper index: assume `u ⟨i + k, _⟩ - u i ≤ X ⟨i + k, _⟩ * (v ⟨i + k, _⟩ - v i)`.  Step:
`h (i + k) hk` bounds the new increment by `X ⟨i + k + 1, _⟩ * (v ⟨i + k + 1, _⟩ - v ⟨i + k, _⟩)`,
and `X ⟨i + k, _⟩ ≤ X ⟨i + k + 1, _⟩` (`hX`) with `0 ≤ v ⟨i + k, _⟩ - v i` (`hv`) upgrades the
induction hypothesis; conclude with `nlinarith`. -/
theorem sub_le_of_adjacent {v X u : Fin N → ℝ} (hv : Monotone v) (hX : Monotone X)
    (h : ∀ h, h + 1 < N → ext u (h + 1) - ext u h ≤ ext X (h + 1) * (ext v (h + 1) - ext v h))
    {i i' : Fin N} (hii : i ≤ i') : u i' - u i ≤ X i' * (v i' - v i) := by
  sorry

/-- For nondecreasing values and net shares, the incentive constraints between neighbouring
types imply the incentive constraints between every pair of types.

Proof sketch. `intro i i'`, `rcases le_total i' i with hle | hle`.  In the first case
`le_sub_of_adjacent hv hX (fun h hh => (h h hh).1) hle` and `linarith`; in the second
`sub_le_of_adjacent hv hX (fun h hh => (h h hh).2) hle` and `linarith`. -/
theorem ic_of_adjacent {v X u : Fin N → ℝ} (hv : Monotone v) (hX : Monotone X)
    (h : ∀ h, h + 1 < N →
      ext X h * (ext v (h + 1) - ext v h) ≤ ext u (h + 1) - ext u h ∧
        ext u (h + 1) - ext u h ≤ ext X (h + 1) * (ext v (h + 1) - ext v h)) :
    ∀ i i', u i' + X i' * (v i - v i') ≤ u i := by
  sorry

/-- With two types, the rent at a point anchor on the lower type. -/
example : sideRent ![0, 1] ![1 / 2, 1 / 2] ![1, 0] ![2, 3] = 1 := by
  simp [sideRent, ext, gap, cum, Finset.sum_filter, Fin.sum_univ_succ]
  norm_num

/-- With two types and net shares of opposite signs, the rent at the split anchor vanishes,
while the rents at the two point anchors are negative. -/
example : sideRent ![0, 1] ![1 / 2, 1 / 2] ![1 / 2, 1 / 2] ![-1 / 10, 1 / 5] = 0 := by
  simp [sideRent, ext, gap, cum, Finset.sum_filter, Fin.sum_univ_succ]

example : sideRent ![0, 1] ![1 / 2, 1 / 2] ![1, 0] ![-1 / 10, 1 / 5] = -1 / 20 := by
  simp [sideRent, ext, gap, cum, Finset.sum_filter, Fin.sum_univ_succ]
  norm_num

example : sideRent ![0, 1] ![1 / 2, 1 / 2] ![0, 1] ![-1 / 10, 1 / 5] = -1 / 10 := by
  simp [sideRent, ext, gap, cum, Finset.sum_filter, Fin.sum_univ_succ]
  norm_num

end FinPartnership

end Auctions
