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
* `min_mul_combo_le`: the map `D ↦ min (D a) (D b)` is concave;
* `sideRent_combo`: the rent is linear in the net shares;
* `sideRent_eq_sum_min`: for nondecreasing net shares, the rent of every gap is a minimum of
  two functions that are linear in the gap;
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
  rcases le_total 0 D with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h),
      min_eq_left (mul_le_mul_of_nonneg_left hab h)]
    ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h),
      min_eq_right (mul_le_mul_of_nonpos_left hab h)]
    ring

/-- The rent of one gap is at most the gap times the increment of the utility, when the
increment `δ` lies between `a * d` and `b * d`.

Proof sketch. `rcases le_total 0 D with h | h`, rewrite the two maxima as in
`max_mul_sub_max_neg_mul`, and conclude with `nlinarith [mul_le_mul_of_nonneg_left h1 h]` in the
first case and `nlinarith [mul_le_mul_of_nonpos_left h2 h]` in the second. -/
theorem mul_max_sub_le {D d a b δ : ℝ} (h1 : a * d ≤ δ) (h2 : δ ≤ b * d) :
    d * (max D 0 * a - max (-D) 0 * b) ≤ D * δ := by
  rcases le_total 0 D with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
    nlinarith [mul_le_mul_of_nonneg_left h1 h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
    nlinarith [mul_le_mul_of_nonpos_left h2 h]

/-- The map `D ↦ min (D * a) (D * b)` is concave: a combination with nonnegative coefficients
of its values at `D` and `D'` is at most its value at the combination. -/
theorem min_mul_combo_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (D D' a b : ℝ) :
    s * min (D * a) (D * b) + t * min (D' * a) (D' * b) ≤
      min ((s * D + t * D') * a) ((s * D + t * D') * b) := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (D * a) (D * b)) hs
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (D * a) (D * b)) hs
  have h3 := mul_le_mul_of_nonneg_left (min_le_left (D' * a) (D' * b)) ht
  have h4 := mul_le_mul_of_nonneg_left (min_le_right (D' * a) (D' * b)) ht
  refine le_min ?_ ?_ <;> linarith

/-- The rent is linear in the net shares.

Proof sketch. Unfold `sideRent`; rewrite the right side with `Finset.mul_sum` and
`← Finset.sum_add_distrib`, then `Finset.sum_congr rfl`.  For every `h`,
`ext (s • X + t • X') h = s * ext X h + t * ext X' h` (unfold `ext`, `split_ifs`,
`Pi.add_apply`, `Pi.smul_apply`, `smul_eq_mul`; the value outside the range is
`0 = s * 0 + t * 0`); finish with `ring`. -/
theorem sideRent_combo (v w M X X' : Fin N → ℝ) (s t : ℝ) :
    sideRent v w M (s • X + t • X') = s * sideRent v w M X + t * sideRent v w M X' := by
  have hext : ∀ h, ext (s • X + t • X') h = s * ext X h + t * ext X' h := by
    intro h
    unfold ext
    split_ifs <;> simp
  unfold sideRent
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hext, hext]
  ring

/-- For nondecreasing net shares, the rent is the sum over the gaps of the value increment times
the smaller of the gap times the lower net share and the gap times the upper net share. -/
theorem sideRent_eq_sum_min (v w M : Fin N → ℝ) {X : Fin N → ℝ} (hX : Monotone X) :
    sideRent v w M X = ∑ h ∈ range (N - 1), (ext v (h + 1) - ext v h) *
      min (ext (gap w M) h * ext X h) (ext (gap w M) h * ext X (h + 1)) := by
  unfold sideRent
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh' : h + 1 < N := by have := Finset.mem_range.1 hh; omega
  rw [max_mul_sub_max_neg_mul (ext_le_ext_succ hX hh')]

/-- The rent is continuous in the anchor weights.

Proof sketch. Unfold `sideRent`; `continuous_finsetSum`.  For `h ∈ range (N - 1)` we have
`h < N`, so `ext (gap w M) h = cum M ⟨h, _⟩ - cum w ⟨h, _⟩` (`ext_of_lt`, `gap`); `cum M i` is a
finite sum of coordinates (`continuous_finsetSum`, `continuous_apply`), and the term is built
from it with `Continuous.max`, `continuous_const`, `Continuous.mul`, `Continuous.sub`,
`Continuous.neg`. -/
theorem continuous_sideRent_anchor (v w X : Fin N → ℝ) :
    Continuous fun M : Fin N → ℝ => sideRent v w M X := by
  unfold sideRent
  refine continuous_finsetSum _ fun h _ => continuous_const.mul ?_
  have hg : Continuous fun M : Fin N → ℝ => ext (gap w M) h := by
    unfold ext gap cum
    split_ifs
    · exact (continuous_finsetSum _ fun j _ =>
      (continuous_apply j : Continuous fun M : Fin N → ℝ => M j)).sub continuous_const
    · exact continuous_const
  exact ((hg.max continuous_const).mul continuous_const).sub
    ((hg.neg.max continuous_const).mul continuous_const)

/-- The rent is continuous in the net shares.

Proof sketch. Unfold `sideRent`; `continuous_finsetSum`.  The map `X ↦ ext X k` is continuous
for every `k`: unfold `ext` and split on `k < N` (`continuous_apply` or `continuous_const`).
The term is a constant times a difference of constant multiples of two such maps. -/
theorem continuous_sideRent_share (v w M : Fin N → ℝ) :
    Continuous fun X : Fin N → ℝ => sideRent v w M X := by
  have hext : ∀ k, Continuous fun X : Fin N → ℝ => ext X k := by
    intro k
    unfold ext
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  unfold sideRent
  exact continuous_finsetSum _ fun h _ => continuous_const.mul
    ((continuous_const.mul (hext h)).sub (continuous_const.mul (hext (h + 1))))

/-- Upward incentive constraints from the adjacent ones: if every increment `u (h + 1) - u h`
is at least `X h * (v (h + 1) - v h)`, then `X i' * (v i - v i') ≤ u i - u i'` for `i' ≤ i`.

Proof sketch. Prove by induction on `k` the statement for the indices `i'` and `i' + k`
(`∀ k (hk : i' + k < N), X i' * (v ⟨i' + k, hk⟩ - v i') ≤ u ⟨i' + k, hk⟩ - u i'`), then take
`k = i - i'`.  Base: both sides are `0`.  Step: `hadj (i' + k) hk` with `ext_of_lt` gives the
increment bound at `i' + k`; `hX` gives `X i' ≤ X ⟨i' + k, _⟩` and `hv` gives
`0 ≤ v ⟨i' + k + 1, _⟩ - v ⟨i' + k, _⟩`; conclude with `nlinarith` or
`mul_le_mul_of_nonneg_right` and `linarith`. -/
theorem le_sub_of_adjacent {v X u : Fin N → ℝ} (hv : Monotone v) (hX : Monotone X)
    (hadj : ∀ h, h + 1 < N →
      ext X h * (ext v (h + 1) - ext v h) ≤ ext u (h + 1) - ext u h)
    {i i' : Fin N} (hii : i' ≤ i) : X i' * (v i - v i') ≤ u i - u i' := by
  have key : ∀ k (hk : (i' : ℕ) + k < N),
      X i' * (v ⟨i' + k, hk⟩ - v i') ≤ u ⟨i' + k, hk⟩ - u i' := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have hk' : (i' : ℕ) + k < N := by omega
      have h1 := ih hk'
      have hk1 : (i' : ℕ) + k + 1 < N := hk
      have h2 := hadj (i' + k) hk1
      rw [ext_of_lt X hk', ext_of_lt v hk', ext_of_lt u hk', ext_of_lt v hk1,
        ext_of_lt u hk1] at h2
      have hXle : X i' ≤ X ⟨i' + k, hk'⟩ := hX (Fin.mk_le_mk.2 (by simp) : _)
      have hvle : v ⟨i' + k, hk'⟩ ≤ v ⟨i' + k + 1, hk1⟩ :=
        hv (Fin.mk_le_mk.2 (Nat.le_succ _))
      have h3 := mul_le_mul_of_nonneg_right hXle (sub_nonneg.2 hvle)
      show X i' * (v ⟨i' + k + 1, hk1⟩ - v i') ≤ u ⟨i' + k + 1, hk1⟩ - u i'
      nlinarith
  have hk : (i' : ℕ) + ((i : ℕ) - i') < N := by have := Fin.le_def.1 hii; omega
  have e : (⟨(i' : ℕ) + ((i : ℕ) - i'), hk⟩ : Fin N) = i :=
    Fin.ext (by have := Fin.le_def.1 hii; simp; omega)
  have := key _ hk
  rwa [e] at this

/-- Downward incentive constraints from the adjacent ones: if every increment `u (h + 1) - u h`
is at most `X (h + 1) * (v (h + 1) - v h)`, then `u i' - u i ≤ X i' * (v i' - v i)` for
`i ≤ i'`.

Proof sketch. Induction on `k` for the indices `i` and `i + k`, keeping `i' = i + k` as the
upper index: assume `u ⟨i + k, _⟩ - u i ≤ X ⟨i + k, _⟩ * (v ⟨i + k, _⟩ - v i)`.  Step:
`hadj (i + k) hk` bounds the new increment by
`X ⟨i + k + 1, _⟩ * (v ⟨i + k + 1, _⟩ - v ⟨i + k, _⟩)`, and `X ⟨i + k, _⟩ ≤ X ⟨i + k + 1, _⟩`
(`hX`) with `0 ≤ v ⟨i + k, _⟩ - v i` (`hv`) upgrades the induction hypothesis; conclude with
`nlinarith`. -/
theorem sub_le_of_adjacent {v X u : Fin N → ℝ} (hv : Monotone v) (hX : Monotone X)
    (hadj : ∀ h, h + 1 < N →
      ext u (h + 1) - ext u h ≤ ext X (h + 1) * (ext v (h + 1) - ext v h))
    {i i' : Fin N} (hii : i ≤ i') : u i' - u i ≤ X i' * (v i' - v i) := by
  have key : ∀ k (hk : (i : ℕ) + k < N),
      u ⟨i + k, hk⟩ - u i ≤ X ⟨i + k, hk⟩ * (v ⟨i + k, hk⟩ - v i) := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have hk' : (i : ℕ) + k < N := by omega
      have h1 := ih hk'
      have hk1 : (i : ℕ) + k + 1 < N := hk
      have h2 := hadj (i + k) hk1
      rw [ext_of_lt X hk1, ext_of_lt v hk', ext_of_lt u hk', ext_of_lt v hk1,
        ext_of_lt u hk1] at h2
      have hXle : X ⟨i + k, hk'⟩ ≤ X ⟨i + k + 1, hk1⟩ :=
        hX (Fin.mk_le_mk.2 (Nat.le_succ _))
      have hvle : v i ≤ v ⟨i + k, hk'⟩ := hv (Fin.mk_le_mk.2 (by simp) : _)
      have h3 := mul_le_mul_of_nonneg_right hXle (sub_nonneg.2 hvle)
      show u ⟨i + k + 1, hk1⟩ - u i ≤ X ⟨i + k + 1, hk1⟩ * (v ⟨i + k + 1, hk1⟩ - v i)
      nlinarith
  have hk : (i : ℕ) + ((i' : ℕ) - i) < N := by have := Fin.le_def.1 hii; omega
  have e : (⟨(i : ℕ) + ((i' : ℕ) - i), hk⟩ : Fin N) = i' :=
    Fin.ext (by have := Fin.le_def.1 hii; simp; omega)
  have := key _ hk
  rwa [e] at this

/-- For nondecreasing values and net shares, the incentive constraints between neighbouring
types imply the incentive constraints between every pair of types. -/
theorem ic_of_adjacent {v X u : Fin N → ℝ} (hv : Monotone v) (hX : Monotone X)
    (hadj : ∀ h, h + 1 < N →
      ext X h * (ext v (h + 1) - ext v h) ≤ ext u (h + 1) - ext u h ∧
        ext u (h + 1) - ext u h ≤ ext X (h + 1) * (ext v (h + 1) - ext v h)) :
    ∀ i i', u i' + X i' * (v i - v i') ≤ u i := by
  intro i i'
  rcases le_total i' i with hle | hle
  · have := le_sub_of_adjacent hv hX (fun h hh => (hadj h hh).1) hle
    linarith
  · have := sub_le_of_adjacent hv hX (fun h hh => (hadj h hh).2) hle
    linarith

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
