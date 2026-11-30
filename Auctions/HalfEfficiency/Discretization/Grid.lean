/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.CellIntegral

/-!
# A uniform grid adapted to the seller

For a seller distribution `S` and `n ≥ 1` the grid has mesh `gridMesh S n = (S.hi - S.lo) / n`
and points `gridPoint S n k = S.lo + k * gridMesh S n`, `k : ℕ`.  So `gridPoint S n 0 = S.lo`,
`gridPoint S n n = S.hi`, and the grid continues above `S.hi` with the same mesh, as far as the
buyer's values require.

Costs and values are sorted into cells by two index maps.

* `sellerIdx S n s = ⌈(s - S.lo) / mesh⌉₊ - 1`: the seller's cell `i ≥ 1` is
  `(gridPoint i, gridPoint (i + 1)]`, and cell `0` is `(-∞, gridPoint 1]`.
* `buyerIdx S n b = ⌊(b - S.lo) / mesh⌋₊ - 1`: the buyer's cell `j ≥ 1` is
  `[gridPoint (j + 1), gridPoint (j + 2))`, and cell `0` is `(-∞, gridPoint 2)`.

Both cells with index `k` are represented by the grid point `gridPoint S n (k + 1)`: a seller
is rounded up and a buyer is rounded down, so the discrete gain `(j - i) * mesh` never
overstates the true gain.  The seller's cell `0` is her first cell, so its mass is positive; the
buyer's cell `0` holds the values too low to trade with any seller cell.
-/

open Set

namespace Auctions

namespace BilateralTrade

variable (S : ValueDistribution) (n : ℕ)

/-- The mesh of the grid with `n` cells on the seller's interval. -/
noncomputable def gridMesh : ℝ :=
  (S.hi - S.lo) / n

/-- The `k`-th grid point, counted from `S.lo`. -/
noncomputable def gridPoint (k : ℕ) : ℝ :=
  S.lo + k * gridMesh S n

/-- The index of the seller's cell containing the cost `s`. -/
noncomputable def sellerIdx (s : ℝ) : ℕ :=
  ⌈(s - S.lo) / gridMesh S n⌉₊ - 1

/-- The index of the buyer's cell containing the value `b`. -/
noncomputable def buyerIdx (b : ℝ) : ℕ :=
  ⌊(b - S.lo) / gridMesh S n⌋₊ - 1

theorem gridMesh_nonneg : 0 ≤ gridMesh S n :=
  div_nonneg (sub_nonneg.2 S.lo_le_hi) (Nat.cast_nonneg n)

@[simp] theorem gridPoint_zero : gridPoint S n 0 = S.lo := by
  simp [gridPoint]

theorem gridPoint_succ (k : ℕ) : gridPoint S n (k + 1) = gridPoint S n k + gridMesh S n := by
  simp only [gridPoint, Nat.cast_add, Nat.cast_one]
  ring

theorem gridPoint_sub_gridPoint (j i : ℕ) :
    gridPoint S n j - gridPoint S n i = ((j : ℝ) - i) * gridMesh S n := by
  simp only [gridPoint]
  ring

theorem monotone_gridPoint : Monotone (gridPoint S n) := fun i j h => by
  have h' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 h) (gridMesh_nonneg S n)
  simp only [gridPoint]
  linarith

variable {n}

theorem gridMesh_pos (hn : 0 < n) : 0 < gridMesh S n :=
  div_pos (sub_pos.2 S.lo_lt_hi) (Nat.cast_pos.2 hn)

theorem strictMono_gridPoint (hn : 0 < n) : StrictMono (gridPoint S n) := fun i j h => by
  have h' := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ).2 h) (gridMesh_pos S hn)
  simp only [gridPoint]
  linarith

/-- The `n`-th grid point is the top of the seller's interval. -/
theorem gridPoint_self (hn : 0 < n) : gridPoint S n n = S.hi := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [gridPoint, gridMesh]
  field_simp
  ring

/-- The grid points up to the `n`-th lie in the seller's interval. -/
theorem gridPoint_mem_Icc (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    gridPoint S n k ∈ Icc S.lo S.hi :=
  ⟨(gridPoint_zero S n).symm.le.trans (monotone_gridPoint S n (Nat.zero_le k)),
    (monotone_gridPoint S n hk).trans (gridPoint_self S hn).le⟩

/-- The grid points from the `n`-th on lie at or above the seller's interval. -/
theorem hi_le_gridPoint (hn : 0 < n) {k : ℕ} (hk : n ≤ k) : S.hi ≤ gridPoint S n k :=
  (gridPoint_self S hn).symm.le.trans (monotone_gridPoint S n hk)

/-- The mesh is below any given positive bound once there are enough cells. -/
theorem exists_gridMesh_lt {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, 0 < n ∧ gridMesh S n < η := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((S.hi - S.lo) / η)
  refine ⟨m + 1, Nat.succ_pos m, ?_⟩
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
  rw [div_lt_iff₀ hη] at hm
  rw [gridMesh, div_lt_iff₀ hpos]
  have h : η * ((m + 1 : ℕ) : ℝ) = m * η + η := by
    push_cast
    ring
  rw [h]
  linarith

/-- The grid reaches above any given level: some `N ≥ n` has `c < gridPoint S n (N + 1)`. -/
theorem exists_lt_gridPoint (hn : 0 < n) (c : ℝ) :
    ∃ N : ℕ, n ≤ N ∧ c < gridPoint S n (N + 1) := by
  refine ⟨n + ⌈(c - S.lo) / gridMesh S n⌉₊, Nat.le_add_right _ _, ?_⟩
  have hm := gridMesh_pos S hn
  have h1 : (c - S.lo) / gridMesh S n ≤ ((n + ⌈(c - S.lo) / gridMesh S n⌉₊ : ℕ) : ℝ) := by
    have h2 := Nat.le_ceil ((c - S.lo) / gridMesh S n)
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    linarith
  rw [div_le_iff₀ hm] at h1
  rw [gridPoint_succ]
  simp only [gridPoint]
  linarith

/-- A grid as fine as wanted that reaches above any given level: there are `n ≥ 1` and `N ≥ n`
with mesh below `η` and `c < gridPoint S n (N + 1)`. -/
theorem exists_grid (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ n N : ℕ, 0 < n ∧ n ≤ N ∧ gridMesh S n < η ∧ c < gridPoint S n (N + 1) := by
  obtain ⟨n, hn, hlt⟩ := exists_gridMesh_lt S hη
  obtain ⟨N, hnN, hN⟩ := exists_lt_gridPoint S hn c
  exact ⟨n, N, hn, hnN, hlt, hN⟩

end BilateralTrade

end Auctions
