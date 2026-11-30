/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Discretization.Grid

/-!
# The index maps of the grid

Order properties of `sellerIdx` and `buyerIdx`: the two Galois-type characterizations
`sellerIdx_le_iff` and `le_buyerIdx_iff`, monotonicity, the bounds that place a
type between the grid points of its cell, and the range of the indices on the supports.  The
truncated subtraction in the definitions only affects index `0`, which is why the buyer's
characterization needs `1 ≤ j`.
-/

open Set

namespace Auctions

namespace BilateralTrade

variable (S : ValueDistribution) {n : ℕ}

/-- A cost lies in a seller cell of index at most `i` iff it is at most the upper end of
cell `i`.

Proof sketch. `sellerIdx S n s ≤ i ↔ ⌈t⌉₊ ≤ i + 1` with `t = (s - S.lo) / gridMesh S n`
(`Nat.sub_le_iff_le_add`), `↔ t ≤ (i + 1 : ℕ)` (`Nat.ceil_le`), `↔ s - S.lo ≤ (i + 1) * mesh`
(`div_le_iff₀ (gridMesh_pos S hn)`), which is `s ≤ gridPoint S n (i + 1)` after unfolding
`gridPoint` (`sub_le_iff_le_add'`). -/
theorem sellerIdx_le_iff (hn : 0 < n) {s : ℝ} {i : ℕ} :
    sellerIdx S n s ≤ i ↔ s ≤ gridPoint S n (i + 1) := by
  rw [sellerIdx, Nat.sub_le_iff_le_add, Nat.ceil_le, div_le_iff₀ (gridMesh_pos S hn), gridPoint]
  constructor <;> intro h <;> linarith

/-- A value lies in a buyer cell of index at least `j ≥ 1` iff it is at least the lower end of
cell `j`.

Proof sketch. For `1 ≤ j`: `j ≤ m - 1 ↔ j + 1 ≤ m` for every `m : ℕ` (`omega`), with
`m = ⌊t⌋₊`, `t = (b - S.lo) / gridMesh S n`; then `Nat.le_floor_iff' (Nat.succ_ne_zero j)`
gives `↔ ((j + 1 : ℕ) : ℝ) ≤ t`, and `le_div_iff₀ (gridMesh_pos S hn)` with the definition of
`gridPoint` finishes. -/
theorem le_buyerIdx_iff (hn : 0 < n) {b : ℝ} {j : ℕ} (hj : 1 ≤ j) :
    j ≤ buyerIdx S n b ↔ gridPoint S n (j + 1) ≤ b := by
  have key : j ≤ buyerIdx S n b ↔ j + 1 ≤ ⌊(b - S.lo) / gridMesh S n⌋₊ := by
    unfold buyerIdx; omega
  rw [key, Nat.le_floor_iff' (Nat.succ_ne_zero j), le_div_iff₀ (gridMesh_pos S hn), gridPoint]
  constructor <;> intro h <;> linarith

/-- The seller's index map is monotone.

Proof sketch. Composition of monotone maps: `s ↦ (s - S.lo) / gridMesh S n`
(`div_le_div_of_nonneg_right` with `gridMesh_nonneg`), `Nat.ceil_mono`, and
`Nat.sub_le_sub_right`. -/
theorem monotone_sellerIdx (n : ℕ) : Monotone (sellerIdx S n) := by
  intro a b h
  exact Nat.sub_le_sub_right
    (Nat.ceil_mono (div_le_div_of_nonneg_right (sub_le_sub_right h _) (gridMesh_nonneg S n))) 1

/-- The buyer's index map is monotone.

Proof sketch. As `monotone_sellerIdx`, with `Nat.floor_mono`. -/
theorem monotone_buyerIdx (n : ℕ) : Monotone (buyerIdx S n) := by
  intro a b h
  exact Nat.sub_le_sub_right
    (Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right h _) (gridMesh_nonneg S n))) 1

/-- A cost is at most the upper end of its cell. -/
theorem le_gridPoint_sellerIdx (hn : 0 < n) (s : ℝ) :
    s ≤ gridPoint S n (sellerIdx S n s + 1) :=
  (sellerIdx_le_iff S hn).1 le_rfl

/-- A cost in the seller's interval is at least the lower end of its cell.

Proof sketch. If `sellerIdx S n s = 0` the claim is `S.lo ≤ s` (`gridPoint_zero`).  Otherwise
write the index as `i + 1`; `sellerIdx S n s ≤ i` fails, so `gridPoint S n (i + 1) < s` by
`sellerIdx_le_iff` (`not_le`). -/
theorem gridPoint_sellerIdx_le (hn : 0 < n) {s : ℝ} (hs : S.lo ≤ s) :
    gridPoint S n (sellerIdx S n s) ≤ s := by
  rcases h : sellerIdx S n s with _ | i
  · simpa using hs
  · have hi : ¬sellerIdx S n s ≤ i := by omega
    rw [sellerIdx_le_iff S hn] at hi
    exact (not_le.1 hi).le

/-- A value is below the upper end of its cell.

Proof sketch. Put `j = buyerIdx S n b`.  `j + 1 ≤ buyerIdx S n b` is false, so by
`le_buyerIdx_iff S hn (Nat.succ_pos j).nat_succ_le` (with index `j + 1 ≥ 1`),
`¬gridPoint S n (j + 2) ≤ b`. -/
theorem lt_gridPoint_buyerIdx (hn : 0 < n) (b : ℝ) :
    b < gridPoint S n (buyerIdx S n b + 2) := by
  by_contra h
  have := (le_buyerIdx_iff S hn (Nat.le_add_left 1 (buyerIdx S n b))).2 (not_lt.1 h)
  omega

/-- On the seller's interval the indices are below `n`.

Proof sketch. `Nat.lt_iff_le_pred hn`, then `sellerIdx_le_iff` with `i = n - 1`:
`n - 1 + 1 = n` (`Nat.sub_add_cancel hn`) and `gridPoint_self`. -/
theorem sellerIdx_lt (hn : 0 < n) {s : ℝ} (hs : s ≤ S.hi) : sellerIdx S n s < n := by
  have := (sellerIdx_le_iff S hn (s := s) (i := n - 1)).2 <| by
    rwa [Nat.sub_add_cancel hn, gridPoint_self S hn]
  omega

/-- Below the grid point `N + 1` the buyer's indices are below `N`.

Proof sketch. By contradiction: `N ≤ buyerIdx S n b` gives `gridPoint S n (N + 1) ≤ b` by
`le_buyerIdx_iff S hn hN`. -/
theorem buyerIdx_lt (hn : 0 < n) {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : b < gridPoint S n (N + 1)) :
    buyerIdx S n b < N := by
  by_contra h
  exact absurd ((le_buyerIdx_iff S hn hN).1 (not_lt.1 h)) (not_le.2 hb)

end BilateralTrade

end Auctions
