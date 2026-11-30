/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Discretization.Index

/-!
# The cells of the grid

`sellerCell S n i` and `buyerCell S n j` are the fibres of the index maps.  They are intervals:

* `sellerCell S n 0 = Iic (gridPoint S n 1)`, `sellerCell S n (i + 1) = Ioc (gridPoint S n (i + 1))
  (gridPoint S n (i + 2))`;
* `buyerCell S n 0 = Iio (gridPoint S n 2)`, `buyerCell S n (j + 1) = Ico (gridPoint S n (j + 2))
  (gridPoint S n (j + 3))`.

Up to null sets of the laws, the seller's cell `i` is `Ioc (gridPoint i) (gridPoint (i + 1))`
for every `i`, and the buyer's cell `j ≥ 1` is `Ioc (gridPoint (j + 1)) (gridPoint (j + 2))`.
The buyer's cell `0` is different in kind: it is unbounded below and may carry mass far from
the grid; it is the cell in which no discrete rule of interest trades.
-/

open MeasureTheory Set

namespace Auctions

namespace BilateralTrade

variable (S : ValueDistribution) (n : ℕ)

/-- The seller's cell with index `i`: the costs with `sellerIdx S n s = i`. -/
noncomputable def sellerCell (i : ℕ) : Set ℝ :=
  sellerIdx S n ⁻¹' {i}

/-- The buyer's cell with index `j`: the values with `buyerIdx S n b = j`. -/
noncomputable def buyerCell (j : ℕ) : Set ℝ :=
  buyerIdx S n ⁻¹' {j}

@[simp] theorem mem_sellerCell {i : ℕ} {s : ℝ} : s ∈ sellerCell S n i ↔ sellerIdx S n s = i :=
  Iff.rfl

@[simp] theorem mem_buyerCell {j : ℕ} {b : ℝ} : b ∈ buyerCell S n j ↔ buyerIdx S n b = j :=
  Iff.rfl

/-- The seller's index map is measurable.

Proof sketch. `sellerIdx S n = (fun m : ℕ => m - 1) ∘ Nat.ceil ∘ fun s => (s - S.lo) /
gridMesh S n`: the last map is measurable (`fun_prop`), `Nat.measurable_ceil`, and every
function on `ℕ` is measurable (`measurable_from_nat`). -/
theorem measurable_sellerIdx : Measurable (sellerIdx S n) := by
  have h : Measurable fun s : ℝ => (s - S.lo) / gridMesh S n := by fun_prop
  exact (measurable_from_nat (f := fun m : ℕ => m - 1)).comp (Nat.measurable_ceil.comp h)

/-- The buyer's index map is measurable.

Proof sketch. As `measurable_sellerIdx`, with `Nat.measurable_floor`. -/
theorem measurable_buyerIdx : Measurable (buyerIdx S n) := by
  have h : Measurable fun b : ℝ => (b - S.lo) / gridMesh S n := by fun_prop
  exact (measurable_from_nat (f := fun m : ℕ => m - 1)).comp (Nat.measurable_floor.comp h)

theorem measurableSet_sellerCell (i : ℕ) : MeasurableSet (sellerCell S n i) :=
  measurable_sellerIdx S n (measurableSet_singleton i)

theorem measurableSet_buyerCell (j : ℕ) : MeasurableSet (buyerCell S n j) :=
  measurable_buyerIdx S n (measurableSet_singleton j)

variable {n}

/-- The seller's first cell.

Proof sketch. `ext s`; `sellerIdx S n s = 0 ↔ sellerIdx S n s ≤ 0` (`Nat.le_zero`), then
`sellerIdx_le_iff S hn`. -/
theorem sellerCell_zero (hn : 0 < n) : sellerCell S n 0 = Iic (gridPoint S n 1) := by
  ext s
  rw [mem_sellerCell, ← Nat.le_zero, sellerIdx_le_iff S hn, mem_Iic]

/-- The seller's later cells.

Proof sketch. `ext s`; `sellerIdx S n s = i + 1 ↔ sellerIdx S n s ≤ i + 1 ∧ ¬sellerIdx S n s ≤ i`
(`omega`); rewrite both with `sellerIdx_le_iff S hn` and `not_le`; `and_comm`. -/
theorem sellerCell_succ (hn : 0 < n) (i : ℕ) :
    sellerCell S n (i + 1) = Ioc (gridPoint S n (i + 1)) (gridPoint S n (i + 2)) := by
  ext s
  have h : sellerIdx S n s = i + 1 ↔ sellerIdx S n s ≤ i + 1 ∧ ¬sellerIdx S n s ≤ i := by omega
  rw [mem_sellerCell, h, sellerIdx_le_iff S hn, sellerIdx_le_iff S hn, not_le, mem_Ioc, and_comm]

/-- The buyer's cell of the values too low to trade.

Proof sketch. `ext b`; `buyerIdx S n b = 0 ↔ ¬1 ≤ buyerIdx S n b` (`omega`); then
`le_buyerIdx_iff S hn le_rfl` and `not_le`. -/
theorem buyerCell_zero (hn : 0 < n) : buyerCell S n 0 = Iio (gridPoint S n 2) := by
  ext b
  have h : buyerIdx S n b = 0 ↔ ¬1 ≤ buyerIdx S n b := by omega
  rw [mem_buyerCell, h, le_buyerIdx_iff S hn le_rfl, not_le, mem_Iio]

/-- The buyer's later cells.

Proof sketch. `ext b`; `buyerIdx S n b = j + 1 ↔ j + 1 ≤ buyerIdx S n b ∧ ¬j + 2 ≤ buyerIdx S n b`
(`omega`); rewrite both with `le_buyerIdx_iff S hn` (indices `j + 1 ≥ 1` and `j + 2 ≥ 1`) and
`not_le`. -/
theorem buyerCell_succ (hn : 0 < n) (j : ℕ) :
    buyerCell S n (j + 1) = Ico (gridPoint S n (j + 2)) (gridPoint S n (j + 3)) := by
  ext b
  have h : buyerIdx S n b = j + 1 ↔ j + 1 ≤ buyerIdx S n b ∧ ¬j + 2 ≤ buyerIdx S n b := by
    omega
  rw [mem_buyerCell, h, le_buyerIdx_iff S hn (by omega), le_buyerIdx_iff S hn (by omega), not_le,
    mem_Ico]

/-- Up to a null set of the seller's law, her cell `i` is `(gridPoint i, gridPoint (i + 1)]`.

Proof sketch. For `i = j + 1` this is `sellerCell_succ` (`Filter.EventuallyEq.of_eq`).  For
`i = 0`: by `sellerCell_zero` and `gridPoint_zero` compare `Iic (gridPoint S n 1)` with
`Ioc S.lo (gridPoint S n 1)`; they differ by `Iic S.lo`, which is null (`S.law_Iic_lo`):
`Iic c = Iic S.lo ∪ Ioc S.lo c` (`Iic_union_Ioc_eq_Iic`, with `S.lo ≤ gridPoint S n 1` from
`monotone_gridPoint`), and `MeasureTheory.union_ae_eq_right_of_ae_eq_empty` or
`MeasureTheory.ae_eq_set` directly. -/
theorem sellerCell_ae_eq (hn : 0 < n) (i : ℕ) :
    sellerCell S n i =ᵐ[S.law] Ioc (gridPoint S n i) (gridPoint S n (i + 1)) := by
  cases i with
  | succ i => rw [sellerCell_succ S hn i]
  | zero =>
    rw [sellerCell_zero S hn, gridPoint_zero, zero_add]
    have hle : S.lo ≤ gridPoint S n 1 := by
      simpa using monotone_gridPoint S (n := n) (Nat.zero_le 1)
    rw [← Iic_union_Ioc_eq_Iic hle]
    exact union_ae_eq_right_of_ae_eq_empty (ae_eq_empty.2 S.law_Iic_lo)

/-- Up to a null set of the buyer's law, his cell `j ≥ 1` is
`(gridPoint (j + 1), gridPoint (j + 2)]`: the law has no atoms.

Proof sketch. Write `j = k + 1`; `buyerCell_succ` and `MeasureTheory.Ico_ae_eq_Ioc`. -/
theorem buyerCell_ae_eq (B : ValueDistribution) (hn : 0 < n) {j : ℕ} (hj : 1 ≤ j) :
    buyerCell S n j =ᵐ[B.law] Ioc (gridPoint S n (j + 1)) (gridPoint S n (j + 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [buyerCell_succ S hn k]
  exact Ico_ae_eq_Ioc

end BilateralTrade

end Auctions
