/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.VirtualMap
import Auctions.Partnership.Finite.Vertex.Merge

/-!
# Virtual values of a merged side

Let `s : Fin N → Fin d` be a nondecreasing surjection, `w > 0` probabilities and `M` anchor
weights on `Fin N`, and `ζ : Fin d → ℝ` values on the blocks.  The vector `ζ ∘ s` on `Fin N` is
constant on the blocks, and its virtual values (for `w`, `M`) have the block sums

  `∑ i in block l, w i * virtualValue k (ζ ∘ s) w M i
      = mergeW s w l * virtualValue k ζ (mergeW s w) (mergeW s M) l`

(`mergeW_mul_virtualValue`): the virtual values of the merged side, with the merged
probabilities and the merged anchor weights, are the block averages of the virtual values of
`ζ ∘ s`.  The proof goes through the rent: the rent of `ζ ∘ s` against a vector that is constant
on the blocks is the rent of `ζ` on the merged side (`sideRent_comp`), because only the steps
between two blocks contribute, and there the gap is the gap of the merged side (`gap_mergeW`).

## Main statements

* `FinPartnership.sideRent_eq_sum`: the rent as a sum over the types.
* `FinPartnership.sideRent_comp`: the rent of a merged side.
* `FinPartnership.mergeW_mul_virtualValue`: block sums of the virtual values.
* `FinPartnership.cum_mul_virtualValue_comp`: cumulative sums at the end of a block.
-/

namespace Auctions

namespace FinPartnership

variable {N d : ℕ}

/-- The rent as a sum over the types that have an upper neighbour.

Proof sketch. Unfold `sideRent` and apply `sum_ite_succ_lt` (in `Cum.lean`) from right to left
to the summand as a function of the natural index; then `Finset.sum_congr`, and for
`h : i + 1 < N` rewrite `ext_val` and `ext_of_lt _ h` (turn `dite` into `ite` by
`split_ifs`/`dif_pos`). -/
theorem sideRent_eq_sum (v w M X : Fin N → ℝ) :
    sideRent v w M X = ∑ i : Fin N, if h : (i : ℕ) + 1 < N then
      (v ⟨i + 1, h⟩ - v i) *
        (max (gap w M i) 0 * X i - max (-gap w M i) 0 * X ⟨i + 1, h⟩) else 0 := by
  sorry

/-- The rent of a merged side: for a nondecreasing surjection `s`, the rent of the vector
`ζ ∘ s` against the vector `Y ∘ s` is the rent of `ζ` against `Y` for the merged weights.

Proof sketch. Rewrite both sides by `sideRent_eq_sum` and the left side by
`(Finset.sum_fiberwise Finset.univ s _).symm`; it suffices that for each `l` the sum over the
fibre of `l` is the term of `l`.  Let `e` be the end of the fibre (`exists_fibre_end`).  For
`i ≠ e` in the fibre, the upper neighbour of `i` is in the same fibre, so `ζ (s _) - ζ (s i)`
vanishes: `Finset.sum_eq_single e`.  At `e`: if `e` has an upper neighbour `j` then
`s j = l + 1` (`succ_of_ne`), and conversely if `l + 1 < d` some index has the value `l + 1`
and it is above `e`; so the two `dite` conditions agree, `gap_mergeW` identifies the gaps, and
the terms are equal. -/
theorem sideRent_comp {s : Fin N → Fin d} (hs : Monotone s) (hsurj : Function.Surjective s)
    (ζ Y : Fin d → ℝ) (w M : Fin N → ℝ) :
    sideRent (ζ ∘ s) w M (Y ∘ s) = sideRent ζ (mergeW s w) (mergeW s M) Y := by
  sorry

/-- The block sums of the virtual values of a vector that is constant on the blocks are the
virtual values of the merged side, weighted by the merged probabilities.

Proof sketch. Apply `sum_mul_virtualValue` on `Fin N` to `v = ζ ∘ s`, `X = Pi.single l 1 ∘ s`
and on `Fin d` to `v = ζ`, `X = Pi.single l 1` (the merged weights are nonzero by
`mergeW_pos`).  The two rents agree by `sideRent_comp`.  The sums `∑ w i * ζ (s i) * X (s i)`
and `∑ mergeW s w l' * ζ l' * X l'` agree by `sum_mergeW` and `mergeW_mul_comp`.  The left
sides are the two sides of the statement (`Finset.sum_filter`, `Pi.single_apply`,
`Finset.sum_ite_eq`). -/
theorem mergeW_mul_virtualValue {s : Fin N → Fin d} (hs : Monotone s)
    (hsurj : Function.Surjective s) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (k : ℝ)
    (ζ : Fin d → ℝ) (M : Fin N → ℝ) (l : Fin d) :
    mergeW s w l * virtualValue k ζ (mergeW s w) (mergeW s M) l =
      mergeW s (fun i => w i * virtualValue k (ζ ∘ s) w M i) l := by
  sorry

/-- At the end of a block, the cumulative sum of the weighted virtual values of `ζ ∘ s` is the
cumulative sum of the weighted virtual values of the merged side. -/
theorem cum_mul_virtualValue_comp {s : Fin N → Fin d} (hs : Monotone s)
    (hsurj : Function.Surjective s) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (k : ℝ)
    (ζ : Fin d → ℝ) (M : Fin N → ℝ) {i : Fin N} (hi : ∀ j, i < j → s i < s j) :
    cum (fun j => w j * virtualValue k (ζ ∘ s) w M j) i =
      cum (fun l => mergeW s w l * virtualValue k ζ (mergeW s w) (mergeW s M) l) (s i) := by
  rw [← cum_mergeW hs _ hi]
  congr 1
  funext l
  exact (mergeW_mul_virtualValue hs hsurj hw k ζ M l).symm

/-! ### Sanity checks -/

/-- With one type the rent vanishes. -/
example (v w M X : Fin 1 → ℝ) : sideRent v w M X = 0 := by
  simp [sideRent]

/-- Merging everything into one block: the weighted virtual values of a constant vector sum to
the constant times the total weight. -/
example (k c : ℝ) (w M : Fin N → ℝ) :
    ∑ i, w i * virtualValue k (fun _ => c) w M i = (∑ i, w i) * c := by
  rw [virtualValue_const, Finset.sum_mul]

end FinPartnership

end Auctions
