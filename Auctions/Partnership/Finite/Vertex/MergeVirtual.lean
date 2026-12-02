/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.VirtualMap
import Auctions.Partnership.Finite.Vertex.Merge

/-!
# Virtual values of a merged side

Let `s : Fin N → Fin d` be a nondecreasing surjection, `w > 0` probabilities and `M` weights
on `Fin N`, and `ζ : Fin d → ℝ` values on the blocks.  The vector `ζ ∘ s` on `Fin N` is
constant on the blocks, and its virtual values (for `w`, `M`) have the block sums

  `∑ i in block l, w i * virtualValue k (ζ ∘ s) w M i
      = mergeW s w l * virtualValue k ζ (mergeW s w) (mergeW s M) l`

(`mergeW_mul_virtualValue`): the virtual values of the merged side, with the merged
probabilities and the merged weights `M`, are the block averages of the virtual values of
`ζ ∘ s`.  The proof goes through the rent: the rent of `ζ ∘ s` against a vector that is constant
on the blocks is the rent of `ζ` on the merged side (`sideRent_comp`), because only the steps
between two blocks contribute, and there the gap is the gap of the merged side (`gap_mergeW`).

## Main statements

* `FinPartnership.rentTerm`, `FinPartnership.sideRent_eq_sum`: the rent as a sum over the types.
* `FinPartnership.rentTerm_comp_of_not_end`, `FinPartnership.rentTerm_comp_of_end`: the terms of
  a vector that is constant on the blocks.
* `FinPartnership.sideRent_comp`: the rent of a merged side.
* `FinPartnership.sum_mul_single_comp`: the sum against the indicator of a block.
* `FinPartnership.mergeW_mul_virtualValue`: block sums of the virtual values.
* `FinPartnership.cum_mul_virtualValue_comp`: cumulative sums at the end of a block.
-/

namespace Auctions

namespace FinPartnership

variable {N d : ℕ}

/-- The term of the type `i` in the rent: zero at the last type, and otherwise the step of `v`
from `i` to its upper neighbour times the slope paid on the gap at `i`. -/
noncomputable def rentTerm (v w M X : Fin N → ℝ) (i : Fin N) : ℝ :=
  if h : (i : ℕ) + 1 < N then
    (v ⟨i + 1, h⟩ - v i) * (max (gap w M i) 0 * X i - max (-gap w M i) 0 * X ⟨i + 1, h⟩)
  else 0

/-- The rent as a sum over the types.

Proof sketch. Unfold `sideRent`, `rentTerm` and apply `sum_ite_succ_lt` (in `Cum.lean`) from
right to left to the summand as a function of the natural index; then `Finset.sum_congr`, and
for `h : i + 1 < N` rewrite `ext_val` and `ext_of_lt _ h` (`dif_pos h`, `if_pos h`). -/
theorem sideRent_eq_sum (v w M X : Fin N → ℝ) :
    sideRent v w M X = ∑ i : Fin N, rentTerm v w M X i := by
  unfold sideRent
  rw [← sum_ite_succ_lt]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold rentTerm
  by_cases h : (i : ℕ) + 1 < N
  · simp only [h, ↓reduceIte, ↓reduceDIte, ext_val, ext_of_lt _ h]
  · simp only [h, ↓reduceIte, ↓reduceDIte]

/-- The term of a vector that is constant on the blocks vanishes at an index that is not the
end of its block.

Proof sketch. `push_neg at hi` gives `j > i` with `s j ≤ s i`.  So `h : i + 1 < N`, and by
monotonicity `s i ≤ s ⟨i + 1, h⟩ ≤ s j ≤ s i`; hence `(ζ ∘ s) ⟨i + 1, h⟩ - (ζ ∘ s) i = 0`.
Unfold `rentTerm`, `dif_pos h`, `zero_mul`. -/
theorem rentTerm_comp_of_not_end {s : Fin N → Fin d} (hs : Monotone s) (ζ Y : Fin d → ℝ)
    (w M : Fin N → ℝ) {i : Fin N} (hi : ¬ ∀ j, i < j → s i < s j) :
    rentTerm (ζ ∘ s) w M (Y ∘ s) i = 0 := by
  simp only [not_forall, not_lt, exists_prop] at hi
  obtain ⟨j, hij, hj⟩ := hi
  have h : (i : ℕ) + 1 < N := lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.isLt
  have h1 : s i ≤ s ⟨i + 1, h⟩ := hs (Fin.mk_le_mk.mpr (Nat.le_succ _))
  have h2 : s ⟨i + 1, h⟩ ≤ s j := hs (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hij))
  have h3 : s ⟨i + 1, h⟩ = s i := le_antisymm (h2.trans hj) h1
  unfold rentTerm
  simp [h, h3]

/-- At the end of a block, the term of a vector that is constant on the blocks is the term of
the block on the merged side.

Proof sketch. Unfold `rentTerm` on both sides.  If `h : i + 1 < N`, let `j = ⟨i + 1, h⟩`; then
`s i < s j` by `hi`, `(s i : ℕ) + 1 = s j` by `succ_of_ne`, so the condition on the right holds
and `⟨s i + 1, _⟩ = s j` (`Fin.ext`); the gaps agree by `gap_mergeW hs w M hi`.  If `i` is the
last index, every block is `s r` for some `r ≤ i` (surjectivity), so `s i` is the last block
and both sides are `0` (`dif_neg`). -/
theorem rentTerm_comp_of_end {s : Fin N → Fin d} (hs : Monotone s)
    (hsurj : Function.Surjective s) (ζ Y : Fin d → ℝ) (w M : Fin N → ℝ) {i : Fin N}
    (hi : ∀ j, i < j → s i < s j) :
    rentTerm (ζ ∘ s) w M (Y ∘ s) i = rentTerm ζ (mergeW s w) (mergeW s M) Y (s i) := by
  unfold rentTerm
  by_cases h : (i : ℕ) + 1 < N
  · set j : Fin N := ⟨i + 1, h⟩ with hj
    have hlt : s i < s j := hi j (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have hsucc : (s i : ℕ) + 1 = s j := succ_of_ne hs hsurj rfl hlt.ne
    have h' : (s i : ℕ) + 1 < d := hsucc ▸ (s j).isLt
    have hfin : (⟨(s i : ℕ) + 1, h'⟩ : Fin d) = s j := Fin.ext hsucc
    simp only [h, h', ↓reduceDIte]
    rw [hfin, gap_mergeW hs w M hi]
    rfl
  · have h' : ¬ (s i : ℕ) + 1 < d := by
      intro h'
      obtain ⟨r, hr⟩ := hsurj ⟨(s i : ℕ) + 1, h'⟩
      have hri : r ≤ i := Fin.mk_le_mk.mpr (by omega)
      have := hs hri
      rw [hr, Fin.le_def] at this
      simp at this
    simp only [h, h', ↓reduceDIte]

/-- The rent of a merged side: for a nondecreasing surjection `s`, the rent of the vector
`ζ ∘ s` against the vector `Y ∘ s` is the rent of `ζ` against `Y` for the merged weights.

Proof sketch. Rewrite both sides by `sideRent_eq_sum` and the left side by
`(Finset.sum_fiberwise Finset.univ s _).symm`; it suffices that for each `l` the sum over the
fibre of `l` is the term of `l` (`Finset.sum_congr`).  Let `e` be the end of the fibre
(`exists_fibre_end`).  By `Finset.sum_eq_single e` and `rentTerm_comp_of_not_end` (an index
`i ≠ e` of the fibre is not a fibre end, by `fibre_end_unique`) the sum is the term at `e`,
which is the term of `l` by `rentTerm_comp_of_end`. -/
theorem sideRent_comp {s : Fin N → Fin d} (hs : Monotone s) (hsurj : Function.Surjective s)
    (ζ Y : Fin d → ℝ) (w M : Fin N → ℝ) :
    sideRent (ζ ∘ s) w M (Y ∘ s) = sideRent ζ (mergeW s w) (mergeW s M) Y := by
  rw [sideRent_eq_sum, sideRent_eq_sum, ← Finset.sum_fiberwise Finset.univ s]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨e, he, hend⟩ := exists_fibre_end hs hsurj l
  have he_mem : e ∈ Finset.univ.filter (fun i => s i = l) := by simp [he]
  rw [Finset.sum_eq_single_of_mem e he_mem, rentTerm_comp_of_end hs hsurj ζ Y w M hend, he]
  intro i hi hie
  refine rentTerm_comp_of_not_end hs ζ Y w M fun hiend => hie ?_
  have hsi : s i = l := (Finset.mem_filter.mp hi).2
  exact fibre_end_unique hiend hend (hsi.trans he.symm)

/-- The sum of a vector against the indicator of a block, composed with `s`, is the block sum. -/
theorem sum_mul_single_comp (s : Fin N → Fin d) (g : Fin N → ℝ) (l : Fin d) :
    ∑ i, g i * (Pi.single l (1 : ℝ) ∘ s) i = mergeW s g l := by
  unfold mergeW
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : s i = l <;> simp [h]

/-- The block sums of the virtual values of a vector that is constant on the blocks are the
virtual values of the merged side, weighted by the merged probabilities.

The proof applies `sum_mul_virtualValue` on `Fin N` to `v = ζ ∘ s`, `X = Pi.single l 1 ∘ s` and
on `Fin d` to `v = ζ`, `X = Pi.single l 1`.  The two rents agree by `sideRent_comp`, and the
sums against the indicator are block sums (`sum_mul_single_comp`, `mergeW_mul_comp`). -/
theorem mergeW_mul_virtualValue {s : Fin N → Fin d} (hs : Monotone s)
    (hsurj : Function.Surjective s) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (k : ℝ)
    (ζ : Fin d → ℝ) (M : Fin N → ℝ) (l : Fin d) :
    mergeW s w l * virtualValue k ζ (mergeW s w) (mergeW s M) l =
      mergeW s (fun i => w i * virtualValue k (ζ ∘ s) w M i) l := by
  have h1 := sum_mul_virtualValue (k := k) (v := ζ ∘ s) (w := w) (M := M)
    (X := Pi.single l (1 : ℝ) ∘ s) fun i => (hw i).ne'
  have h2 := sum_mul_virtualValue (k := k) (v := ζ) (w := mergeW s w) (M := mergeW s M)
    (X := Pi.single l (1 : ℝ)) fun l' => (mergeW_pos hsurj hw l').ne'
  rw [sum_mul_single_comp s (fun i => w i * virtualValue k (ζ ∘ s) w M i) l,
    sum_mul_single_comp s (fun i => w i * (ζ ∘ s) i) l, sideRent_comp hs hsurj] at h1
  have h3 : mergeW s (fun i => w i * (ζ ∘ s) i) l = mergeW s w l * ζ l :=
    mergeW_mul_comp s w ζ l
  have h4 : ∀ g : Fin d → ℝ, ∑ l', g l' * (Pi.single l (1 : ℝ) : Fin d → ℝ) l' = g l :=
    fun g => by simp [Pi.single_apply]
  rw [h4, h4] at h2
  rw [h1, h2, h3]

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

/-- The term of the last type vanishes. -/
example (v w M X : Fin N → ℝ) (i : Fin N) (hi : (i : ℕ) + 1 = N) : rentTerm v w M X i = 0 := by
  simp [rentTerm, hi]

/-- Merging everything into one block: the weighted virtual values of a constant vector sum to
the constant times the total weight. -/
example (k c : ℝ) (w M : Fin N → ℝ) :
    ∑ i, w i * virtualValue k (fun _ => c) w M i = (∑ i, w i) * c := by
  rw [virtualValue_const, Finset.sum_mul]

end FinPartnership

end Auctions
