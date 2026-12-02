/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Cum

/-!
# Merging the types of one side along a nondecreasing surjection

A nondecreasing surjection `s : Fin N → Fin d` groups the `N` types of one side into `d` blocks
of consecutive types (the fibres of `s`).  `mergeW s w` is the vector of the block sums of `w`;
it is used for the probabilities and for the anchor weights of the merged side.

A *fibre end* is an index `i` with `s i < s j` for all `j > i`: the last index of its block.
The cumulative sums, and hence the gaps, of the merged weights at a block are those of the
original weights at the end of the block (`cum_mergeW`, `gap_mergeW`).

## Main statements

* `FinPartnership.mergeW`: block sums.
* `FinPartnership.sum_mergeW`, `FinPartnership.mergeW_pos`, `FinPartnership.mergeW_mem_anchors`:
  totals, positivity, anchor weights.
* `FinPartnership.exists_fibre_end`, `FinPartnership.fibre_end_unique`,
  `FinPartnership.succ_of_ne`: the blocks are consecutive.
* `FinPartnership.cum_mergeW`, `FinPartnership.gap_mergeW`: cumulative sums and gaps at the end
  of a block.
-/

namespace Auctions

namespace FinPartnership

variable {N d : ℕ}

/-- The merged weights: `mergeW s w l` is the sum of `w` over the fibre of `s` at `l`. -/
noncomputable def mergeW (s : Fin N → Fin d) (w : Fin N → ℝ) (l : Fin d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => s i = l), w i

/-- The merged weights have the same total.

Proof sketch. `Finset.sum_fiberwise Finset.univ s w`. -/
theorem sum_mergeW (s : Fin N → Fin d) (w : Fin N → ℝ) : ∑ l, mergeW s w l = ∑ i, w i :=
  Finset.sum_fiberwise Finset.univ s w

/-- Merging positive weights along a surjection gives positive weights.

Proof sketch. The fibre at `l` is nonempty (`hs l`), so `Finset.sum_pos` applies to the filter;
its nonemptiness is `⟨i, by simp [hi]⟩` for `hi : s i = l`. -/
theorem mergeW_pos {s : Fin N → Fin d} (hs : Function.Surjective s) {w : Fin N → ℝ}
    (hw : ∀ i, 0 < w i) (l : Fin d) : 0 < mergeW s w l := by
  obtain ⟨i, hi⟩ := hs l
  exact Finset.sum_pos (fun j _ => hw j) ⟨i, by simp [hi]⟩

/-- Merging anchor weights gives anchor weights.

Proof sketch. Nonnegativity by `Finset.sum_nonneg`; the total by `sum_mergeW`. -/
theorem mergeW_mem_anchors (s : Fin N → Fin d) {M : Fin N → ℝ} (hM : M ∈ anchors N) :
    mergeW s M ∈ anchors d := by
  refine ⟨fun l => Finset.sum_nonneg fun j _ => hM.1 j, ?_⟩
  rw [sum_mergeW, hM.2]

/-- A factor that depends on the block only comes out of the block sum.

Proof sketch. Unfold `mergeW`; on the filter `s i = l`, so `Finset.sum_congr` and
`Finset.sum_mul`. -/
theorem mergeW_mul_comp (s : Fin N → Fin d) (w : Fin N → ℝ) (g : Fin d → ℝ) (l : Fin d) :
    mergeW s (fun i => w i * g (s i)) l = mergeW s w l * g l := by
  unfold mergeW
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [(Finset.mem_filter.1 hi).2]

/-- Every block of a nondecreasing surjection has a last index.

Proof sketch. The filter `{i | s i = l}` is nonempty by surjectivity; take `i` its maximum
(`Finset.max'`, with `Finset.max'_mem` and `Finset.le_max'`).  For `j > i`, `s i ≤ s j` by
monotonicity, and `s j = l` would give `j ≤ i`. -/
theorem exists_fibre_end {s : Fin N → Fin d} (hs : Monotone s) (hsurj : Function.Surjective s)
    (l : Fin d) : ∃ i, s i = l ∧ ∀ j, i < j → s i < s j := by
  have hne : (Finset.univ.filter (fun i => s i = l)).Nonempty := by
    obtain ⟨i, hi⟩ := hsurj l
    exact ⟨i, by simp [hi]⟩
  have hmem := Finset.max'_mem _ hne
  set i := (Finset.univ.filter (fun i => s i = l)).max' hne
  have hil : s i = l := (Finset.mem_filter.1 hmem).2
  refine ⟨i, hil, fun j hj => lt_of_le_of_ne (hs hj.le) fun hij => ?_⟩
  have : j ≤ i := Finset.le_max' _ j (by simp [← hij, hil])
  exact absurd hj (not_lt.2 this)

/-- Two fibre ends of the same block are equal. -/
theorem fibre_end_unique {s : Fin N → Fin d} {i i' : Fin N} (hi : ∀ j, i < j → s i < s j)
    (hi' : ∀ j, i' < j → s i' < s j) (h : s i = s i') : i = i' := by
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact absurd h (hi i' h1).ne
  · exact h1
  · exact absurd h.symm (hi' i h1).ne

/-- At the end of a block, the cumulative sum of the merged weights is the cumulative sum of
the original weights.

Proof sketch. Unfold `cum` and `mergeW`.  By `Finset.sum_fiberwise_of_maps_to` (or
`Finset.sum_comm'`, `Finset.sum_biUnion`), the left side is the sum of `w j` over the `j` with
`s j ≤ s i`.  This filter equals `{j | j ≤ i}`: if `j ≤ i` then `s j ≤ s i` by `hs`; if `i < j`
then `s i < s j` by `hi`. -/
theorem cum_mergeW {s : Fin N → Fin d} (hs : Monotone s) (w : Fin N → ℝ) {i : Fin N}
    (hi : ∀ j, i < j → s i < s j) : cum (mergeW s w) (s i) = cum w i := by
  unfold cum mergeW
  rw [Finset.sum_fiberwise_eq_sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj
    by_contra hji
    exact absurd hj (not_le.2 (hi j (lt_of_not_ge hji)))
  · intro hj
    exact hs hj

/-- At the end of a block, the gap of the merged weights is the gap of the original weights. -/
theorem gap_mergeW {s : Fin N → Fin d} (hs : Monotone s) (w M : Fin N → ℝ) {i : Fin N}
    (hi : ∀ j, i < j → s i < s j) : gap (mergeW s w) (mergeW s M) (s i) = gap w M i := by
  unfold gap
  rw [cum_mergeW hs M hi, cum_mergeW hs w hi]

/-- A nondecreasing surjection increases by at most one from an index to the next.

Proof sketch. `s i < s j` by `hs` and `h`.  If `s i + 1 < s j`, the value `s i + 1` is taken at
some `r` (surjectivity); `r ≤ i` gives `s r ≤ s i` and `j ≤ r` gives `s j ≤ s r`, both
impossible, and there is no index strictly between `i` and `j`. -/
theorem succ_of_ne {s : Fin N → Fin d} (hs : Monotone s) (hsurj : Function.Surjective s)
    {i j : Fin N} (hij : (i : ℕ) + 1 = j) (h : s i ≠ s j) : (s i : ℕ) + 1 = s j := by
  have hle : i ≤ j := by rw [Fin.le_def]; omega
  have hlt : s i < s j := lt_of_le_of_ne (hs hle) h
  by_contra hne
  have hlt' : (s i : ℕ) + 1 < s j := by
    have := Fin.lt_def.1 hlt
    omega
  obtain ⟨r, hr⟩ := hsurj ⟨(s i : ℕ) + 1, by omega⟩
  rcases le_or_gt r i with hri | hri
  · have := Fin.le_def.1 (hs hri)
    rw [hr] at this
    simp at this
  · have hjr : j ≤ r := by rw [Fin.le_def]; rw [Fin.lt_def] at hri; omega
    have := Fin.le_def.1 (hs hjr)
    rw [hr] at this
    simp at this
    omega

/-! ### Sanity checks -/

/-- Merging along the identity changes nothing. -/
example (w : Fin N → ℝ) : mergeW id w = w := by
  funext l
  simp [mergeW, Finset.filter_eq']

/-- Merging everything into one block gives the total. -/
example (w : Fin N → ℝ) (l : Fin 1) : mergeW (fun _ => (0 : Fin 1)) w l = ∑ i, w i := by
  have hl : l = 0 := Subsingleton.elim _ _
  simp [mergeW, hl]

end FinPartnership

end Auctions
