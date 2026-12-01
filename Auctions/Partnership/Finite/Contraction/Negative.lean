/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Threshold
import Auctions.Partnership.Finite.Contraction.Stretch

/-!
# The mixing measure of a threshold with negative gap

Let `v` be the vector whose virtual values are the indicator of the types above `j`, and let the
gap at `j` be negative.  `exists_measure_of_gap_neg`: there is a probability measure `ρ` on
`[0, 1]` with `∫ x ^ k ∂ρ = cum w j` such that `∑ i, w i * |1 - v i - τ| ≤ ∫ E|V_x - τ| ∂ρ(x)`
for every `τ`.

The gaps are negative on `[j, i₁)` and nonnegative at `i₁` (`exists_stretch_end`), and `1 - v`
is `negThreshold`.  Read downwards from `i₁`, the types `i₁ - l`, `0 ≤ l < i₁ - j`, form a
stretch with probabilities `negProb w i₁ l = ext w (i₁ - l)` and gaps
`negGap w M i₁ l = -ext (gap w M) (i₁ - l - 1)`, and `negThreshold` at `i₁ - l` is its value,
scaled at `l = 0` by `negScale` (`negThreshold_eq_stretch`).  The measure is that of
`exists_measure_of_stretch`.
-/

open MeasureTheory Set

namespace Auctions

namespace FinPartnership

variable {N : ℕ} {k : ℝ} {w M : Fin N → ℝ}

/-- The probabilities of the stretch below `i₁`, read downwards. -/
def negProb (w : Fin N → ℝ) (i₁ l : ℕ) : ℝ :=
  ext w (i₁ - l)

/-- The gaps of the stretch below `i₁`, read downwards, with the sign changed. -/
noncomputable def negGap (w M : Fin N → ℝ) (i₁ l : ℕ) : ℝ :=
  -ext (gap w M) (i₁ - l - 1)

/-- The factor by which the extra weight scales the value at the last type `i₁` of the
stretch. -/
noncomputable def negScale (k : ℝ) (w M : Fin N → ℝ) (i₁ : ℕ) : ℝ :=
  (ext w i₁ + k * (-ext (gap w M) (i₁ - 1))) /
    (ext w i₁ + k * (-ext (gap w M) (i₁ - 1)) + k * max (ext (gap w M) i₁) 0)

/-- The run of negative gaps that starts at `j` ends: there is a first index above `j` with
nonnegative gap.

Proof sketch.  The last index `⟨N - 1, _⟩` has gap zero (`gap_last (hM.2.trans hw1.symm)`), so
it is not `j` and lies above `j`; hence the finset of the `i > j` with `0 ≤ gap w M i` is
nonempty.  Let `i₁` be its least element.  For `j ≤ h < i₁`: `h = j` is `hgap`; if `j < h` and
`0 ≤ gap w M h`, then `h` is in the finset, against the minimality of `i₁`. -/
theorem exists_stretch_end (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {j : Fin N}
    (hgap : gap w M j < 0) :
    ∃ i₁ : Fin N, j < i₁ ∧ (∀ h, j ≤ h → h < i₁ → gap w M h < 0) ∧ 0 ≤ gap w M i₁ := by
  sorry

/-- The scale lies in `[0, 1]`.

Proof sketch.  As `posScale_mem_Icc`: positive numerator, and the denominator exceeds it by
`k * max _ 0 ≥ 0`. -/
theorem negScale_mem_Icc (hk : 0 ≤ k) {i₁ : ℕ}
    (h0 : 0 < ext w i₁ + k * (-ext (gap w M) (i₁ - 1))) :
    negScale k w M i₁ ∈ Icc (0 : ℝ) 1 := by
  sorry

/-- A factor of the mirror image of formula (24) is the factor of the stretch read downwards,
scaled at `l = 0`.

Proof sketch.  Unfold `negFactor`, `negProb`, `negGap`, `firstScale`, `negScale`.  Since
`l ≤ i₁`, `i₁ - l = i₁ ↔ l = 0` (`omega`).  For `l ≠ 0`: `add_zero`, `one_mul`.  For `l = 0`:
`Nat.sub_zero`, `div_mul_div_comm` and `mul_div_mul_left _ _ h0`. -/
theorem negFactor_eq (k : ℝ) (w M : Fin N → ℝ) {i₁ l : ℕ} (hl : l ≤ i₁)
    (h0 : ext w i₁ + k * (-ext (gap w M) (i₁ - 1)) ≠ 0) :
    negFactor k w M i₁ (i₁ - l) = firstScale 0 (negScale k w M i₁) l *
      (k * negGap w M i₁ l / (negProb w i₁ l + k * negGap w M i₁ l)) := by
  sorry

/-- On the stretch the mirror image of the threshold vector is the scaled value of the stretch
read downwards.

Proof sketch.  Unfold `negThreshold` (`if_neg` twice) and `stretchValue`.
`Finset.prod_Ico_reflect (negFactor k w M i₁) (i₁ - i) (m := i₁ - j) (n := i₁)` turns the product
of `negFactor k w M i₁ (i₁ - l)` over `l ∈ [i₁ - i, i₁ - j)` into the product over
`[j + 1, i + 1) = (j, i]` (`omega` for the ends).  Then `negFactor_eq` on each factor
(`l < i₁ - j ≤ i₁`), `Finset.prod_mul_distrib`, and `Finset.prod_eq_single (i₁ - i)` for the
scales (`l > i₁ - i ≥ 0` gives scale `1`). -/
theorem negThreshold_eq_stretch (k : ℝ) (w M : Fin N → ℝ) {j i₁ i : ℕ} (hji : j < i)
    (hi : i ≤ i₁) (h0 : ext w i₁ + k * (-ext (gap w M) (i₁ - 1)) ≠ 0) :
    negThreshold k w M j i₁ i = firstScale 0 (negScale k w M i₁) (i₁ - i) *
      stretchValue k (negProb w i₁) (negGap w M i₁) (i₁ - j) (i₁ - i) := by
  sorry

/-- The probabilities above `i₁`, on the stretch and up to `j` add up to one.

Proof sketch.  `Finset.sum_Ico_reflect (ext w) 0 (m := i₁ - j) (n := i₁)` turns the middle sum
into the sum of `ext w` over `[j + 1, i₁ + 1)`, which is `cum w i₁ - cum w j`
(`cum_eq_sum_range`, `Finset.range_eq_Ico`, `Finset.sum_Ico_consecutive`); `ring`. -/
theorem one_sub_cum_add_sum_add_cum (w : Fin N → ℝ) {j i₁ : Fin N} (hji : j < i₁) :
    (1 - cum w i₁) + ∑ l ∈ Finset.Ico 0 ((i₁ : ℕ) - j), negProb w i₁ l + cum w j = 1 := by
  sorry

/-- The potential of the law of the mirror image of the threshold vector, split into the types
above `i₁` (value `0`), the stretch read downwards, and the types up to `j` (value `1`).

Proof sketch.  `Fin.sum_univ_eq_sum_range` as in `sum_abs_posThreshold`; split `[0, N)` at
`j + 1` and `i₁ + 1`.  Up to `j`: `negThreshold_of_le`, `Finset.sum_mul`, `cum_eq_sum_range`.
Above `i₁`: `negThreshold_of_gt`, `zero_sub`, `abs_neg`, and the sum of `ext w` over
`[i₁ + 1, N)` is `1 - cum w i₁` (`sum_eq_sum_range_ext`, `hw1`).  The middle sum over
`[j + 1, i₁ + 1)` is reflected with `Finset.sum_Ico_reflect _ 0 (m := i₁ - j) (n := i₁)`. -/
theorem sum_abs_negThreshold (k : ℝ) (w M : Fin N → ℝ) (hw1 : ∑ i, w i = 1) {j i₁ : Fin N}
    (hji : j < i₁) (τ : ℝ) :
    ∑ i : Fin N, w i * |negThreshold k w M j i₁ i - τ| =
      (1 - cum w i₁) * |τ| +
        ∑ l ∈ Finset.Ico 0 ((i₁ : ℕ) - j),
          negProb w i₁ l * |negThreshold k w M j i₁ ((i₁ : ℕ) - l) - τ| +
        cum w j * |1 - τ| := by
  sorry

/-- The mixing measure for the mirror image of the threshold vector.

Proof sketch.  `exists_measure_of_stretch` with `p = negProb w i₁`, `Δ = negGap w M i₁`,
`a = 0`, `b = i₁ - j`, `z = 1 - cum w i₁`, `A = cum w j`, `t = negScale k w M i₁`.  Hypotheses:
positivity from `hw` and `hneg` (the index `i₁ - l - 1` lies in `[j, i₁)`); `0 ≤ z` from
`cum_le_sum`, `0 ≤ A` from `cum_nonneg`; the total from `one_sub_cum_add_sum_add_cum`; the
steps from `gap_le_gap_add hM` at the indices `i₁ - l - 2`, `i₁ - l - 1`; the top from
`neg_gap_le_cum hM j`; the scale from `negScale_mem_Icc`.  Then rewrite the left side with
`sum_abs_negThreshold` and, inside the sum, `negThreshold_eq_stretch` at `i = i₁ - l`
(`i₁ - (i₁ - l) = l`). -/
theorem exists_measure_negThreshold (hk : k ∈ Ioo (0 : ℝ) 1) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {j i₁ : Fin N} (hji : j < i₁)
    (hneg : ∀ h, j ≤ h → h < i₁ → gap w M h < 0) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∫ x, x ^ k ∂ρ = cum w j ∧
      ∀ τ : ℝ, ∑ i : Fin N, w i * |negThreshold k w M j i₁ i - τ| ≤
        ∫ x, Extremal.potential x k τ ∂ρ := by
  sorry

/-- **Headline** (inequality (29) for a threshold with negative gap).  Let the virtual values of
`v` be the indicator of the types above `j`, and let the gap at `j` be negative.  There is a
probability measure `ρ` on `[0, 1]` in the parameter `x` of the power laws, with
`∫ x ^ k ∂ρ = cum w j`, such that for every `τ` the potential `∑ i, w i * |1 - v i - τ|` of the
law of `1 - v` is at most the mixture `∫ E|V_x - τ| ∂ρ(x)` of the potentials of the power laws.
The measure constructed is finitely supported. -/
theorem exists_measure_of_gap_neg {v : Fin N → ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {j : Fin N}
    (hgap : gap w M j < 0) (hv : virtualValue k v w M = fun i => if j < i then 1 else 0) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∫ x, x ^ k ∂ρ = cum w j ∧
      ∀ τ : ℝ, ∑ i, w i * |1 - v i - τ| ≤ ∫ x, Extremal.potential x k τ ∂ρ := by
  obtain ⟨i₁, hji, hneg, hend⟩ := exists_stretch_end hw1 hM hgap
  have hv' : ∀ i, 1 - v i = negThreshold k w M j i₁ i := fun i =>
    (threshold_of_gap_neg hk hw hw1 hM hji hneg hend hv i).trans
      (negThreshold_eq k w M j i₁ i).symm
  obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_measure_negThreshold hk hw hw1 hM hji hneg
  refine ⟨ρ, h1, h2, h3, fun τ => ?_⟩
  simp only [hv']
  exact h4 τ

/-! ### Sanity checks -/

/-- The stretch read downwards starts at `i₁`: its first probability is that of `i₁` and its
first gap is minus the gap just below `i₁`. -/
example (w M : Fin N → ℝ) (i₁ : ℕ) :
    negProb w i₁ 0 = ext w i₁ ∧ negGap w M i₁ 0 = -ext (gap w M) (i₁ - 1) := by
  simp [negProb, negGap]

end FinPartnership

end Auctions
