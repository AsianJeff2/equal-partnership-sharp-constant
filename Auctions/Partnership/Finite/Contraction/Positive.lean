/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Threshold
import Auctions.Partnership.Finite.Contraction.Stretch

/-!
# The mixing measure of a threshold with positive gap

Let `v` be the vector whose virtual values are the indicator of the types above `j`, and let the
gap at `j` be positive.  `exists_measure_of_gap_pos`: there is a probability measure `ρ` on
`[0, 1]` with `∫ x ^ k ∂ρ = 1 - cum w j` such that `∑ i, w i * |v i - τ| ≤ ∫ E|V_x - τ| ∂ρ(x)`
for every `τ`.

The stretch is `[i₀, j]`, where `i₀` starts the maximal run of positive gaps that ends at `j`
(`exists_stretch_start`); on it `v` is `posThreshold` (formula (24)), which is the value of the
stretch with probabilities `ext w` and gaps `ext (gap w M)`, scaled at `i₀` by `posScale`
(`posThreshold_eq_stretch`).  The measure is that of `exists_measure_of_stretch`.
-/

open MeasureTheory Set

namespace Auctions

namespace FinPartnership

variable {N : ℕ} {k : ℝ} {w M : Fin N → ℝ}

/-- The factor by which the extra weight of formula (24) scales the value at the first type
`i₀` of the stretch. -/
noncomputable def posScale (k : ℝ) (w M : Fin N → ℝ) (i₀ : ℕ) : ℝ :=
  (ext w i₀ + k * ext (gap w M) i₀) /
    (ext w i₀ + k * ext (gap w M) i₀ + k * max (-ext (gap w M) (i₀ - 1)) 0)

/-- The maximal run of positive gaps that ends at `j`.

Proof sketch.  The finset of the `i ≤ j` with `0 < gap w M h` for all `i ≤ h ≤ j` contains `j`;
let `i₀` be its least element (`Finset.min'`, `Finset.min'_mem`, `Finset.min'_le`).  If
`h + 1 = i₀` and `0 < gap w M h`, then `h` is in the finset (an index `h' ≥ h` is `h` or is
`≥ i₀`) and `h < i₀`, a contradiction. -/
theorem exists_stretch_start {j : Fin N} (hgap : 0 < gap w M j) :
    ∃ i₀ : Fin N, i₀ ≤ j ∧ (∀ h, i₀ ≤ h → h ≤ j → 0 < gap w M h) ∧
      ∀ h : Fin N, (h : ℕ) + 1 = i₀ → gap w M h ≤ 0 := by
  sorry

/-- The scale lies in `[0, 1]`.

Proof sketch.  The numerator is positive and the denominator is the numerator plus
`k * max _ 0 ≥ 0`: `div_nonneg`, `div_le_one`. -/
theorem posScale_mem_Icc (hk : 0 ≤ k) {i₀ : ℕ} (h0 : 0 < ext w i₀ + k * ext (gap w M) i₀) :
    posScale k w M i₀ ∈ Icc (0 : ℝ) 1 := by
  sorry

/-- A factor of formula (24) is the factor of the stretch, scaled at `i₀`.

Proof sketch.  Unfold `posFactor`, `firstScale`, `posScale`.  For `h ≠ i₀`: `add_zero`,
`one_mul`.  For `h = i₀`: `div_mul_div_comm` and `mul_div_mul_left _ _ h0` (after `mul_comm`). -/
theorem posFactor_eq (k : ℝ) (w M : Fin N → ℝ) {i₀ : ℕ} (h : ℕ)
    (h0 : ext w i₀ + k * ext (gap w M) i₀ ≠ 0) :
    posFactor k w M i₀ h = firstScale i₀ (posScale k w M i₀) h *
      (k * ext (gap w M) h / (ext w h + k * ext (gap w M) h)) := by
  sorry

/-- On the stretch the threshold vector is the scaled value of the stretch.

Proof sketch.  Unfold `posThreshold` (`if_neg` twice) and `stretchValue`; the index sets agree
(`Finset.Ico_add_one_right_eq_Icc`).  Rewrite each factor with `posFactor_eq`
(`Finset.prod_congr`), split with `Finset.prod_mul_distrib`, and evaluate the product of the
scales with `Finset.prod_eq_single i`: for `h ≠ i` in `[i, j]`, `h > i ≥ i₀`, so the scale is
`1`. -/
theorem posThreshold_eq_stretch (k : ℝ) (w M : Fin N → ℝ) {i₀ j i : ℕ} (h₀ : i₀ ≤ i)
    (hij : i ≤ j) (h0 : ext w i₀ + k * ext (gap w M) i₀ ≠ 0) :
    posThreshold k w M i₀ j i = firstScale i₀ (posScale k w M i₀) i *
      stretchValue k (ext w) (ext (gap w M)) (j + 1) i := by
  sorry

/-- The probabilities below the stretch, on the stretch and above `j` add up to one.

Proof sketch.  `cum_eq_sum_range w j`, `Finset.range_eq_Ico` and
`Finset.sum_Ico_consecutive _ (Nat.zero_le _) _` split `cum w j`; `ring`. -/
theorem sum_range_add_sum_Ico_add (w : Fin N → ℝ) {i₀ j : Fin N} (hij : i₀ ≤ j) :
    ∑ h ∈ Finset.range i₀, ext w h + ∑ h ∈ Finset.Ico (i₀ : ℕ) (j + 1), ext w h +
      (1 - cum w j) = 1 := by
  sorry

/-- The potential of the law of the threshold vector, split into the types below the stretch
(value `0`), the stretch, and the types above `j` (value `1`).

Proof sketch.  `Fin.sum_univ_eq_sum_range (fun h => ext w h * |posThreshold k w M i₀ j h - τ|) N`
(terms agree by `ext_val`); `Finset.range_eq_Ico` and `Finset.sum_Ico_consecutive` twice split
`[0, N)` at `i₀` and `j + 1`.  Below `i₀`: `posThreshold_of_lt`, `zero_sub`, `abs_neg`,
`Finset.sum_mul`.  Above `j`: `posThreshold_of_gt`, `Finset.sum_mul`, and the sum of `ext w`
over `[j + 1, N)` is `1 - cum w j` (`sum_eq_sum_range_ext`, `hw1`, `cum_eq_sum_range`). -/
theorem sum_abs_posThreshold (k : ℝ) (w M : Fin N → ℝ) (hw1 : ∑ i, w i = 1) {i₀ j : Fin N}
    (hij : i₀ ≤ j) (τ : ℝ) :
    ∑ i : Fin N, w i * |posThreshold k w M i₀ j i - τ| =
      (∑ h ∈ Finset.range i₀, ext w h) * |τ| +
        ∑ h ∈ Finset.Ico (i₀ : ℕ) (j + 1), ext w h * |posThreshold k w M i₀ j h - τ| +
        (1 - cum w j) * |1 - τ| := by
  sorry

/-- The mixing measure for the threshold vector of formula (24).

Proof sketch.  `exists_measure_of_stretch` with `p = ext w`, `Δ = ext (gap w M)`, `a = i₀`,
`b = j + 1`, `z = ∑ h ∈ range i₀, ext w h`, `A = 1 - cum w j`, `t = posScale k w M i₀`.
Hypotheses: positivity from `hw`, `hpos` (`ext_of_lt`); `0 ≤ A` from `cum_le_sum`; the total
from `sum_range_add_sum_Ico_add`; the steps from `gap_le_gap_add hM`; the top from
`gap_le_one_sub_cum hM j`; the scale from `posScale_mem_Icc`.  Then rewrite the left side with
`sum_abs_posThreshold` and, inside the sum over the stretch, `posThreshold_eq_stretch`. -/
theorem exists_measure_posThreshold (hk : k ∈ Ioo (0 : ℝ) 1) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {i₀ j : Fin N} (hij : i₀ ≤ j)
    (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < gap w M h) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∫ x, x ^ k ∂ρ = 1 - cum w j ∧
      ∀ τ : ℝ, ∑ i : Fin N, w i * |posThreshold k w M i₀ j i - τ| ≤
        ∫ x, Extremal.potential x k τ ∂ρ := by
  sorry

/-- **Headline** (inequality (29) for a threshold with positive gap).  Let the virtual values of
`v` be the indicator of the types above `j`, and let the gap at `j` be positive.  There is a
probability measure `ρ` on `[0, 1]` in the parameter `x` of the power laws, with
`∫ x ^ k ∂ρ = 1 - cum w j`, such that for every `τ` the potential `∑ i, w i * |v i - τ|` of the
law of `v` is at most the mixture `∫ E|V_x - τ| ∂ρ(x)` of the potentials of the power laws.  The
measure constructed is finitely supported. -/
theorem exists_measure_of_gap_pos {v : Fin N → ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {j : Fin N}
    (hgap : 0 < gap w M j) (hv : virtualValue k v w M = fun i => if j < i then 1 else 0) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∫ x, x ^ k ∂ρ = 1 - cum w j ∧
      ∀ τ : ℝ, ∑ i, w i * |v i - τ| ≤ ∫ x, Extremal.potential x k τ ∂ρ := by
  obtain ⟨i₀, hij, hpos, hstart⟩ := exists_stretch_start hgap
  have hv' : ∀ i, v i = posThreshold k w M i₀ j i := fun i =>
    (threshold_of_gap_pos hk hw hw1 hM hij hpos hstart hv i).trans
      (posThreshold_eq k w M i₀ j i).symm
  obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_measure_posThreshold hk hw hw1 hM hij hpos
  refine ⟨ρ, h1, h2, h3, fun τ => ?_⟩
  simp only [hv']
  exact h4 τ

/-! ### Sanity checks -/

/-- Without extra weight (the gap below the stretch is zero) the scale is one. -/
example (k : ℝ) (w M : Fin N → ℝ) {i₀ : ℕ} (h0 : ext w i₀ + k * ext (gap w M) i₀ ≠ 0)
    (hg : ext (gap w M) (i₀ - 1) = 0) : posScale k w M i₀ = 1 := by
  simp [posScale, hg, div_self h0]

end FinPartnership

end Auctions
