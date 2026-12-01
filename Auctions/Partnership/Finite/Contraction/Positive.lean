/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Contraction.Index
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
(`posThreshold_eq_stretch`).  The stretch satisfies the hypotheses of
`exists_measure_of_stretch` (`posStretch_admissible`), the potential of the law of `v` splits
into the types below the stretch, the stretch and the types above `j` (`sum_abs_posThreshold`,
`sum_Ico_posThreshold_eq`), and the proof uses the measure of `exists_measure_of_stretch`.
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

/-- The maximal run of positive gaps that ends at `j`: there is `i₀ ≤ j` such that the gaps
are positive on `[i₀, j]` and the gap just below `i₀`, if there is one, is not positive (`i₀`
is the least index with positive gaps up to `j`). -/
theorem exists_stretch_start {j : Fin N} (hgap : 0 < gap w M j) :
    ∃ i₀ : Fin N, i₀ ≤ j ∧ (∀ h, i₀ ≤ h → h ≤ j → 0 < gap w M h) ∧
      ∀ h : Fin N, (h : ℕ) + 1 = i₀ → gap w M h ≤ 0 := by
  classical
  have hex : ∃ n : ℕ, n ≤ j ∧ ∀ h : Fin N, n ≤ h → h ≤ j → 0 < gap w M h :=
    ⟨j, le_rfl, fun h h1 h2 => by rwa [le_antisymm h2 (Fin.le_def.2 h1)]⟩
  obtain ⟨hn, hP⟩ := Nat.find_spec hex
  refine ⟨⟨Nat.find hex, lt_of_le_of_lt hn j.2⟩, Fin.le_def.2 hn,
    fun h h1 h2 => hP h (Fin.le_def.1 h1) h2, fun h hh => ?_⟩
  have hh' : (h : ℕ) + 1 = Nat.find hex := hh
  by_contra hcon
  have hgh : 0 < gap w M h := not_le.1 hcon
  refine Nat.find_min hex (by omega : (h : ℕ) < Nat.find hex) ⟨by omega, fun h' h1 h2 => ?_⟩
  rcases Nat.eq_or_lt_of_le h1 with heq | hlt
  · rwa [← Fin.ext heq]
  · exact hP h' (by omega) h2

/-- The scale lies in `[0, 1]`: its numerator is positive and its denominator is the numerator
plus `k * max _ 0 ≥ 0`. -/
theorem posScale_mem_Icc (hk : 0 ≤ k) {i₀ : ℕ} (h0 : 0 < ext w i₀ + k * ext (gap w M) i₀) :
    posScale k w M i₀ ∈ Icc (0 : ℝ) 1 := by
  unfold posScale
  have hd : 0 ≤ k * max (-ext (gap w M) (i₀ - 1)) 0 := mul_nonneg hk (le_max_right _ _)
  exact ⟨div_nonneg h0.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- A factor of formula (24) is the factor of the stretch, scaled at `i₀`. -/
theorem posFactor_eq (k : ℝ) (w M : Fin N → ℝ) {i₀ : ℕ} (h : ℕ)
    (h0 : ext w i₀ + k * ext (gap w M) i₀ ≠ 0) :
    posFactor k w M i₀ h = firstScale i₀ (posScale k w M i₀) h *
      (k * ext (gap w M) h / (ext w h + k * ext (gap w M) h)) := by
  unfold posFactor firstScale posScale
  split_ifs with hh
  · subst hh
    rw [div_mul_div_comm, mul_comm (ext w h + k * ext (gap w M) h) (k * ext (gap w M) h),
      mul_div_mul_right _ _ h0]
  · rw [add_zero, one_mul]

/-- On the stretch the threshold vector is the scaled value of the stretch: the factors agree
by `posFactor_eq`, and the product of the scales over `[i, j]` is the scale at `i`
(`prod_Ico_firstScale`). -/
theorem posThreshold_eq_stretch (k : ℝ) (w M : Fin N → ℝ) {i₀ j i : ℕ} (h₀ : i₀ ≤ i)
    (hij : i ≤ j) (h0 : ext w i₀ + k * ext (gap w M) i₀ ≠ 0) :
    posThreshold k w M i₀ j i = firstScale i₀ (posScale k w M i₀) i *
      stretchValue k (ext w) (ext (gap w M)) (j + 1) i := by
  have h1 : ¬ i < i₀ := by omega
  have h2 : ¬ j < i := by omega
  unfold posThreshold stretchValue
  simp only [h1, h2, ite_false]
  rw [← Finset.Ico_add_one_right_eq_Icc,
    ← prod_Ico_firstScale (posScale k w M i₀) h₀ (Nat.lt_succ_of_le hij),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun h _ => posFactor_eq k w M h h0

/-- The positivity of the probabilities and of the gaps and the bounds (25) on the stretch
`[i₀, j]`, on natural indices: the hypotheses of `exists_measure_of_stretch` for the
probabilities `ext w`, the gaps `ext (gap w M)` and the mass `1 - cum w j` above the stretch. -/
theorem posStretch_admissible (hw : ∀ i, 0 < w i) (hM : M ∈ anchors N) {i₀ j : Fin N}
    (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < gap w M h) :
    (∀ l : ℕ, (i₀ : ℕ) ≤ l → l < (j : ℕ) + 1 → 0 < ext w l) ∧
      (∀ l : ℕ, (i₀ : ℕ) ≤ l → l < (j : ℕ) + 1 → 0 < ext (gap w M) l) ∧
      (∀ l : ℕ, (i₀ : ℕ) ≤ l → l + 1 < (j : ℕ) + 1 →
        ext (gap w M) l ≤ ext (gap w M) (l + 1) + ext w (l + 1)) ∧
      ∀ l : ℕ, (i₀ : ℕ) ≤ l → l + 1 = (j : ℕ) + 1 → ext (gap w M) l ≤ 1 - cum w j := by
  have hj := j.2
  refine ⟨fun l _ hl => ext_pos hw (by omega), fun l h0 hl => ?_,
    fun l _ hl => ext_gap_le_ext_gap_add hM (by omega), fun l _ hl => ?_⟩
  · have hlN : l < N := by omega
    rw [ext_of_lt _ hlN]
    exact hpos ⟨l, hlN⟩ (Fin.le_def.2 h0) (Fin.le_def.2 (Nat.lt_succ_iff.1 hl))
  · have hlj : l = j := by omega
    rw [hlj, ext_val]
    exact gap_le_one_sub_cum hM j

/-- The probabilities below the stretch, on the stretch and above `j` add up to one. -/
theorem sum_range_add_sum_Ico_add (w : Fin N → ℝ) {i₀ j : Fin N} (hij : i₀ ≤ j) :
    ∑ h ∈ Finset.range i₀, ext w h + ∑ h ∈ Finset.Ico (i₀ : ℕ) (j + 1), ext w h +
      (1 - cum w j) = 1 := by
  have h := Finset.sum_Ico_consecutive (ext w) (Nat.zero_le (i₀ : ℕ))
    (Nat.le_succ_of_le hij : (i₀ : ℕ) ≤ (j : ℕ) + 1)
  rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico, ← cum_eq_sum_range] at h
  linarith

/-- The potential of the law of the threshold vector, split into the types below the stretch
(value `0`), the stretch, and the types above `j` (value `1`). -/
theorem sum_abs_posThreshold (k : ℝ) (w M : Fin N → ℝ) (hw1 : ∑ i, w i = 1) {i₀ j : Fin N}
    (hij : i₀ ≤ j) (τ : ℝ) :
    ∑ i : Fin N, w i * |posThreshold k w M i₀ j i - τ| =
      (∑ h ∈ Finset.range i₀, ext w h) * |τ| +
        ∑ h ∈ Finset.Ico (i₀ : ℕ) (j + 1), ext w h * |posThreshold k w M i₀ j h - τ| +
        (1 - cum w j) * |1 - τ| := by
  have hsplit := sum_univ_eq_sum_range_add_sum_Ico_add_sum_Ico (N := N)
    (fun h => ext w h * |posThreshold k w M i₀ j h - τ|)
    (Nat.le_succ_of_le hij : (i₀ : ℕ) ≤ (j : ℕ) + 1) (Nat.succ_le_of_lt j.2)
  simp only [ext_val] at hsplit
  have h1 : ∑ h ∈ Finset.range i₀, ext w h * |posThreshold k w M i₀ j h - τ| =
      (∑ h ∈ Finset.range i₀, ext w h) * |τ| := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [posThreshold_of_lt k w M j (Finset.mem_range.1 hh), zero_sub, abs_neg]
  have h2 : ∑ h ∈ Finset.Ico ((j : ℕ) + 1) N, ext w h * |posThreshold k w M i₀ j h - τ| =
      (1 - cum w j) * |1 - τ| := by
    rw [← sum_Ico_ext_eq_one_sub_cum w hw1 j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [posThreshold_of_gt k w M hij (Nat.lt_of_succ_le (Finset.mem_Ico.1 hh).1)]
  rw [hsplit, h1, h2]

/-- On the stretch, the potential of the threshold vector is that of the scaled values of the
stretch. -/
theorem sum_Ico_posThreshold_eq (k : ℝ) (w M : Fin N → ℝ) {i₀ j : ℕ}
    (h0 : ext w i₀ + k * ext (gap w M) i₀ ≠ 0) (τ : ℝ) :
    ∑ h ∈ Finset.Ico i₀ (j + 1), ext w h * |posThreshold k w M i₀ j h - τ| =
      ∑ h ∈ Finset.Ico i₀ (j + 1), ext w h *
        |firstScale i₀ (posScale k w M i₀) h *
          stretchValue k (ext w) (ext (gap w M)) (j + 1) h - τ| := by
  refine Finset.sum_congr rfl fun h hh => ?_
  have h1 := Finset.mem_Ico.1 hh
  rw [posThreshold_eq_stretch k w M h1.1 (Nat.lt_succ_iff.1 h1.2) h0]

/-- The mixing measure for the threshold vector of formula (24): `exists_measure_of_stretch`
for the stretch `[i₀, j]` with probabilities `ext w` and gaps `ext (gap w M)`, the mass
`∑ h ∈ range i₀, ext w h` below, the mass `1 - cum w j` above and the scale
`posScale k w M i₀`. -/
theorem exists_measure_posThreshold (hk : k ∈ Ioo (0 : ℝ) 1) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {i₀ j : Fin N} (hij : i₀ ≤ j)
    (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < gap w M h) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∫ x, x ^ k ∂ρ = 1 - cum w j ∧
      ∀ τ : ℝ, ∑ i : Fin N, w i * |posThreshold k w M i₀ j i - τ| ≤
        ∫ x, Extremal.potential x k τ ∂ρ := by
  obtain ⟨hp, hΔ, hstep, htop⟩ := posStretch_admissible hw hM hpos
  have hi₀ : (i₀ : ℕ) < (j : ℕ) + 1 := Nat.lt_succ_of_le hij
  have h0 : 0 < ext w i₀ + k * ext (gap w M) i₀ :=
    add_pos (hp i₀ le_rfl hi₀) (mul_pos hk.1 (hΔ i₀ le_rfl hi₀))
  have hz : 0 ≤ ∑ h ∈ Finset.range i₀, ext w h := Finset.sum_nonneg fun h hh =>
    (ext_pos hw ((Finset.mem_range.1 hh).trans i₀.2)).le
  have hA : 0 ≤ 1 - cum w j := by
    have h := cum_le_sum (fun i => (hw i).le) j
    rw [hw1] at h
    linarith
  obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_measure_of_stretch hk hi₀.le hp hΔ hz hA
    (sum_range_add_sum_Ico_add w hij) hstep htop (posScale_mem_Icc hk.1.le h0)
  refine ⟨ρ, h1, h2, h3, fun τ => ?_⟩
  rw [sum_abs_posThreshold k w M hw1 hij τ, sum_Ico_posThreshold_eq k w M h0.ne' τ]
  exact h4 τ

/-- **Headline** (inequality (29) for a threshold with positive gap).  Let the virtual values of
`v` be the indicator of the types above `j`, and let the gap at `j` be positive.  There is a
probability measure `ρ` on `[0, 1]` in the parameter `x` of the power laws, with
`∫ x ^ k ∂ρ = 1 - cum w j`, such that for every `τ` the potential `∑ i, w i * |v i - τ|` of the
law of `v` is at most the mixture `∫ E|V_x - τ| ∂ρ(x)` of the potentials of the power laws. -/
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
