/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Contraction.Index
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
scaled at `l = 0` by `negScale` (`negThreshold_eq_stretch`).  The stretch satisfies the
hypotheses of `exists_measure_of_stretch` (`negStretch_admissible`), the potential of the law of
`1 - v` splits into the types above `i₁`, the stretch and the types up to `j`
(`sum_abs_negThreshold`, `sum_Ico_negThreshold_eq`), and the proof uses the measure of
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

/-- The run of negative gaps that starts at `j` ends: there is a first index `i₁` above `j`
with nonnegative gap, and the gaps are negative on `[j, i₁)`.  (The last gap is zero, so the
last type is above `j` and has a nonnegative gap.) -/
theorem exists_stretch_end (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {j : Fin N}
    (hgap : gap w M j < 0) :
    ∃ i₁ : Fin N, j < i₁ ∧ (∀ h, j ≤ h → h < i₁ → gap w M h < 0) ∧ 0 ≤ gap w M i₁ := by
  classical
  have hN := j.2
  have hlast : gap w M ⟨N - 1, by omega⟩ = 0 :=
    gap_last (hM.2.trans hw1.symm) (Nat.sub_add_cancel (by omega : 1 ≤ N))
  have hjl : (j : ℕ) < N - 1 := by
    by_contra hcon
    have hj := gap_last (w := w) (hM.2.trans hw1.symm) (by omega : (j : ℕ) + 1 = N)
    linarith
  have hex : ∃ n : ℕ, ∃ hn : n < N, (j : ℕ) < n ∧ 0 ≤ gap w M ⟨n, hn⟩ :=
    ⟨N - 1, by omega, hjl, hlast.ge⟩
  obtain ⟨hn, hjn, hg⟩ := Nat.find_spec hex
  refine ⟨⟨Nat.find hex, hn⟩, Fin.lt_def.2 hjn, fun h h1 h2 => ?_, hg⟩
  rcases eq_or_lt_of_le h1 with heq | hlt
  · rw [← heq]
    exact hgap
  · by_contra hcon
    exact Nat.find_min hex (Fin.lt_def.1 h2) ⟨h.2, Fin.lt_def.1 hlt, not_lt.1 hcon⟩

/-- The scale lies in `[0, 1]`: its numerator is positive and its denominator is the numerator
plus `k * max _ 0 ≥ 0`. -/
theorem negScale_mem_Icc (hk : 0 ≤ k) {i₁ : ℕ}
    (h0 : 0 < ext w i₁ + k * (-ext (gap w M) (i₁ - 1))) :
    negScale k w M i₁ ∈ Icc (0 : ℝ) 1 := by
  unfold negScale
  have hd : 0 ≤ k * max (ext (gap w M) i₁) 0 := mul_nonneg hk (le_max_right _ _)
  exact ⟨div_nonneg h0.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- A factor of the mirror image of formula (24) is the factor of the stretch read downwards,
scaled at `l = 0`. -/
theorem negFactor_eq (k : ℝ) (w M : Fin N → ℝ) {i₁ l : ℕ} (hl : l ≤ i₁)
    (h0 : ext w i₁ + k * (-ext (gap w M) (i₁ - 1)) ≠ 0) :
    negFactor k w M i₁ (i₁ - l) = firstScale 0 (negScale k w M i₁) l *
      (k * negGap w M i₁ l / (negProb w i₁ l + k * negGap w M i₁ l)) := by
  unfold negFactor firstScale negScale negProb negGap
  by_cases hl0 : l = 0
  · subst hl0
    simp only [Nat.sub_zero, ite_true]
    rw [div_mul_div_comm,
      mul_comm (ext w i₁ + k * (-ext (gap w M) (i₁ - 1))) (k * (-ext (gap w M) (i₁ - 1))),
      mul_div_mul_right _ _ h0]
  · have h1 : i₁ - l ≠ i₁ := by omega
    simp only [h1, hl0, ite_false, add_zero, one_mul]

/-- On the stretch the mirror image of the threshold vector is the scaled value of the stretch
read downwards: the product over `(j, i]` is reflected (`prod_Ico_reflect_sub`), the factors
agree by `negFactor_eq`, and the product of the scales is the scale at `i₁ - i`
(`prod_Ico_firstScale`). -/
theorem negThreshold_eq_stretch (k : ℝ) (w M : Fin N → ℝ) {j i₁ i : ℕ} (hji : j < i)
    (hi : i ≤ i₁) (h0 : ext w i₁ + k * (-ext (gap w M) (i₁ - 1)) ≠ 0) :
    negThreshold k w M j i₁ i = firstScale 0 (negScale k w M i₁) (i₁ - i) *
      stretchValue k (negProb w i₁) (negGap w M i₁) (i₁ - j) (i₁ - i) := by
  have h1 : ¬ i ≤ j := by omega
  have h2 : ¬ i₁ < i := by omega
  unfold negThreshold stretchValue
  simp only [h1, h2, ite_false]
  rw [← prod_Ico_firstScale (negScale k w M i₁) (Nat.zero_le _) (by omega : i₁ - i < i₁ - j),
    ← Finset.prod_mul_distrib, ← Finset.Ico_add_one_add_one_eq_Ioc,
    ← prod_Ico_reflect_sub (negFactor k w M i₁) hji.le hi]
  exact Finset.prod_congr rfl fun l hl =>
    negFactor_eq k w M (by have := (Finset.mem_Ico.1 hl).2; omega) h0

/-- The positivity of the probabilities and of the gaps and the bounds (25) on the stretch
below `i₁` read downwards, on natural indices: the hypotheses of `exists_measure_of_stretch`
for the probabilities `negProb w i₁`, the gaps `negGap w M i₁` and the mass `cum w j` above the
stretch. -/
theorem negStretch_admissible (hw : ∀ i, 0 < w i) (hM : M ∈ anchors N) {j i₁ : Fin N}
    (hji : j < i₁) (hneg : ∀ h, j ≤ h → h < i₁ → gap w M h < 0) :
    (∀ l : ℕ, 0 ≤ l → l < (i₁ : ℕ) - j → 0 < negProb w i₁ l) ∧
      (∀ l : ℕ, 0 ≤ l → l < (i₁ : ℕ) - j → 0 < negGap w M i₁ l) ∧
      (∀ l : ℕ, 0 ≤ l → l + 1 < (i₁ : ℕ) - j →
        negGap w M i₁ l ≤ negGap w M i₁ (l + 1) + negProb w i₁ (l + 1)) ∧
      ∀ l : ℕ, 0 ≤ l → l + 1 = (i₁ : ℕ) - j → negGap w M i₁ l ≤ cum w j := by
  have hi₁ := i₁.2
  have hji' : (j : ℕ) < i₁ := hji
  refine ⟨fun l _ _ => ext_pos hw (by omega), fun l _ hl => ?_, fun l _ hl => ?_,
    fun l _ hl => ?_⟩
  · have hm : (i₁ : ℕ) - l - 1 < N := by omega
    unfold negGap
    rw [ext_of_lt _ hm]
    exact neg_pos.2 (hneg ⟨(i₁ : ℕ) - l - 1, hm⟩ (Fin.le_def.2 (by simp only []; omega))
      (Fin.lt_def.2 (by simp only []; omega)))
  · have e1 : (i₁ : ℕ) - l - 1 = (i₁ : ℕ) - l - 2 + 1 := by omega
    have e2 : (i₁ : ℕ) - (l + 1) - 1 = (i₁ : ℕ) - l - 2 := by omega
    have e3 : (i₁ : ℕ) - (l + 1) = (i₁ : ℕ) - l - 2 + 1 := by omega
    have h := ext_gap_le_ext_gap_add (w := w) hM (h := (i₁ : ℕ) - l - 2) (by omega)
    unfold negGap negProb
    rw [e2, e3, e1]
    linarith
  · have e : (i₁ : ℕ) - l - 1 = j := by omega
    unfold negGap
    rw [e, ext_val]
    exact neg_gap_le_cum hM j

/-- The probabilities above `i₁`, on the stretch and up to `j` add up to one. -/
theorem one_sub_cum_add_sum_add_cum (w : Fin N → ℝ) {j i₁ : Fin N} (hji : j < i₁) :
    (1 - cum w i₁) + ∑ l ∈ Finset.Ico 0 ((i₁ : ℕ) - j), negProb w i₁ l + cum w j = 1 := by
  have h := sum_Ico_reflect_sub (ext w) (Fin.le_def.1 hji.le) (le_refl (i₁ : ℕ))
  rw [Nat.sub_self, sum_Ico_ext_eq_cum_sub_cum w hji.le] at h
  simp only [negProb]
  rw [h]
  ring

/-- The potential of the law of the mirror image of the threshold vector, split into the types
above `i₁` (value `0`), the stretch read downwards, and the types up to `j` (value `1`). -/
theorem sum_abs_negThreshold (k : ℝ) (w M : Fin N → ℝ) (hw1 : ∑ i, w i = 1) {j i₁ : Fin N}
    (hji : j < i₁) (τ : ℝ) :
    ∑ i : Fin N, w i * |negThreshold k w M j i₁ i - τ| =
      (1 - cum w i₁) * |τ| +
        ∑ l ∈ Finset.Ico 0 ((i₁ : ℕ) - j),
          negProb w i₁ l * |negThreshold k w M j i₁ ((i₁ : ℕ) - l) - τ| +
        cum w j * |1 - τ| := by
  have hsplit := sum_univ_eq_sum_range_add_sum_Ico_add_sum_Ico (N := N)
    (fun h => ext w h * |negThreshold k w M j i₁ h - τ|)
    (Nat.succ_le_succ hji.le : (j : ℕ) + 1 ≤ (i₁ : ℕ) + 1) (Nat.succ_le_of_lt i₁.2)
  simp only [ext_val] at hsplit
  have h1 : ∑ h ∈ Finset.range ((j : ℕ) + 1), ext w h * |negThreshold k w M j i₁ h - τ| =
      cum w j * |1 - τ| := by
    rw [cum_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [negThreshold_of_le k w M i₁ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hh))]
  have h2 : ∑ h ∈ Finset.Ico ((i₁ : ℕ) + 1) N, ext w h * |negThreshold k w M j i₁ h - τ| =
      (1 - cum w i₁) * |τ| := by
    rw [← sum_Ico_ext_eq_one_sub_cum w hw1 i₁, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [negThreshold_of_gt k w M (Fin.lt_def.1 hji)
      (Nat.lt_of_succ_le (Finset.mem_Ico.1 hh).1), zero_sub, abs_neg]
  have h3 := sum_Ico_reflect_sub (fun h => ext w h * |negThreshold k w M j i₁ h - τ|)
    (Fin.le_def.1 hji.le) (le_refl (i₁ : ℕ))
  simp only [Nat.sub_self] at h3
  simp only [negProb]
  rw [hsplit, h1, h2, h3]
  ring

/-- On the stretch read downwards, the potential of the mirror image of the threshold vector
is that of the scaled values of the stretch. -/
theorem sum_Ico_negThreshold_eq (k : ℝ) (w M : Fin N → ℝ) {j i₁ : ℕ}
    (h0 : ext w i₁ + k * (-ext (gap w M) (i₁ - 1)) ≠ 0) (τ : ℝ) :
    ∑ l ∈ Finset.Ico 0 (i₁ - j), negProb w i₁ l * |negThreshold k w M j i₁ (i₁ - l) - τ| =
      ∑ l ∈ Finset.Ico 0 (i₁ - j), negProb w i₁ l *
        |firstScale 0 (negScale k w M i₁) l *
          stretchValue k (negProb w i₁) (negGap w M i₁) (i₁ - j) l - τ| := by
  refine Finset.sum_congr rfl fun l hl => ?_
  have h1 := (Finset.mem_Ico.1 hl).2
  rw [negThreshold_eq_stretch k w M (by omega : j < i₁ - l) (Nat.sub_le _ _) h0,
    Nat.sub_sub_self (by omega : l ≤ i₁)]

/-- The mixing measure for the mirror image of the threshold vector:
`exists_measure_of_stretch` for the stretch below `i₁` read downwards, with probabilities
`negProb w i₁` and gaps `negGap w M i₁`, the mass `1 - cum w i₁` at `0`, the mass `cum w j` at
`1` and the scale `negScale k w M i₁`. -/
theorem exists_measure_negThreshold (hk : k ∈ Ioo (0 : ℝ) 1) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {j i₁ : Fin N} (hji : j < i₁)
    (hneg : ∀ h, j ≤ h → h < i₁ → gap w M h < 0) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∫ x, x ^ k ∂ρ = cum w j ∧
      ∀ τ : ℝ, ∑ i : Fin N, w i * |negThreshold k w M j i₁ i - τ| ≤
        ∫ x, Extremal.potential x k τ ∂ρ := by
  obtain ⟨hp, hΔ, hstep, htop⟩ := negStretch_admissible hw hM hji hneg
  have hlen : 0 < (i₁ : ℕ) - j := Nat.sub_pos_of_lt hji
  have h0 : 0 < ext w i₁ + k * (-ext (gap w M) ((i₁ : ℕ) - 1)) := by
    have h1 := hp 0 le_rfl hlen
    have h2 := hΔ 0 le_rfl hlen
    simp only [negProb, negGap, Nat.sub_zero] at h1 h2
    exact add_pos h1 (mul_pos hk.1 h2)
  have hz : 0 ≤ 1 - cum w i₁ := by
    have h := cum_le_sum (fun i => (hw i).le) i₁
    rw [hw1] at h
    linarith
  have hA : 0 ≤ cum w j := cum_nonneg (fun i => (hw i).le) j
  obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_measure_of_stretch hk (Nat.zero_le _) hp hΔ hz hA
    (one_sub_cum_add_sum_add_cum w hji) hstep htop (negScale_mem_Icc hk.1.le h0)
  refine ⟨ρ, h1, h2, h3, fun τ => ?_⟩
  rw [sum_abs_negThreshold k w M hw1 hji τ, sum_Ico_negThreshold_eq k w M h0.ne' τ]
  exact h4 τ

/-- **Headline** (inequality (29) for a threshold with negative gap).  Let the virtual values of
`v` be the indicator of the types above `j`, and let the gap at `j` be negative.  There is a
probability measure `ρ` on `[0, 1]` in the parameter `x` of the power laws, with
`∫ x ^ k ∂ρ = cum w j`, such that for every `τ` the potential `∑ i, w i * |1 - v i - τ|` of the
law of `1 - v` is at most the mixture `∫ E|V_x - τ| ∂ρ(x)` of the potentials of the power laws. -/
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
