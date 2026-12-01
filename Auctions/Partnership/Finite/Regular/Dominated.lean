/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Contraction
import Auctions.Partnership.Finite.Regular.Levels

/-!
# Domination of the image of a level indicator by a mixture of power laws

`IsDominated k w v A`: there is a probability measure `ρ` on `[0, 1]`, in the parameter `x` of
the law of `V_x`, with `∫ x ^ k ∂ρ = A`, such that `∑ i, w i * |v i - τ| ≤ ∫ E|V_x - τ| ∂ρ(x)`
for every `τ`.

One side of a finite instance: probabilities `w > 0` with sum one, anchor weights `M`,
`k ∈ (0, 1)`.  Let `f` be nondecreasing, `t` a level, and `v` the vector whose virtual values
are the level indicator `level f t`; let `A = ∑ i, w i * level f t i` be the probability of the
level set.  `isDominated_or_of_level`: `v` is dominated with mean mass `A`, or `1 - v` is
dominated with mean mass `1 - A`.

The cases: the level indicator is the constant `1` (`isDominated_one`); it is the indicator of
the types above `j` and the gap at `j` is positive (`exists_measure_of_gap_pos`), negative
(`exists_measure_of_gap_neg`, for `1 - v`), or zero (`threshold_of_gap_eq_zero`: `v` is the
indicator itself, a two-point law, `isDominated_indicator`).  The constant `0` is the indicator
of the types above the last type, where the gap is zero.
-/

open MeasureTheory Set

namespace Auctions

namespace FinPartnership

variable {N : ℕ} {k : ℝ} {w v M : Fin N → ℝ}

/-- The law of `v` under the weights `w` is dominated, potential by potential, by a mixture of
power laws: a probability measure `ρ` on `[0, 1]` in the parameter `x`, whose mean of the mass
`x ^ k` of the atom at `1` is `A`, with `∑ i, w i * |v i - τ| ≤ ∫ x, potential x k τ ∂ρ` for
every `τ`.  (The definition puts no condition on `w`; the proof of `Instance.regular_bound`
applies it to the probabilities of an instance.) -/
def IsDominated (k : ℝ) (w v : Fin N → ℝ) (A : ℝ) : Prop :=
  ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Icc (0 : ℝ) 1)ᶜ = 0 ∧ ∫ x, x ^ k ∂ρ = A ∧
    ∀ τ : ℝ, ∑ i, w i * |v i - τ| ≤ ∫ x, Extremal.potential x k τ ∂ρ

/-! ### Two-point laws -/

/-- A law whose potential is at most that of the two-point law `z δ_0 + A δ_1` is dominated
with mean mass `A`: the mixing measure is `z δ_0 + A δ_1` in the parameter, since `V_0 = 0` and
`V_1 = 1`.

Proof.  `exists_measure_of_atoms (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0) hz hA` gives a
probability measure `ρ` on `[0, 1]` with `∫ f ∂ρ = z * f 0 + A * f 1 + 0` for every `f`.  For
`f x = x ^ k` this is `A` (`Real.zero_rpow hk.1.ne'`, `Real.one_rpow`); for
`f x = Extremal.potential x k τ` it is `z * |τ| + A * |1 - τ|` (`potential_zero_left`,
`potential_one_left`). -/
theorem isDominated_of_le_twoPoint (hk : k ∈ Ioo (0 : ℝ) 1) {z A : ℝ} (hz : 0 ≤ z)
    (hA : 0 ≤ A) (hzA : z + A = 1)
    (h : ∀ τ : ℝ, ∑ i, w i * |v i - τ| ≤ z * |τ| + A * |1 - τ|) : IsDominated k w v A := by
  obtain ⟨ρ, h1, h2, h3⟩ := exists_measure_of_atoms (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0)
    hz hA (by simp) (by simpa using hzA) (by simp)
  refine ⟨ρ, h1, h2, ?_, fun τ => ?_⟩
  · rw [h3]
    simp [Real.zero_rpow hk.1.ne']
  · rw [h3]
    simpa [potential_zero_left, potential_one_left] using h τ

/-- The potential of the indicator of the types above `j`.

Proof sketch.  Split the sum with
`Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ≤ j)`.  For `i ≤ j` the term is
`w i * |0 - τ| = w i * |τ|` (`not_lt.2`, `zero_sub`, `abs_neg`), and `∑ i ≤ j, w i = cum w j`
by the definition of `cum` (`Finset.sum_mul`).  For `¬ i ≤ j` the term is `w i * |1 - τ|`, and
the weights add up to `1 - cum w j` (the same splitting applied to `w`, with `hw1`). -/
theorem sum_mul_abs_indicator_sub (w : Fin N → ℝ) (hw1 : ∑ i, w i = 1) (j : Fin N) (τ : ℝ) :
    ∑ i, w i * |(if j < i then (1 : ℝ) else 0) - τ| =
      cum w j * |τ| + (1 - cum w j) * |1 - τ| := by
  have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i ≤ j) w
  have e : ∀ i, w i * |(if j < i then (1 : ℝ) else 0) - τ| =
      if i ≤ j then w i * |τ| else w i * |1 - τ| := by
    intro i
    by_cases h : i ≤ j
    · simp [h, not_lt.2 h, abs_neg]
    · simp [h, not_le.1 h]
  simp only [e, Finset.sum_ite, ← Finset.sum_mul]
  unfold cum
  rw [hw1] at h2
  rw [← h2]
  ring

/-- The probability of the types above `j`.

Proof.  `mul_ite`, `mul_one`, `mul_zero`, `Finset.sum_ite` (or `Finset.sum_filter`
from right to left); then `Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ≤ j) w`
with `not_le`, the definition of `cum` and `hw1`. -/
theorem sum_mul_indicator (w : Fin N → ℝ) (hw1 : ∑ i, w i = 1) (j : Fin N) :
    ∑ i, w i * (if j < i then (1 : ℝ) else 0) = 1 - cum w j := by
  have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i ≤ j) w
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  simp only [not_le] at h2
  unfold cum
  linarith

/-- The indicator of the types above `j` is dominated with mean mass `1 - cum w j`, the
probability of the types above `j`. -/
theorem isDominated_indicator (hk : k ∈ Ioo (0 : ℝ) 1) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (j : Fin N) :
    IsDominated k w (fun i => if j < i then 1 else 0) (1 - cum w j) :=
  isDominated_of_le_twoPoint hk (cum_nonneg hw j)
    (sub_nonneg.2 ((cum_le_sum hw j).trans_eq hw1)) (by ring)
    fun τ => (sum_mul_abs_indicator_sub w hw1 j τ).le

/-- The constant `1` is dominated with mean mass `1`. -/
theorem isDominated_one (hk : k ∈ Ioo (0 : ℝ) 1) (hw1 : ∑ i, w i = 1) :
    IsDominated k w (fun _ => 1) 1 :=
  isDominated_of_le_twoPoint hk le_rfl zero_le_one (by ring) fun τ => by
    rw [← Finset.sum_mul, hw1]
    simp

/-! ### Thresholds and levels -/

/-- Let the virtual values of `v` be the indicator of the types above `j`.  Then `v` is
dominated with mean mass `1 - cum w j`, or `1 - v` is dominated with mean mass `cum w j`,
according to the sign of the gap at `j` (the first case if the gap is zero or positive). -/
theorem isDominated_or_of_threshold (hk : k ∈ Ioo (0 : ℝ) 1) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {j : Fin N}
    (hv : virtualValue k v w M = fun i => if j < i then 1 else 0) :
    IsDominated k w v (1 - cum w j) ∨ IsDominated k w (fun i => 1 - v i) (cum w j) := by
  rcases lt_trichotomy (gap w M j) 0 with hg | hg | hg
  · exact Or.inr (exists_measure_of_gap_neg hk hw hw1 hM hg hv)
  · left
    rw [threshold_of_gap_eq_zero hk hw hw1 hM hg hv]
    exact isDominated_indicator hk (fun i => (hw i).le) hw1 j
  · exact Or.inl (exists_measure_of_gap_pos hk hw hw1 hM hg hv)

/-- Let `f` be nondecreasing and let the virtual values of `v` be the level indicator of `f` at
the level `t`, with `A = ∑ i, w i * level f t i` the probability of the level set.  Then `v` is
dominated with mean mass `A`, or `1 - v` is dominated with mean mass `1 - A`.

The cases of `level_eq_one_or_eq_indicator hf t`.  If the level indicator is the constant
`1`: `v` is the constant `1` (`virtualValue_injective hk.1.le hw` and `virtualValue_const`),
`A = 1` (`mul_one`, `hw1`), and `isDominated_one` applies.  If it is the indicator of the types
above `j`: `A = 1 - cum w j` (`sum_mul_indicator`), `1 - A = cum w j`, and
`isDominated_or_of_threshold` applies. -/
theorem isDominated_or_of_level (hk : k ∈ Ioo (0 : ℝ) 1) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {f : Fin N → ℝ} (hf : Monotone f) (t : ℝ)
    (hv : virtualValue k v w M = level f t) :
    IsDominated k w v (∑ i, w i * level f t i) ∨
      IsDominated k w (fun i => 1 - v i) (1 - ∑ i, w i * level f t i) := by
  rcases level_eq_one_or_eq_indicator hf t with h1 | ⟨j, hj⟩
  · left
    rw [h1] at hv ⊢
    have hv1 : v = fun _ => 1 :=
      virtualValue_injective hk.1.le hw (hv.trans (virtualValue_const k 1 w M).symm)
    rw [hv1]
    simpa [hw1] using isDominated_one (k := k) (w := w) hk hw1
  · have hsum : ∑ i, w i * level f t i = 1 - cum w j := by
      rw [hj]
      exact sum_mul_indicator w hw1 j
    rw [hj] at hv
    rw [hsum, sub_sub_cancel]
    exact isDominated_or_of_threshold hk hw hw1 hM hv

/-! ### Sanity checks -/

/-- A law that is dominated by one power law `V_x`, `x ∈ [0, 1]`, is dominated in the sense of
`IsDominated` with mean mass `x ^ k`: the mixing measure is the point mass at `x`. -/
example {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (h : ∀ τ : ℝ, ∑ i, w i * |v i - τ| ≤ Extremal.potential x k τ) : IsDominated k w v (x ^ k) :=
  ⟨Measure.dirac x, inferInstance,
    by rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; simp [hx], by simp,
    fun τ => by simpa using h τ⟩

/-- With one type the only level indicators are the constants `1` and `0`, and the constant
`0` is the indicator of the types above the only type. -/
example (f : Fin 1 → ℝ) (t : ℝ) :
    level f t = (fun _ => 1) ∨ level f t = fun i => if (0 : Fin 1) < i then 1 else 0 := by
  rcases level_eq_one_or_eq_indicator (Subsingleton.monotone f) t with h | ⟨j, hj⟩
  · exact Or.inl h
  · exact Or.inr (by rw [hj, Subsingleton.elim j 0])

end FinPartnership

end Auctions
