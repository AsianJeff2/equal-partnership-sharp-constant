/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.Comparison
import Auctions.HalfEfficiency.Certificate.Crossing

/-!
# The core inequality: the splice gap of a weakly regular seller is nonnegative

Let `α > 0`, `z = (1 + α)⁻¹` and let `f` be weakly regular with `0 < f 0`.  If the virtual
sequence of `f` exceeds `f 0` at row `k + 1`, then the splice gap of `cum f` at `k` is
nonnegative (`spliceGap_nonneg`).  This is the only place where weak regularity is used, apart
from the fact that it survives merging.

The proof compares `cum f` with `f 0` times the comparison sequence `cmpCum (1 - z) k` of
`Auctions.HalfEfficiency.Certificate.Comparison`, whose virtual cost is constant.  Weak
regularity makes the two sequences cross at most once (`cum_single_crossing`).  The virtual
sequence at `k + 1` and the splice gap at `k` are both positive combinations of the values of
the cumulative sequence, the second with weights that are tilted towards the low indices by a
nonincreasing factor; by the single-crossing form of the Chebyshev sum inequality, a sequence
that is above the comparison sequence in the first combination is above it in the second
(`spliceGap_nonneg_of_crossing`).  For the comparison sequence itself the first is below `1` and
the second is nonnegative.

## Main results

* `Discrete.costMass_le_of_succ`: under weak regularity the set of indices `j` with
  `costMass α f j ≤ K * f j` is an initial segment.
* `Discrete.cum_single_crossing`: `cum f` crosses `f 0 * cmpCum (1 - z) k` at most once.
* `Discrete.spliceGap_nonneg_of_crossing`: the Chebyshev step.
* `Discrete.spliceGap_nonneg`: the core inequality.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {f : ℕ → ℝ} {α z : ℝ} {k : ℕ}

/-- For `α > 0` the weight `(1 + α)⁻¹` is less than `1`. -/
theorem inv_one_add_lt_one (hα : 0 < α) : (1 + α)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith)

/-- **Virtual cost below a level is an initial segment.**  If `f` is weakly regular, a bound
`costMass α f (j + 1) ≤ K * f (j + 1)` on the virtual cost at `j + 1` passes down to `j`.

Proof sketch.  If `f (j + 1) = 0`, the hypothesis reads `α * cum f (j + 1) ≤ 0` (unfold
`costMass`), which contradicts `0 < α` and `f 0 ≤ cum f (j + 1)` (`le_cum_of_pos`).  Otherwise
`0 < f (j + 1)`, and weak regularity at `j` (`(isWeaklyRegular_iff α f).1 hreg j`) gives
`costMass α f j * f (j + 1) ≤ costMass α f (j + 1) * f j ≤ K * f (j + 1) * f j`
(`mul_le_mul_of_nonneg_right`, `hf j`); cancel `f (j + 1)` with `le_of_mul_le_mul_right`. -/
theorem costMass_le_of_succ (hα : 0 < α) (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0)
    (hreg : IsWeaklyRegular α f) (K : ℝ) (j : ℕ) (h : costMass α f (j + 1) ≤ K * f (j + 1)) :
    costMass α f j ≤ K * f j := by
  rcases (hf (j + 1)).eq_or_lt with h0 | h0
  · exfalso
    have hc := le_cum_of_pos hf (Nat.succ_pos j)
    rw [costMass, ← h0] at h
    nlinarith
  · have hr := (isWeaklyRegular_iff α f).1 hreg j
    have hfj := hf j
    refine le_of_mul_le_mul_right ?_ h0
    nlinarith [mul_le_mul_of_nonneg_right h hfj]

/-- The cumulative sequence grows from `j` to `j + 1` at least by the ratio of the comparison
sequence if and only if the virtual cost at `j` is at most the constant virtual cost
`(1 + α) * (k + 1) - α` of the comparison sequence.

Proof sketch.  Put `a = 1 - (1 + α)⁻¹` and `d = k + 1 - j - a`; then `0 < d` (as `j ≤ k`,
`Nat.cast_le`, and `a < 1`) and `(1 + α) * a = α` (`field_simp`).  Rewrite `cum f (j + 1)` by
`cum_succ` and the left side by `div_mul_eq_mul_div`, `div_le_iff₀`: it becomes
`a * cum f j ≤ d * f j`.  Multiply by `1 + α > 0` (`mul_le_mul_iff_of_pos_left`) and unfold
`costMass`; both sides then agree by `ring`-normalization (`constructor <;> intro h <;>
nlinarith` also works once `(1 + α) * a = α` is in the context). -/
theorem ratio_mul_cum_le_iff (hα : 0 ≤ α) (f : ℕ → ℝ) {j : ℕ} (hjk : j ≤ k) :
    ((k : ℝ) + 1 - j) / ((k : ℝ) + 1 - j - (1 - (1 + α)⁻¹)) * cum f j ≤ cum f (j + 1)
      ↔ costMass α f j ≤ ((1 + α) * ((k : ℝ) + 1) - α) * f j := by
  have hz := (inv_one_add_mem_Ioc hα).1
  have hαz : (1 + α) * (1 - (1 + α)⁻¹) = α := by
    have : (1 + α) ≠ 0 := by linarith
    field_simp
    ring
  have hj : (j : ℝ) ≤ k := Nat.cast_le.2 hjk
  have hd : 0 < (k : ℝ) + 1 - j - (1 - (1 + α)⁻¹) := by linarith
  have h1α : 0 < 1 + α := by linarith
  rw [cum_succ, div_mul_eq_mul_div, div_le_iff₀ hd, costMass]
  have key : ((1 + α) * ((k : ℝ) + 1) - α) * f j - ((1 + α) * j * f j + α * cum f j)
      = (1 + α) * ((cum f j + f j) * ((k : ℝ) + 1 - j - (1 - (1 + α)⁻¹))
        - ((k : ℝ) + 1 - j) * cum f j) := by
    linear_combination (f j + cum f j) * hαz
  rw [← sub_nonneg, ← sub_nonneg (b := (1 + α) * j * f j + α * cum f j), key]
  exact (mul_nonneg_iff_of_pos_left h1α).symm

/-- **Single crossing.**  A weakly regular cumulative sequence crosses the comparison sequence
at most once on the indices `1, …, k + 1`: once below, it stays weakly below.

Proof sketch.  Apply `Auctions.le_of_lt_of_ratio` with `c = cum f`,
`e j = f 0 * cmpCum (1 - (1 + α)⁻¹) k j` and
`ρ j = (k + 1 - j) / (k + 1 - j - (1 - (1 + α)⁻¹))`.
* `hρ`: numerator and denominator are positive for `j ≤ k`.
* `he`: `cmpCum_succ` (divide by the positive denominator, `field_simp`).
* `h1`: `cum_one` and `cmpCum_one`.
* `hP`: for `1 ≤ i < k`, `ratio_mul_cum_le_iff` at `i + 1` and at `i` (after `push_cast`)
  turns the claim into `costMass_le_of_succ` with `K = (1 + α) * (k + 1) - α`. -/
theorem cum_single_crossing (hα : 0 < α) (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0)
    (hreg : IsWeaklyRegular α f) (k : ℕ) {j j' : ℕ} (hj1 : 1 ≤ j) (hjj' : j ≤ j')
    (hj'k : j' ≤ k + 1) (h : cum f j < f 0 * cmpCum (1 - (1 + α)⁻¹) k j) :
    cum f j' ≤ f 0 * cmpCum (1 - (1 + α)⁻¹) k j' := by
  have hz := (inv_one_add_mem_Ioc hα.le).1
  have ha : 1 - (1 + α)⁻¹ < 1 := by linarith
  have hρ : ∀ i, 1 ≤ i → i ≤ k →
      0 < ((k : ℝ) + 1 - i) / ((k : ℝ) + 1 - i - (1 - (1 + α)⁻¹)) := by
    intro i _ hik
    have hi : (i : ℝ) ≤ k := Nat.cast_le.2 hik
    exact div_pos (by linarith) (by linarith)
  refine Auctions.le_of_lt_of_ratio (c := cum f) (e := fun j => f 0 * cmpCum (1 - (1 + α)⁻¹) k j)
    (ρ := fun j => ((k : ℝ) + 1 - j) / ((k : ℝ) + 1 - j - (1 - (1 + α)⁻¹))) hρ ?_ ?_ ?_
    hj1 hjj' hj'k h
  · intro i _ hik
    have hi : (i : ℝ) ≤ k := Nat.cast_le.2 hik
    have hd : (k : ℝ) + 1 - i - (1 - (1 + α)⁻¹) ≠ 0 := by linarith
    have hs := cmpCum_succ (1 - (1 + α)⁻¹) hik
    show _ = _ * (_ * _)
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    linear_combination f 0 * hs
  · simp [cmpCum_one ha]
  · intro i _ hik hi
    have hK := (ratio_mul_cum_le_iff hα.le f (j := i + 1) hik).1 hi
    exact (ratio_mul_cum_le_iff hα.le f hik.le).2 (costMass_le_of_succ hα hf hf0 hreg _ i hK)

/-- **The Chebyshev step.**  Let `d` vanish at index `1` and change sign at most once, from
nonnegative to nonpositive, on the indices `2, …, k + 1`.  If its virtual sequence at `k + 1`
is nonnegative, so is its splice gap at `k`.

Proof sketch.  By `virtualSeq_eq_sum hz1 d (k + 1)` and `Finset.sum_range_succ'`, with
`hd1`, the hypothesis `hv` says
`0 ≤ z * decayProd z (k + 1) / 2 * ∑ u ∈ range k, d (u + 2) * invWeight z (u + 1)`, so the sum
is nonnegative (`nonneg_of_mul_nonneg_right`, the factor being positive by `decayProd_pos`).
Apply `Auctions.sum_mul_mul_nonneg_of_single_crossing` with
`D t = d (t + 2)`, `ω t = invWeight z (t + 1)` (`invWeight_pos`) and
`g t = (k - 1 - t) / (t + 1)`: it is nonnegative for `t < k` (`Nat.cast_le`, `div_nonneg`) and
nonincreasing (`div_le_div_of_nonneg_right` for the numerator, then
`div_le_div_of_nonneg_left` for the denominator; or cross-multiply with `div_le_div_iff₀`).
Then `spliceGap_eq_sum hz1 d k`, with `hd1` killing the last term, writes the splice gap as
`z * decayProd z k * (1 - z) / 2` times that sum. -/
theorem spliceGap_nonneg_of_crossing (hz : 0 < z) (hz1 : z < 1) {d : ℕ → ℝ} (hd1 : d 1 = 0)
    (hcross : ∀ t t', t ≤ t' → t' < k → d (t + 2) < 0 → d (t' + 2) ≤ 0)
    (hv : 0 ≤ virtualSeq z d (k + 1)) : 0 ≤ spliceGap z d k := by
  have hdec := decayProd_pos hz1
  have hS : 0 ≤ ∑ u ∈ range k, d (u + 2) * invWeight z (u + 1) := by
    rw [virtualSeq_eq_sum hz1, sum_range_succ', hd1, zero_mul, add_zero] at hv
    have hpos : 0 < z * decayProd z (k + 1) / 2 := by
      have := hdec (k + 1)
      positivity
    exact (mul_nonneg_iff_of_pos_left hpos).1 hv
  have hg : ∀ t < k, 0 ≤ ((k : ℝ) - 1 - t) / ((t : ℝ) + 1) := by
    intro t ht
    have : (t : ℝ) + 1 ≤ k := by exact_mod_cast ht
    exact div_nonneg (by linarith) (by positivity)
  have hga : ∀ t t', t ≤ t' → t' < k →
      ((k : ℝ) - 1 - t') / ((t' : ℝ) + 1) ≤ ((k : ℝ) - 1 - t) / ((t : ℝ) + 1) := by
    intro t t' htt' _
    have h1 : (t : ℝ) ≤ t' := by exact_mod_cast htt'
    have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hT := Auctions.sum_mul_mul_nonneg_of_single_crossing (D := fun t => d (t + 2))
    (ω := fun t => invWeight z (t + 1)) (g := fun t => ((k : ℝ) - 1 - t) / ((t : ℝ) + 1))
    (fun t _ => (invWeight_pos hz1 _).le) hg hga hcross hS
  rw [spliceGap_eq_sum hz1, hd1, zero_mul, add_zero]
  have hk := hdec k
  have h1z : 0 < 1 - z := by linarith
  exact mul_nonneg (by positivity) hT

/-- **The core inequality.**  For `α > 0` and a weakly regular seller with `0 < f 0`: if the
virtual sequence exceeds `f 0` at row `k + 1` (`k ≥ 1`), the splice gap at `k` is nonnegative.

Proof sketch.  Put `z = (1 + α)⁻¹` (`0 < z < 1` by `inv_one_add_mem_Ioc`, `inv_one_add_lt_one`)
and `d j = cum f j - f 0 * cmpCum (1 - z) k j`.
* `d 1 = 0` by `cum_one`, `cmpCum_one`.
* Sign changes: `cum_single_crossing` at `j = t + 2`, `j' = t' + 2` (`sub_neg`, `sub_nonpos`).
* `virtualSeq_sub_mul` gives `virtualSeq z d (k + 1) = atomSeq α f (k + 1)
  - f 0 * virtualSeq z (cmpCum (1 - z) k) (k + 1)`, which is positive by `h` and
  `virtualSeq_cmpCum_lt_one`.
So `spliceGap_nonneg_of_crossing` gives `0 ≤ spliceGap z d k`, and by `spliceGap_sub_mul` this
is `spliceGap z (cum f) k - f 0 * spliceGap z (cmpCum (1 - z) k) k`; conclude with
`spliceGap_cmpCum_nonneg`. -/
theorem spliceGap_nonneg (hα : 0 < α) (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0)
    (hreg : IsWeaklyRegular α f) (hk : 1 ≤ k) (h : f 0 < atomSeq α f (k + 1)) :
    0 ≤ spliceGap (1 + α)⁻¹ (cum f) k := by
  obtain ⟨hz, -⟩ := inv_one_add_mem_Ioc hα.le
  have hz1 := inv_one_add_lt_one hα
  have hd := spliceGap_nonneg_of_crossing (k := k) hz hz1
    (d := fun j => cum f j - f 0 * cmpCum (1 - (1 + α)⁻¹) k j) ?_ ?_ ?_
  · rw [spliceGap_sub_mul] at hd
    nlinarith [mul_nonneg hf0.le (spliceGap_cmpCum_nonneg hz hz1 hk)]
  · simp [cmpCum_one (by linarith : 1 - (1 + α)⁻¹ < 1)]
  · intro t t' htt' ht' hneg
    simp only [sub_neg, sub_nonpos] at hneg ⊢
    exact cum_single_crossing hα hf hf0 hreg k (by omega) (by omega) (by omega) hneg
  · rw [virtualSeq_sub_mul]
    have := virtualSeq_cmpCum_lt_one hz hz1 k
    change f 0 < virtualSeq (1 + α)⁻¹ (cum f) (k + 1) at h
    nlinarith

end Discrete

end BilateralTrade

end Auctions
