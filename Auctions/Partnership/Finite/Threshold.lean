/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.ThresholdPos
import Auctions.Partnership.Finite.ThresholdNeg

/-!
# Thresholds of the inverse of the virtual map

Let `v` be the vector whose virtual values are the indicator of the types above a threshold `j`
(by `exists_kernel` it is the image of that indicator under the inverse kernel).  Write
`D = gap w M`.

* `threshold_of_gap_eq_zero`: if `D j = 0` then `v` is the indicator itself.
* `threshold_of_gap_pos` (formula (24)): if `D > 0` on the stretch `[i₀, j]` and the gap just
  below `i₀` is nonpositive, then `v` is `0` below `i₀`, `1` above `j`, and on the stretch the
  product of the factors `k * D_h / (w_h + k * D_h + extra)`, the extra weight `k * (D_{i₀-1})⁻`
  being present at `h = i₀` only.
* `threshold_of_gap_neg` (its mirror image): if `D < 0` on `[j, i₁)` and `0 ≤ D i₁`, then
  `1 - v` is `1` up to `j`, `0` above `i₁`, and in between the product of the factors
  `k * (-D_{h-1}) / (w_h + k * (-D_{h-1}) + extra)`, the extra weight `k * (D_{i₁})⁺` being
  present at `h = i₁` only.
* The bounds (25) on the gaps of anchor weights: `gap_le_one_sub_cum`, `gap_le_gap_add`,
  `neg_gap_le_cum`.

Each formula is proved by checking that the stated vector has the right virtual values and
using the injectivity of the virtual map.
-/

namespace Auctions

namespace FinPartnership

open Set

variable {N : ℕ}

/-! ### The bounds (25) -/

/-- The gap is at most the probability of the types above. -/
theorem gap_le_one_sub_cum {w M : Fin N → ℝ} (hM : M ∈ anchors N) (j : Fin N) :
    gap w M j ≤ 1 - cum w j := by
  have h := cum_le_sum hM.1 j
  rw [hM.2] at h
  unfold gap
  linarith

/-- The gap decreases by at most the probability of the next type. -/
theorem gap_le_gap_add {w M : Fin N → ℝ} (hM : M ∈ anchors N) {i j : Fin N}
    (h : (i : ℕ) + 1 = j) : gap w M i ≤ gap w M j + w j := by
  rw [gap_succ w M h]
  linarith [hM.1 j]

/-- Minus the gap is at most the cumulative probability. -/
theorem neg_gap_le_cum {w M : Fin N → ℝ} (hM : M ∈ anchors N) (i : Fin N) :
    -gap w M i ≤ cum w i := by
  have h := cum_nonneg hM.1 i
  unfold gap
  linarith

/-- The negative part of the gap is at most the cumulative probability, for nonnegative
probabilities. -/
theorem max_neg_gap_le_cum {w M : Fin N → ℝ} (hM : M ∈ anchors N) (hw : ∀ i, 0 ≤ w i)
    (i : Fin N) : max (-gap w M i) 0 ≤ cum w i :=
  max_le (neg_gap_le_cum hM i) (cum_nonneg hw i)

/-! ### A threshold with zero gap -/

/-- If the gap at `j` is zero, the indicator of the types above `j` is its own vector of virtual
values: the edge between `j` and the next type has weight zero in both directions, and the
indicator is constant across every other edge. -/
theorem virtualValue_indicator_of_gap_eq_zero (k : ℝ) {w M : Fin N → ℝ} {j : Fin N}
    (hgap : gap w M j = 0) :
    virtualValue k (fun i : Fin N => if j < i then (1 : ℝ) else 0) w M =
      fun i => if j < i then 1 else 0 := by
  let g : ℕ → ℝ := fun h => if (j : ℕ) < h then 1 else 0
  have key : ∀ i : Fin N, virtualValue k (fun l : Fin N => g l) w M i = g i := by
    intro i
    refine virtualValue_restrict_eq_self g i ?_ ?_
    · rcases eq_or_ne i j with hij | hij
      · rw [hij, upWeight_of_gap_nonpos k hgap.le, zero_mul]
      · have h1 : ((j : ℕ) < (i : ℕ) + 1 ↔ (j : ℕ) < (i : ℕ)) := by
          have := Fin.val_ne_of_ne hij
          omega
        simp only [g, h1, sub_self, mul_zero]
    · rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
      · rw [downWeight_of_first k w M h0, zero_mul]
      · by_cases h1 : (i : ℕ) - 1 = j
        · have hg : 0 ≤ ext (gap w M) ((i : ℕ) - 1) := by rw [h1, ext_val, hgap]
          rw [downWeight_of_ext_nonneg k hg, zero_mul]
        · have h2 : ((j : ℕ) < (i : ℕ) ↔ (j : ℕ) < (i : ℕ) - 1) := by omega
          simp only [g, h2, sub_self, mul_zero]
  have hfun : (fun i : Fin N => if j < i then (1 : ℝ) else 0) = fun l : Fin N => g l := by
    funext l
    simp only [g, Fin.lt_def]
  rw [hfun]
  funext i
  exact key i

set_option linter.unusedVariables false in
/-- If the gap at the threshold `j` is zero, the vector whose virtual values are the indicator
of the types above `j` is that indicator.

The hypotheses `hw1` and `hM` are not used (the linter is silenced for them); they are kept so
that the three threshold statements have the same form. -/
theorem threshold_of_gap_eq_zero {k : ℝ} {v w M : Fin N → ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {j : Fin N}
    (hgap : gap w M j = 0) (hv : virtualValue k v w M = fun i => if j < i then 1 else 0) :
    v = fun i => if j < i then 1 else 0 :=
  virtualValue_injective hk.1.le hw (hv.trans (virtualValue_indicator_of_gap_eq_zero k hgap).symm)

/-! ### A threshold with positive gap -/

/-- **Headline** (formula (24)).  Let the gaps be positive on the stretch `[i₀, j]` and the gap
just below `i₀` (if any) nonpositive.  The vector `v` whose virtual values are the indicator of
the types above `j` is `0` below `i₀`, `1` above `j`, and on the stretch the product over
`h ∈ [i, j]` of `k * D_h / (w_h + k * D_h + extra)`, where the extra weight
`k * max (-D_{i₀ - 1}) 0` is present at `h = i₀` only (for `i₀ = 0` the index `i₀ - 1` is `0`
and the extra weight is zero). -/
theorem threshold_of_gap_pos {k : ℝ} {v w M : Fin N → ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {i₀ j : Fin N}
    (hij : i₀ ≤ j) (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < gap w M h)
    (hstart : ∀ h : Fin N, (h : ℕ) + 1 = i₀ → gap w M h ≤ 0)
    (hv : virtualValue k v w M = fun i => if j < i then 1 else 0) (i : Fin N) :
    v i = if i < i₀ then 0 else if j < i then 1 else
      ∏ h ∈ Finset.Icc i j, k * gap w M h /
        (w h + k * gap w M h + if h = i₀ then k * max (-ext (gap w M) (i₀ - 1)) 0 else 0) := by
  have hjN : (j : ℕ) + 1 < N := by
    by_contra hcon
    have hlast : (j : ℕ) + 1 = N := by have := j.2; omega
    have h0 := gap_last (hM.2.trans hw1.symm) hlast
    have h1 := hpos j hij le_rfl
    linarith
  have hpos' : ∀ h, (i₀ : ℕ) ≤ h → h ≤ (j : ℕ) → 0 < ext (gap w M) h := by
    intro h h1 h2
    have hh : h < N := by have := j.2; omega
    rw [ext_of_lt _ hh]
    exact hpos ⟨h, hh⟩ (Fin.le_def.mpr h1) (Fin.le_def.mpr h2)
  have hstart' : ∀ h, h + 1 = (i₀ : ℕ) → ext (gap w M) h ≤ 0 := by
    intro h h1
    have hh : h < N := by have := i₀.2; omega
    rw [ext_of_lt _ hh]
    exact hstart ⟨h, hh⟩ h1
  have hP := virtualValue_posThreshold hk.1.le hw (Fin.le_def.mp hij) hjN hpos' hstart'
  have hvP : v = fun l : Fin N => posThreshold k w M i₀ j l := by
    apply virtualValue_injective hk.1.le hw (M := M)
    show virtualValue k v w M = virtualValue k _ w M
    rw [hv, hP]
    funext l
    simp only [Fin.lt_def]
  exact (congrFun hvP i).trans (posThreshold_eq k w M i₀ j i)

/-! ### A threshold with negative gap -/

/-- **Headline** (mirror image of formula (24)).  Let the gaps be negative on `[j, i₁)` and the
gap at `i₁` nonnegative.  For the vector `v` whose virtual values are the indicator of the types
above `j`, `1 - v` is `1` up to `j`, `0` above `i₁`, and for `j < i ≤ i₁` the product over
`h ∈ (j, i]` of `k * (-D_{h - 1}) / (w_h + k * (-D_{h - 1}) + extra)`, where the extra weight
`k * max (D_{i₁}) 0` is present at `h = i₁` only. -/
theorem threshold_of_gap_neg {k : ℝ} {v w M : Fin N → ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {j i₁ : Fin N}
    (hji : j < i₁) (hneg : ∀ h, j ≤ h → h < i₁ → gap w M h < 0) (hend : 0 ≤ gap w M i₁)
    (hv : virtualValue k v w M = fun i => if j < i then 1 else 0) (i : Fin N) :
    1 - v i = if i ≤ j then 1 else if i₁ < i then 0 else
      ∏ h ∈ Finset.Ioc j i, k * (-ext (gap w M) (h - 1)) /
        (w h + k * (-ext (gap w M) (h - 1)) + if h = i₁ then k * max (gap w M i₁) 0 else 0) := by
  have hneg' : ∀ h, (j : ℕ) ≤ h → h < (i₁ : ℕ) → ext (gap w M) h < 0 := by
    intro h h1 h2
    have hh : h < N := by have := i₁.2; omega
    rw [ext_of_lt _ hh]
    exact hneg ⟨h, hh⟩ (Fin.le_def.mpr h1) (Fin.lt_def.mpr h2)
  have hend' : 0 ≤ ext (gap w M) (i₁ : ℕ) := by
    rw [ext_val]
    exact hend
  have hlast' : (i₁ : ℕ) + 1 = N → ext (gap w M) (i₁ : ℕ) ≤ 0 := fun h => by
    rw [ext_val, gap_last (hM.2.trans hw1.symm) h]
  have hP := virtualValue_negThreshold hk.1.le hw (Fin.lt_def.mp hji) hneg' hend' hlast'
  have hvP : (fun l : Fin N => 1 - v l) = fun l : Fin N => negThreshold k w M j i₁ l := by
    apply virtualValue_injective hk.1.le hw (M := M)
    show virtualValue k (fun l : Fin N => 1 - v l) w M = virtualValue k _ w M
    rw [virtualValue_one_sub, hv, hP]
    funext l
    by_cases h : (j : ℕ) < (l : ℕ)
    · simp [Fin.lt_def, h, Nat.not_le.mpr h]
    · simp [Fin.lt_def, h, Nat.not_lt.mp h]
  exact (congrFun hvP i).trans (negThreshold_eq k w M j i₁ i)

/-! ### Sanity checks -/

/-- With one type the only threshold has zero gap and the threshold vector is zero. -/
example {k : ℝ} {v w M : Fin 1 → ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors 1)
    (hv : virtualValue k v w M = fun i => if (0 : Fin 1) < i then 1 else 0) : v 0 = 0 := by
  have h := threshold_of_gap_eq_zero hk hw hw1 hM
    (gap_last (hM.2.trans hw1.symm) (i := (0 : Fin 1)) rfl) hv
  rw [h]
  simp

end FinPartnership

end Auctions
