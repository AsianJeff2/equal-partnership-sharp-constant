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

/-! ### A threshold with zero gap -/

/-- If the gap at `j` is zero, the indicator of the types above `j` is its own vector of virtual
values.

Proof sketch.  `funext i`; unfold `virtualValue`.  In the first bracket (`i + 1 < N`) the
difference `ext u (i + 1) - u i` of the indicator `u` is zero unless `i = j`
(`ext_of_lt`, `Fin.lt_def`, `omega`), and then `max (gap w M j) 0 = 0` by `hgap`.  In the second
bracket (`0 < i`) the difference `u i - ext u (i - 1)` is zero unless `i - 1 = j`, and then
`ext (gap w M) (i - 1) = gap w M j = 0` (`ext_of_lt`, `Fin.ext`), so `max (-0) 0 = 0`. -/
theorem virtualValue_indicator_of_gap_eq_zero (k : ℝ) {w M : Fin N → ℝ} {j : Fin N}
    (hgap : gap w M j = 0) :
    virtualValue k (fun i : Fin N => if j < i then (1 : ℝ) else 0) w M =
      fun i => if j < i then 1 else 0 := by
  sorry

set_option linter.unusedVariables false in
/-- If the gap at the threshold `j` is zero, the vector whose virtual values are the indicator
of the types above `j` is that indicator.

Proof sketch.  `virtualValue_injective hk.1.le hw` applied to `hv` and
`virtualValue_indicator_of_gap_eq_zero k hgap`.  The hypotheses `hw1` and `hM` are not used; they
are kept so that the three threshold statements have the same form. -/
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
and the extra weight is zero).

Proof sketch.  `j` is not the last type: otherwise `gap w M j = 0` by `gap_last` (totals
`hM.2`, `hw1`), against `hpos j hij le_rfl`.  Apply `virtualValue_posThreshold hk.1.le hw` with
the natural indices `(i₀ : ℕ)`, `(j : ℕ)`; its hypotheses on `ext (gap w M) h` follow from
`hpos` and `hstart` through `ext_of_lt` (for `h ≤ j` or `h + 1 = i₀` one has `h < N`).  Its right
side is the right side of `hv` (`Fin.lt_def`), so `virtualValue_injective` gives
`v = fun l => posThreshold k w M i₀ j l`; evaluate at `i` and rewrite with `posThreshold_eq`. -/
theorem threshold_of_gap_pos {k : ℝ} {v w M : Fin N → ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {i₀ j : Fin N}
    (hij : i₀ ≤ j) (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < gap w M h)
    (hstart : ∀ h : Fin N, (h : ℕ) + 1 = i₀ → gap w M h ≤ 0)
    (hv : virtualValue k v w M = fun i => if j < i then 1 else 0) (i : Fin N) :
    v i = if i < i₀ then 0 else if j < i then 1 else
      ∏ h ∈ Finset.Icc i j, k * gap w M h /
        (w h + k * gap w M h + if h = i₀ then k * max (-ext (gap w M) (i₀ - 1)) 0 else 0) := by
  sorry

/-! ### A threshold with negative gap -/

/-- **Headline** (mirror image of formula (24)).  Let the gaps be negative on `[j, i₁)` and the
gap at `i₁` nonnegative.  For the vector `v` whose virtual values are the indicator of the types
above `j`, `1 - v` is `1` up to `j`, `0` above `i₁`, and for `j < i ≤ i₁` the product over
`h ∈ (j, i]` of `k * (-D_{h - 1}) / (w_h + k * (-D_{h - 1}) + extra)`, where the extra weight
`k * max (D_{i₁}) 0` is present at `h = i₁` only.

Proof sketch.  By `virtualValue_one_sub` and `hv` the virtual values of `fun i => 1 - v i` are
`fun i => if i ≤ j then 1 else 0` (`funext`, `split_ifs`, `not_lt`).  Apply
`virtualValue_negThreshold hk.1.le hw` with the natural indices `(j : ℕ)`, `(i₁ : ℕ)`: its
hypotheses follow from `hneg`, `hend` through `ext_of_lt` and `ext_val`, and the last one from
`gap_last` (totals `hM.2`, `hw1`).  `virtualValue_injective` gives
`(fun i => 1 - v i) = fun l => negThreshold k w M j i₁ l`; evaluate at `i` and rewrite with
`negThreshold_eq`. -/
theorem threshold_of_gap_neg {k : ℝ} {v w M : Fin N → ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors N) {j i₁ : Fin N}
    (hji : j < i₁) (hneg : ∀ h, j ≤ h → h < i₁ → gap w M h < 0) (hend : 0 ≤ gap w M i₁)
    (hv : virtualValue k v w M = fun i => if j < i then 1 else 0) (i : Fin N) :
    1 - v i = if i ≤ j then 1 else if i₁ < i then 0 else
      ∏ h ∈ Finset.Ioc j i, k * (-ext (gap w M) (h - 1)) /
        (w h + k * (-ext (gap w M) (h - 1)) + if h = i₁ then k * max (gap w M i₁) 0 else 0) := by
  sorry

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
