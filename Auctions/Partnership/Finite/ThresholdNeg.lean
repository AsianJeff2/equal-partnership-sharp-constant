/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.VirtualMap

/-!
# The threshold vector at a negative crossing

Fix a threshold `j` whose gap is negative, and let `i₁ > j` be the end of the maximal stretch of
negative gaps starting at `j` (the gaps at `j, …, i₁ - 1` are negative and the gap at `i₁` is
not).  `negThreshold k w M j i₁` is the mirror image of formula (24), written on natural
indices: `1` up to `j`, `0` above `i₁`, and for `j < i ≤ i₁` the product over `h ∈ (j, i]` of the
factors `k * (-D_{h - 1}) / (w_h + k * (-D_{h - 1}) + extra)`, where `D = gap w M` and the extra
weight `k * (D_{i₁})⁺` is present at `h = i₁` only.

The main statement `virtualValue_negThreshold` says that the virtual values of this vector are
the indicator of the types up to `j`; it is the vector `1 - v` for the threshold vector `v` of
the types above `j`.  It is checked type by type, as in the file for a positive crossing, and
directly (without reversing the order of the types).
-/

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- The factor of the mirror image of formula (24) at the type `h`, for a stretch that ends at
`i₁`. -/
noncomputable def negFactor (k : ℝ) (w M : Fin N → ℝ) (i₁ h : ℕ) : ℝ :=
  k * (-ext (gap w M) (h - 1)) /
    (ext w h + k * (-ext (gap w M) (h - 1)) +
      if h = i₁ then k * max (ext (gap w M) i₁) 0 else 0)

/-- The mirror image of the threshold vector on natural indices: `1` up to `j`, `0` above `i₁`,
and the product of the factors over `(j, i]` in between. -/
noncomputable def negThreshold (k : ℝ) (w M : Fin N → ℝ) (j i₁ i : ℕ) : ℝ :=
  if i ≤ j then 1 else if i₁ < i then 0 else ∏ h ∈ Finset.Ioc j i, negFactor k w M i₁ h

theorem negThreshold_of_le (k : ℝ) (w M : Fin N → ℝ) {j i : ℕ} (i₁ : ℕ) (h : i ≤ j) :
    negThreshold k w M j i₁ i = 1 := by
  simp [negThreshold, h]

theorem negThreshold_of_gt (k : ℝ) (w M : Fin N → ℝ) {j i₁ i : ℕ} (hji : j < i₁) (h : i₁ < i) :
    negThreshold k w M j i₁ i = 0 := by
  have h1 : ¬ i ≤ j := by omega
  simp [negThreshold, h, h1]

/-- On the stretch the vector at the next type is its factor times its value at the type.

Proof sketch.  Unfold `negThreshold` at `i + 1` (neither `i + 1 ≤ j` nor `i₁ < i + 1`) and use
`Finset.prod_Ioc_succ_top hj`: the product over `Finset.Ioc j (i + 1)` is the product over
`Finset.Ioc j i` times the factor at `i + 1`.  If `i = j` the value at `i` is `1`
(`negThreshold_of_le`) and `Finset.Ioc j j = ∅`; if `j < i` the value at `i` is the product over
`Finset.Ioc j i`.  Finish with `mul_comm`. -/
theorem negThreshold_succ (k : ℝ) (w M : Fin N → ℝ) {j i₁ i : ℕ} (hj : j ≤ i) (hi : i < i₁) :
    negThreshold k w M j i₁ (i + 1) = negFactor k w M i₁ (i + 1) * negThreshold k w M j i₁ i := by
  sorry

/-- The mirror image of formula (24) in terms of the indices of `Fin N`.

Proof sketch.  `Fin.le_def` and `Fin.lt_def` turn the two conditions into conditions on
values.  For the product, `Fin.map_valEmbedding_Ioc` and `Finset.prod_map` give
`∏ h ∈ Finset.Ioc (j : ℕ) i, g h = ∏ h ∈ Finset.Ioc j i, g h` for `g : ℕ → ℝ`; each factor is
`negFactor k w M i₁ h` after `ext_val` and `Fin.ext_iff` (for `h = i₁`). -/
theorem negThreshold_eq (k : ℝ) (w M : Fin N → ℝ) (j i₁ i : Fin N) :
    negThreshold k w M j i₁ i = if i ≤ j then 1 else if i₁ < i then 0 else
      ∏ h ∈ Finset.Ioc j i, k * (-ext (gap w M) (h - 1)) /
        (w h + k * (-ext (gap w M) (h - 1)) + if h = i₁ then k * max (gap w M i₁) 0 else 0) := by
  sorry

/-- Up to the threshold the virtual value of the vector is one.

Proof sketch.  Unfold `virtualValue`.  The value at `i` and at `i - 1` is `1`
(`negThreshold_of_le`, `ext_restrict`), so the second bracket vanishes.  In the first bracket
the value at `i + 1` is `1` unless `i = j`, and then `max (gap w M i) 0 = 0` because
`ext (gap w M) j < 0` (`hneg j le_rfl hji`, `ext_val`). -/
theorem virtualValue_negThreshold_of_le {k : ℝ} {w M : Fin N → ℝ} {j i₁ : ℕ} (hji : j < i₁)
    (hneg : ∀ h, j ≤ h → h < i₁ → ext (gap w M) h < 0) (i : Fin N) (hi : (i : ℕ) ≤ j) :
    virtualValue k (fun l : Fin N => negThreshold k w M j i₁ l) w M i = 1 := by
  sorry

/-- Above the stretch the virtual value of the vector is zero.

Proof sketch.  Unfold `virtualValue`.  The value at `i` and at `i + 1` (if `i + 1 < N`) is `0`
(`negThreshold_of_gt`, `ext_restrict`), so the first bracket vanishes.  In the second bracket
the value at `i - 1` is `0` unless `i - 1 = i₁`, and then `max (-ext (gap w M) i₁) 0 = 0` by
`hend`. -/
theorem virtualValue_negThreshold_of_gt {k : ℝ} {w M : Fin N → ℝ} {j i₁ : ℕ} (hji : j < i₁)
    (hend : 0 ≤ ext (gap w M) i₁) (i : Fin N) (hi : i₁ < (i : ℕ)) :
    virtualValue k (fun l : Fin N => negThreshold k w M j i₁ l) w M i = 0 := by
  sorry

/-- Strictly inside the stretch the virtual value of the vector is zero.

Proof sketch.  Here `0 < i` and `g := -ext (gap w M) (i - 1) > 0` (`hneg (i - 1)`); the first
bracket of `virtualValue` vanishes, because `gap w M i < 0` when `i + 1 < N` (`hneg i`,
`ext_val`, `max_eq_right`), and the second is `g * (u i - u (i - 1))` with
`u = negThreshold k w M j i₁` (`ext_restrict`, `max_eq_left`).  By `negThreshold_succ` at
`i - 1`, `u i = k * g / (w i + k * g + 0) * u (i - 1)` (`negFactor`, `ext_val`, `i ≠ i₁`).  Then
`u i + k / w i * (g * (u i - u (i - 1))) = 0` by `field_simp` and `ring`
(`w i + k * g > 0`). -/
theorem virtualValue_negThreshold_of_mem {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) {j i₁ : ℕ} (hneg : ∀ h, j ≤ h → h < i₁ → ext (gap w M) h < 0)
    (i : Fin N) (hj : j < (i : ℕ)) (hi : (i : ℕ) < i₁) :
    virtualValue k (fun l : Fin N => negThreshold k w M j i₁ l) w M i = 0 := by
  sorry

/-- At the end of the stretch the virtual value of the vector is zero.

Proof sketch.  Here `0 < i`, `g := -ext (gap w M) (i - 1) > 0` (`hneg (i₁ - 1)`), and the value
at `i + 1` (if `i + 1 < N`) is `0` (`negThreshold_of_gt`).  With
`u = negThreshold k w M j i₁` and `c = if i + 1 < N then k * max (gap w M i) 0 else 0`,
`mul_virtualValue` gives `w i * α i = (w i + c + k * g) * u i - k * g * u (i - 1)`.  By
`negThreshold_succ` at `i - 1`,
`u i = k * g / (w i + k * g + k * max (ext (gap w M) i₁) 0) * u (i - 1)`.  If `i + 1 < N` the
extra weights agree (`ext_val`); if `i + 1 = N` then `max (ext (gap w M) i₁) 0 = 0` by `hlast`.
The denominator is positive; conclude with `field_simp` and `ring`, and cancel `w i ≠ 0`. -/
theorem virtualValue_negThreshold_end {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) {j i₁ : ℕ} (hji : j < i₁)
    (hneg : ∀ h, j ≤ h → h < i₁ → ext (gap w M) h < 0)
    (hlast : i₁ + 1 = N → ext (gap w M) i₁ ≤ 0) (i : Fin N) (hi : (i : ℕ) = i₁) :
    virtualValue k (fun l : Fin N => negThreshold k w M j i₁ l) w M i = 0 := by
  sorry

/-- The virtual values of the mirror image of the threshold vector are the indicator of the
types up to `j`: here `gap < 0` on `[j, i₁)`, the gap at `i₁` is nonnegative, and it is
nonpositive if `i₁` is the last type.

Proof sketch.  `funext i` and four cases: `i ≤ j` (`virtualValue_negThreshold_of_le`),
`j < i < i₁` (`virtualValue_negThreshold_of_mem`), `i = i₁`
(`virtualValue_negThreshold_end`), `i₁ < i` (`virtualValue_negThreshold_of_gt`); the right
side is evaluated with `simp` and `omega`. -/
theorem virtualValue_negThreshold {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    {j i₁ : ℕ} (hji : j < i₁) (hneg : ∀ h, j ≤ h → h < i₁ → ext (gap w M) h < 0)
    (hend : 0 ≤ ext (gap w M) i₁) (hlast : i₁ + 1 = N → ext (gap w M) i₁ ≤ 0) :
    virtualValue k (fun l : Fin N => negThreshold k w M j i₁ l) w M =
      fun i : Fin N => if (i : ℕ) ≤ j then (1 : ℝ) else 0 := by
  sorry

/-- With a stretch of one edge, the vector at its upper type is `k * g / (w + k * g + extra)`,
`g` minus the gap at the lower type. -/
example (k : ℝ) (w M : Fin N → ℝ) :
    negThreshold k w M 0 1 1 =
      k * (-ext (gap w M) 0) /
        (ext w 1 + k * (-ext (gap w M) 0) + k * max (ext (gap w M) 1) 0) := by
  simp [negThreshold, negFactor]

end FinPartnership

end Auctions
