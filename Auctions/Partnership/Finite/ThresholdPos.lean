/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.VirtualMap

/-!
# The threshold vector at a positive crossing

Fix a threshold `j` whose gap is positive, and let `i₀ ≤ j` be the start of the maximal stretch
of positive gaps ending at `j`.  `posThreshold k w M i₀ j` is the vector of formula (24), written
on natural indices: `0` below `i₀`, `1` above `j`, and on the stretch the product over
`h ∈ [i, j]` of the factors `k * D_h / (w_h + k * D_h + extra)`, where `D = gap w M` and the
extra weight `k * (D_{i₀ - 1})⁻` is present at `h = i₀` only.

The main statement `virtualValue_posThreshold` says that the virtual values of this vector are
the indicator of the types above `j`.  It is checked type by type: below the stretch, at its
start, inside it, and above the threshold.  Indices are natural numbers throughout; the
hypotheses on the gaps are stated for `ext (gap w M)`.
-/

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- The factor of formula (24) at the type `h`, for a stretch that starts at `i₀`. -/
noncomputable def posFactor (k : ℝ) (w M : Fin N → ℝ) (i₀ h : ℕ) : ℝ :=
  k * ext (gap w M) h /
    (ext w h + k * ext (gap w M) h +
      if h = i₀ then k * max (-ext (gap w M) (i₀ - 1)) 0 else 0)

/-- The threshold vector of formula (24) on natural indices: `0` below `i₀`, `1` above `j`, and
the product of the factors over `[i, j]` in between. -/
noncomputable def posThreshold (k : ℝ) (w M : Fin N → ℝ) (i₀ j i : ℕ) : ℝ :=
  if i < i₀ then 0 else if j < i then 1 else ∏ h ∈ Finset.Icc i j, posFactor k w M i₀ h

theorem posThreshold_of_lt (k : ℝ) (w M : Fin N → ℝ) {i₀ i : ℕ} (j : ℕ) (h : i < i₀) :
    posThreshold k w M i₀ j i = 0 := by
  simp [posThreshold, h]

theorem posThreshold_of_gt (k : ℝ) (w M : Fin N → ℝ) {i₀ j i : ℕ} (h₀ : i₀ ≤ j) (h : j < i) :
    posThreshold k w M i₀ j i = 1 := by
  have h1 : ¬ i < i₀ := by omega
  simp [posThreshold, h, h1]

/-- On the stretch the threshold vector is its factor times its value at the next type.

Proof sketch.  Unfold `posThreshold` at `i` (neither `i < i₀` nor `j < i`).  If `i = j` the
product is over `Finset.Icc j j = {j}` (`Finset.Icc_self`, `Finset.prod_singleton`) and the
value at `j + 1` is `1` (`posThreshold_of_gt`).  If `i < j` the value at `i + 1` is the product
over `Finset.Icc (i + 1) j`, and `Finset.Icc i j = insert i (Finset.Icc (i + 1) j)`
(`Finset.prod_Ioc_mul_eq_prod_Icc` with `Finset.Icc_add_one_left_eq_Ioc`, or
`Finset.Icc_eq_cons_Ioc` with `Finset.prod_cons`). -/
theorem posThreshold_eq_mul (k : ℝ) (w M : Fin N → ℝ) {i₀ j i : ℕ} (h₀ : i₀ ≤ i) (hj : i ≤ j) :
    posThreshold k w M i₀ j i = posFactor k w M i₀ i * posThreshold k w M i₀ j (i + 1) := by
  sorry

/-- Formula (24) in terms of the indices of `Fin N`.

Proof sketch.  `Fin.lt_def` turns the two conditions into conditions on values.  For the
product, `Fin.map_valEmbedding_Icc` and `Finset.prod_map` give
`∏ h ∈ Finset.Icc (i : ℕ) j, g h = ∏ h ∈ Finset.Icc i j, g h` for `g : ℕ → ℝ`; each factor is
`posFactor k w M i₀ h` after `ext_val` and `Fin.ext_iff` (for `h = i₀`). -/
theorem posThreshold_eq (k : ℝ) (w M : Fin N → ℝ) (i₀ j i : Fin N) :
    posThreshold k w M i₀ j i = if i < i₀ then 0 else if j < i then 1 else
      ∏ h ∈ Finset.Icc i j, k * gap w M h /
        (w h + k * gap w M h + if h = i₀ then k * max (-ext (gap w M) (i₀ - 1)) 0 else 0) := by
  sorry

/-- Below the stretch the virtual value of the threshold vector is zero.

Proof sketch.  Unfold `virtualValue`.  The value at `i` and at `i - 1` is `0`
(`posThreshold_of_lt`, `ext_restrict`), so the second bracket vanishes.  In the first bracket
the value at `i + 1` is `0` unless `i + 1 = i₀`, and then `max (gap w M i) 0 = 0` by `hstart`
(`ext_val`, `max_eq_right`). -/
theorem virtualValue_posThreshold_of_lt {k : ℝ} {w M : Fin N → ℝ} {i₀ j : ℕ}
    (hstart : ∀ h, h + 1 = i₀ → ext (gap w M) h ≤ 0) (i : Fin N) (hi : (i : ℕ) < i₀) :
    virtualValue k (fun l : Fin N => posThreshold k w M i₀ j l) w M i = 0 := by
  sorry

/-- Above the threshold the virtual value of the threshold vector is one.

Proof sketch.  Unfold `virtualValue`.  The value at `i` and at `i + 1` (if `i + 1 < N`) is `1`
(`posThreshold_of_gt`, `ext_restrict`), so the first bracket vanishes.  In the second bracket
the value at `i - 1` is `1` unless `i - 1 = j`, and then `max (-ext (gap w M) j) 0 = 0` because
`0 < ext (gap w M) j` (`hpos j hij le_rfl`). -/
theorem virtualValue_posThreshold_of_gt {k : ℝ} {w M : Fin N → ℝ} {i₀ j : ℕ} (hij : i₀ ≤ j)
    (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < ext (gap w M) h) (i : Fin N) (hi : j < (i : ℕ)) :
    virtualValue k (fun l : Fin N => posThreshold k w M i₀ j l) w M i = 1 := by
  sorry

/-- Strictly inside the stretch the virtual value of the threshold vector is zero.

Proof sketch.  Here `0 < i`, `i + 1 < N`, `0 < gap w M i` and `0 < ext (gap w M) (i - 1)`
(`hpos`), so the second bracket of `virtualValue` vanishes and the first is
`gap w M i * (u (i + 1) - u i)` with `u = posThreshold k w M i₀ j` (`ext_restrict`,
`max_eq_left`).  By `posThreshold_eq_mul`, `u i = r * u (i + 1)` with
`r = k * D / (w i + k * D + 0)`, `D = gap w M i` (`posFactor`, `ext_val`, `i ≠ i₀`).  Then
`u i - k / w i * (D * (u (i + 1) - u i)) = 0` by `field_simp` and `ring`
(`w i + k * D > 0`). -/
theorem virtualValue_posThreshold_of_mem {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) {i₀ j : ℕ} (hjN : j + 1 < N)
    (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < ext (gap w M) h) (i : Fin N) (hi₀ : i₀ < (i : ℕ))
    (hi : (i : ℕ) ≤ j) :
    virtualValue k (fun l : Fin N => posThreshold k w M i₀ j l) w M i = 0 := by
  sorry

/-- At the start of the stretch the virtual value of the threshold vector is zero.

Proof sketch.  Here `i + 1 < N` and `0 < gap w M i`; the value at `i - 1` (if `0 < i`) is `0`
(`posThreshold_of_lt`).  With `u = posThreshold k w M i₀ j`, `D = gap w M i` and
`e = if 0 < i then k * max (-ext (gap w M) (i - 1)) 0 else 0`, `mul_virtualValue` gives
`w i * α i = (w i + k * D + e) * u i - k * D * u (i + 1)`.  By `posThreshold_eq_mul`,
`u i = k * D / (w i + k * D + k * max (-ext (gap w M) (i₀ - 1)) 0) * u (i + 1)`.  If `0 < i` the
extra weights agree; if `i = 0` then `i₀ - 1 = 0` and `max (-D) 0 = 0`, so both are zero.  The
denominator is positive (`hk`, `hw`, `le_max_right`); conclude with `field_simp` and `ring`,
and cancel `w i ≠ 0`. -/
theorem virtualValue_posThreshold_start {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) {i₀ j : ℕ} (hij : i₀ ≤ j) (hjN : j + 1 < N)
    (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < ext (gap w M) h) (i : Fin N) (hi : (i : ℕ) = i₀) :
    virtualValue k (fun l : Fin N => posThreshold k w M i₀ j l) w M i = 0 := by
  sorry

/-- The virtual values of the threshold vector of formula (24) are the indicator of the types
above `j`: here `0 < gap` on the stretch `[i₀, j]`, the gap just below `i₀` (if any) is
nonpositive, and `j` is not the last type.

Proof sketch.  `funext i` and four cases: `i < i₀` (`virtualValue_posThreshold_of_lt`),
`i = i₀` (`virtualValue_posThreshold_start`), `i₀ < i ≤ j`
(`virtualValue_posThreshold_of_mem`), `j < i` (`virtualValue_posThreshold_of_gt`); the
right side is evaluated with `if_pos`/`if_neg` or `simp` and `omega`. -/
theorem virtualValue_posThreshold {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    {i₀ j : ℕ} (hij : i₀ ≤ j) (hjN : j + 1 < N)
    (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < ext (gap w M) h)
    (hstart : ∀ h, h + 1 = i₀ → ext (gap w M) h ≤ 0) :
    virtualValue k (fun l : Fin N => posThreshold k w M i₀ j l) w M =
      fun i : Fin N => if j < (i : ℕ) then (1 : ℝ) else 0 := by
  sorry

/-- The index `i₀ - 1` in the extra weight is a natural number (truncated subtraction). -/
example (f : Fin N → ℝ) (i₀ : Fin N) : ext f (i₀ - 1) = ext f ((i₀ : ℕ) - 1) :=
  rfl

/-- With a stretch of one type that is the first type, the threshold vector at that type is
`k * D / (w + k * D)`, `D` the gap at the first type. -/
example (k : ℝ) (w M : Fin N → ℝ) :
    posThreshold k w M 0 0 0 =
      k * ext (gap w M) 0 / (ext w 0 + k * ext (gap w M) 0 + k * max (-ext (gap w M) 0) 0) := by
  simp [posThreshold, posFactor]

end FinPartnership

end Auctions
