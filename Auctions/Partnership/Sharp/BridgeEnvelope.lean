/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Sharp.BridgeSlope

/-!
# Integrals of the net share of the mixture of rows

For one side of a finite instance with strictly increasing values `v`, net shares `X` and
utilities `u` that satisfy the incentive constraints, the step function
`FinPartnership.bridgeSlope v X u` integrates to the utilities:

* between two types, `∫ x in v i..v j, bridgeSlope v X u x = u j - u i`
  (`FinPartnership.integral_bridgeSlope_atoms`);
* for nonnegative utilities, from an arbitrary real number `t` to a type,
  `∫ x in t..v i, bridgeSlope v X u x ≤ u i` (`FinPartnership.integral_bridgeSlope_le`).

The second statement says that a primitive of the step function, normalized to vanish at its
lowest point, is at most `u` at every type.
-/

open MeasureTheory

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- The integral over an interval of a function that is constant on the open interval.  No
measurability is needed.

Proof sketch.  `intervalIntegral.integral_of_le hst`, `integral_Ioc_eq_integral_Ioo`,
`setIntegral_congr_fun measurableSet_Ioo hf`, `setIntegral_const`,
`Real.volume_real_Ioo_of_le hst`, `smul_eq_mul`, `mul_comm`. -/
theorem intervalIntegral_eq_of_eqOn_Ioo {f : ℝ → ℝ} {c s t : ℝ} (hst : s ≤ t)
    (hf : ∀ x ∈ Set.Ioo s t, f x = c) : ∫ x in s..t, f x = c * (t - s) := by
  rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hf, setIntegral_const, Real.volume_real_Ioo_of_le hst,
    smul_eq_mul, mul_comm]

/-- The net share of the mixture of rows is interval integrable: it is nondecreasing. -/
theorem intervalIntegrable_bridgeSlope {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) (a b : ℝ) :
    IntervalIntegrable (bridgeSlope v X u) volume a b :=
  (monotone_bridgeSlope hv hIC).intervalIntegrable

/-! ### The three kinds of intervals -/

/-- The integral over an interval between two consecutive types.

Proof sketch.  `intervalIntegral_eq_of_eqOn_Ioo hst`: for `x ∈ Set.Ioo s t`,
`ext v h < x < ext v (h + 1)`, so `bridgeSlope_gap hv hIC hh` applies. -/
theorem integral_bridgeSlope_gap {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) {h : ℕ} (hh : h + 1 < N) {s t : ℝ}
    (hs : ext v h ≤ s) (hst : s ≤ t) (ht : t ≤ ext v (h + 1)) :
    ∫ x in s..t, bridgeSlope v X u x = chordSlope v u h * (t - s) := by
  exact intervalIntegral_eq_of_eqOn_Ioo hst fun x hx =>
    bridgeSlope_gap hv hIC hh (lt_of_le_of_lt hs hx.1) (lt_of_lt_of_le hx.2 ht)

/-- The integral over an interval below the lowest type.

Proof sketch.  `intervalIntegral_eq_of_eqOn_Ioo hst`: for `x ∈ Set.Ioo s t`, `x < ext v 0`, so
`bridgeSlope_below hv X u hN` applies. -/
theorem integral_bridgeSlope_below {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ)
    (hN : 0 < N) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ ext v 0) :
    ∫ x in s..t, bridgeSlope v X u x = min (ext X 0) 0 * (t - s) := by
  exact intervalIntegral_eq_of_eqOn_Ioo hst fun x hx =>
    bridgeSlope_below hv X u hN (lt_of_lt_of_le hx.2 ht)

/-- The integral over an interval above the highest type.

Proof sketch.  `intervalIntegral_eq_of_eqOn_Ioo hst`: for `x ∈ Set.Ioo s t`,
`ext v (N - 1) < x`, so `bridgeSlope_above hv X u hN` applies. -/
theorem integral_bridgeSlope_above {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ)
    (hN : 0 < N) {s t : ℝ} (hs : ext v (N - 1) ≤ s) (hst : s ≤ t) :
    ∫ x in s..t, bridgeSlope v X u x = max (ext X (N - 1)) 0 * (t - s) := by
  exact intervalIntegral_eq_of_eqOn_Ioo hst fun x hx =>
    bridgeSlope_above hv X u hN (lt_of_le_of_lt hs hx.1)

/-! ### From type to type -/

/-- The integral between two consecutive types is the difference of their utilities.

Proof sketch.  `integral_bridgeSlope_gap hv hIC hh le_rfl _ le_rfl` (the order of the two
consecutive values from `hv`, `ext_of_lt`), then `chordSlope_mul hv u hh`. -/
theorem integral_bridgeSlope_succ {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) {h : ℕ} (hh : h + 1 < N) :
    ∫ x in ext v h..ext v (h + 1), bridgeSlope v X u x = ext u (h + 1) - ext u h := by
  have hle : ext v h ≤ ext v (h + 1) := by
    rw [ext_of_lt v (by omega : h < N), ext_of_lt v hh]
    exact hv.monotone (by simp [Fin.le_def])
  rw [integral_bridgeSlope_gap hv hIC hh le_rfl hle le_rfl, chordSlope_mul hv u hh]

/-- The integral between two types is the difference of their utilities.

Proof sketch.  First, by induction on `k`: for `k < N`,
`∫ x in ext v 0..ext v k, bridgeSlope v X u x = ext u k - ext u 0`
(`intervalIntegral.integral_same` at `0`; `intervalIntegral.integral_add_adjacent_intervals`
with `intervalIntegrable_bridgeSlope hv hIC` and `integral_bridgeSlope_succ hv hIC` in the
step).  Then `intervalIntegral.integral_interval_sub_left` with the two integrals from
`ext v 0` to `v i = ext v i` and to `v j = ext v j` (`ext_val`). -/
theorem integral_bridgeSlope_atoms {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) (i j : Fin N) :
    ∫ x in v i..v j, bridgeSlope v X u x = u j - u i := by
  have key : ∀ k, k < N →
      ∫ x in ext v 0..ext v k, bridgeSlope v X u x = ext u k - ext u 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_bridgeSlope hv hIC _ _) (intervalIntegrable_bridgeSlope hv hIC _ _),
        ih (by omega), integral_bridgeSlope_succ hv hIC hk]
      ring
  have hi := key i i.isLt
  have hj := key j j.isLt
  simp only [ext_val] at hi hj
  rw [← intervalIntegral.integral_interval_sub_left (intervalIntegrable_bridgeSlope hv hIC _ _)
    (intervalIntegrable_bridgeSlope hv hIC _ _), hj, hi]
  ring

/-! ### From an arbitrary value to a type -/

/-- From a value between two consecutive types to the upper one, the integral is at most the
utility of the upper type, when the utilities are nonnegative.

Proof sketch.  `integral_bridgeSlope_gap hv hIC hh h1 h2 le_rfl` gives
`c * (ext v (h + 1) - t)` with `c := chordSlope v u h`.  If `c ≤ 0` this is `≤ 0 ≤ ext u (h + 1)`
(`mul_nonpos_of_nonpos_of_nonneg`, `hu`, `ext_of_lt`).  If `0 ≤ c` it is at most
`c * (ext v (h + 1) - ext v h) = ext u (h + 1) - ext u h` (`mul_le_mul_of_nonneg_left`,
`chordSlope_mul hv u hh`) `≤ ext u (h + 1)` (`hu`, `ext_of_lt`). -/
theorem integral_bridgeSlope_gap_le {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) (hu : ∀ i, 0 ≤ u i) {h : ℕ}
    (hh : h + 1 < N) {t : ℝ} (h1 : ext v h ≤ t) (h2 : t ≤ ext v (h + 1)) :
    ∫ x in t..ext v (h + 1), bridgeSlope v X u x ≤ ext u (h + 1) := by
  rw [integral_bridgeSlope_gap hv hIC hh h1 h2 le_rfl]
  have hm := chordSlope_mul hv u hh
  have hu1 : 0 ≤ ext u (h + 1) := by rw [ext_of_lt u hh]; exact hu _
  have hu0 : 0 ≤ ext u h := by rw [ext_of_lt u (by omega)]; exact hu _
  rcases le_total (chordSlope v u h) 0 with hc | hc
  · have := mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.2 h2)
    linarith
  · have : chordSlope v u h * (ext v (h + 1) - t) ≤
        chordSlope v u h * (ext v (h + 1) - ext v h) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    linarith

/-- From every real number there is a type such that the integral from the number to the type
is at most the utility of the type, when the utilities are nonnegative.

Proof sketch.  Position of `t` (`exists_position hv hN t`).  Below the lowest type: the type
`⟨0, hN⟩`, with `integral_bridgeSlope_below hv X u hN ht.le le_rfl`, `min_le_right`,
`mul_nonpos_of_nonpos_of_nonneg` and `hu` (`ext_of_lt`).  Above the highest type: the type
`⟨N - 1, _⟩`; `intervalIntegral.integral_symm` and
`integral_bridgeSlope_above hv X u hN le_rfl ht.le` give `-(max _ 0 * (t - ext v (N - 1))) ≤ 0`.
At a type `v j`: the type `j`, `intervalIntegral.integral_same` and `hu j`.  Strictly between
`h` and `h + 1`: the type `⟨h + 1, hh⟩`, by `integral_bridgeSlope_gap_le` (`ext_of_lt`). -/
theorem exists_integral_bridgeSlope_le {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) (hu : ∀ i, 0 ≤ u i) (hN : 0 < N)
    (t : ℝ) : ∃ j : Fin N, ∫ x in t..v j, bridgeSlope v X u x ≤ u j := by
  rcases exists_position hv hN t with ht | ht | ⟨j, rfl⟩ | ⟨h, hh, h1, h2⟩
  · refine ⟨⟨0, hN⟩, ?_⟩
    rw [← ext_of_lt v hN, integral_bridgeSlope_below hv X u hN ht.le le_rfl]
    have := hu ⟨0, hN⟩
    have : min (ext X 0) 0 * (ext v 0 - t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (by linarith)
    linarith
  · refine ⟨⟨N - 1, by omega⟩, ?_⟩
    rw [← ext_of_lt v (by omega : N - 1 < N), intervalIntegral.integral_symm,
      integral_bridgeSlope_above hv X u hN le_rfl ht.le]
    have := hu ⟨N - 1, by omega⟩
    have : 0 ≤ max (ext X (N - 1)) 0 * (t - ext v (N - 1)) :=
      mul_nonneg (le_max_right _ _) (by linarith)
    linarith
  · exact ⟨j, by simp [hu j]⟩
  · refine ⟨⟨h + 1, hh⟩, ?_⟩
    rw [← ext_of_lt v hh, ← ext_of_lt u hh]
    exact integral_bridgeSlope_gap_le hv hIC hu hh h1.le h2.le

/-- For nonnegative utilities that satisfy the incentive constraints, the integral of the net
share of the mixture of rows from an arbitrary real number to a type is at most the utility of
the type. -/
theorem integral_bridgeSlope_le {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) (hu : ∀ i, 0 ≤ u i) (t : ℝ)
    (i : Fin N) : ∫ x in t..v i, bridgeSlope v X u x ≤ u i := by
  obtain ⟨j, hj⟩ := exists_integral_bridgeSlope_le hv hIC hu i.pos t
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_bridgeSlope hv hIC t (v j))
    (intervalIntegrable_bridgeSlope hv hIC (v j) (v i))
  rw [integral_bridgeSlope_atoms hv hIC j i] at hadd
  linarith

/-! ### Sanity checks -/

/-- Sanity check: with one type, the integral from a value below the type to the type is the
negative part of its net share times the distance. -/
example {v : Fin 1 → ℝ} (hv : StrictMono v) (X u : Fin 1 → ℝ) {t : ℝ} (ht : t ≤ v 0) :
    ∫ x in t..v 0, bridgeSlope v X u x = min (X 0) 0 * (v 0 - t) := by
  have h := integral_bridgeSlope_below hv X u one_pos ht (by simp [ext])
  simpa [ext] using h

end FinPartnership

end Auctions
