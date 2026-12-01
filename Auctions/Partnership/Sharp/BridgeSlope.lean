/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Sharp.BridgeRows

/-!
# The net share of the mixture of rows

For one side of a finite instance with strictly increasing values `v`, net shares `X` and
utilities `u` that satisfy the incentive constraints, `FinPartnership.bridgeSlope v X u t` is the
net share of the mixture of rows given to the value `t`.  It is a step function of `t`:

* `X j` at the type `v j`;
* the slope `chordSlope v u h` of the utilities strictly between the types `h` and `h + 1`;
* `min (X 0) 0` below the lowest type and `max (X (N - 1)) 0` above the highest type.

It is nondecreasing on the whole real line.

## Main statements

* `FinPartnership.sum_rowWeight_le_one`: the row weights add up to at most one.
* `FinPartnership.bridgeSlope_atom`, `FinPartnership.bridgeSlope_gap`,
  `FinPartnership.bridgeSlope_below`, `FinPartnership.bridgeSlope_above`: the four values.
* `FinPartnership.le_bridgeSlope_of_le`, `FinPartnership.bridgeSlope_le_of_le`: comparison with
  the net shares of the types below and above a value.
* `FinPartnership.bridgeSlope_eq_of_forall_notMem_Icc`: the same value at the two ends of an
  interval that contains no type.
* `FinPartnership.monotone_bridgeSlope`.
-/

open Finset

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- The row weights add up to at most one.

Proof sketch.  If `N = 0` the sum is empty.  Otherwise take the position of `t`
(`exists_position hv hN t`) and evaluate `∑ i, rowWeight v X u t i * 1` (`mul_one`) with the
function `fun _ => 1`: `sum_rowWeight_mul_below` and `sum_rowWeight_mul_above` give `1` or `0`
(`split_ifs`, `ext_of_lt`), `sum_rowWeight_mul_atom` gives `1`, and `sum_rowWeight_mul_gap`
gives `(1 - λ) * 1 + λ * 1 = 1` (`ext_of_lt`, `ring`). -/
theorem sum_rowWeight_le_one {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) (t : ℝ) :
    ∑ i, rowWeight v X u t i ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  have key : ∑ i, rowWeight v X u t i = ∑ i, rowWeight v X u t i * (fun _ => (1 : ℝ)) i := by
    simp
  rw [key]
  rcases exists_position hv hN t with ht | ht | ⟨j, rfl⟩ | ⟨h, hh, h1, h2⟩
  · rw [sum_rowWeight_mul_below hv X u _ hN ht]
    split_ifs
    · rw [ext_of_lt _ hN]
    · norm_num
  · rw [sum_rowWeight_mul_above hv X u _ hN ht]
    split_ifs
    · rw [ext_of_lt _ (Nat.sub_lt hN one_pos)]
    · norm_num
  · rw [sum_rowWeight_mul_atom hv X u _ j]
  · rw [sum_rowWeight_mul_gap hv X u _ hh h1 h2, ext_of_lt _ (show h < N by omega),
      ext_of_lt _ hh]
    linarith

/-! ### The four values -/

/-- At a type the net share of the mixture is the net share of the type. -/
theorem bridgeSlope_atom {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) (j : Fin N) :
    bridgeSlope v X u (v j) = X j :=
  sum_rowWeight_mul_atom hv X u X j

/-- Strictly between two consecutive types the net share of the mixture is the slope of the
utilities between them. -/
theorem bridgeSlope_gap {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) {h : ℕ} (hh : h + 1 < N) {t : ℝ}
    (h1 : ext v h < t) (h2 : t < ext v (h + 1)) : bridgeSlope v X u t = chordSlope v u h :=
  (sum_rowWeight_mul_gap hv X u X hh h1 h2).trans (mixWeight_combo hv hIC hh)

/-- Below the lowest type the net share of the mixture is the negative part of the net share of
the lowest type, `min (X 0) 0`.

Proof sketch.  `sum_rowWeight_mul_below hv X u X hN ht` gives
`if ext X 0 ≤ 0 then ext X 0 else 0`; `split_ifs` with `min_eq_left`, `min_eq_right`. -/
theorem bridgeSlope_below {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) (hN : 0 < N)
    {t : ℝ} (ht : t < ext v 0) : bridgeSlope v X u t = min (ext X 0) 0 := by
  rw [bridgeSlope, sum_rowWeight_mul_below hv X u X hN ht]
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

/-- Above the highest type the net share of the mixture is the positive part of the net share
of the highest type, `max (X (N - 1)) 0`.

Proof sketch.  `sum_rowWeight_mul_above hv X u X hN ht` gives
`if 0 ≤ ext X (N - 1) then ext X (N - 1) else 0`; `split_ifs` with `max_eq_left`,
`max_eq_right`. -/
theorem bridgeSlope_above {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) (hN : 0 < N)
    {t : ℝ} (ht : ext v (N - 1) < t) : bridgeSlope v X u t = max (ext X (N - 1)) 0 := by
  rw [bridgeSlope, sum_rowWeight_mul_above hv X u X hN ht]
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_not_ge h)).symm

/-! ### Monotonicity -/

/-- The net share of a type is at most the net share of the mixture at every value above the
type.

Proof sketch.  `hX := monotone_of_ic hv hIC`, `hN : 0 < N` from `i`.  Position of `t`
(`exists_position hv hN t`).  Below the lowest type: impossible, since `ext v 0 ≤ v i ≤ t`
(`ext_of_lt`, `hv.monotone`).  Above the highest: `bridgeSlope_above`, and
`X i ≤ ext X (N - 1) ≤ max _ 0` (`ext_of_lt`, `hX`, `le_max_left`).  At a type `v j`:
`bridgeSlope_atom`, and `v i ≤ v j` gives `i ≤ j` (`hv.le_iff_le`), so `X i ≤ X j`.  Strictly
between `h` and `h + 1`: `bridgeSlope_gap`; `v i ≤ t < ext v (h + 1)` gives `(i : ℕ) ≤ h`
(`apply_lt_ext_iff hv`), so `X i ≤ ext X h` (`ext_of_lt`, `hX`) `≤ chordSlope v u h`
(`chordSlope_mem hv hIC hh`). -/
theorem le_bridgeSlope_of_le {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) {i : Fin N} {t : ℝ} (hit : v i ≤ t) :
    X i ≤ bridgeSlope v X u t := by
  have hX := monotone_of_ic hv hIC
  have hN : 0 < N := i.pos
  rcases exists_position hv hN t with ht | ht | ⟨j, rfl⟩ | ⟨h, hh, h1, h2⟩
  · exfalso
    rw [ext_of_lt v hN] at ht
    have := hv.monotone (show (⟨0, hN⟩ : Fin N) ≤ i from Fin.le_def.2 (Nat.zero_le _))
    linarith
  · rw [bridgeSlope_above hv X u hN ht, ext_of_lt X (Nat.sub_lt hN one_pos)]
    have hi := i.2
    exact (hX (Fin.le_def.2 (by dsimp only; omega))).trans (le_max_left _ _)
  · rw [bridgeSlope_atom hv X u j]
    exact hX (hv.le_iff_le.1 hit)
  · rw [bridgeSlope_gap hv hIC hh h1 h2]
    have hi : (i : ℕ) < h + 1 := (apply_lt_ext_iff hv hh i).1 (lt_of_le_of_lt hit h2)
    refine le_trans ?_ (chordSlope_mem hv hIC hh).1
    rw [ext_of_lt X (show h < N by omega)]
    exact hX (Fin.le_def.2 (by dsimp only; omega))

/-- The net share of the mixture at a value is at most the net share of every type above the
value.

Proof sketch.  Mirror image of `le_bridgeSlope_of_le`: below the lowest type
`min (ext X 0) 0 ≤ ext X 0 ≤ X i`; above the highest type is impossible; at a type `v j`,
`j ≤ i`; strictly between `h` and `h + 1`, `ext v h < t ≤ v i` gives `h + 1 ≤ (i : ℕ)`
(`ext_lt_apply_iff hv`), so `chordSlope v u h ≤ ext X (h + 1) ≤ X i`. -/
theorem bridgeSlope_le_of_le {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) {i : Fin N} {t : ℝ} (hti : t ≤ v i) :
    bridgeSlope v X u t ≤ X i := by
  have hX := monotone_of_ic hv hIC
  have hN : 0 < N := i.pos
  rcases exists_position hv hN t with ht | ht | ⟨j, rfl⟩ | ⟨h, hh, h1, h2⟩
  · rw [bridgeSlope_below hv X u hN ht, ext_of_lt X hN]
    exact (min_le_left _ _).trans (hX (Fin.le_def.2 (Nat.zero_le _)))
  · exfalso
    rw [ext_of_lt v (Nat.sub_lt hN one_pos)] at ht
    have hi := i.2
    have := hv.monotone
      (show i ≤ (⟨N - 1, Nat.sub_lt hN one_pos⟩ : Fin N) from Fin.le_def.2 (by dsimp only; omega))
    linarith
  · rw [bridgeSlope_atom hv X u j]
    exact hX (hv.le_iff_le.1 hti)
  · rw [bridgeSlope_gap hv hIC hh h1 h2]
    have hi : h < (i : ℕ) := (ext_lt_apply_iff hv (show h < N by omega) i).1 (lt_of_lt_of_le h1 hti)
    refine (chordSlope_mem hv hIC hh).2.trans ?_
    rw [ext_of_lt X hh]
    exact hX (Fin.le_def.2 (by dsimp only; omega))

/-- The net share of the mixture of rows takes the same value at the two ends of an interval
`[s, t]` that contains no type. -/
theorem bridgeSlope_eq_of_forall_notMem_Icc {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) {s t : ℝ} (hst : s ≤ t)
    (hno : ∀ i, v i ∉ Set.Icc s t) : bridgeSlope v X u s = bridgeSlope v X u t := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [bridgeSlope]
  rcases exists_position hv hN s with hs | hs | ⟨j, hj⟩ | ⟨h, hh, h1, h2⟩
  · have ht : t < ext v 0 := by
      by_contra hc
      rw [ext_of_lt v hN] at hs hc
      exact hno ⟨0, hN⟩ ⟨hs.le, not_lt.1 hc⟩
    rw [bridgeSlope_below hv X u hN hs, bridgeSlope_below hv X u hN ht]
  · rw [bridgeSlope_above hv X u hN hs, bridgeSlope_above hv X u hN (hs.trans_le hst)]
  · exact absurd ⟨hj.le, hj ▸ hst⟩ (hno j)
  · have ht : t < ext v (h + 1) := by
      by_contra hc
      rw [ext_of_lt v hh] at h2 hc
      exact hno ⟨h + 1, hh⟩ ⟨h2.le, not_lt.1 hc⟩
    rw [bridgeSlope_gap hv hIC hh h1 h2, bridgeSlope_gap hv hIC hh (h1.trans_le hst) ht]

/-- The net share of the mixture of rows is a nondecreasing function of the value. -/
theorem monotone_bridgeSlope {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) : Monotone (bridgeSlope v X u) := by
  intro s t hst
  by_cases hex : ∃ i, v i ∈ Set.Icc s t
  · obtain ⟨i, hi⟩ := hex
    exact (bridgeSlope_le_of_le hv hIC hi.1).trans (le_bridgeSlope_of_le hv hIC hi.2)
  · exact (bridgeSlope_eq_of_forall_notMem_Icc hv hIC hst (not_exists.1 hex)).le

/-! ### Sanity checks -/

/-- Sanity check: with one type of net share `0`, the net share of the mixture is `0`
everywhere below the type. -/
example {v : Fin 1 → ℝ} (hv : StrictMono v) (u : Fin 1 → ℝ) {t : ℝ} (ht : t < v 0) :
    bridgeSlope v (fun _ => 0) u t = 0 := by
  rw [bridgeSlope_below hv _ u one_pos (by simpa [ext] using ht)]
  simp [ext]

end FinPartnership

end Auctions
