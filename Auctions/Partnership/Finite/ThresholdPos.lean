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
the indicator of the types above `j`.  It is checked type by type: below the stretch, on the
stretch (where the factor is the share of the upper neighbour in formula (17),
`posFactor_eq_weights`), and above the threshold.  Indices are natural numbers throughout; the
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

/-- On the stretch the threshold vector is its factor times its value at the next type. -/
theorem posThreshold_eq_mul (k : ℝ) (w M : Fin N → ℝ) {i₀ j i : ℕ} (h₀ : i₀ ≤ i) (hj : i ≤ j) :
    posThreshold k w M i₀ j i = posFactor k w M i₀ i * posThreshold k w M i₀ j (i + 1) := by
  have h1 : ¬ i < i₀ := by omega
  have h2 : ¬ j < i := by omega
  have h3 : ¬ i + 1 < i₀ := by omega
  have hu : posThreshold k w M i₀ j (i + 1) = ∏ h ∈ Finset.Ioc i j, posFactor k w M i₀ h := by
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · simp [posThreshold, h3]
    · have h4 : ¬ j < i + 1 := by omega
      simp only [posThreshold, h3, h4, ↓reduceIte]
      rw [Finset.Icc_add_one_left_eq_Ioc]
  rw [hu, Finset.mul_prod_Ioc_eq_prod_Icc hj]
  simp only [posThreshold, h1, h2, ↓reduceIte]

/-- Formula (24) in terms of the indices of `Fin N`. -/
theorem posThreshold_eq (k : ℝ) (w M : Fin N → ℝ) (i₀ j i : Fin N) :
    posThreshold k w M i₀ j i = if i < i₀ then 0 else if j < i then 1 else
      ∏ h ∈ Finset.Icc i j, k * gap w M h /
        (w h + k * gap w M h + if h = i₀ then k * max (-ext (gap w M) (i₀ - 1)) 0 else 0) := by
  have hprod : ∏ h ∈ Finset.Icc i j, k * gap w M h /
      (w h + k * gap w M h + if h = i₀ then k * max (-ext (gap w M) (i₀ - 1)) 0 else 0) =
      ∏ h ∈ Finset.Icc (i : ℕ) j, posFactor k w M i₀ h := by
    rw [← prod_Icc_fin (posFactor k w M i₀) i j]
    refine Finset.prod_congr rfl fun h _ => ?_
    simp only [posFactor, ext_val, Fin.ext_iff]
  rw [hprod]
  simp only [posThreshold, Fin.lt_def]

/-- Below the stretch the virtual value of the threshold vector is zero: the vector vanishes at
the type and at its neighbours, except at the upper neighbour `i₀`, whose weight is zero. -/
theorem virtualValue_posThreshold_of_lt {k : ℝ} {w M : Fin N → ℝ} {i₀ j : ℕ}
    (hstart : ∀ h, h + 1 = i₀ → ext (gap w M) h ≤ 0) (i : Fin N) (hi : (i : ℕ) < i₀) :
    virtualValue k (fun l : Fin N => posThreshold k w M i₀ j l) w M i = 0 := by
  have h0 : posThreshold k w M i₀ j i = 0 := posThreshold_of_lt k w M j hi
  refine (virtualValue_restrict_eq_self (posThreshold k w M i₀ j) i ?_ ?_).trans h0
  · rcases Nat.lt_or_ge ((i : ℕ) + 1) i₀ with h1 | h1
    · rw [posThreshold_of_lt k w M j h1, h0, sub_zero, mul_zero]
    · have hg : gap w M i ≤ 0 := by
        have h := hstart i (by omega)
        rwa [ext_val] at h
      rw [upWeight_of_gap_nonpos k hg, zero_mul]
  · rw [h0, posThreshold_of_lt k w M j (by omega : (i : ℕ) - 1 < i₀), sub_zero, mul_zero]

/-- Above the threshold the virtual value of the threshold vector is one: the vector is one at
the type and at its neighbours, except at the lower neighbour `j`, whose weight is zero. -/
theorem virtualValue_posThreshold_of_gt {k : ℝ} {w M : Fin N → ℝ} {i₀ j : ℕ} (hij : i₀ ≤ j)
    (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < ext (gap w M) h) (i : Fin N) (hi : j < (i : ℕ)) :
    virtualValue k (fun l : Fin N => posThreshold k w M i₀ j l) w M i = 1 := by
  have h1 : posThreshold k w M i₀ j i = 1 := posThreshold_of_gt k w M hij hi
  refine (virtualValue_restrict_eq_self (posThreshold k w M i₀ j) i ?_ ?_).trans h1
  · rw [posThreshold_of_gt k w M hij (by omega : j < (i : ℕ) + 1), h1, sub_self, mul_zero]
  · rcases Nat.lt_or_ge j ((i : ℕ) - 1) with h2 | h2
    · rw [posThreshold_of_gt k w M hij h2, h1, sub_self, mul_zero]
    · have hg : 0 ≤ ext (gap w M) ((i : ℕ) - 1) := by
        have hji : (i : ℕ) - 1 = j := by omega
        rw [hji]
        exact (hpos j hij le_rfl).le
      rw [downWeight_of_ext_nonneg k hg, zero_mul]

/-- On the stretch the lower weight of a type is the extra weight of its factor: the negative
part of the gap just below `i₀` at the start of the stretch, and zero elsewhere. -/
theorem downWeight_eq_of_mem_stretch {k : ℝ} {w M : Fin N → ℝ} {i₀ j : ℕ}
    (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < ext (gap w M) h) (i : Fin N) (hi₀ : i₀ ≤ (i : ℕ))
    (hi : (i : ℕ) ≤ j) :
    downWeight k w M i = if (i : ℕ) = i₀ then k * max (-ext (gap w M) (i₀ - 1)) 0 else 0 := by
  split_ifs with h
  · rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · have hg : 0 ≤ ext (gap w M) (i₀ - 1) := by
        have h' := (hpos (i : ℕ) hi₀ hi).le
        rwa [show i₀ - 1 = (i : ℕ) by omega]
      rw [downWeight_of_first k w M h0, max_eq_right (neg_nonpos.mpr hg), mul_zero]
    · unfold downWeight
      rw [ite_eq_left h0, h]
  · exact downWeight_of_ext_nonneg k (hpos _ (by omega) (by omega)).le

/-- On the stretch the factor of formula (24) is the share `c i / (w i + c i + d i)` of the
upper neighbour in formula (17). -/
theorem posFactor_eq_weights {k : ℝ} {w M : Fin N → ℝ} {i₀ j : ℕ} (hjN : j + 1 < N)
    (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < ext (gap w M) h) (i : Fin N) (hi₀ : i₀ ≤ (i : ℕ))
    (hi : (i : ℕ) ≤ j) :
    posFactor k w M i₀ i =
      upWeight k w M i / (w i + upWeight k w M i + downWeight k w M i) := by
  have hg : 0 < gap w M i := by
    have h := hpos i hi₀ hi
    rwa [ext_val] at h
  rw [upWeight_of_gap_nonneg k (by omega) hg.le, downWeight_eq_of_mem_stretch hpos i hi₀ hi]
  simp only [posFactor, ext_val]

/-- On the stretch (its start included) the virtual value of the threshold vector is zero. -/
theorem virtualValue_posThreshold_of_mem_stretch {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) {i₀ j : ℕ} (hjN : j + 1 < N)
    (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < ext (gap w M) h) (i : Fin N) (hi₀ : i₀ ≤ (i : ℕ))
    (hi : (i : ℕ) ≤ j) :
    virtualValue k (fun l : Fin N => posThreshold k w M i₀ j l) w M i = 0 := by
  refine virtualValue_restrict_eq_zero_of_up hk (posThreshold k w M i₀ j) (hw i) ?_ ?_
  · rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · rw [downWeight_of_first k w M h0, zero_mul]
    · rcases Nat.eq_or_lt_of_le hi₀ with h1 | h1
      · rw [posThreshold_of_lt k w M j (by omega : (i : ℕ) - 1 < i₀), mul_zero]
      · rw [downWeight_of_ext_nonneg k (hpos _ (by omega) (by omega)).le, zero_mul]
  · rw [← posFactor_eq_weights hjN hpos i hi₀ hi]
    exact posThreshold_eq_mul k w M hi₀ hi

/-- Strictly inside the stretch the virtual value of the threshold vector is zero. -/
theorem virtualValue_posThreshold_of_mem {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) {i₀ j : ℕ} (hjN : j + 1 < N)
    (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < ext (gap w M) h) (i : Fin N) (hi₀ : i₀ < (i : ℕ))
    (hi : (i : ℕ) ≤ j) :
    virtualValue k (fun l : Fin N => posThreshold k w M i₀ j l) w M i = 0 :=
  virtualValue_posThreshold_of_mem_stretch hk hw hjN hpos i hi₀.le hi

/-- At the start of the stretch the virtual value of the threshold vector is zero. -/
theorem virtualValue_posThreshold_start {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) {i₀ j : ℕ} (hij : i₀ ≤ j) (hjN : j + 1 < N)
    (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < ext (gap w M) h) (i : Fin N) (hi : (i : ℕ) = i₀) :
    virtualValue k (fun l : Fin N => posThreshold k w M i₀ j l) w M i = 0 :=
  virtualValue_posThreshold_of_mem_stretch hk hw hjN hpos i hi.ge (hi.le.trans hij)

/-- The virtual values of the threshold vector of formula (24) are the indicator of the types
above `j`: here `0 < gap` on the stretch `[i₀, j]`, the gap just below `i₀` (if any) is
nonpositive, and `j` is not the last type. -/
theorem virtualValue_posThreshold {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    {i₀ j : ℕ} (hij : i₀ ≤ j) (hjN : j + 1 < N)
    (hpos : ∀ h, i₀ ≤ h → h ≤ j → 0 < ext (gap w M) h)
    (hstart : ∀ h, h + 1 = i₀ → ext (gap w M) h ≤ 0) :
    virtualValue k (fun l : Fin N => posThreshold k w M i₀ j l) w M =
      fun i : Fin N => if j < (i : ℕ) then (1 : ℝ) else 0 := by
  funext i
  show _ = if j < (i : ℕ) then (1 : ℝ) else 0
  rcases Nat.lt_or_ge (i : ℕ) i₀ with h1 | h1
  · rw [virtualValue_posThreshold_of_lt hstart i h1, ite_eq_right (by omega)]
  · rcases Nat.lt_or_ge j (i : ℕ) with h2 | h2
    · rw [virtualValue_posThreshold_of_gt hij hpos i h2, ite_eq_left h2]
    · rw [virtualValue_posThreshold_of_mem_stretch hk hw hjN hpos i h1 h2,
        ite_eq_right (by omega)]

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
