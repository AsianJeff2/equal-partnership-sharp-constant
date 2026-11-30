/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.FineScheme
import Auctions.HalfEfficiency.Certificate.CumCost

/-!
# The fine seller

The increments `fineMass α c T Θ` of the fine scheme
(`Auctions.HalfEfficiency.Certificate.FineScheme`) are the masses of a seller on `ℕ`:
`fineMass 0 = c` and `fineMass (j + 1) = fineCum (j + 1) - fineCum j`.  Under
`IsFineCost c T Θ` and `α > 0` this seller has nonnegative masses with finite support, its
cumulative virtual cost of the sellers up to the index `j` (`cumCost … (j + 1)`) is
`Θ (fineCum j) + fineDefect j (fineCum j)` (`Discrete.cumCost_fineMass`), so the vertices of
its cost polygon lie on or above the graph of `Θ`, and:

* it is weakly regular at `α` (`Discrete.isWeaklyRegular_fineMass`), by the convexity of `Θ`;
* the cost of its threshold rows dominates `Θ` (`Discrete.le_rowCost_fineMass`).
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {α c T : ℝ} {Θ : ℝ → ℝ} {j k : ℕ} {m : ℝ}

/-- The masses of the fine seller: the increments of the fine scheme. -/
noncomputable def fineMass (α c T : ℝ) (Θ : ℝ → ℝ) : ℕ → ℝ
  | 0 => c
  | j + 1 => fineCum α c T Θ (j + 1) - fineCum α c T Θ j

@[simp] theorem fineMass_zero (α c T : ℝ) (Θ : ℝ → ℝ) : fineMass α c T Θ 0 = c :=
  rfl

theorem fineMass_succ (α c T : ℝ) (Θ : ℝ → ℝ) (j : ℕ) :
    fineMass α c T Θ (j + 1) = fineCum α c T Θ (j + 1) - fineCum α c T Θ j :=
  rfl

/-- The cumulative masses of the fine seller are the values of the fine scheme. -/
theorem cum_fineMass (α c T : ℝ) (Θ : ℝ → ℝ) (j : ℕ) :
    cum (fineMass α c T Θ) (j + 1) = fineCum α c T Θ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [cum_succ, ih, fineMass_succ]
    ring

theorem cumArea_fineMass (α c T : ℝ) (Θ : ℝ → ℝ) (j : ℕ) :
    cumArea (fineMass α c T Θ) j = fineArea α c T Θ j :=
  sum_congr rfl fun i _ => cum_fineMass α c T Θ i

theorem fineMass_nonneg (h : IsFineCost c T Θ) (hα : 0 < α) : ∀ j, 0 ≤ fineMass α c T Θ j
  | 0 => h.pos.le
  | j + 1 => sub_nonneg.2 (fineCum_mono h hα (Nat.le_succ j))

theorem cum_fineMass_le (h : IsFineCost c T Θ) (hα : 0 < α) (k : ℕ) :
    cum (fineMass α c T Θ) k ≤ T := by
  rcases k with _ | k
  · simpa using h.pos.le.trans h.le
  · rw [cum_fineMass]
    exact fineCum_le h hα k

/-- The fine seller has finite support. -/
theorem exists_fineMass_eq_zero (h : IsFineCost c T Θ) (hα : 0 < α) :
    ∃ J, ∀ s, J < s → fineMass α c T Θ s = 0 := by
  obtain ⟨J, hJ⟩ := exists_fineCum_eq h hα
  refine ⟨J, fun s hs => ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  change fineCum α c T Θ (s + 1) - fineCum α c T Θ s = 0
  rw [fineCum_eq_of_le h hα hJ (by omega), fineCum_eq_of_le h hα hJ (by omega), sub_self]

/-- The cumulative virtual cost of the sellers of the fine seller up to the index `j`: the cost
function at the vertex `j` plus the defect of the scheme there. -/
theorem cumCost_fineMass (α c T : ℝ) (Θ : ℝ → ℝ) (j : ℕ) :
    cumCost α (fineMass α c T Θ) (j + 1)
      = Θ (fineCum α c T Θ j) + fineDefect α c T Θ j (fineCum α c T Θ j) := by
  rw [cumCost_succ_eq, cum_fineMass, cumArea_fineMass, fineDefect]
  ring

/-- The virtual cost times the mass of the fine seller at the index `j + 1`, as the increment
of the cumulative virtual cost. -/
theorem costMass_fineMass_succ (α c T : ℝ) (Θ : ℝ → ℝ) (j : ℕ) :
    costMass α (fineMass α c T Θ) (j + 1)
      = Θ (fineCum α c T Θ (j + 1)) + fineDefect α c T Θ (j + 1) (fineCum α c T Θ (j + 1))
        - (Θ (fineCum α c T Θ j) + fineDefect α c T Θ j (fineCum α c T Θ j)) := by
  have e := cumCost_succ α (fineMass α c T Θ) (j + 1)
  rw [cumCost_fineMass, cumCost_fineMass] at e
  linarith

/-- Below a vertex that has not reached `T`, and one step beyond it, the fine seller has no
hole.

Proof sketch: `fineMass 0 = c > 0`.  For `s = s' + 1 ≤ k + 1`, `fineCum s' ≤ fineCum k < T`
(`fineCum_mono`), so `fineCum s' < fineCum (s' + 1)` by `fineCum_lt_succ`; `fineMass_succ`. -/
theorem fineMass_pos_of_lt (h : IsFineCost c T Θ) (hα : 0 < α) (hk : fineCum α c T Θ k < T) :
    ∀ s ≤ k + 1, 0 < fineMass α c T Θ s := by
  intro s hs
  rcases s with _ | s
  · exact h.pos
  · rw [fineMass_succ, sub_pos]
    exact fineCum_lt_succ h hα ((fineCum_mono h hα (by omega : s ≤ k)).trans_lt hk)

/-- The chord inequality behind weak regularity: for a function `Θ` convex on `[0, T]` and
points `0 ≤ a < b < d ≤ T`, the slope of `Θ` from `a` to `b` is at most the slope from `b` to
the point `(d, Θ d + δ)` with `δ ≥ 0`, in cross-multiplied form. -/
theorem convex_chord_step {a b d δ : ℝ} (hΘ : ConvexOn ℝ (Set.Icc 0 T) Θ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hd : d ≤ T) (hδ : 0 ≤ δ) :
    (Θ b - Θ a) * (d - b) ≤ (Θ d + δ - Θ b) * (b - a) := by
  have hs := hΘ.slope_mono_adjacent (x := a) (y := b) (z := d) ⟨ha, by linarith⟩
    ⟨by linarith, hd⟩ hab hbd
  rw [div_le_div_iff₀ (sub_pos.2 hab) (sub_pos.2 hbd)] at hs
  nlinarith [mul_nonneg hδ (sub_pos.2 hab).le]

/-- **The fine seller is weakly regular.**

At the index `0` the left side of the cross-multiplied inequality vanishes.  At an index
`j + 1` with `fineCum (j + 1) = T` the next mass vanishes.  Otherwise the three vertices
`fineCum j < fineCum (j + 1) < fineCum (j + 2)` are distinct, the defects at the first two
vanish, and the claim is `convex_chord_step` with the defect at the third as `δ`. -/
theorem isWeaklyRegular_fineMass (h : IsFineCost c T Θ) (hα : 0 < α) :
    IsWeaklyRegular α (fineMass α c T Θ) := by
  rw [isWeaklyRegular_iff]
  intro s
  rcases s with _ | j
  · rw [costMass_zero, zero_mul]
    exact mul_nonneg (costMass_nonneg hα.le (fineMass_nonneg h hα) _) (fineMass_nonneg h hα _)
  · rcases (fineCum_le h hα (j + 1)).eq_or_lt with hT | hlt
    · have h0 : fineMass α c T Θ (j + 1 + 1) = 0 := by
        rw [fineMass_succ, fineCum_eq_of_le h hα hT (Nat.le_succ _), hT, sub_self]
      rw [h0, mul_zero]
      exact mul_nonneg (costMass_nonneg hα.le (fineMass_nonneg h hα) _)
        (fineMass_nonneg h hα _)
    · have hlt0 : fineCum α c T Θ j < T := (fineCum_mono h hα (Nat.le_succ j)).trans_lt hlt
      have hstep := convex_chord_step h.convexOn (h.pos.le.trans (le_fineCum h hα j))
        (fineCum_lt_succ h hα hlt0) (fineCum_lt_succ h hα hlt) (fineCum_le h hα (j + 1 + 1))
        (fineDefect_fineCum_nonneg h hα (j + 1 + 1))
      rw [costMass_fineMass_succ, costMass_fineMass_succ, fineDefect_fineCum_eq_zero h hα hlt0,
        fineDefect_fineCum_eq_zero h hα hlt, fineMass_succ, fineMass_succ]
      linarith

/-- The convexity step for the row cost: on the piece between the vertices `k` and `k + 1`,
the chord of the fine seller's cost polygon lies above `Θ`.

Proof sketch: `fineCum k < T`, so `fineCum k < fineCum (k + 1)` (`fineCum_lt_succ`) and
`fineMass (k + 1) > 0`.  With `θ = (m - fineCum k) / (fineCum (k + 1) - fineCum k) ∈ (0, 1]`
the threshold row at `k + 1` equals `θ` (`thresholdRow`, `cum_fineMass`, `max_eq_right`,
`min_eq_right`).  By `costMass_fineMass_succ`, `fineDefect_fineCum_eq_zero` at `k` and
`fineDefect_fineCum_nonneg` at `k + 1`,
`costMass α (fineMass …) (k + 1) ≥ Θ (fineCum (k + 1)) - Θ (fineCum k)`.  Finally
`m = (1 - θ) * fineCum k + θ * fineCum (k + 1)` and the convexity inequality `h.convexOn.2`
give `Θ m ≤ (1 - θ) * Θ (fineCum k) + θ * Θ (fineCum (k + 1))`. -/
theorem le_rowCost_fineMass_step (h : IsFineCost c T Θ) (hα : 0 < α)
    (hm1 : fineCum α c T Θ k < m) (hm2 : m ≤ fineCum α c T Θ (k + 1)) :
    Θ m ≤ Θ (fineCum α c T Θ k)
      + thresholdRow (fineMass α c T Θ) m (k + 1) * costMass α (fineMass α c T Θ) (k + 1) := by
  set a := fineCum α c T Θ k with ha
  set b := fineCum α c T Θ (k + 1) with hb
  have hkT : a < T := hm1.trans_le (hm2.trans (fineCum_le h hα (k + 1)))
  have hab : a < b := fineCum_lt_succ h hα hkT
  have hba : 0 < b - a := sub_pos.2 hab
  set θ := (m - a) / (b - a) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hba.le
  have hθ1 : θ ≤ 1 := (div_le_one hba).2 (by linarith)
  have hrow : thresholdRow (fineMass α c T Θ) m (k + 1) = θ := by
    rw [thresholdRow, cum_fineMass, fineMass_succ, ← ha, ← hb, ← hθ, min_eq_right hθ1,
      max_eq_right hθ0]
  have hcost : Θ b - Θ a ≤ costMass α (fineMass α c T Θ) (k + 1) := by
    rw [costMass_fineMass_succ, ← ha, ← hb, fineDefect_fineCum_eq_zero h hα hkT]
    have := fineDefect_fineCum_nonneg h hα (k + 1)
    rw [← hb] at this
    linarith
  have hmeq : (1 - θ) • a + θ • b = m := by
    simp only [smul_eq_mul, hθ]
    field_simp
    ring
  have hconv := h.convexOn.2 (x := a) (y := b)
    ⟨h.pos.le.trans (le_fineCum h hα k), hkT.le⟩
    ⟨h.pos.le.trans (le_fineCum h hα (k + 1)), fineCum_le h hα (k + 1)⟩
    (sub_nonneg.2 hθ1) hθ0 (by ring)
  rw [hmeq, smul_eq_mul, smul_eq_mul] at hconv
  rw [hrow]
  nlinarith [mul_le_mul_of_nonneg_left hcost hθ0]

/-- The row cost on the piece between the vertices `k` and `k + 1`: a threshold row whose mass
`m` lies in `(fineCum k, fineCum (k + 1)]` costs at least `Θ m` on the sellers up to `k + 1`.

The sellers up to `k` have positive mass and are served in full, at the cost
`cumCost α (fineMass …) (k + 1) = Θ (fineCum k)`; the seller `k + 1` is covered by
`le_rowCost_fineMass_step`. -/
theorem le_rowCost_fineMass_piece (h : IsFineCost c T Θ) (hα : 0 < α)
    (hm1 : fineCum α c T Θ k < m) (hm2 : m ≤ fineCum α c T Θ (k + 1)) :
    Θ m ≤ rowCost α (fineMass α c T Θ) (k + 1 + 1) m := by
  have hkT : fineCum α c T Θ k < T := hm1.trans_le (hm2.trans (fineCum_le h hα (k + 1)))
  have e : rowCost α (fineMass α c T Θ) (k + 1 + 1) m
      = rowCost α (fineMass α c T Θ) (k + 1) m
        + thresholdRow (fineMass α c T Θ) m (k + 1) * costMass α (fineMass α c T Θ) (k + 1) :=
    sum_range_succ _ _
  rw [e, rowCost_eq_cumCost (fineMass_nonneg h hα)
      (fun s hs => fineMass_pos_of_lt h hα hkT s (Nat.le_succ_of_le (Nat.lt_succ_iff.1 hs)))
      (by rw [cum_fineMass]; exact hm1.le),
    cumCost_fineMass, fineDefect_fineCum_eq_zero h hα hkT, add_zero]
  exact le_rowCost_fineMass_step h hα hm1 hm2

/-- **The row costs of the fine seller dominate the cost function.**  For
`0 ≤ m ≤ cum (fineMass α c T Θ) k`, the threshold row of mass `m` costs at least `Θ m` on the
sellers below `k`.

The proof is by induction on `k`.  A mass `m ≤ cum … k` is covered by the induction
hypothesis, because the seller `k` is not served.  A mass in `(cum … 0, cum … 1] = (0, c]` has
`Θ m = 0`.  A mass in `(cum … (k + 1), cum … (k + 2)]` is `le_rowCost_fineMass_piece`. -/
theorem le_rowCost_fineMass (h : IsFineCost c T Θ) (hα : 0 < α) (hm0 : 0 ≤ m)
    (hm : m ≤ cum (fineMass α c T Θ) k) : Θ m ≤ rowCost α (fineMass α c T Θ) k m := by
  induction k with
  | zero =>
    have hm' : m = 0 := le_antisymm (by simpa using hm) hm0
    rw [hm', h.eq_zero 0 ⟨le_rfl, h.pos.le⟩]
    simp [rowCost]
  | succ k ih =>
    rcases le_or_gt m (cum (fineMass α c T Θ) k) with hle | hgt
    · have e : rowCost α (fineMass α c T Θ) (k + 1) m
          = rowCost α (fineMass α c T Θ) k m
            + thresholdRow (fineMass α c T Θ) m k * costMass α (fineMass α c T Θ) k :=
        sum_range_succ _ _
      rw [e, thresholdRow_eq_zero (fineMass_nonneg h hα) hle, zero_mul, add_zero]
      exact ih hle
    · rw [cum_fineMass] at hm
      rcases k with _ | k
      · rw [h.eq_zero m ⟨hm0, by simpa using hm⟩]
        exact rowCost_nonneg hα.le (fineMass_nonneg h hα) _ _
      · rw [cum_fineMass] at hgt
        exact le_rowCost_fineMass_piece h hα hgt hm

/-- The lowest seller of the fine seller has the mass `c`, and the mass below index `2` is the
first value of the scheme. -/
example (α c T : ℝ) (Θ : ℝ → ℝ) : cum (fineMass α c T Θ) 1 = c ∧
    cum (fineMass α c T Θ) 2 = fineCum α c T Θ 1 :=
  ⟨by simp, cum_fineMass α c T Θ 1⟩

end Discrete

end BilateralTrade

end Auctions
