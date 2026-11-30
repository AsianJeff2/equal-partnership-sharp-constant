/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Duality.InterimMonotone
import Auctions.BilateralTrade.Overlap

/-!
# A Slater point: a posted-price rule with positive virtual surplus

When the lowest cost is below the highest value (`S.lo < B.hi`), the *corner rule*, which
trades exactly when the seller's cost is below a price `x` and the buyer's value is above a
price `y`, has positive virtual surplus for prices close enough to the corner `(S.lo, B.hi)`
of the type box, where the virtual gain is positive.  The rule is measurable and interim
monotone.  It is the strictly feasible point needed for strong duality.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution)

/-- The corner rule with prices `x` and `y`: trade exactly when the seller's cost is below `x`
and the buyer's value is above `y`. -/
noncomputable def cornerRule (x y : ℝ) (θ : Fin 2 → ℝ) : unitInterval :=
  if θ 0 < x ∧ y < θ 1 then 1 else 0

theorem cornerRule_of_mem {x y : ℝ} {θ : Fin 2 → ℝ} (h0 : θ 0 < x) (h1 : y < θ 1) :
    cornerRule x y θ = 1 := by
  simp [cornerRule, h0, h1]

theorem cornerRule_of_notMem {x y : ℝ} {θ : Fin 2 → ℝ} (h : ¬(θ 0 < x ∧ y < θ 1)) :
    cornerRule x y θ = 0 := by
  simp [cornerRule, h]

/-- The corner rule is measurable.

Proof sketch. `Measurable.ite` with the measurable set `{θ | θ 0 < x ∧ y < θ 1}`
(`MeasurableSet.inter` of `measurableSet_lt (measurable_pi_apply 0) measurable_const` and
`measurableSet_lt measurable_const (measurable_pi_apply 1)`) and two constants. -/
theorem measurable_cornerRule (x y : ℝ) : Measurable (cornerRule x y) :=
  Measurable.ite ((measurableSet_lt (measurable_pi_apply 0) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_pi_apply 1))) measurable_const measurable_const

/-- The corner rule is interim monotone.

Proof sketch. `isInterimMonotone_of_pointwise S B (measurable_cornerRule x y)`.  For `s ≤ s'`:
if `s' < x ∧ y < v` then also `s < x`, so both values are `1`; otherwise the left value is `0`
(`cornerRule_of_notMem`, `Matrix.cons_val_zero`, `Matrix.cons_val_one`), and `0 ≤ _` in
`unitInterval`.  The buyer's side is symmetric. -/
theorem isInterimMonotone_cornerRule (x y : ℝ) : IsInterimMonotone S B (cornerRule x y) := by
  refine isInterimMonotone_of_pointwise S B (measurable_cornerRule x y) ?_ ?_
  · intro s s' v hs
    by_cases h : s' < x ∧ y < v
    · rw [cornerRule_of_mem (θ := ![s, v]) (by simpa using lt_of_le_of_lt hs h.1)
        (by simpa using h.2)]
      exact unitInterval.le_one'
    · rw [cornerRule_of_notMem (θ := ![s', v]) (by simpa using h)]
      exact unitInterval.nonneg'
  · intro s v v' hv
    by_cases h : s < x ∧ y < v
    · rw [cornerRule_of_mem (θ := ![s, v']) (by simpa using h.1)
        (by simpa using lt_of_lt_of_le h.2 hv)]
      exact unitInterval.le_one'
    · rw [cornerRule_of_notMem (θ := ![s, v]) (by simpa using h)]
      exact unitInterval.nonneg'

/-- If the virtual gain is positive on the corner cut out by the prices `x`, `y`, the corner
rule has positive virtual surplus.

Proof sketch. Unfold `virtualSurplus` and apply `integral_pos_of_pos_on_corner S B _ _ hx hy _`
to `f θ = virtualGain S B 1 θ * (cornerRule x y θ : ℝ)`: integrable by
`integrable_virtualGain_mul S B ⟨zero_le_one, le_rfl⟩ (measurable_cornerRule x y)`; on the type
box `f θ` is `virtualGain S B 1 θ > 0` on the corner (`cornerRule_of_mem`, `mul_one`, `hpos`)
and `0` off it (`cornerRule_of_notMem`, `mul_zero`). -/
theorem virtualSurplus_cornerRule_pos {x y : ℝ} (hx : S.lo < x) (hy : y < B.hi)
    (hpos : ∀ θ ∈ (env S B).typeBox, θ 0 < x → y < θ 1 → 0 < virtualGain S B 1 θ) :
    0 < virtualSurplus S B (cornerRule x y) := by
  refine integral_pos_of_pos_on_corner S B
    (integrable_virtualGain_mul S B ⟨zero_le_one, le_rfl⟩ (measurable_cornerRule x y))
    (fun θ hθ => ?_) hx hy fun θ hθ h0 h1 => ?_
  · by_cases h : θ 0 < x ∧ y < θ 1
    · rw [cornerRule_of_mem h.1 h.2]
      simpa using (hpos θ hθ h.1 h.2).le
    · simp [cornerRule_of_notMem h]
  · rw [cornerRule_of_mem h0 h1]
    simpa using hpos θ hθ h0 h1

/-- **A Slater point.**  If the lowest cost is below the highest value, some measurable
interim-monotone trade rule has positive virtual surplus. -/
theorem exists_isInterimMonotone_virtualSurplus_pos (h : S.lo < B.hi) :
    ∃ p : (Fin 2 → ℝ) → unitInterval, Measurable p ∧ IsInterimMonotone S B p ∧
      0 < virtualSurplus S B p := by
  obtain ⟨x, y, hx, hy, hpos⟩ := exists_corner_virtualGain_pos S B h
  exact ⟨cornerRule x y, measurable_cornerRule x y, isInterimMonotone_cornerRule S B x y,
    virtualSurplus_cornerRule_pos S B hx hy hpos⟩

end BilateralTrade

end Auctions
