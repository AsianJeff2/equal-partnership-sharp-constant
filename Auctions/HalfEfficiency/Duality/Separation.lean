/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.PlanarDuality
import Auctions.HalfEfficiency.Duality.Convex
import Auctions.HalfEfficiency.Duality.Slater

/-!
# Strong duality for the second best

For every pair of distributions with `S.lo < B.hi` there is a multiplier `κ ≥ 0` such that
every measurable interim-monotone trade rule `p`, implementable or not, satisfies

`gains S B p + κ * virtualSurplus S B p ≤ secondBest S B`

(`exists_multiplier_lagrangian_le_secondBest`).  No regularity is assumed: the multiplier
comes from separating the convex attainable set from an open quadrant, with the corner rule
as Slater point.  Consequently a constant `c` that is nearly beaten in the Lagrangian for
every multiplier is a lower bound for the second best
(`le_secondBest_of_forall_lagrangian`); this is the form used for the lower bound
`firstBest / 2 ≤ secondBest`.

Here `κ` is the multiplier of the constraint `0 ≤ virtualSurplus`; the weight `α ∈ [0, 1]` of
`BilateralTrade.lagrangian_le` corresponds to `κ = α / (1 - α)`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution)

/-- On the attainable set, a nonnegative virtual surplus bounds the gains by the second best.

Proof sketch. Destructure `z ∈ attainable S B` as `(gains p, virtualSurplus p)` with `p`
measurable and interim monotone (`obtain ⟨p, hp, hm, rfl⟩`), and apply
`IsInterimMonotone.gains_le_secondBest`. -/
theorem fst_le_secondBest_of_mem_attainable {z : ℝ × ℝ} (hz : z ∈ attainable S B)
    (h0 : 0 ≤ z.2) : z.1 ≤ secondBest S B := by
  obtain ⟨p, hp, hm, rfl⟩ := hz
  exact hm.gains_le_secondBest hp h0

/-- **Strong duality with attainment of the multiplier.**

Proof sketch. `exists_multiplier_of_convex (convex_attainable S B)` with `c = secondBest S B`:
the Slater point is `(gains p₀, virtualSurplus p₀)` for the rule `p₀` of
`exists_isInterimMonotone_virtualSurplus_pos S B h`, and the hypothesis `hd` is
`fst_le_secondBest_of_mem_attainable`.  The resulting `κ` works because
`(gains p, virtualSurplus p) ∈ attainable S B` for measurable interim-monotone `p`. -/
theorem exists_multiplier_lagrangian_le_secondBest (h : S.lo < B.hi) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ p : (Fin 2 → ℝ) → unitInterval, Measurable p → IsInterimMonotone S B p →
      gains S B p + κ * virtualSurplus S B p ≤ secondBest S B := by
  obtain ⟨p₀, hp₀, hm₀, hpos⟩ := exists_isInterimMonotone_virtualSurplus_pos S B h
  obtain ⟨κ, hκ, hle⟩ := exists_multiplier_of_convex (convex_attainable S B)
    ⟨_, ⟨p₀, hp₀, hm₀, rfl⟩, hpos⟩ fun z hz h0 => fst_le_secondBest_of_mem_attainable S B hz h0
  exact ⟨κ, hκ, fun p hp hm => hle _ ⟨p, hp, hm, rfl⟩⟩

variable {S B}

/-- **From Lagrangian values to the second best.**  If for every multiplier `κ ≥ 0` and every
`η > 0` some measurable interim-monotone trade rule has Lagrangian value at least `c - η`, then
`c ≤ secondBest S B`.

Proof sketch. `le_of_forall_pos_le_add`: fix `η > 0` and show `c ≤ secondBest S B + η`.  If
`S.lo < B.hi`, take `κ` from `exists_multiplier_lagrangian_le_secondBest` and `p` from
`h κ hκ η hη`; chain the two inequalities.  Otherwise `B.hi ≤ S.lo`; take `p` from
`h 0 le_rfl η hη`, so `c - η ≤ gains S B p` (`zero_mul`, `add_zero`), and
`gains S B p ≤ firstBest S B = 0` by `gains_le_firstBest` and `firstBest_eq_zero_of_le`;
conclude with `secondBest_nonneg`. -/
theorem le_secondBest_of_forall_lagrangian {c : ℝ}
    (h : ∀ κ : ℝ, 0 ≤ κ → ∀ η : ℝ, 0 < η → ∃ p : (Fin 2 → ℝ) → unitInterval,
      Measurable p ∧ IsInterimMonotone S B p ∧
        c - η ≤ gains S B p + κ * virtualSurplus S B p) :
    c ≤ secondBest S B := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  rcases lt_or_ge S.lo B.hi with hlt | hge
  · obtain ⟨κ, hκ, hle⟩ := exists_multiplier_lagrangian_le_secondBest S B hlt
    obtain ⟨p, hp, hm, hc⟩ := h κ hκ η hη
    linarith [hle p hp hm]
  · obtain ⟨p, -, -, hc⟩ := h 0 le_rfl η hη
    rw [zero_mul, add_zero] at hc
    have h1 := gains_le_firstBest S B p
    rw [firstBest_eq_zero_of_le S B hge] at h1
    linarith [secondBest_nonneg (S := S) (B := B)]

end BilateralTrade

end Auctions
