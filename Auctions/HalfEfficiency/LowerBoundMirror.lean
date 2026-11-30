/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.LowerBoundRegular
import Auctions.BilateralTrade.Mirror

/-!
# The lower bound `firstBest / 2 ≤ secondBest` for buyers with monotone virtual value

`Auctions.HalfEfficiency.LowerBoundRegular` proves the bound for every seller whose virtual cost
is nondecreasing and every buyer.  The mirror symmetry of `Auctions.BilateralTrade.Mirror`
exchanges the roles of the two traders: the seller of the mirrored pair `(B.reflect 0, S.reflect 0)`
has virtual cost `u ↦ -B.virtualValue 1 (-u)`, which is nondecreasing exactly when the buyer's
virtual value is, and the first and second bests are unchanged.  This gives the bound for every
buyer whose virtual value is nondecreasing and every seller, and hence whenever one of the two
traders is regular in this sense.

## Main statements

* `ValueDistribution.monotoneOn_virtualCost_reflect`: reflection turns a nondecreasing virtual
  value into a nondecreasing virtual cost.
* `BilateralTrade.half_firstBest_le_secondBest_of_monotoneOn_virtualValue`: the bound for a buyer
  with nondecreasing virtual value and an arbitrary seller.
* `BilateralTrade.half_firstBest_le_secondBest_of_monotoneOn_or`: the bound when the seller's
  virtual cost or the buyer's virtual value is nondecreasing.
-/

open Set

namespace Auctions

namespace ValueDistribution

/-- If the virtual value `F.virtualValue α` is nondecreasing on `[F.lo, F.hi]`, then for every
`c : ℝ` the virtual cost `(F.reflect c).virtualCost α` is nondecreasing on the reflected interval.

Proof sketch.  On the reflected interval `(F.reflect c).virtualCost α u = c - F.virtualValue α
(c - u)` (`virtualCost_reflect`), and `u ↦ c - u` maps it antitonically onto `[F.lo, F.hi]`
(`mem_Icc_reflect_iff`). -/
theorem monotoneOn_virtualCost_reflect {F : ValueDistribution} {α : ℝ} (c : ℝ)
    (hF : MonotoneOn (F.virtualValue α) (Icc F.lo F.hi)) :
    MonotoneOn ((F.reflect c).virtualCost α) (Icc (F.reflect c).lo (F.reflect c).hi) := by
  intro u hu w hw huw
  rw [virtualCost_reflect α hu, virtualCost_reflect α hw]
  exact sub_le_sub_left (hF (mem_Icc_reflect_iff.1 hw) (mem_Icc_reflect_iff.1 hu)
    (by linarith)) c

end ValueDistribution

namespace BilateralTrade

variable {S B : ValueDistribution}

/-- **Headline.**  For a buyer with nondecreasing virtual value (`B.virtualValue 1` monotone on
`[B.lo, B.hi]`) and an arbitrary seller, the second-best gains from trade are at least half of
the first-best gains.

Proof sketch.  Apply `half_firstBest_le_secondBest_of_monotoneOn` to the mirrored pair
`(B.reflect 0, S.reflect 0)`, whose seller has nondecreasing virtual cost
(`ValueDistribution.monotoneOn_virtualCost_reflect`), and rewrite with `firstBest_mirror` and
`secondBest_mirror`. -/
theorem half_firstBest_le_secondBest_of_monotoneOn_virtualValue
    (hB : MonotoneOn (B.virtualValue 1) (Icc B.lo B.hi)) :
    firstBest S B / 2 ≤ secondBest S B := by
  have h := half_firstBest_le_secondBest_of_monotoneOn (B := S.reflect 0)
    (ValueDistribution.monotoneOn_virtualCost_reflect 0 hB)
  rwa [firstBest_mirror, secondBest_mirror] at h

/-- **Headline.**  If the seller's virtual cost `S.virtualCost 1` is nondecreasing on
`[S.lo, S.hi]` or the buyer's virtual value `B.virtualValue 1` is nondecreasing on
`[B.lo, B.hi]`, the second-best gains from trade are at least half of the first-best gains. -/
theorem half_firstBest_le_secondBest_of_monotoneOn_or
    (h : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi) ∨
      MonotoneOn (B.virtualValue 1) (Icc B.lo B.hi)) :
    firstBest S B / 2 ≤ secondBest S B :=
  h.elim half_firstBest_le_secondBest_of_monotoneOn
    half_firstBest_le_secondBest_of_monotoneOn_virtualValue

end BilateralTrade

end Auctions
