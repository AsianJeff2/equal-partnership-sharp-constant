/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.LowerBound
import Auctions.HalfEfficiency.Certificate.Certificate

/-!
# The lower bound `firstBest / 2 ≤ secondBest` for sellers with monotone virtual cost

`Auctions.HalfEfficiency.LowerBound` reduces the lower bound of Liu, Qin, Ren and Wang,
*Second-Best Bilateral Trade is 1/2 Efficient*, to the discrete certificate property, and
`Auctions.HalfEfficiency.Certificate.Certificate` proves that property.  Together they give the
bound for every seller whose virtual cost is nondecreasing and every buyer, within the
library's class of distributions (continuous densities, positive on a compact interval).

The seller's regularity is not removed here; the bound without it, for every pair, is
`half_firstBest_le_secondBest` (`Auctions.HalfEfficiency.LowerBoundAll`).
-/

open Set

namespace Auctions

namespace BilateralTrade

variable {S B : ValueDistribution}

/-- **Headline.**  For a seller with nondecreasing virtual cost and an arbitrary buyer, the
second-best gains from trade are at least half of the first-best gains.

The name records the hypothesis on the seller; the bound for every seller is
`half_firstBest_le_secondBest`. -/
theorem half_firstBest_le_secondBest_of_monotoneOn
    (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi)) :
    firstBest S B / 2 ≤ secondBest S B :=
  half_firstBest_le_secondBest_of_hasCertificate Discrete.hasCertificate hS

end BilateralTrade

end Auctions
