/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.LowerBoundGeneral
import Auctions.HalfEfficiency.Certificate.CertificateAll

/-!
# The lower bound `firstBest / 2 ≤ secondBest` for all pairs of distributions

`Auctions.HalfEfficiency.LowerBoundGeneral` reduces the lower bound
`firstBest S B / 2 ≤ secondBest S B`, for every pair of distributions in the library's class
(continuous densities, positive on a compact interval), to the general discrete certificate
property, and `Auctions.HalfEfficiency.Certificate.CertificateAll` proves that property.
Together they give the bound with no regularity assumption on the seller or on the buyer.
-/

namespace Auctions

namespace BilateralTrade

/-- **Headline.**  For every seller distribution `S` and every buyer distribution `B` in the
library's class, with no regularity assumption, the second-best gains from trade are at least
half of the first-best gains. -/
theorem half_firstBest_le_secondBest (S B : ValueDistribution) :
    firstBest S B / 2 ≤ secondBest S B :=
  half_firstBest_le_secondBest_of_hasGeneralCertificate Discrete.hasGeneralCertificate S B

end BilateralTrade

end Auctions
