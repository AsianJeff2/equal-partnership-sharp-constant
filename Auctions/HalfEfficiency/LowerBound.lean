/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Discrete.Identity
import Auctions.HalfEfficiency.Discretization.Gains
import Auctions.HalfEfficiency.Discretization.FirstBest
import Auctions.HalfEfficiency.Discretization.Regular
import Auctions.HalfEfficiency.Duality.Separation

/-!
# Reduction of the lower bound `firstBest / 2 ≤ secondBest` to the discrete certificate

This file reduces the lower bound of Liu, Qin, Ren and Wang, *Second-Best Bilateral Trade is
1/2 Efficient*, to a purely discrete statement, `Discrete.HasCertificate`: for a seller whose
virtual cost is nondecreasing and an arbitrary buyer,

`Discrete.HasCertificate → firstBest S B / 2 ≤ secondBest S B`

(`half_firstBest_le_secondBest_of_hasCertificate`).  Every step of the chain below is proved.
The certificate property is proved separately, by induction on the size of the seller's
support (`Discrete.hasCertificate`, in `Auctions.HalfEfficiency.Certificate.Certificate`), and
`Auctions.HalfEfficiency.LowerBoundRegular` combines the two into the lower bound for sellers
with nondecreasing virtual cost (`half_firstBest_le_secondBest_of_monotoneOn`).  The paper's
analysis of its greedy algorithm is not used.

The hypothesis on the seller enters only through the certificate: it makes the seller's cell
masses weakly regular (`isWeaklyRegular_sellerMass`), as `Discrete.HasCertificate` requires.
The paper's reduction of a general seller to a regular one (its ironing lemma) is not
formalized; the bound for sellers without monotone virtual cost is proved instead through the
certificate without regularity, `half_firstBest_le_secondBest`
(`Auctions.HalfEfficiency.LowerBoundAll`).  The
result is also limited to the library's class of distributions (continuous densities, positive
on a compact interval, for the seller and for the buyer), whereas the paper's claim is for all
pairs of independent distributions; and the chain below is not the paper's chain of
reductions.

The chain.  Fix a multiplier `κ ≥ 0` and `η > 0`.  Take a grid with mesh `ε < η` covering the
buyer's values; the seller's cell masses `f` are weakly regular at `κ`, so the certificate
gives a discrete rule `x`.  For its step rule `p`, with `g` the buyer's cell masses,

`gains p + κ * virtualSurplus p ≥ ε * (dGains + κ * dSurplus) ≥ ε * dFirstBest / 2
  ≥ (firstBest - 2 * ε) / 2 ≥ firstBest / 2 - η`,

by the discretization inequalities, the buyer-wise decomposition, and `0 ≤ H`.  Strong duality
(`le_secondBest_of_forall_lagrangian`) turns this into the bound on the second best.  No limit
is taken.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable {S B : ValueDistribution} {n N : ℕ} {x : ℕ → ℕ → ℝ} {κ : ℝ}

/-- The Lagrangian of the step rule of a certificate is at least half the first best, up to
one mesh width.

Proof sketch. Write `f = sellerMass S n`, `g = buyerMass S B n`, `ε = gridMesh S n > 0`
(`gridMesh_pos`).  From `hx0`, `x s 0 = 0` for all `s` (`Nat.zero_le`).  Then
`gridMesh_mul_dGains_le_gains` and `κ` times `gridMesh_mul_dSurplus_le_virtualSurplus` bound the
right side below by `ε * (dGains N f g x + κ * dSurplus N f g x)`;
`Discrete.half_dFirstBest_le (buyerMass_nonneg S B n) hx0 hH` bounds that below by
`ε * (dFirstBest N f g / 2)`; and `firstBest_le_gridMesh_mul_dFirstBest` gives
`firstBest S B / 2 - ε ≤ ε * (dFirstBest N f g / 2)`.  Finish with `nlinarith`/`linarith`. -/
theorem half_firstBest_sub_le_lagrangian_stepRule (hn : 0 < n) (hnN : n ≤ N)
    (hN : B.hi < gridPoint S n (N + 1)) (hκ : 0 ≤ κ) (hx : ∀ s b, x s b ∈ Icc (0 : ℝ) 1)
    (hx0 : ∀ s b, b ≤ s → x s b = 0)
    (hH : ∀ b, 0 ≤ Discrete.H (sellerMass S n) κ (1 / 2) b x) :
    firstBest S B / 2 - gridMesh S n
      ≤ gains S B (stepRule S n x) + κ * virtualSurplus S B (stepRule S n x) := by
  have hε := gridMesh_pos S hn
  have hx0' : ∀ s, x s 0 = 0 := fun s => hx0 s 0 (Nat.zero_le s)
  have hG := gridMesh_mul_dGains_le_gains S B hn hnN hN hx hx0'
  have hV := gridMesh_mul_dSurplus_le_virtualSurplus S B hn hnN hN hx hx0'
  have hD := Discrete.half_dFirstBest_le (N := N) (buyerMass_nonneg S B n) hx0 hH
  have hF := firstBest_le_gridMesh_mul_dFirstBest S B hn hnN hN
  have hD' := mul_le_mul_of_nonneg_left hD hε.le
  have hV' := mul_le_mul_of_nonneg_left hV hκ
  nlinarith

/-- Given the certificate, for every multiplier some measurable interim-monotone rule nearly
beats half the first best in the Lagrangian.

Proof sketch. `exists_grid S B.hi hη` gives `n`, `N` with `0 < n ≤ N`, `gridMesh S n < η`,
`B.hi < gridPoint S n (N + 1)`.  Apply `hC κ (sellerMass S n) hκ (sellerMass_nonneg S n)
(sellerMass_pos S hn hn) (finite_support_sellerMass S hn) (isWeaklyRegular_sellerMass S hS hn hκ)`
to get `x` with its five properties.  Take `p = stepRule S n x`: `measurable_stepRule`,
`isInterimMonotone_stepRule S n B hb hs`, and `half_firstBest_sub_le_lagrangian_stepRule`
together with `gridMesh S n < η`. -/
theorem exists_lagrangian_ge_of_hasCertificate (hC : Discrete.HasCertificate)
    (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi)) (hκ : 0 ≤ κ) {η : ℝ} (hη : 0 < η) :
    ∃ p : (Fin 2 → ℝ) → unitInterval, Measurable p ∧ IsInterimMonotone S B p ∧
      firstBest S B / 2 - η ≤ gains S B p + κ * virtualSurplus S B p := by
  obtain ⟨n, N, hn, hnN, hη', hN⟩ := exists_grid S B.hi hη
  obtain ⟨x, hx, hb, hs, hx0, hH⟩ := hC κ (sellerMass S n) hκ (sellerMass_nonneg S n)
    (sellerMass_pos S hn hn) (finite_support_sellerMass S hn)
    (isWeaklyRegular_sellerMass S hS hn hκ)
  refine ⟨stepRule S n x, measurable_stepRule S n x, isInterimMonotone_stepRule S n B hb hs, ?_⟩
  have := half_firstBest_sub_le_lagrangian_stepRule hn hnN hN hκ hx hx0 hH
  linarith

/-- **Headline** (the reduction).  If the discrete certificate property holds, then for a seller
with nondecreasing virtual cost and an arbitrary buyer the second-best gains from trade are at
least half of the first-best gains.

The property `Discrete.HasCertificate` is proved as `Discrete.hasCertificate`;
`half_firstBest_le_secondBest_of_monotoneOn` is this theorem with the hypothesis discharged. -/
theorem half_firstBest_le_secondBest_of_hasCertificate (hC : Discrete.HasCertificate)
    (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi)) :
    firstBest S B / 2 ≤ secondBest S B :=
  le_secondBest_of_forall_lagrangian fun _ hκ _ hη =>
    exists_lagrangian_ge_of_hasCertificate hC hS hκ hη

end BilateralTrade

end Auctions
