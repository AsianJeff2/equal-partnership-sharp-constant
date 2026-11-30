/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.General
import Auctions.HalfEfficiency.Discretization.Gains
import Auctions.HalfEfficiency.Discretization.FirstBest
import Auctions.HalfEfficiency.Discretization.Surplus
import Auctions.HalfEfficiency.Duality.Separation

/-!
# Reduction of `firstBest / 2 ≤ secondBest` for all pairs to the general discrete certificate

This file reduces the lower bound `firstBest S B / 2 ≤ secondBest S B`, for **every** pair of
distributions `S`, `B` in the library's class (no regularity of the seller), to the discrete
statement `Discrete.HasGeneralCertificate`:

`Discrete.HasGeneralCertificate → ∀ S B, firstBest S B / 2 ≤ secondBest S B`

(`half_firstBest_le_secondBest_of_hasGeneralCertificate`).  The property
`Discrete.HasGeneralCertificate` is proved as `Discrete.hasGeneralCertificate`
(`Auctions.HalfEfficiency.Certificate.CertificateAll`), and the bound for all pairs is
`half_firstBest_le_secondBest` (`Auctions.HalfEfficiency.LowerBoundAll`).  For weakly regular
seller masses the property also follows from `Discrete.exists_HFull_nonneg_of_isWeaklyRegular`;
the seller masses of a distribution whose virtual cost is not nondecreasing need not be weakly
regular.

The chain is that of `Auctions.HalfEfficiency.LowerBound`, with two changes.  The seller's
masses on the grid enter the certificate with no regularity condition, and the certificate's
rule may trade between a buyer cell `b` and seller cells `s ≥ b` (such trade never helps:
`Discrete.hasGeneralCertificate_iff` shows that the general certificate property is the
certificate property `Discrete.HasCertificate` with the weak regularity hypothesis removed,
and `half_firstBest_le_secondBest_of_forall_certificate` restates the reduction that way).  The discretization
inequalities `gridMesh_mul_dGains_le_gains` and `gridMesh_mul_dSurplus_le_virtualSurplus` hold
for such rules as they stand (they only need no trade with the buyer cell `0`), and the
buyer-wise decomposition is replaced by its version for arbitrary rules,
`Discrete.dGains_add_mul_dSurplus_sub_eq_sum_HFull`.  For a multiplier `κ ≥ 0`, `η > 0`, a grid
with mesh `ε < η`, and the certificate's rule `x` with step rule `p`,

`gains p + κ * virtualSurplus p ≥ ε * (dGains + κ * dSurplus) ≥ ε * dFirstBest / 2
  ≥ (firstBest - 2 * ε) / 2 ≥ firstBest / 2 - η`,

and strong duality (`le_secondBest_of_forall_lagrangian`) gives the bound.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable {S B : ValueDistribution} {n N : ℕ} {x : ℕ → ℕ → ℝ} {κ : ℝ}

/-- For a discrete rule `x` with values in `[0, 1]` and no trade with the buyer cell `0` (trade
at or above the diagonal is allowed), if every `HFull (sellerMass S n) κ (1 / 2) N b x` is
nonnegative, then the Lagrangian of its step rule at the multiplier `κ ≥ 0` is at least half
the first best minus one mesh width, on a grid with `0 < n ≤ N` cells whose point `N + 1` lies
above the buyer's highest value. -/
theorem half_firstBest_sub_le_lagrangian_stepRule_of_HFull (hn : 0 < n) (hnN : n ≤ N)
    (hN : B.hi < gridPoint S n (N + 1)) (hκ : 0 ≤ κ) (hx : ∀ s b, x s b ∈ Icc (0 : ℝ) 1)
    (hx0 : ∀ s, x s 0 = 0)
    (hH : ∀ b, 0 ≤ Discrete.HFull (sellerMass S n) κ (1 / 2) N b x) :
    firstBest S B / 2 - gridMesh S n
      ≤ gains S B (stepRule S n x) + κ * virtualSurplus S B (stepRule S n x) := by
  have hε := gridMesh_pos S hn
  have hG := gridMesh_mul_dGains_le_gains S B hn hnN hN hx hx0
  have hV := gridMesh_mul_dSurplus_le_virtualSurplus S B hn hnN hN hx hx0
  have hD := Discrete.half_dFirstBest_le_of_HFull (N := N) (x := x) (α := κ)
    (f := sellerMass S n) (buyerMass_nonneg S B n) fun b _ => hH b
  have hF := firstBest_le_gridMesh_mul_dFirstBest S B hn hnN hN
  have hD' := mul_le_mul_of_nonneg_left hD hε.le
  have hV' := mul_le_mul_of_nonneg_left hV hκ
  nlinarith

/-- Given the general certificate, for every pair `S`, `B` and every multiplier `κ ≥ 0`, some
measurable interim-monotone rule has Lagrangian at least `firstBest S B / 2 - η`, for every
`η > 0`. -/
theorem exists_lagrangian_ge_of_hasGeneralCertificate (hC : Discrete.HasGeneralCertificate)
    (hκ : 0 ≤ κ) {η : ℝ} (hη : 0 < η) :
    ∃ p : (Fin 2 → ℝ) → unitInterval, Measurable p ∧ IsInterimMonotone S B p ∧
      firstBest S B / 2 - η ≤ gains S B p + κ * virtualSurplus S B p := by
  obtain ⟨n, N, hn, hnN, hη', hN⟩ := exists_grid S B.hi hη
  obtain ⟨x, hx, hb, hs, hx0, hH⟩ := hC κ N (sellerMass S n) hκ (sellerMass_nonneg S n)
    (sellerMass_pos S hn hn) fun s hs => sellerMass_eq_zero S hn (hnN.trans hs)
  refine ⟨stepRule S n x, measurable_stepRule S n x, isInterimMonotone_stepRule S n B hb hs, ?_⟩
  have := half_firstBest_sub_le_lagrangian_stepRule_of_HFull hn hnN hN hκ hx hx0 hH
  linarith

/-- **Headline** (reduction for all pairs).  If the general discrete certificate
property `Discrete.HasGeneralCertificate` holds, then for every seller distribution `S` and
every buyer distribution `B` in the library's class, with no regularity assumption, the
second-best gains from trade are at least half of the first-best gains.

The hypothesis is proved as `Discrete.hasGeneralCertificate`; with it this gives
`half_firstBest_le_secondBest`. -/
theorem half_firstBest_le_secondBest_of_hasGeneralCertificate
    (hC : Discrete.HasGeneralCertificate) (S B : ValueDistribution) :
    firstBest S B / 2 ≤ secondBest S B :=
  le_secondBest_of_forall_lagrangian fun _ hκ _ hη =>
    exists_lagrangian_ge_of_hasGeneralCertificate hC hκ hη

/-- The reduction with the hypothesis written as the certificate property
`Discrete.HasCertificate` without its weak regularity assumption: if for every `α ≥ 0` and all
nonnegative, finitely supported masses `f` with `0 < f 0` there is a discrete trade rule with
values in `[0, 1]`, nondecreasing in the buyer's index, nonincreasing in the seller's index,
with no trade when `b ≤ s`, and `0 ≤ H f α (1 / 2) b x` for every `b`, then
`firstBest S B / 2 ≤ secondBest S B` for every pair `S`, `B`.  The hypothesis is proved as
`Discrete.hasCertificate_of_nonneg`. -/
theorem half_firstBest_le_secondBest_of_forall_certificate
    (h : ∀ (α : ℝ) (f : ℕ → ℝ), 0 ≤ α → (∀ s, 0 ≤ f s) → 0 < f 0 →
      (Function.support f).Finite →
      ∃ x : ℕ → ℕ → ℝ, (∀ s b, x s b ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ s, Monotone (x s)) ∧
        (∀ b, Antitone fun s => x s b) ∧ (∀ s b, b ≤ s → x s b = 0) ∧
        ∀ b, 0 ≤ Discrete.H f α (1 / 2) b x)
    (S B : ValueDistribution) : firstBest S B / 2 ≤ secondBest S B :=
  half_firstBest_le_secondBest_of_hasGeneralCertificate (Discrete.hasGeneralCertificate_iff.2 h)
    S B

end BilateralTrade

end Auctions
