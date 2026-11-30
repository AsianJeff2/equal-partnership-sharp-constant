/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.KrishnaPerry
import Auctions.Partnership.SpecialCases
import Auctions.Partnership.TradingMechanism

/-!
# Dissolving a partnership efficiently

The theorems of Cramton, Gibbons and Klemperer, *Dissolving a partnership efficiently*,
Econometrica 55 (1987).

A partnership has `n ≥ 2` partners with shares `rᵢ ≥ 0`, `∑ rᵢ = 1`, and valuations drawn
independently from a distribution `F` on `[lo, hi]` with a continuous positive density `f`.
Let `G = F ^ (n - 1)`, with density `g = (n - 1) * F ^ (n - 2) * f`, and let `vᵢ*` be the
valuation with `G vᵢ* = rᵢ`.

## Main statements

* `Partnership.isDissolvable_iff` (their Theorem 1): the partnership can be dissolved
  efficiently, that is, there is an efficient, incentive compatible, individually rational and
  budget balanced trading mechanism, if and only if

  `0 ≤ ∑ i, (∫ u in vᵢ*..hi, (1 - F u) * u * g u - ∫ u in lo..vᵢ*, F u * u * g u)`.

  The paper writes `dG(u)` for `g u du`.
  `Partnership.exists_tradingMechanism_iff` is the same statement with all definitions spelled
  out.
* `Partnership.isDissolvable_of_share_eq` (the equal-shares case of their Proposition 1): a
  partnership with equal shares can be dissolved efficiently.  The full Proposition 1 (the set
  of dissolvable share vectors is nonempty, convex and symmetric) is
  `ValueDistribution.dissolvableShares_subset_convex_symmetric` in
  `Auctions.Partnership.DissolvableSet`.
* `Partnership.not_isDissolvable_of_share_eq_one` (their Proposition 2): a partnership owned by
  a single partner cannot be dissolved efficiently.

The proof applies the Krishna–Perry theorem
(`Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus`) to the environment
`Partnership.env` and computes its VCG surplus (`Partnership.vcgSurplus_env`).
-/

open MeasureTheory Function Set

namespace Auctions

namespace Partnership

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] (P : Partnership ι)

/-- **Headline** (Cramton–Gibbons–Klemperer, Theorem 1).  A partnership with at least two
partners can be dissolved efficiently if and only if the Cramton–Gibbons–Klemperer sum
`Partnership.dissolutionSurplus` is nonnegative. -/
theorem isDissolvable_iff : P.IsDissolvable ↔ 0 ≤ P.dissolutionSurplus := by
  rw [P.isDissolvable_iff_exists_mechanism,
    P.env.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus, P.vcgSurplus_env]
  obtain ⟨k, hk, hkeff, -⟩ := P.exists_measurable_isEfficient
  exact and_iff_right ⟨k, hk, hkeff⟩

/-- **Headline** (Cramton–Gibbons–Klemperer, Theorem 1, spelled out).  For a partnership with
at least two partners, shares `rᵢ = P.share i`, value distribution `F = P.dist.cdf` on
`[lo, hi]` and worst-off valuations `vᵢ* = P.worstOffValue i` (the solutions of
`F vᵢ* ^ (n - 1) = rᵢ`), there is a trading mechanism (final shares `s(v)` that are nonnegative
and sum to one, transfers `t(v)`, net utility `vᵢ (sᵢ - rᵢ) + tᵢ`) that is efficient, incentive
compatible, individually rational and budget balanced if and only if

`0 ≤ ∑ i, (∫ u in vᵢ*..hi, (1 - F u) * u * g u - ∫ u in lo..vᵢ*, F u * u * g u)`,

where `g u = (n - 1) * F u ^ (n - 2) * f u` is the density of `G = F ^ (n - 1)`: the paper's
`dG(u)` is written `g u du`. -/
theorem exists_tradingMechanism_iff :
    (∃ T : P.TradingMechanism, T.IsEfficient ∧ T.IsIncentiveCompatible ∧
      T.IsIndividuallyRational ∧ T.IsBudgetBalanced) ↔
    0 ≤ ∑ i, ((∫ u in P.worstOffValue i..P.dist.hi,
          (1 - P.dist.cdf u) * u
            * (((Fintype.card ι - 1 : ℕ) : ℝ) * P.dist.cdf u ^ (Fintype.card ι - 2)
              * P.dist.pdf u))
        - ∫ u in P.dist.lo..P.worstOffValue i,
          P.dist.cdf u * u
            * (((Fintype.card ι - 1 : ℕ) : ℝ) * P.dist.cdf u ^ (Fintype.card ι - 2)
              * P.dist.pdf u)) :=
  P.isDissolvable_iff

/-- **Headline** (Cramton–Gibbons–Klemperer, Proposition 1, equal shares).  A partnership with
at least two partners and equal shares can be dissolved efficiently. -/
theorem isDissolvable_of_share_eq (h : ∀ i, P.share i = 1 / (Fintype.card ι : ℝ)) :
    P.IsDissolvable :=
  P.isDissolvable_iff.mpr (P.dissolutionSurplus_nonneg_of_share_eq h)

/-- **Headline** (Cramton–Gibbons–Klemperer, Proposition 2).  A partnership with at least two
partners in which one partner owns everything cannot be dissolved efficiently. -/
theorem not_isDissolvable_of_share_eq_one {i : ι} (h : P.share i = 1) : ¬P.IsDissolvable :=
  fun hP => not_le.mpr (P.dissolutionSurplus_neg_of_share_eq_one h) (P.isDissolvable_iff.mp hP)

end Partnership

end Auctions
