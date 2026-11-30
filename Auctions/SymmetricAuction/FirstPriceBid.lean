/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.SymmetricAuction.Basic
import Auctions.Affiliation.DiagonalHazard
import Auctions.Analysis.FactorAverage

/-!
# The first-price equilibrium strategy

The equilibrium strategy of the first-price auction with affiliated signals is
(Milgrom and Weber, 1982, Theorem 14; Krishna, *Auction Theory*, Chapter 6)
`b₁ x = ∫ y in 0..x, v y y dL(y | x)`, where
`L(y | x) = exp (-∫ t in y..x, g(t | t) / G(t | t))`.
Here `dL(y | x)` is written with its density:
`firstPriceBid h v x = ∫ y in 0..x, v y y * (h.diagHazard y * L(y | x))`, with
`L(y | x) = integratingFactor h.diagHazard x y`, that is,
`firstPriceBid h v = factorAverage h.diagHazard v.diag`.

This file transfers the general facts about `factorAverage` to the strategy: it solves
`b₁' = (v x x - b₁ x) * g(x | x) / G(x | x)` on the open interval, lies between `0` and
`v x x`, and is continuous and nondecreasing on `[0, hi]` (strictly increasing if `v` is
strictly increasing in the own signal).  Affiliation is used in this file only to know that
`L(y | x) → 0` as `y → 0` (`SignalDensity.IsAffiliated.tendsto_integratingFactor_diagHazard`).
The condition `v 0 0 = 0` is used exactly for continuity at `0`: `b₁ 0 = 0` by definition and
`b₁ x → v 0 0` as `x → 0`.

## Main definitions

* `SymmetricAuction.firstPriceBid`
* `SymmetricAuction.firstPriceDev`: the first-price payoff from bidding as type `z`.
-/

open Set Function MeasureTheory intervalIntegral

namespace Auctions

namespace SymmetricAuction

variable (h : SignalDensity) (v : SignalValue h.hi) {x z : ℝ}

/-- The first-price equilibrium strategy `b₁ x = ∫ y in 0..x, v y y dL(y | x)`. -/
noncomputable def firstPriceBid (x : ℝ) : ℝ := factorAverage h.diagHazard v.diag x

/-- The first-price payoff of a bidder with signal `x` who bids as type `z` would, when
everyone else uses `firstPriceBid`: `∫ y in 0..z, (v x y - b₁ z) * g(y | x)`. -/
noncomputable def firstPriceDev (x z : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..z, (v x y - firstPriceBid h v z) * h.condPdf x y

/-- The strategy is Krishna's formula, with `dL(y | x)` written as a density. -/
theorem firstPriceBid_eq (x : ℝ) : firstPriceBid h v x =
    ∫ y in (0:ℝ)..x, v y y * (h.diagHazard y * Real.exp (-∫ t in y..x, h.diagHazard t)) := rfl

@[simp] theorem firstPriceBid_zero : firstPriceBid h v 0 = 0 := factorAverage_zero _ _

@[simp] theorem firstPriceDev_zero (x : ℝ) : firstPriceDev h v x 0 = 0 := by
  simp [firstPriceDev]

variable {h}

/-- `L(· | x)` is a distribution function on `[0, x]`: its density integrates to one. -/
theorem integral_diagHazard_mul_integratingFactor (haff : h.IsAffiliated) (hx : x ∈ Ioc 0 h.hi) :
    ∫ y in (0:ℝ)..x, h.diagHazard y * integratingFactor h.diagHazard x y = 1 :=
  integral_mul_integratingFactor_self h.hi_pos h.continuousOn_diagHazard
    (fun _ ht => (h.diagHazard_pos ht).le) haff.tendsto_integratingFactor_diagHazard hx

/-- The differential equation of the first-price strategy on the open interval:
`b₁' x = (v x x - b₁ x) * g(x | x) / G(x | x)`. -/
theorem hasDerivAt_firstPriceBid (haff : h.IsAffiliated) (hx : x ∈ Ioo 0 h.hi) :
    HasDerivAt (firstPriceBid h v) ((v x x - firstPriceBid h v x) * h.diagHazard x) x :=
  hasDerivAt_factorAverage h.hi_pos h.continuousOn_diagHazard
    (fun _ ht => (h.diagHazard_pos ht).le) haff.tendsto_integratingFactor_diagHazard
    v.continuousOn_diag hx

/-- The first-price bid is at most the second-price bid: `b₁ x ≤ v x x`. -/
theorem firstPriceBid_le (haff : h.IsAffiliated) (hx : x ∈ Ioc 0 h.hi) :
    firstPriceBid h v x ≤ v x x :=
  factorAverage_le h.hi_pos h.continuousOn_diagHazard (fun _ ht => (h.diagHazard_pos ht).le)
    haff.tendsto_integratingFactor_diagHazard v.continuousOn_diag v.monotoneOn_diag hx

/-- The first-price bid is nonnegative.  Proof: at `x = 0` it is `0` (`firstPriceBid_zero`);
for `x ∈ (0, hi]`, `0 = v 0 0 ≤ b₁ x` by `le_factorAverage` (with `continuousOn_diagHazard`,
`diagHazard_pos`, `IsAffiliated.tendsto_integratingFactor_diagHazard`,
`SignalValue.continuousOn_diag`, `SignalValue.monotoneOn_diag`, `SignalValue.diag_zero`). -/
theorem firstPriceBid_nonneg (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi) :
    0 ≤ firstPriceBid h v x := by
  rcases hx.1.eq_or_lt with rfl | hx0
  · simp
  · have := le_factorAverage h.hi_pos h.continuousOn_diagHazard
      (fun _ ht => (h.diagHazard_pos ht).le) haff.tendsto_integratingFactor_diagHazard
      v.continuousOn_diag v.monotoneOn_diag ⟨hx0, hx.2⟩
    rwa [v.diag_zero] at this

/-- The first-price strategy is continuous on `[0, hi]`. -/
theorem continuousOn_firstPriceBid (haff : h.IsAffiliated) :
    ContinuousOn (firstPriceBid h v) (Icc 0 h.hi) :=
  continuousOn_factorAverage h.hi_pos h.continuousOn_diagHazard
    (fun _ ht => (h.diagHazard_pos ht).le) haff.tendsto_integratingFactor_diagHazard
    v.continuousOn_diag v.monotoneOn_diag v.diag_zero

/-- The first-price strategy is nondecreasing on `[0, hi]`. -/
theorem monotoneOn_firstPriceBid (haff : h.IsAffiliated) :
    MonotoneOn (firstPriceBid h v) (Icc 0 h.hi) :=
  monotoneOn_factorAverage h.hi_pos h.continuousOn_diagHazard
    (fun _ ht => (h.diagHazard_pos ht).le) haff.tendsto_integratingFactor_diagHazard
    v.continuousOn_diag v.monotoneOn_diag v.diag_zero

variable {v}

/-- If the value is strictly increasing in the own signal, the first-price bid is strictly
below the second-price bid: `b₁ x < v x x` for `x ∈ (0, hi]`. -/
theorem firstPriceBid_lt (haff : h.IsAffiliated) (hv : v.IsStrictMono) (hx : x ∈ Ioc 0 h.hi) :
    firstPriceBid h v x < v x x :=
  factorAverage_lt h.hi_pos h.continuousOn_diagHazard (fun _ ht => h.diagHazard_pos ht)
    haff.tendsto_integratingFactor_diagHazard v.continuousOn_diag hv.strictMonoOn_diag hx

/-- If the value is strictly increasing in the own signal, the first-price strategy is strictly
increasing on `[0, hi]`. -/
theorem strictMonoOn_firstPriceBid (haff : h.IsAffiliated) (hv : v.IsStrictMono) :
    StrictMonoOn (firstPriceBid h v) (Icc 0 h.hi) :=
  strictMonoOn_factorAverage h.hi_pos h.continuousOn_diagHazard (fun _ ht => h.diagHazard_pos ht)
    haff.tendsto_integratingFactor_diagHazard v.continuousOn_diag hv.strictMonoOn_diag
    v.diag_zero

/-- Bidding `b₁ z` against rivals who use `b₁` gives the type-deviation payoff. -/
theorem firstPricePayoff_firstPriceBid (haff : h.IsAffiliated) (hv : v.IsStrictMono) (x : ℝ)
    (hz : z ∈ Icc 0 h.hi) :
    firstPricePayoff h v (firstPriceBid h v) x (firstPriceBid h v z) = firstPriceDev h v x z := by
  rw [firstPricePayoff, winSet_eq_Ico (strictMonoOn_firstPriceBid haff hv) hz,
    setIntegral_Ico_eq_intervalIntegral hz.1]
  rfl

end SymmetricAuction

end Auctions
