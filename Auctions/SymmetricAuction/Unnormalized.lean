/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.SymmetricAuction.FirstPriceEquilibrium
import Auctions.SymmetricAuction.RevenueRanking

/-!
# The first-price auction without the normalization `v 0 0 = 0`

`SignalValue` carries the normalization `v 0 0 = 0`, which the library uses for the continuity
of the first-price strategy at the lowest signal.  The normalization is harmless: adding a
constant `a` to the value and to every bid changes neither the win sets nor any payoff
difference.  This file makes that precise.  An `UnnormalizedSignalValue` is a value function
that is continuous and nondecreasing in both signals, with no condition at `(0, 0)`; its
first-price strategy is the strategy of the normalized value `u x y - u 0 0` raised by `u 0 0`,
which is Krishna's formula `∫ y in 0..x, u y y dL(y | x)` at every positive signal
(`SymmetricAuction.Unnormalized.firstPriceBid_eq`).  The deviation bound, the weak ranking of
expected payments and of revenues, and the equilibrium property carry over.

## Main definitions

* `UnnormalizedSignalValue`, `UnnormalizedSignalValue.normalize`.
* `SymmetricAuction.Unnormalized.firstPriceBid`, `firstPriceDev`, `firstPricePayment`,
  `secondPricePayment`, `firstPriceRevenue`, `secondPriceRevenue`, `firstPricePayoff`.

## Main statements

* `SymmetricAuction.Unnormalized.firstPriceDev_le`: the first-price deviation bound.
* `SymmetricAuction.Unnormalized.firstPricePayment_le_secondPricePayment`,
  `SymmetricAuction.Unnormalized.firstPriceRevenue_le_secondPriceRevenue`: the weak ranking.
* `SymmetricAuction.Unnormalized.isEquilibrium_firstPrice`: the equilibrium property.
-/

open Set Function MeasureTheory intervalIntegral

namespace Auctions

/-- A value function `u x y` of the own signal `x` and the highest rival signal `y` on
`[0, w]²`, continuous and nondecreasing in each argument.  This is `SignalValue` without the
normalization `u 0 0 = 0`. -/
structure UnnormalizedSignalValue (w : ℝ) where
  /-- The value `u x y`. -/
  toFun : ℝ → ℝ → ℝ
  continuousOn' : ContinuousOn (uncurry toFun) (Icc 0 w ×ˢ Icc 0 w)
  monotoneOn_left' : ∀ y ∈ Icc 0 w, MonotoneOn (fun x => toFun x y) (Icc 0 w)
  monotoneOn_right' : ∀ x ∈ Icc 0 w, MonotoneOn (toFun x) (Icc 0 w)

namespace UnnormalizedSignalValue

variable {w x y : ℝ}

instance : CoeFun (UnnormalizedSignalValue w) fun _ => ℝ → ℝ → ℝ := ⟨toFun⟩

variable (u : UnnormalizedSignalValue w)

/-- The normalized value `u x y - u 0 0`. -/
def normalize : SignalValue w where
  toFun x y := u x y - u 0 0
  continuousOn' := u.continuousOn'.sub continuousOn_const
  monotoneOn_left' y hy _ ha _ hb hab := sub_le_sub_right (u.monotoneOn_left' y hy ha hb hab) _
  monotoneOn_right' x hx _ ha _ hb hab := sub_le_sub_right (u.monotoneOn_right' x hx ha hb hab) _
  map_zero' := sub_self _

@[simp]
theorem normalize_apply (x y : ℝ) : u.normalize x y = u x y - u 0 0 :=
  rfl

/-- `normalize_apply` with the coercions unfolded. -/
theorem normalize_toFun (x y : ℝ) : u.normalize.toFun x y = u.toFun x y - u.toFun 0 0 :=
  rfl

theorem apply_eq (x y : ℝ) : u x y = u.normalize x y + u 0 0 := by
  simp

/-- The value is strictly increasing in the own signal. -/
def IsStrictMono : Prop := ∀ y ∈ Icc 0 w, StrictMonoOn (fun x => u x y) (Icc 0 w)

/-- Proof sketch. Unfold both definitions; `u.normalize x y = u x y - u 0 0`, and subtracting
a constant preserves strict monotonicity (`sub_lt_sub_iff_right`). -/
theorem isStrictMono_normalize : u.normalize.IsStrictMono ↔ u.IsStrictMono := by
  simp only [SignalValue.IsStrictMono, IsStrictMono, normalize_apply]
  refine forall₂_congr fun y _ => ⟨fun hs a ha b hb hab => ?_, fun hs a ha b hb hab => ?_⟩
  · exact (sub_lt_sub_iff_right _).1 (hs ha hb hab)
  · exact sub_lt_sub_right (hs ha hb hab) _

end UnnormalizedSignalValue

/-- A normalized value function, with the normalization forgotten. -/
def SignalValue.toUnnormalized {w : ℝ} (v : SignalValue w) : UnnormalizedSignalValue w where
  toFun := v
  continuousOn' := v.continuousOn'
  monotoneOn_left' := v.monotoneOn_left'
  monotoneOn_right' := v.monotoneOn_right'

/-- Forgetting the normalization of a normalized value and normalizing again changes
nothing. -/
@[simp]
theorem SignalValue.normalize_toUnnormalized {w : ℝ} (v : SignalValue w) :
    v.toUnnormalized.normalize = v := by
  cases v with
  | mk f hc hl hr h0 =>
    simp only [UnnormalizedSignalValue.normalize, SignalValue.toUnnormalized]
    congr
    funext x y
    show f x y - f 0 0 = f x y
    rw [h0, sub_zero]

namespace SymmetricAuction

namespace Unnormalized

variable (h : SignalDensity) (u : UnnormalizedSignalValue h.hi) {x z : ℝ}

/-- The first-price strategy for a value without normalization: the strategy of the normalized
value, raised by `u 0 0`. -/
noncomputable def firstPriceBid (x : ℝ) : ℝ :=
  SymmetricAuction.firstPriceBid h u.normalize x + u 0 0

/-- The first-price payoff of a bidder with signal `x` who bids as type `z` would, when
everyone else uses `Unnormalized.firstPriceBid`. -/
noncomputable def firstPriceDev (x z : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..z, (u x y - firstPriceBid h u z) * h.condPdf x y

/-- The expected payment in the second-price equilibrium of a bidder with signal `x`. -/
noncomputable def secondPricePayment (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, u y y * h.condPdf x y

/-- The expected payment in the first-price equilibrium of a bidder with signal `x`. -/
noncomputable def firstPricePayment (x : ℝ) : ℝ := firstPriceBid h u x * h.condCdf x x

/-- The ex ante expected payment of one bidder in the second-price equilibrium. -/
noncomputable def secondPriceRevenue : ℝ :=
  ∫ x in (0:ℝ)..h.hi, secondPricePayment h u x * h.marginalPdf x

/-- The ex ante expected payment of one bidder in the first-price equilibrium. -/
noncomputable def firstPriceRevenue : ℝ :=
  ∫ x in (0:ℝ)..h.hi, firstPricePayment h u x * h.marginalPdf x

/-- The expected payoff in a first-price auction of a bidder with signal `x` who bids `β` when
the rivals use the strategy `b`. -/
noncomputable def firstPricePayoff (b : ℝ → ℝ) (x β : ℝ) : ℝ :=
  ∫ y in winSet h.hi b β, (u x y - β) * h.condPdf x y

/-- At the lowest signal the first-price bid is the value `u 0 0`. -/
@[simp]
theorem firstPriceBid_zero : firstPriceBid h u 0 = u 0 0 := by
  simp [firstPriceBid]

/-- For a normalized value this is the first-price strategy of the library, so the statements
of this file contain those for normalized values. -/
theorem firstPriceBid_toUnnormalized (v : SignalValue h.hi) :
    firstPriceBid h v.toUnnormalized = SymmetricAuction.firstPriceBid h v := by
  funext x
  simp only [firstPriceBid, SignalValue.normalize_toUnnormalized]
  show _ + v 0 0 = _
  rw [v.map_zero', add_zero]

variable {h u}

/-- Krishna's formula for the first-price strategy, without normalization, at every positive
signal: `b₁ x = ∫ y in 0..x, u y y dL(y | x)`.

Proof sketch. Write `u y y = u.normalize.diag y + u 0 0` under the integral
(`intervalIntegral.integral_congr`, `add_mul`), split with `intervalIntegral.integral_add`
(first summand: `Auctions.intervalIntegrable_mul_factor`; second: a constant times the weight, whose
integrability is part of `integral_diagHazard_mul_integratingFactor` or follows from the same
lemma), pull out the constant (`intervalIntegral.integral_const_mul`).  The first integral is
`SymmetricAuction.firstPriceBid_eq`; the weight integrates to `1` by
`integral_diagHazard_mul_integratingFactor haff hx`. -/
theorem firstPriceBid_eq (haff : h.IsAffiliated) (hx : x ∈ Ioc 0 h.hi) :
    firstPriceBid h u x =
      ∫ y in (0:ℝ)..x, u y y * (h.diagHazard y * Real.exp (-∫ t in y..x, h.diagHazard t)) := by
  set g : ℝ → ℝ := fun y => h.diagHazard y * Real.exp (-∫ t in y..x, h.diagHazard t)
  have h1 : ∫ y in (0:ℝ)..x, g y = 1 := integral_diagHazard_mul_integratingFactor haff hx
  have hgi : IntervalIntegrable g volume 0 x :=
    intervalIntegrable_of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hfi : IntervalIntegrable (fun y => u.normalize y y * g y) volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le] at hgi ⊢
    exact IntegrableOn.continuousOn_mul_of_subset
      (u.normalize.continuousOn_diag.mono (Icc_subset_Icc_right hx.2)) hgi isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self
  rw [firstPriceBid, SymmetricAuction.firstPriceBid_eq]
  have hsplit : (fun y => u y y * g y) = fun y => u.normalize y y * g y + u 0 0 * g y := by
    funext y
    simp only [UnnormalizedSignalValue.normalize_toFun]
    ring
  rw [hsplit, intervalIntegral.integral_add hfi (hgi.const_mul _),
    intervalIntegral.integral_const_mul, h1, mul_one]

/-- The deviation payoff is that of the normalized value.

Proof sketch. Unfold both; the integrands agree pointwise:
`u x y - (b + u 0 0) = (u x y - u 0 0) - b` (`intervalIntegral.integral_congr`, `ring`). -/
theorem firstPriceDev_eq (x z : ℝ) :
    firstPriceDev h u x z = SymmetricAuction.firstPriceDev h u.normalize x z := by
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [firstPriceBid, UnnormalizedSignalValue.normalize_toFun]
  ring

/-- **Headline** (first-price auction, type deviations, without `v 0 0 = 0`).  With affiliated
signals, for every signal `x ∈ [0, hi]`, bidding as type `z ∈ [0, hi]` against rivals who use
the first-price strategy gives at most the payoff from bidding as type `x`. -/
theorem firstPriceDev_le (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi)
    (hz : z ∈ Icc 0 h.hi) :
    firstPriceDev h u x z ≤ firstPriceDev h u x x := by
  rw [firstPriceDev_eq, firstPriceDev_eq]
  exact SymmetricAuction.firstPriceDev_le haff hx hz

/-- The first-price payment is that of the normalized value plus `u 0 0` times the probability
of winning. -/
theorem firstPricePayment_eq (x : ℝ) :
    firstPricePayment h u x =
      SymmetricAuction.firstPricePayment h u.normalize x + u 0 0 * h.condCdf x x := by
  simp only [firstPricePayment, firstPriceBid, SymmetricAuction.firstPricePayment]
  ring

/-- The second-price payment is that of the normalized value plus `u 0 0` times the
probability of winning.

Proof sketch. Write `u y y = u.normalize y y + u 0 0`, `add_mul`,
`intervalIntegral.integral_add` (the first summand is interval integrable by
`continuousOn_diag_mul_pdf hx` restricted to `[0, x]`; the second is a constant times
`h.condPdf x`, continuous on `[0, hi]`), `intervalIntegral.integral_const_mul` and
`SignalDensity.integral_condPdf`. -/
theorem secondPricePayment_eq (hx : x ∈ Icc 0 h.hi) :
    secondPricePayment h u x =
      SymmetricAuction.secondPricePayment h u.normalize x + u 0 0 * h.condCdf x x := by
  have hc := h.continuousOn_condPdf hx
  have hsub : uIcc 0 x ⊆ Icc 0 h.hi := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  have h1 : IntervalIntegrable (fun y => u.normalize y y * h.condPdf x y) volume 0 x :=
    ((u.normalize.continuousOn_diag.mul hc).mono hsub).intervalIntegrable
  have h2 : IntervalIntegrable (h.condPdf x) volume 0 x := (hc.mono hsub).intervalIntegrable
  rw [secondPricePayment, SymmetricAuction.secondPricePayment, ← h.integral_condPdf,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 (h2.const_mul _)]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [UnnormalizedSignalValue.normalize_toFun]
  ring

/-- **Headline** (weak ranking of expected payments, without `v 0 0 = 0`).  With affiliated
signals a bidder with signal `x` expects to pay at most as much in the first-price equilibrium
as in the second-price equilibrium. -/
theorem firstPricePayment_le_secondPricePayment (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi) :
    firstPricePayment h u x ≤ secondPricePayment h u x := by
  rw [firstPricePayment_eq, secondPricePayment_eq hx]
  exact add_le_add_left (SymmetricAuction.firstPricePayment_le_secondPricePayment haff hx) _

/-- The probability of winning `x ↦ G(x | x)` is continuous on `[0, hi]`. -/
private theorem continuousOn_condCdf_diag :
    ContinuousOn (fun x => h.condCdf x x) (Icc 0 h.hi) :=
  h.continuousOn_cum_diag.div h.continuousOn_marginal fun _ hx => (h.marginal_pos hx).ne'

/-- A function continuous on `[0, hi]` times the marginal density is interval integrable. -/
private theorem intervalIntegrable_mul_marginalPdf {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 h.hi)) :
    IntervalIntegrable (fun x => f x * h.marginalPdf x) volume 0 h.hi := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le h.hi_pos.le]
  exact hf.mul h.continuousOn_marginalPdf

/-- The first-price revenue is that of the normalized value plus `u 0 0` times the ex ante
probability of winning.

Proof sketch. `firstPricePayment_eq` under the integral, `add_mul`,
`intervalIntegral.integral_add`, `intervalIntegral.integral_const_mul` (after `mul_assoc`).
Integrability on `[0, hi]`: `continuousOn_firstPricePayment haff` times the continuous
`marginalPdf` (as in `firstPriceRevenue_le_secondPriceRevenue`); `x ↦ h.condCdf x x` is
continuous on `[0, hi]` (it is `cum x x / marginal x`, jointly continuous with a positive
denominator). -/
theorem firstPriceRevenue_eq (haff : h.IsAffiliated) :
    firstPriceRevenue h u = SymmetricAuction.firstPriceRevenue h u.normalize
      + u 0 0 * ∫ x in (0:ℝ)..h.hi, h.condCdf x x * h.marginalPdf x := by
  rw [firstPriceRevenue, SymmetricAuction.firstPriceRevenue, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (intervalIntegrable_mul_marginalPdf
      (continuousOn_firstPricePayment haff))
      (intervalIntegrable_mul_marginalPdf continuousOn_condCdf_diag |>.const_mul _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [firstPricePayment_eq]
  ring

/-- The second-price revenue is that of the normalized value plus `u 0 0` times the ex ante
probability of winning.

Proof sketch. As `firstPriceRevenue_eq`, with `secondPricePayment_eq` on `[0, hi]`
(`intervalIntegral.integral_congr`, `uIcc_of_le h.hi_pos.le`) and
`continuousOn_secondPricePayment`. -/
theorem secondPriceRevenue_eq :
    secondPriceRevenue h u = SymmetricAuction.secondPriceRevenue h u.normalize
      + u 0 0 * ∫ x in (0:ℝ)..h.hi, h.condCdf x x * h.marginalPdf x := by
  rw [secondPriceRevenue, SymmetricAuction.secondPriceRevenue,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (intervalIntegrable_mul_marginalPdf
      continuousOn_secondPricePayment)
      (intervalIntegrable_mul_marginalPdf continuousOn_condCdf_diag |>.const_mul _)]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le h.hi_pos.le] at hx
  simp only [secondPricePayment_eq hx]
  ring

/-- **Headline** (weak revenue ranking, without `v 0 0 = 0`).  With affiliated signals the
first-price equilibrium raises at most the expected revenue of the second-price equilibrium. -/
theorem firstPriceRevenue_le_secondPriceRevenue (haff : h.IsAffiliated) :
    firstPriceRevenue h u ≤ secondPriceRevenue h u := by
  rw [firstPriceRevenue_eq haff, secondPriceRevenue_eq]
  exact add_le_add_left (SymmetricAuction.firstPriceRevenue_le_secondPriceRevenue haff) _

/-- Raising the value, every rival bid and the own bid by `u 0 0` does not change the
first-price payoff.

Proof sketch. The win sets agree: `winSet h.hi (fun y => b y + a) (β + a) = winSet h.hi b β`
(`Set.ext`, `add_lt_add_iff_right`).  The integrands agree:
`u x y - (β + u 0 0) = u.normalize x y - β` (`normalize_apply`, `ring`). -/
theorem firstPricePayoff_add (b : ℝ → ℝ) (x β : ℝ) :
    firstPricePayoff h u (fun y => b y + u 0 0) x (β + u 0 0) =
      SymmetricAuction.firstPricePayoff h u.normalize b x β := by
  have hw : winSet h.hi (fun y => b y + u 0 0) (β + u 0 0) = winSet h.hi b β := by
    ext y
    simp only [winSet, mem_ofPred_eq, add_lt_add_iff_right]
  rw [firstPricePayoff, hw, SymmetricAuction.firstPricePayoff]
  congr 1
  funext y
  simp only [UnnormalizedSignalValue.normalize_toFun]
  ring

/-- **Headline** (first-price equilibrium, without `v 0 0 = 0`).  With affiliated signals and
a value that is strictly increasing in the own signal, the first-price strategy is a best
reply to itself among all real bids.

Proof sketch. For a signal `x` and a bid `β`, apply
`SymmetricAuction.isEquilibrium_firstPrice haff (isStrictMono_normalize.2 hu)` at the bid
`β - u 0 0`, and rewrite both sides with `firstPricePayoff_add` (`sub_add_cancel`;
`Unnormalized.firstPriceBid h u` is `fun y => SymmetricAuction.firstPriceBid h u.normalize y
+ u 0 0` by definition). -/
theorem isEquilibrium_firstPrice (haff : h.IsAffiliated) (hu : u.IsStrictMono) :
    IsEquilibrium h.hi (firstPricePayoff h u) (firstPriceBid h u) := by
  intro x hx β
  have key := SymmetricAuction.isEquilibrium_firstPrice haff (u.isStrictMono_normalize.2 hu) x hx
    (β - u 0 0)
  have hβ := firstPricePayoff_add (h := h) (u := u)
    (SymmetricAuction.firstPriceBid h u.normalize) x (β - u 0 0)
  rw [sub_add_cancel] at hβ
  change firstPricePayoff h u (fun y => SymmetricAuction.firstPriceBid h u.normalize y + u 0 0) x β
    ≤ firstPricePayoff h u (fun y => SymmetricAuction.firstPriceBid h u.normalize y + u 0 0) x
      (SymmetricAuction.firstPriceBid h u.normalize x + u 0 0)
  rw [hβ, firstPricePayoff_add]
  exact key

end Unnormalized

end SymmetricAuction

end Auctions
