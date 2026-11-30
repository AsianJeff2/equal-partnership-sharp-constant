/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Affiliation.Conditional

/-!
# Symmetric auctions with interdependent values: setting

The reduced form of a symmetric auction (Krishna, *Auction Theory*, Chapter 6; Milgrom and
Weber, 1982).  A bidder has a signal `x ∈ [0, w]`; `y` is the highest signal among the rivals;
`h : SignalDensity` is their joint density and `v x y = E[V | X = x, Y = y]` is the bidder's
expected value, a `SignalValue w`: continuous, nondecreasing in each argument, `v 0 0 = 0`.

All rivals use a strategy `b : ℝ → ℝ`.  A bidder who bids `β` wins against the rival types in
`winSet w b β = {y ∈ [0, w] | b y < β}` (ties lose; for a continuous strictly increasing `b`
ties have probability zero).  The second-price payoff is
`∫ y in winSet w b β, (v x y - b y) * g(y | x)`, the first-price payoff
`∫ y in winSet w b β, (v x y - β) * g(y | x)`.

What is formalized is the problem of this one bidder.  `IsEquilibrium w payoff b` says that for
every signal `x ∈ [0, w]` the bid `b x` is a best reply, among **all real bids** including bids
that no type makes, when the rivals use `b`.  In a symmetric model every bidder faces this same
problem, and then the condition says that `b` is a symmetric Bayes–Nash equilibrium.  With two
bidders `y` is the rival's signal and the symmetry needed is `h.IsSymmetric`
(`h x y = h y x`); the theorems below do not assume it, because the best-reply property of one
bidder does not need it.  With three or more bidders `h` and `v` come from the joint
distribution of all signals by passing to the highest rival signal; that reduction is not
formalized here.  Its density vanishes at `y = 0`, which `SignalDensity` allows.

Strict monotonicity of `v` in the own signal is the separate predicate
`SignalValue.IsStrictMono`: it is needed only to identify the win set of an equilibrium bid
(`winSet_eq_Ico`), not for the comparisons of deviations to another type's bid.

## Main definitions

* `Auctions.SignalValue`, `SignalValue.diag`, `SignalValue.IsStrictMono`
* `SymmetricAuction.winSet`, `SymmetricAuction.IsEquilibrium`
* `SymmetricAuction.secondPricePayoff`, `SymmetricAuction.firstPricePayoff`
* `SymmetricAuction.secondPriceDev`: the second-price payoff from bidding as type `z`.

## Main statements

* `SymmetricAuction.winSet_eq_Ico`, `SymmetricAuction.winSet_trichotomy`: win sets against a
  continuous strictly increasing strategy.
* `SymmetricAuction.secondPricePayoff_diag`: bidding as type `z` against `b y = v y y`.
-/

open Set Function MeasureTheory intervalIntegral

namespace Auctions

/-- The expected value `v x y = E[V | X = x, Y = y]` of the object to a bidder with signal `x`
when the highest rival signal is `y`, on the square `[0, w]²`: continuous, nondecreasing in
each argument, and `v 0 0 = 0`. -/
structure SignalValue (w : ℝ) where
  /-- The value `v x y`. -/
  toFun : ℝ → ℝ → ℝ
  continuousOn' : ContinuousOn (uncurry toFun) (Icc 0 w ×ˢ Icc 0 w)
  monotoneOn_left' : ∀ y ∈ Icc 0 w, MonotoneOn (fun x => toFun x y) (Icc 0 w)
  monotoneOn_right' : ∀ x ∈ Icc 0 w, MonotoneOn (toFun x) (Icc 0 w)
  map_zero' : toFun 0 0 = 0

namespace SignalValue

variable {w x y : ℝ}

instance : CoeFun (SignalValue w) fun _ => ℝ → ℝ → ℝ := ⟨toFun⟩

variable (v : SignalValue w)

theorem continuousOn : ContinuousOn (uncurry v) (Icc 0 w ×ˢ Icc 0 w) := v.continuousOn'

theorem monotoneOn_left (hy : y ∈ Icc 0 w) : MonotoneOn (fun x => v x y) (Icc 0 w) :=
  v.monotoneOn_left' y hy

theorem monotoneOn_right (hx : x ∈ Icc 0 w) : MonotoneOn (v x) (Icc 0 w) :=
  v.monotoneOn_right' x hx

@[simp] theorem map_zero : v 0 0 = 0 := v.map_zero'

theorem continuousOn_right (hx : x ∈ Icc 0 w) : ContinuousOn (v x) (Icc 0 w) :=
  v.continuousOn.comp (f := fun y : ℝ => (x, y)) (by fun_prop) fun _ hy => ⟨hx, hy⟩

/-- The value is strictly increasing in the own signal. -/
def IsStrictMono : Prop := ∀ y ∈ Icc 0 w, StrictMonoOn (fun x => v x y) (Icc 0 w)

/-- The value on the diagonal, `y ↦ v y y`: the second-price equilibrium strategy. -/
def diag (y : ℝ) : ℝ := v y y

@[simp] theorem diag_apply (y : ℝ) : v.diag y = v y y := rfl

theorem diag_zero : v.diag 0 = 0 := v.map_zero

theorem continuousOn_diag : ContinuousOn v.diag (Icc 0 w) :=
  v.continuousOn.comp (f := fun t : ℝ => (t, t)) (by fun_prop) fun _ ht => ⟨ht, ht⟩

theorem monotoneOn_diag : MonotoneOn v.diag (Icc 0 w) := fun _ hy _ hy' hyy =>
  (v.monotoneOn_left hy hy hy' hyy).trans (v.monotoneOn_right hy' hy hy' hyy)

variable {v}

theorem IsStrictMono.strictMonoOn_diag (hv : v.IsStrictMono) : StrictMonoOn v.diag (Icc 0 w) :=
  fun y hy _ hy' hyy => (hv y hy hy hy' hyy).trans_le (v.monotoneOn_right hy' hy hy' hyy.le)

end SignalValue

namespace SymmetricAuction

variable {w z : ℝ} {b : ℝ → ℝ}

/-- The rival types against which the bid `β` wins when rivals use the strategy `b`: those
`y ∈ [0, w]` with `b y < β`. -/
def winSet (w : ℝ) (b : ℝ → ℝ) (β : ℝ) : Set ℝ := {y ∈ Icc 0 w | b y < β}

/-- The equilibrium condition of the reduced form, for the interim payoff `payoff b x β`
(signal `x`, bid `β`, rivals using `b`): for every signal `x ∈ [0, w]` the bid `b x` is a best
reply among all real bids when the rivals use `b`.  In a symmetric model every bidder faces
this same condition, so it says that `b` is a symmetric Bayes–Nash equilibrium; with two
bidders the symmetry needed is `SignalDensity.IsSymmetric`. -/
def IsEquilibrium (w : ℝ) (payoff : (ℝ → ℝ) → ℝ → ℝ → ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc 0 w, ∀ β : ℝ, payoff b x β ≤ payoff b x (b x)

theorem winSet_subset (w : ℝ) (b : ℝ → ℝ) (β : ℝ) : winSet w b β ⊆ Icc 0 w := fun _ hy => hy.1

/-- The win set against a strategy continuous on `[0, w]` is measurable. -/
theorem measurableSet_winSet (hb : ContinuousOn b (Icc 0 w)) (β : ℝ) :
    MeasurableSet (winSet w b β) := by
  obtain ⟨u, hu, huw⟩ := continuousOn_iff'.1 hb (Iio β) isOpen_Iio
  have : winSet w b β = u ∩ Icc 0 w := by
    rw [← huw]; ext y; simp [winSet, and_comm]
  rw [this]
  exact hu.measurableSet.inter measurableSet_Icc

/-- Against a strictly increasing strategy, the bid of type `z` wins exactly against the types
below `z`. -/
theorem winSet_eq_Ico (hmono : StrictMonoOn b (Icc 0 w)) (hz : z ∈ Icc 0 w) :
    winSet w b (b z) = Ico 0 z := by
  ext y
  simp only [winSet, mem_ofPred_eq, mem_Ico]
  constructor
  · rintro ⟨hy, hlt⟩
    exact ⟨hy.1, (hmono.lt_iff_lt hy hz).1 hlt⟩
  · rintro ⟨hy0, hyz⟩
    have hy : y ∈ Icc 0 w := ⟨hy0, hyz.le.trans hz.2⟩
    exact ⟨hy, hmono hy hz hyz⟩

/-- Against a continuous strictly increasing strategy, a real bid wins against no type, against
every type, or it is the bid of some type `z` and wins against the types below `z`
(`intermediate_value_Icc`). -/
theorem winSet_trichotomy {w : ℝ} {b : ℝ → ℝ} (hw : 0 ≤ w) (hb : ContinuousOn b (Icc 0 w))
    (hmono : StrictMonoOn b (Icc 0 w)) (β : ℝ) :
    winSet w b β = ∅ ∨ winSet w b β = Icc 0 w ∨
      ∃ z ∈ Icc 0 w, b z = β ∧ winSet w b β = Ico 0 z := by
  have h0 : (0:ℝ) ∈ Icc 0 w := ⟨le_rfl, hw⟩
  have hwm : w ∈ Icc 0 w := ⟨hw, le_rfl⟩
  rcases le_or_gt β (b 0) with h1 | h1
  · left
    ext y
    simp only [winSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun hy => h1.trans (hmono.monotoneOn h0 hy hy.1)
  rcases lt_or_ge (b w) β with h2 | h2
  · right; left
    ext y
    simp only [winSet, mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun hy => (hmono.monotoneOn hy hwm hy.2).trans_lt h2
  · right; right
    obtain ⟨z, hz, hzb⟩ := intermediate_value_Icc hw hb ⟨h1.le, h2⟩
    refine ⟨z, hz, hzb, ?_⟩
    ext y
    simp only [winSet, mem_ofPred_eq, mem_Ico, mem_Icc]
    constructor
    · rintro ⟨hy, hlt⟩
      exact ⟨hy.1, (hmono.lt_iff_lt hy hz).1 (hzb ▸ hlt)⟩
    · rintro ⟨hy0, hyz⟩
      have hy : y ∈ Icc 0 w := ⟨hy0, hyz.le.trans hz.2⟩
      exact ⟨hy, hzb ▸ hmono hy hz hyz⟩

/-- A set integral over `[0, z)` is the interval integral from `0` to `z`. -/
theorem setIntegral_Ico_eq_intervalIntegral (hz : 0 ≤ z) (f : ℝ → ℝ) :
    ∫ y in Ico 0 z, f y = ∫ y in (0:ℝ)..z, f y := by
  rw [integral_of_le hz, integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

variable (h : SignalDensity) (v : SignalValue h.hi)

/-- The expected payoff in a second-price auction of a bidder with signal `x` who bids `β`
when the rivals use the strategy `b`: the bidder wins against the rival types in the win set
and then pays the highest rival bid `b y`. -/
noncomputable def secondPricePayoff (b : ℝ → ℝ) (x β : ℝ) : ℝ :=
  ∫ y in winSet h.hi b β, (v x y - b y) * h.condPdf x y

/-- The expected payoff in a first-price auction of a bidder with signal `x` who bids `β` when
the rivals use the strategy `b`: the bidder wins against the rival types in the win set and
then pays the own bid `β`. -/
noncomputable def firstPricePayoff (b : ℝ → ℝ) (x β : ℝ) : ℝ :=
  ∫ y in winSet h.hi b β, (v x y - β) * h.condPdf x y

/-- The second-price payoff of a bidder with signal `x` who bids as type `z` would, when
everyone else bids `v y y`: `∫ y in 0..z, (v x y - v y y) * g(y | x)`. -/
noncomputable def secondPriceDev (x z : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..z, (v x y - v y y) * h.condPdf x y

variable {h v}

/-- Bidding `v z z` against rivals who bid `v y y` gives the type-deviation payoff. -/
theorem secondPricePayoff_diag (hv : v.IsStrictMono) (x : ℝ) (hz : z ∈ Icc 0 h.hi) :
    secondPricePayoff h v v.diag x (v.diag z) = secondPriceDev h v x z := by
  rw [secondPricePayoff, winSet_eq_Ico hv.strictMonoOn_diag hz,
    setIntegral_Ico_eq_intervalIntegral hz.1]
  rfl

end SymmetricAuction

end Auctions
