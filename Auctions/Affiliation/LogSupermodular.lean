/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Log-supermodular functions and total positivity of order two

A function `f` on a lattice is *log-supermodular* on a set `s` if
`f a * f b ≤ f (a ⊔ b) * f (a ⊓ b)` for `a, b ∈ s`.  Random variables with a log-supermodular
joint density are called *affiliated* (Milgrom and Weber, 1982).  For a function of two
linearly ordered variables this is the same as total positivity of order two (TP2):
`f x y' * f x' y ≤ f x y * f x' y'` whenever `x ≤ x'` and `y ≤ y'`, the form used in proofs.

Mathlib has the four functions theorem for finite distributive lattices
(`Mathlib/Combinatorics/SetFamily/FourFunctions.lean`) but no definition of log-supermodular
functions on a general lattice.

## Main definitions

* `Auctions.LogSupermodularOn f s`
* `Auctions.TP2On f s t`, `Auctions.StrictTP2On f s t`

## Main statements

* `Auctions.logSupermodularOn_uncurry_iff_tp2On`: the two notions agree on a product of sets in
  linear orders.
* `Auctions.tp2On_mul`: a product `a x * b y` is TP2 (independence is a case of affiliation).
-/

open Set Function

namespace Auctions

variable {α β R : Type*}

/-- `f` is log-supermodular on `s`: `f a * f b ≤ f (a ⊔ b) * f (a ⊓ b)` for `a, b ∈ s`. -/
def LogSupermodularOn [Lattice α] [Mul R] [LE R] (f : α → R) (s : Set α) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, f a * f b ≤ f (a ⊔ b) * f (a ⊓ b)

/-- `f` is totally positive of order two on `s × t`: `f x y' * f x' y ≤ f x y * f x' y'` for
`x ≤ x'` in `s` and `y ≤ y'` in `t`. -/
def TP2On [LE α] [LE β] [Mul R] [LE R] (f : α → β → R) (s : Set α) (t : Set β) : Prop :=
  ∀ x ∈ s, ∀ x' ∈ s, ∀ y ∈ t, ∀ y' ∈ t, x ≤ x' → y ≤ y' → f x y' * f x' y ≤ f x y * f x' y'

/-- `f` is strictly totally positive of order two on `s × t`:
`f x y' * f x' y < f x y * f x' y'` for `x < x'` in `s` and `y < y'` in `t`. -/
def StrictTP2On [LT α] [LT β] [Mul R] [LT R] (f : α → β → R) (s : Set α) (t : Set β) : Prop :=
  ∀ x ∈ s, ∀ x' ∈ s, ∀ y ∈ t, ∀ y' ∈ t, x < x' → y < y' → f x y' * f x' y < f x y * f x' y'

theorem LogSupermodularOn.mono [Lattice α] [Mul R] [LE R] {f : α → R} {s u : Set α}
    (h : LogSupermodularOn f s) (hu : u ⊆ s) : LogSupermodularOn f u :=
  fun a ha b hb => h a (hu ha) b (hu hb)

theorem TP2On.mono [LE α] [LE β] [Mul R] [LE R] {f : α → β → R} {s s' : Set α} {t t' : Set β}
    (h : TP2On f s t) (hs : s' ⊆ s) (ht : t' ⊆ t) : TP2On f s' t' :=
  fun x hx x' hx' y hy y' hy' => h x (hs hx) x' (hs hx') y (ht hy) y' (ht hy')

section LinearOrder

variable [LinearOrder α] [LinearOrder β] [CommMonoid R] [Preorder R] {f : α → β → R}
  {s : Set α} {t : Set β}

/-- On a product of sets in linear orders, log-supermodularity is total positivity of order
two: for comparable pairs the defining inequality is an equality, and for the two crossed
configurations it is the TP2 inequality. -/
theorem logSupermodularOn_uncurry_iff_tp2On :
    LogSupermodularOn (uncurry f) (s ×ˢ t) ↔ TP2On f s t := by
  constructor
  · intro h x hx x' hx' y hy y' hy' hxx hyy
    have := h (x, y') ⟨hx, hy'⟩ (x', y) ⟨hx', hy⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, uncurry_apply_pair, sup_of_le_right hxx,
      inf_of_le_left hxx, sup_of_le_left hyy, inf_of_le_right hyy] at this
    rwa [mul_comm (f x' y')] at this
  · rintro h ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, uncurry_apply_pair]
    rcases le_total x x' with hxx | hxx <;> rcases le_total y y' with hyy | hyy
    · rw [sup_of_le_right hxx, inf_of_le_left hxx, sup_of_le_right hyy, inf_of_le_left hyy,
        mul_comm]
    · rw [sup_of_le_right hxx, inf_of_le_left hxx, sup_of_le_left hyy, inf_of_le_right hyy]
      exact (h x hx x' hx' y' hy' y hy hxx hyy).trans_eq (mul_comm _ _)
    · rw [sup_of_le_left hxx, inf_of_le_right hxx, sup_of_le_right hyy, inf_of_le_left hyy]
      exact (mul_comm _ _).trans_le ((h x' hx' x hx y hy y' hy' hxx hyy).trans_eq (mul_comm _ _))
    · rw [sup_of_le_left hxx, inf_of_le_right hxx, sup_of_le_left hyy, inf_of_le_right hyy]

/-- A product `a x * b y` is totally positive of order two, with equality. -/
theorem tp2On_mul (a : α → R) (b : β → R) (s : Set α) (t : Set β) :
    TP2On (fun x y => a x * b y) s t :=
  fun x _ x' _ y _ y' _ _ _ => by
    show a x * b y' * (a x' * b y) ≤ a x * b y * (a x' * b y')
    rw [mul_mul_mul_comm, mul_comm (b y'), mul_mul_mul_comm]

end LinearOrder

/-- Strict total positivity implies total positivity: if `x = x'` or `y = y'` the two sides of
the inequality are equal. -/
theorem StrictTP2On.tp2On [PartialOrder α] [PartialOrder β] [CommMonoid R] [Preorder R]
    {f : α → β → R} {s : Set α} {t : Set β} (h : StrictTP2On f s t) : TP2On f s t := by
  intro x hx x' hx' y hy y' hy' hxx hyy
  rcases hxx.eq_or_lt with rfl | hxx
  · exact (mul_comm _ _).le
  rcases hyy.eq_or_lt with rfl | hyy
  · exact le_rfl
  · exact (h x hx x' hx' y hy y' hy' hxx hyy).le

end Auctions
