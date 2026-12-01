/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.FixedPoint.Basic

/-!
# Products and squares of fixed-point intervals

The product of two intervals for all sign combinations and the square, rounded outward. The
product first reads the signs of the four endpoints (`Int.casesOn`) and then computes two
products of natural numbers (four when both intervals contain zero in their interior), each
shifted by `P` binary places with the rounding direction of its endpoint.

## Main statements

* `Auctions.FixedPoint.Ivl.mul_sound`: the product interval contains the product.
* `Auctions.FixedPoint.Ivl.sqr_sound`: the square interval contains the square.
-/

namespace Auctions.FixedPoint.Ivl

/-- The interval `[0, 0]`, returned for inputs with `hi < lo`. -/
def zero : Ivl := ⟨Int.ofNat 0, Int.ofNat 0⟩

/-- The product of `[al, ah]` (natural numbers) and `b`. -/
def mulPos (al ah P : ℕ) (b : Ivl) : Ivl :=
  Int.casesOn (motive := fun _ => Ivl) b.lo
    (fun bl => Int.casesOn (motive := fun _ => Ivl) b.hi
      (fun bh => ⟨Int.ofNat (mulFl al bl P), Int.ofNat (mulCl ah bh P)⟩) (fun _ => zero))
    (fun bl => Int.casesOn (motive := fun _ => Ivl) b.hi
      (fun bh => ⟨negOf (mulCl ah (Nat.succ bl) P), Int.ofNat (mulCl ah bh P)⟩)
      (fun bh => ⟨negOf (mulCl ah (Nat.succ bl) P), negOf (mulFl al (Nat.succ bh) P)⟩))

/-- The product of `[-(al + 1), ah]` and `b`. -/
def mulMix (al ah P : ℕ) (b : Ivl) : Ivl :=
  Int.casesOn (motive := fun _ => Ivl) b.lo
    (fun _ => Int.casesOn (motive := fun _ => Ivl) b.hi
      (fun bh => ⟨negOf (mulCl (Nat.succ al) bh P), Int.ofNat (mulCl ah bh P)⟩) (fun _ => zero))
    (fun bl => Int.casesOn (motive := fun _ => Ivl) b.hi
      (fun bh =>
        ⟨negOf (shrUp (natMax (Nat.mul (Nat.succ al) bh) (Nat.mul ah (Nat.succ bl))) P),
          Int.ofNat (shrUp (natMax (Nat.mul (Nat.succ al) (Nat.succ bl)) (Nat.mul ah bh)) P)⟩)
      (fun _ => ⟨negOf (mulCl ah (Nat.succ bl) P),
        Int.ofNat (mulCl (Nat.succ al) (Nat.succ bl) P)⟩))

/-- The product of `[-(al + 1), -(ah + 1)]` and `b`. -/
def mulNeg (al ah P : ℕ) (b : Ivl) : Ivl :=
  Int.casesOn (motive := fun _ => Ivl) b.lo
    (fun bl => Int.casesOn (motive := fun _ => Ivl) b.hi
      (fun bh => ⟨negOf (mulCl (Nat.succ al) bh P), negOf (mulFl (Nat.succ ah) bl P)⟩)
      (fun _ => zero))
    (fun bl => Int.casesOn (motive := fun _ => Ivl) b.hi
      (fun bh => ⟨negOf (mulCl (Nat.succ al) bh P),
        Int.ofNat (mulCl (Nat.succ al) (Nat.succ bl) P)⟩)
      (fun bh => ⟨Int.ofNat (mulFl (Nat.succ ah) (Nat.succ bh) P),
        Int.ofNat (mulCl (Nat.succ al) (Nat.succ bl) P)⟩))

/-- The product, for all sign combinations. -/
def mul (a : Ivl) (P : ℕ) (b : Ivl) : Ivl :=
  Int.casesOn (motive := fun _ => Ivl) a.lo
    (fun al => Int.casesOn (motive := fun _ => Ivl) a.hi (fun ah => mulPos al ah P b)
      (fun _ => zero))
    (fun al => Int.casesOn (motive := fun _ => Ivl) a.hi (fun ah => mulMix al ah P b)
      (fun ah => mulNeg al ah P b))

/-- The square. -/
def sqr (a : Ivl) (P : ℕ) : Ivl :=
  Int.casesOn (motive := fun _ => Ivl) a.lo
    (fun al => Int.casesOn (motive := fun _ => Ivl) a.hi
      (fun ah => ⟨Int.ofNat (mulFl al al P), Int.ofNat (mulCl ah ah P)⟩) (fun _ => zero))
    (fun al => Int.casesOn (motive := fun _ => Ivl) a.hi
      (fun ah => ⟨Int.ofNat 0,
        Int.ofNat (shrUp (natMax (Nat.mul (Nat.succ al) (Nat.succ al)) (Nat.mul ah ah)) P)⟩)
      (fun ah => ⟨Int.ofNat (mulFl (Nat.succ ah) (Nat.succ ah) P),
        Int.ofNat (mulCl (Nat.succ al) (Nat.succ al) P)⟩))

variable {P : ℕ} {a b : Ivl} {r s : ℝ}

/-- From bounds at the scale `2 ^ P * 2 ^ P` to containment. Proof: the hypotheses are
`lo * 2 ^ P ≤ (r * s * 2 ^ P) * 2 ^ P ≤ hi * 2 ^ P` after `ring_nf`; cancel `2 ^ P > 0`
(`le_of_mul_le_mul_right`). -/
theorem contains_of_mul_bounds {lo hi : ℤ}
    (h1 : (lo : ℝ) * 2 ^ P ≤ r * 2 ^ P * (s * 2 ^ P))
    (h2 : r * 2 ^ P * (s * 2 ^ P) ≤ (hi : ℝ) * 2 ^ P) : Contains P ⟨lo, hi⟩ (r * s) := by
  sorry

/-- Proof: write `x = r * 2 ^ P ∈ [al, ah]`, `y = s * 2 ^ P ∈ [b.lo, b.hi]`, `0 ≤ al`. Cases on
`b.lo`, `b.hi` (`Int.ofNat`, `Int.negSucc`); the case `0 ≤ b.lo`, `b.hi < 0` contradicts
`hb.lo_le_hi`. In the three other cases apply `contains_of_mul_bounds` with `mulFl_le`,
`le_mulCl`, `negOf_eq` (`Int.cast_neg`, `Int.cast_natCast`) and the corner bounds
`al * bl ≤ x * y ≤ ah * bh`; `-(ah * (bl + 1)) ≤ x * y ≤ ah * bh`;
`-(ah * (bl + 1)) ≤ x * y ≤ -(al * (bh + 1))`, each by `nlinarith` from products of the
nonnegative differences. -/
theorem mulPos_sound {al ah : ℕ} (hl : (al : ℝ) ≤ r * 2 ^ P) (hh : r * 2 ^ P ≤ (ah : ℝ))
    (hb : b.Contains P s) : (mulPos al ah P b).Contains P (r * s) := by
  sorry

/-- Proof: as `mulPos_sound`, with `x ∈ [-(al + 1), ah]`. For `0 ≤ b.lo`:
`-((al + 1) * bh) ≤ x * y ≤ ah * bh`. For `b.hi < 0`:
`-(ah * (bl + 1)) ≤ x * y ≤ (al + 1) * (bl + 1)`. For `b.lo < 0 ≤ b.hi`: split on the signs of
`x` and `y`; `x * y ≥ -max ((al + 1) * bh) (ah * (bl + 1))` and
`x * y ≤ max ((al + 1) * (bl + 1)) (ah * bh)` (`natMax_eq`, `le_max_left`, `le_max_right`,
`le_shrUp_mul`). -/
theorem mulMix_sound {al ah : ℕ} (hl : -((al : ℝ) + 1) ≤ r * 2 ^ P) (hh : r * 2 ^ P ≤ (ah : ℝ))
    (hb : b.Contains P s) : (mulMix al ah P b).Contains P (r * s) := by
  sorry

/-- Proof: as `mulPos_sound`, with `x ∈ [-(al + 1), -(ah + 1)]`, `x < 0`. For `0 ≤ b.lo`:
`-((al + 1) * bh) ≤ x * y ≤ -((ah + 1) * bl)`. For `b.lo < 0 ≤ b.hi`:
`-((al + 1) * bh) ≤ x * y ≤ (al + 1) * (bl + 1)`. For `b.hi < 0`:
`(ah + 1) * (bh + 1) ≤ x * y ≤ (al + 1) * (bl + 1)`. -/
theorem mulNeg_sound {al ah : ℕ} (hl : -((al : ℝ) + 1) ≤ r * 2 ^ P)
    (hh : r * 2 ^ P ≤ -((ah : ℝ) + 1)) (hb : b.Contains P s) :
    (mulNeg al ah P b).Contains P (r * s) := by
  sorry

/-- The product interval contains the product. Proof: cases on `a.lo` and `a.hi`; the case
`0 ≤ a.lo`, `a.hi < 0` contradicts `ha.lo_le_hi`; the other three are `mulPos_sound`,
`mulMix_sound`, `mulNeg_sound` after `Int.cast_natCast`, `Int.cast_negSucc` (`push_cast`). -/
theorem mul_sound (ha : a.Contains P r) (hb : b.Contains P s) : (a.mul P b).Contains P (r * s) := by
  sorry

/-- The square interval contains the square. Proof: cases on `a.lo`, `a.hi`; with
`x = r * 2 ^ P`, `r ^ 2 = r * r` and `contains_of_mul_bounds`: `al * al ≤ x * x ≤ ah * ah` for
`0 ≤ a.lo`; `(ah + 1) ^ 2 ≤ x * x ≤ (al + 1) ^ 2` for `a.hi < 0`; `0 ≤ x * x ≤ max ..` otherwise
(`natMax_eq`, `abs_le`, `sq_le_sq'`). -/
theorem sqr_sound (ha : a.Contains P r) : (a.sqr P).Contains P (r ^ 2) := by
  sorry

example : (ofRat 4 (1 / 3)).mul 4 (ofRat 4 (1 / 2)) = ⟨2, 3⟩ ∧
    (ofRat 4 (-1 / 3)).mul 4 (ofRat 4 (1 / 2)) = ⟨-3, -2⟩ ∧
    (ofRat 4 (-1 / 3)).mul 4 (ofRat 4 (-1 / 2)) = ⟨2, 3⟩ ∧
    (⟨-16, 32⟩ : Ivl).mul 4 ⟨-48, 16⟩ = ⟨-96, 48⟩ ∧ (⟨-16, 32⟩ : Ivl).mul 4 ⟨-48, -16⟩ = ⟨-96, 48⟩ ∧
    (⟨-16, 32⟩ : Ivl).sqr 4 = ⟨0, 64⟩ ∧ (⟨-32, -16⟩ : Ivl).sqr 4 = ⟨16, 64⟩ := by decide +kernel

end Auctions.FixedPoint.Ivl
