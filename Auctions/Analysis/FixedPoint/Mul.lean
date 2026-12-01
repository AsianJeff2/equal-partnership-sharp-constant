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
* `Auctions.FixedPoint.Ivl.neg_max_le_mul_of_mem`, `Auctions.FixedPoint.Ivl.mul_le_max_of_mem`:
  the bounds of a product of two real numbers of either sign, used when both intervals contain
  zero.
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
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  constructor
  · show (lo : ℝ) ≤ r * s * 2 ^ P
    refine le_of_mul_le_mul_right ?_ hP
    calc (lo : ℝ) * 2 ^ P ≤ r * 2 ^ P * (s * 2 ^ P) := h1
      _ = r * s * 2 ^ P * 2 ^ P := by ring
  · show r * s * 2 ^ P ≤ (hi : ℝ)
    refine le_of_mul_le_mul_right ?_ hP
    calc r * s * 2 ^ P * 2 ^ P = r * 2 ^ P * (s * 2 ^ P) := by ring
      _ ≤ (hi : ℝ) * 2 ^ P := h2

/-- The lower bound of a product of two numbers of either sign: for `x ∈ [-A, B]` and
`y ∈ [-C, D]` with `A, B, C, D ≥ 0`, `-max (A * D) (B * C) ≤ x * y`. -/
theorem neg_max_le_mul_of_mem {A B C D x y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hx1 : -A ≤ x) (hx2 : x ≤ B) (hy1 : -C ≤ y) (hy2 : y ≤ D) :
    -max (A * D) (B * C) ≤ x * y := by
  have h1 := le_max_left (A * D) (B * C)
  have h2 := le_max_right (A * D) (B * C)
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · nlinarith [mul_nonneg hx hy, mul_nonneg hA hD]
  · have hBC := mul_nonneg hB hC
    nlinarith [mul_nonneg (sub_nonneg.2 hx2) (neg_nonneg.2 hy),
      mul_nonneg hB (by linarith : 0 ≤ y + C)]
  · nlinarith [mul_nonneg (neg_nonneg.2 hx) (sub_nonneg.2 hy2),
      mul_nonneg hD (by linarith : 0 ≤ x + A)]
  · nlinarith [mul_nonneg (neg_nonneg.2 hx) (neg_nonneg.2 hy), mul_nonneg hA hD]

/-- The upper bound of a product of two numbers of either sign: for `x ∈ [-A, B]` and
`y ∈ [-C, D]` with `A, B, C, D ≥ 0`, `x * y ≤ max (A * C) (B * D)`. -/
theorem mul_le_max_of_mem {A B C D x y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hx1 : -A ≤ x) (hx2 : x ≤ B) (hy1 : -C ≤ y) (hy2 : y ≤ D) :
    x * y ≤ max (A * C) (B * D) := by
  have h := neg_max_le_mul_of_mem hA hB hD hC hx1 hx2 (neg_le_neg hy2) (by linarith : -y ≤ C)
  nlinarith [h]

/-- A lower end `⌊m * n / 2 ^ P⌋` from a lower bound `m * n ≤ z`. Proof: `mulFl_le m n P`,
`Int.ofNat_eq_natCast`, `Int.cast_natCast`, `le_trans`. -/
theorem ofNat_mulFl_le {m n : ℕ} {z : ℝ} (h : (m : ℝ) * n ≤ z) :
    ((Int.ofNat (mulFl m n P) : ℤ) : ℝ) * 2 ^ P ≤ z := by
  have := mulFl_le m n P
  rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  linarith

/-- A lower end `-⌈m * n / 2 ^ P⌉` from a lower bound `-(m * n) ≤ z`. Proof: `le_mulCl m n P`,
`negOf_eq`, `Int.cast_neg`, `Int.cast_natCast`, `neg_mul`, `linarith`. -/
theorem negOf_mulCl_le {m n : ℕ} {z : ℝ} (h : -((m : ℝ) * n) ≤ z) :
    ((negOf (mulCl m n P) : ℤ) : ℝ) * 2 ^ P ≤ z := by
  have := le_mulCl m n P
  rw [negOf_eq, Int.cast_neg, Int.cast_natCast, neg_mul]
  linarith

/-- An upper end `⌈m * n / 2 ^ P⌉` from an upper bound `z ≤ m * n`. Proof: `le_mulCl m n P`,
casts as in `ofNat_mulFl_le`. -/
theorem le_ofNat_mulCl {m n : ℕ} {z : ℝ} (h : z ≤ (m : ℝ) * n) :
    z ≤ ((Int.ofNat (mulCl m n P) : ℤ) : ℝ) * 2 ^ P := by
  have := le_mulCl m n P
  rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  linarith

/-- An upper end `-⌊m * n / 2 ^ P⌋` from an upper bound `z ≤ -(m * n)`. Proof: `mulFl_le m n P`,
casts as in `negOf_mulCl_le`. -/
theorem le_negOf_mulFl {m n : ℕ} {z : ℝ} (h : z ≤ -((m : ℝ) * n)) :
    z ≤ ((negOf (mulFl m n P) : ℤ) : ℝ) * 2 ^ P := by
  have := mulFl_le m n P
  rw [negOf_eq, Int.cast_neg, Int.cast_natCast, neg_mul]
  linarith

/-- A lower end `-⌈max (m * n) (m' * n') / 2 ^ P⌉`. Proof: `natMax_eq`, `Nat.cast_max`,
`Nat.cast_mul` identify the cast of the maximum; `le_shrUp_mul` (cast to `ℝ`) and `negOf_eq` as
in `negOf_mulCl_le`. -/
theorem negOf_shrUp_natMax_le {m n m' n' : ℕ} {z : ℝ}
    (h : -max ((m : ℝ) * n) ((m' : ℝ) * n') ≤ z) :
    ((negOf (shrUp (natMax (Nat.mul m n) (Nat.mul m' n')) P) : ℤ) : ℝ) * 2 ^ P ≤ z := by
  have h1 := le_shrUp_mul (natMax (Nat.mul m n) (Nat.mul m' n')) P
  rw [natMax_eq] at h1 ⊢
  have h2 : ((max (Nat.mul m n) (Nat.mul m' n') : ℕ) : ℝ) = max ((m : ℝ) * n) ((m' : ℝ) * n') := by
    rw [Nat.cast_max]; simp only [Nat.mul_eq, Nat.cast_mul]
  have h3 : ((max (Nat.mul m n) (Nat.mul m' n') : ℕ) : ℝ) ≤
      (shrUp (max (Nat.mul m n) (Nat.mul m' n')) P : ℝ) * 2 ^ P := by exact_mod_cast h1
  rw [negOf_eq, Int.cast_neg, Int.cast_natCast, neg_mul]
  linarith

/-- An upper end `⌈max (m * n) (m' * n') / 2 ^ P⌉`. Proof: as `negOf_shrUp_natMax_le`. -/
theorem le_ofNat_shrUp_natMax {m n m' n' : ℕ} {z : ℝ}
    (h : z ≤ max ((m : ℝ) * n) ((m' : ℝ) * n')) :
    z ≤ ((Int.ofNat (shrUp (natMax (Nat.mul m n) (Nat.mul m' n')) P) : ℤ) : ℝ) * 2 ^ P := by
  have h1 := le_shrUp_mul (natMax (Nat.mul m n) (Nat.mul m' n')) P
  rw [natMax_eq] at h1 ⊢
  have h2 : ((max (Nat.mul m n) (Nat.mul m' n') : ℕ) : ℝ) = max ((m : ℝ) * n) ((m' : ℝ) * n') := by
    rw [Nat.cast_max]; simp only [Nat.mul_eq, Nat.cast_mul]
  have h3 : ((max (Nat.mul m n) (Nat.mul m' n') : ℕ) : ℝ) ≤
      (shrUp (max (Nat.mul m n) (Nat.mul m' n')) P : ℝ) * 2 ^ P := by exact_mod_cast h1
  rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  linarith

/-- Proof: write `x = r * 2 ^ P ∈ [al, ah]`, `y = s * 2 ^ P ∈ [b.lo, b.hi]`, `0 ≤ al`. Cases on
`b.lo`, `b.hi` (`Int.ofNat`, `Int.negSucc`; `Int.cast_natCast`, `Int.cast_negSucc` in `hb`); the
case `0 ≤ b.lo`, `b.hi < 0` contradicts `hb.lo_le_hi`. Each of the three other cases is
`contains_of_mul_bounds` applied to two of the endpoint lemmas `ofNat_mulFl_le`,
`negOf_mulCl_le`, `le_ofNat_mulCl`, `le_negOf_mulFl` at a corner bound:
`al * bl ≤ x * y ≤ ah * bh`; `-(ah * (bl + 1)) ≤ x * y ≤ ah * bh`;
`-(ah * (bl + 1)) ≤ x * y ≤ -(al * (bh + 1))`, each by `nlinarith` from one product of
nonnegative differences. -/
theorem mulPos_sound {al ah : ℕ} (hl : (al : ℝ) ≤ r * 2 ^ P) (hh : r * 2 ^ P ≤ (ah : ℝ))
    (hb : b.Contains P s) : (mulPos al ah P b).Contains P (r * s) := by
  obtain ⟨lo, hi⟩ := b
  obtain ⟨hb1, hb2⟩ := hb
  dsimp only at hb1 hb2
  have hal : (0 : ℝ) ≤ al := Nat.cast_nonneg _
  cases lo with
  | ofNat bl =>
    cases hi with
    | ofNat bh =>
      push_cast [Int.ofNat_eq_natCast] at hb1 hb2
      have hbl : (0 : ℝ) ≤ bl := Nat.cast_nonneg _
      have hbh : (0 : ℝ) ≤ bh := Nat.cast_nonneg _
      apply contains_of_mul_bounds
      · apply ofNat_mulFl_le
        nlinarith [mul_nonneg (sub_nonneg.2 hl) (le_trans hbl hb1),
          mul_nonneg hal (sub_nonneg.2 hb1)]
      · apply le_ofNat_mulCl
        nlinarith [mul_nonneg (sub_nonneg.2 hh) hbh,
          mul_nonneg (le_trans hal hl) (sub_nonneg.2 hb2)]
    | negSucc bh =>
      push_cast [Int.ofNat_eq_natCast] at hb1 hb2
      have hbl : (0 : ℝ) ≤ bl := Nat.cast_nonneg _
      exfalso; linarith
  | negSucc bl =>
    cases hi with
    | ofNat bh =>
      push_cast [Int.ofNat_eq_natCast] at hb1 hb2
      have hbh : (0 : ℝ) ≤ bh := Nat.cast_nonneg _
      have hbl : (0 : ℝ) ≤ bl := Nat.cast_nonneg _
      apply contains_of_mul_bounds
      · apply negOf_mulCl_le
        push_cast
        nlinarith [mul_nonneg (le_trans hal hl) (by linarith : (0 : ℝ) ≤ s * 2 ^ P + (bl + 1)),
          mul_nonneg (sub_nonneg.2 hh) (by linarith : (0 : ℝ) ≤ bl + 1)]
      · apply le_ofNat_mulCl
        nlinarith [mul_nonneg (sub_nonneg.2 hh) hbh,
          mul_nonneg (le_trans hal hl) (sub_nonneg.2 hb2)]
    | negSucc bh =>
      push_cast [Int.ofNat_eq_natCast] at hb1 hb2
      have hbh : (0 : ℝ) ≤ bh := Nat.cast_nonneg _
      have hbl : (0 : ℝ) ≤ bl := Nat.cast_nonneg _
      apply contains_of_mul_bounds
      · apply negOf_mulCl_le
        push_cast
        nlinarith [mul_nonneg (le_trans hal hl) (by linarith : (0 : ℝ) ≤ s * 2 ^ P + (bl + 1)),
          mul_nonneg (sub_nonneg.2 hh) (by linarith : (0 : ℝ) ≤ bl + 1)]
      · apply le_negOf_mulFl
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.2 hl) (by linarith : (0 : ℝ) ≤ -(s * 2 ^ P)),
          mul_nonneg hal (by linarith : (0 : ℝ) ≤ -(s * 2 ^ P) - (bh + 1))]

/-- Proof: as `mulPos_sound`, with `x ∈ [-(al + 1), ah]`. For `0 ≤ b.lo`:
`-((al + 1) * bh) ≤ x * y ≤ ah * bh`. For `b.hi < 0`:
`-(ah * (bl + 1)) ≤ x * y ≤ (al + 1) * (bl + 1)`. For `b.lo < 0 ≤ b.hi`:
`contains_of_mul_bounds` applied to `negOf_shrUp_natMax_le` at `neg_max_le_mul_of_mem` and to
`le_ofNat_shrUp_natMax` at `mul_le_max_of_mem`, with `A = al + 1`, `B = ah`, `C = bl + 1`,
`D = bh` (`Nat.cast_succ`). -/
theorem mulMix_sound {al ah : ℕ} (hl : -((al : ℝ) + 1) ≤ r * 2 ^ P) (hh : r * 2 ^ P ≤ (ah : ℝ))
    (hb : b.Contains P s) : (mulMix al ah P b).Contains P (r * s) := by
  obtain ⟨lo, hi⟩ := b
  obtain ⟨hb1, hb2⟩ := hb
  dsimp only at hb1 hb2
  have hal : (0 : ℝ) ≤ al := Nat.cast_nonneg _
  have hah : (0 : ℝ) ≤ ah := Nat.cast_nonneg _
  cases lo with
  | ofNat bl =>
    cases hi with
    | ofNat bh =>
      push_cast [Int.ofNat_eq_natCast] at hb1 hb2
      have hbl : (0 : ℝ) ≤ bl := Nat.cast_nonneg _
      have hbh : (0 : ℝ) ≤ bh := Nat.cast_nonneg _
      apply contains_of_mul_bounds
      · apply negOf_mulCl_le
        push_cast
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r * 2 ^ P + (al + 1)) (le_trans hbl hb1),
          mul_nonneg (by linarith : (0 : ℝ) ≤ al + 1) (sub_nonneg.2 hb2)]
      · apply le_ofNat_mulCl
        nlinarith [mul_nonneg (sub_nonneg.2 hh) (le_trans hbl hb1),
          mul_nonneg hah (sub_nonneg.2 hb2)]
    | negSucc bh =>
      push_cast [Int.ofNat_eq_natCast] at hb1 hb2
      have hbl : (0 : ℝ) ≤ bl := Nat.cast_nonneg _
      exfalso; linarith
  | negSucc bl =>
    cases hi with
    | ofNat bh =>
      push_cast [Int.ofNat_eq_natCast] at hb1 hb2
      have hbh : (0 : ℝ) ≤ bh := Nat.cast_nonneg _
      have hbl : (0 : ℝ) ≤ bl := Nat.cast_nonneg _
      apply contains_of_mul_bounds
      · apply negOf_shrUp_natMax_le
        push_cast
        exact neg_max_le_mul_of_mem (by linarith) hah (by linarith) hbh hl hh hb1 hb2
      · apply le_ofNat_shrUp_natMax
        push_cast
        exact mul_le_max_of_mem (by linarith) hah (by linarith) hbh hl hh hb1 hb2
    | negSucc bh =>
      push_cast [Int.ofNat_eq_natCast] at hb1 hb2
      have hbh : (0 : ℝ) ≤ bh := Nat.cast_nonneg _
      have hbl : (0 : ℝ) ≤ bl := Nat.cast_nonneg _
      apply contains_of_mul_bounds
      · apply negOf_mulCl_le
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.2 hh) (by linarith : (0 : ℝ) ≤ -(s * 2 ^ P)),
          mul_nonneg hah (by linarith : (0 : ℝ) ≤ s * 2 ^ P + (bl + 1))]
      · apply le_ofNat_mulCl
        push_cast
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r * 2 ^ P + (al + 1))
            (by linarith : (0 : ℝ) ≤ -(s * 2 ^ P)),
          mul_nonneg (by linarith : (0 : ℝ) ≤ al + 1)
              (by linarith : (0 : ℝ) ≤ s * 2 ^ P + (bl + 1))]

/-- Proof: as `mulPos_sound`, with `x ∈ [-(al + 1), -(ah + 1)]`, `x < 0`. For `0 ≤ b.lo`:
`-((al + 1) * bh) ≤ x * y ≤ -((ah + 1) * bl)`. For `b.lo < 0 ≤ b.hi`:
`-((al + 1) * bh) ≤ x * y ≤ (al + 1) * (bl + 1)`. For `b.hi < 0`:
`(ah + 1) * (bh + 1) ≤ x * y ≤ (al + 1) * (bl + 1)`. -/
theorem mulNeg_sound {al ah : ℕ} (hl : -((al : ℝ) + 1) ≤ r * 2 ^ P)
    (hh : r * 2 ^ P ≤ -((ah : ℝ) + 1)) (hb : b.Contains P s) :
    (mulNeg al ah P b).Contains P (r * s) := by
  obtain ⟨lo, hi⟩ := b
  obtain ⟨hb1, hb2⟩ := hb
  dsimp only at hb1 hb2
  have hal : (0 : ℝ) ≤ al := Nat.cast_nonneg _
  have hah : (0 : ℝ) ≤ ah := Nat.cast_nonneg _
  cases lo with
  | ofNat bl =>
    cases hi with
    | ofNat bh =>
      push_cast [Int.ofNat_eq_natCast] at hb1 hb2
      have hbl : (0 : ℝ) ≤ bl := Nat.cast_nonneg _
      have hbh : (0 : ℝ) ≤ bh := Nat.cast_nonneg _
      apply contains_of_mul_bounds
      · apply negOf_mulCl_le
        push_cast
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r * 2 ^ P + (al + 1)) (le_trans hbl hb1),
          mul_nonneg (by linarith : (0 : ℝ) ≤ al + 1) (sub_nonneg.2 hb2)]
      · apply le_negOf_mulFl
        push_cast
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -(r * 2 ^ P) - (ah + 1)) (le_trans hbl hb1),
          mul_nonneg (by linarith : (0 : ℝ) ≤ ah + 1) (sub_nonneg.2 hb1)]
    | negSucc bh =>
      push_cast [Int.ofNat_eq_natCast] at hb1 hb2
      have hbl : (0 : ℝ) ≤ bl := Nat.cast_nonneg _
      exfalso; linarith
  | negSucc bl =>
    cases hi with
    | ofNat bh =>
      push_cast [Int.ofNat_eq_natCast] at hb1 hb2
      have hbh : (0 : ℝ) ≤ bh := Nat.cast_nonneg _
      have hbl : (0 : ℝ) ≤ bl := Nat.cast_nonneg _
      apply contains_of_mul_bounds
      · apply negOf_mulCl_le
        push_cast
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r * 2 ^ P + (al + 1)) hbh,
          mul_nonneg (by linarith : (0 : ℝ) ≤ -(r * 2 ^ P)) (sub_nonneg.2 hb2)]
      · apply le_ofNat_mulCl
        push_cast
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r * 2 ^ P + (al + 1))
            (by linarith : (0 : ℝ) ≤ bl + 1),
          mul_nonneg (by linarith : (0 : ℝ) ≤ -(r * 2 ^ P))
              (by linarith : (0 : ℝ) ≤ s * 2 ^ P + (bl + 1))]
    | negSucc bh =>
      push_cast [Int.ofNat_eq_natCast] at hb1 hb2
      have hbh : (0 : ℝ) ≤ bh := Nat.cast_nonneg _
      have hbl : (0 : ℝ) ≤ bl := Nat.cast_nonneg _
      apply contains_of_mul_bounds
      · apply ofNat_mulFl_le
        push_cast
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -(r * 2 ^ P) - (ah + 1))
            (by linarith : (0 : ℝ) ≤ -(s * 2 ^ P)),
          mul_nonneg (by linarith : (0 : ℝ) ≤ ah + 1)
              (by linarith : (0 : ℝ) ≤ -(s * 2 ^ P) - (bh + 1))]
      · apply le_ofNat_mulCl
        push_cast
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r * 2 ^ P + (al + 1))
            (by linarith : (0 : ℝ) ≤ bl + 1),
          mul_nonneg (by linarith : (0 : ℝ) ≤ -(r * 2 ^ P))
              (by linarith : (0 : ℝ) ≤ s * 2 ^ P + (bl + 1))]

/-- The product interval contains the product. Proof: cases on `a.lo` and `a.hi`; the case
`0 ≤ a.lo`, `a.hi < 0` contradicts `ha.lo_le_hi`; the other three are `mulPos_sound`,
`mulMix_sound`, `mulNeg_sound` after `Int.cast_natCast`, `Int.cast_negSucc` (`push_cast`). -/
theorem mul_sound (ha : a.Contains P r) (hb : b.Contains P s) : (a.mul P b).Contains P (r * s) := by
  obtain ⟨lo, hi⟩ := a
  obtain ⟨ha1, ha2⟩ := ha
  dsimp only at ha1 ha2
  cases lo with
  | ofNat al =>
    cases hi with
    | ofNat ah =>
      push_cast [Int.ofNat_eq_natCast] at ha1 ha2
      exact mulPos_sound ha1 ha2 hb
    | negSucc ah =>
      push_cast [Int.ofNat_eq_natCast] at ha1 ha2
      have hal : (0 : ℝ) ≤ al := Nat.cast_nonneg _
      have hah : (0 : ℝ) ≤ ah := Nat.cast_nonneg _
      exfalso; linarith
  | negSucc al =>
    cases hi with
    | ofNat ah =>
      push_cast [Int.ofNat_eq_natCast] at ha1 ha2
      exact mulMix_sound ha1 ha2 hb
    | negSucc ah =>
      push_cast [Int.ofNat_eq_natCast] at ha1 ha2
      exact mulNeg_sound ha1 ha2 hb

/-- The square interval contains the square. Proof: cases on `a.lo`, `a.hi`; with
`x = r * 2 ^ P`, `r ^ 2 = r * r` and `contains_of_mul_bounds` at the endpoint lemmas:
`al * al ≤ x * x ≤ ah * ah` for `0 ≤ a.lo` (`ofNat_mulFl_le`, `le_ofNat_mulCl`);
`(ah + 1) * (ah + 1) ≤ x * x ≤ (al + 1) * (al + 1)` for `a.hi < 0`; otherwise the lower end is
`0 ≤ x * x` (`mul_self_nonneg`) and the upper end is `le_ofNat_shrUp_natMax` at
`mul_le_max_of_mem` with `A = C = al + 1`, `B = D = ah`. -/
theorem sqr_sound (ha : a.Contains P r) : (a.sqr P).Contains P (r ^ 2) := by
  obtain ⟨lo, hi⟩ := a
  obtain ⟨ha1, ha2⟩ := ha
  dsimp only at ha1 ha2
  rw [sq]
  cases lo with
  | ofNat al =>
    cases hi with
    | ofNat ah =>
      push_cast [Int.ofNat_eq_natCast] at ha1 ha2
      have hal : (0 : ℝ) ≤ al := Nat.cast_nonneg _
      apply contains_of_mul_bounds
      · apply ofNat_mulFl_le
        nlinarith [mul_nonneg (sub_nonneg.2 ha1) (le_trans hal ha1),
          mul_nonneg hal (sub_nonneg.2 ha1)]
      · apply le_ofNat_mulCl
        nlinarith [mul_nonneg (sub_nonneg.2 ha2) (le_trans hal (ha1.trans ha2)),
          mul_nonneg (le_trans hal ha1) (sub_nonneg.2 ha2)]
    | negSucc ah =>
      push_cast [Int.ofNat_eq_natCast] at ha1 ha2
      have hal : (0 : ℝ) ≤ al := Nat.cast_nonneg _
      have hah : (0 : ℝ) ≤ ah := Nat.cast_nonneg _
      exfalso; linarith
  | negSucc al =>
    cases hi with
    | ofNat ah =>
      push_cast [Int.ofNat_eq_natCast] at ha1 ha2
      have hal : (0 : ℝ) ≤ al := Nat.cast_nonneg _
      have hah : (0 : ℝ) ≤ ah := Nat.cast_nonneg _
      apply contains_of_mul_bounds
      · rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_zero, zero_mul]
        exact mul_self_nonneg _
      · apply le_ofNat_shrUp_natMax
        push_cast
        exact mul_le_max_of_mem (by linarith) hah (by linarith) hah ha1 ha2 ha1 ha2
    | negSucc ah =>
      push_cast [Int.ofNat_eq_natCast] at ha1 ha2
      have hal : (0 : ℝ) ≤ al := Nat.cast_nonneg _
      have hah : (0 : ℝ) ≤ ah := Nat.cast_nonneg _
      apply contains_of_mul_bounds
      · apply ofNat_mulFl_le
        push_cast
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -(r * 2 ^ P) - (ah + 1))
            (by linarith : (0 : ℝ) ≤ -(r * 2 ^ P)),
          mul_nonneg (by linarith : (0 : ℝ) ≤ ah + 1)
              (by linarith : (0 : ℝ) ≤ -(r * 2 ^ P) - (ah + 1))]
      · apply le_ofNat_mulCl
        push_cast
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r * 2 ^ P + (al + 1))
            (by linarith : (0 : ℝ) ≤ al + 1),
          mul_nonneg (by linarith : (0 : ℝ) ≤ -(r * 2 ^ P))
              (by linarith : (0 : ℝ) ≤ r * 2 ^ P + (al + 1))]

example : (ofRat 4 (1 / 3)).mul 4 (ofRat 4 (1 / 2)) = ⟨2, 3⟩ ∧
    (ofRat 4 (-1 / 3)).mul 4 (ofRat 4 (1 / 2)) = ⟨-3, -2⟩ ∧
    (ofRat 4 (-1 / 3)).mul 4 (ofRat 4 (-1 / 2)) = ⟨2, 3⟩ ∧
    (⟨-16, 32⟩ : Ivl).mul 4 ⟨-48, 16⟩ = ⟨-96, 48⟩ ∧ (⟨-16, 32⟩ : Ivl).mul 4 ⟨-48, -16⟩ = ⟨-96, 48⟩ ∧
    (⟨-16, 32⟩ : Ivl).sqr 4 = ⟨0, 64⟩ ∧ (⟨-32, -16⟩ : Ivl).sqr 4 = ⟨16, 64⟩ := by decide +kernel

end Auctions.FixedPoint.Ivl
