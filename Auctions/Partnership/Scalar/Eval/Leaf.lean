/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Eval.JSum

/-!
# Evaluator of the scalar problem: the tests on a box

A `Box` is a product of three rational intervals for `(A, B, k)`.  `checkLeaf P c kind b` is a
Boolean test, computed with the fixed-point intervals at the scale `2 ^ P`, whose value `true`
implies `c * DAB A B k ≤ psi A B` on the box (`Scalar.checkLeaf_sound` in
`Auctions.Partnership.Scalar.Eval.Sound`).  The three kinds of test:

* `LeafKind.ordered`: `1 ≤ x + y` on the box (with `x = A ^ (1 / k)`, `y = B ^ (1 / k)`) and
  `c ≤ 1`; no evaluation of the denominator;
* `LeafKind.zero`: an enclosure of the denominator on the box, from the ordered formula and a
  bound of the difference of the two formulas (`zeroI`), valid on both sides of `x + y = 1`;
* `LeafKind.first`: the centred form of first order on a box inside the overlap region
  `x + y < 1`: the value at the midpoint minus the bounds of the three partial derivatives
  times the half-widths.  On the box the integral `Hint` and its derivative in `k` are enclosed
  from two corners (`hintC`).

A statement on the diagonal `B = A` is obtained from a box whose intervals of `A` and `B`
coincide.

`checkUpper` tests `psi A B ≤ c * DAB A B k` at a rational point, and `checkAnti` tests
`4 ≤ c * (1 - k) * antiS A B k` and `x + y < 1` on a box.  This file contains the definitions
and evaluations by the kernel; the statements about them are in
`Auctions.Partnership.Scalar.Eval.SoundPre` and `Auctions.Partnership.Scalar.Eval.Sound`.
-/

namespace Auctions.Scalar

open FixedPoint FixedPoint.Ivl Extremal

/-- A box: three rational intervals `[·.1, ·.2]` for the atom masses `A`, `B` and for `k`. -/
structure Box where
  /-- The interval of `A`. -/
  A : ℚ × ℚ
  /-- The interval of `B`. -/
  B : ℚ × ℚ
  /-- The interval of `k`. -/
  k : ℚ × ℚ

/-- The kinds of test on a box. -/
inductive LeafKind
  /-- The box lies in `1 ≤ x + y`. -/
  | ordered
  /-- An enclosure of the denominator valid on both sides of `x + y = 1`. -/
  | zero
  /-- The centred form of first order, on a box in `x + y < 1`. -/
  | first
  deriving DecidableEq

/-- The interval, rounded outward, of a pair of rational ends. -/
def ratI (P : ℕ) (q : ℚ × ℚ) : Ivl := ⟨(Ivl.ofRat P q.1).lo, (Ivl.ofRat P q.2).hi⟩

/-- The interval `[0, max a.hi 0]`. -/
def posPart (a : Ivl) : Ivl := ⟨Int.ofNat 0, Int.ofNat (natOf a.hi)⟩

/-- The test `0 < A ≤ 1`, `0 < B ≤ 1`, `0 < k < 1` on the three intervals. -/
def boxOk (P : ℕ) (A B K : Ivl) : Bool :=
  posB A && intLe A.hi (one P).hi && posB B && intLe B.hi (one P).hi && posB K &&
    intLe (iadd K.hi (Int.ofNat 1)) (one P).lo

/-- The quantities shared by the formulas on the overlap region, for intervals of `A`, `B`,
`k`. -/
structure Pre where
  /-- `log A`. -/
  lA : Ivl
  /-- `log B`. -/
  lB : Ivl
  /-- `x = A ^ (1 / k)`. -/
  x : Ivl
  /-- `y = B ^ (1 / k)`. -/
  y : Ivl
  /-- `1 - x`. -/
  u : Ivl
  /-- `1 - y`. -/
  v : Ivl
  /-- `log (1 - x)`. -/
  lu : Ivl
  /-- `log (1 - y)`. -/
  lv : Ivl
  /-- `1 - k`. -/
  omk : Ivl
  /-- `(1 - x) ^ (1 - k)`. -/
  pu : Ivl
  /-- `(1 - y) ^ (1 - k)`. -/
  pv : Ivl

/-- The shared quantities. -/
def pre (P : ℕ) (A B K : Ivl) : Pre :=
  let lA := A.logI P
  let lB := B.logI P
  let x := rootI P lA K
  let y := rootI P lB K
  let u := (one P).sub x
  let v := (one P).sub y
  let lu := u.logI P
  let lv := v.logI P
  let omk := (one P).sub K
  ⟨lA, lB, x, y, u, v, lu, lv, omk, expMul P omk lu, expMul P omk lv⟩

/-- The test `0 < x`, `0 < y`, `0 < 1 - x`, `0 < 1 - y` and `x + y < 1` on the intervals. -/
def preOk (P : ℕ) (p : Pre) : Bool :=
  posB p.x && posB p.y && posB p.u && posB p.v && ltB (p.x.add p.y) (one P)

/-- The overlap formula `DABov A B k`, with `H` an enclosure of `Hint x y k`. -/
def dabI (P : ℕ) (A B K : Ivl) (p : Pre) (H : Ivl) : Ivl :=
  ((((p.omk.add (K.mul P (p.x.add p.y))).add (A.add B)).sub (dbl (A.mul P p.pv))).sub
    (dbl (B.mul P p.pu))).add (dbl ((p.omk.mul P (A.mul P B)).mul P H))

/-- The derivative `1 + x / A - 2 * (1 - y) ^ (1 - k) + 2 * (1 - k) * B * H` of `DAB` in `A`. -/
def dAI (P : ℕ) (A B x pv omk H : Ivl) : Ivl :=
  (((one P).add (x.divPos P A)).sub (dbl pv)).add (dbl ((omk.mul P B).mul P H))

/-- The derivative `DABk A B k` of `DAB` in `k`, with `H` enclosing `Hint` and `HintK`. -/
def dKI (P : ℕ) (A B K : Ivl) (p : Pre) (H : JPair) : Ivl :=
  (((((p.x.add p.y).sub (one P)).sub (((p.x.mul P p.lA).add (p.y.mul P p.lB)).divPos P K)).add
    (dbl ((A.mul P p.pv).mul P p.lv))).add (dbl ((B.mul P p.pu).mul P p.lu))).add
    (dbl ((A.mul P B).mul P ((p.omk.mul P H.jk).sub H.j)))

/-- The bound of the loss of the centred form, rounded up: the sum over the three coordinates
of the largest absolute value of the derivative times the radius. -/
def lossN (P : ℕ) (GA GB GK A B K : Ivl) : ℕ :=
  shrUp (Nat.add (Nat.add (Nat.mul (magN GA) (radN A)) (Nat.mul (magN GB) (radN B)))
    (Nat.mul (magN GK) (radN K))) P

/-- The value `psi - c * DAB` at the midpoint of the box. -/
def centreI (P : ℕ) (c A B K : Ivl) : Ivl :=
  (psiI P (midI A) (midI B)).sub (c.mul P (dabI P (midI A) (midI B) (midI K)
    (pre P (midI A) (midI B) (midI K))
    (hintI P (pre P (midI A) (midI B) (midI K)).x (pre P (midI A) (midI B) (midI K)).y
      (pre P (midI A) (midI B) (midI K)).u (pre P (midI A) (midI B) (midI K)).v (midI K)).j))

/-- The three partial derivatives of `psi - c * DAB` on the box. -/
def gradI (P : ℕ) (c A B K : Ivl) (p : Pre) (H : JPair) : Ivl × Ivl × Ivl :=
  (((dbl B).sub (one P)).sub (c.mul P (dAI P A B p.x p.pv p.omk H.j)),
    ((dbl A).sub (one P)).sub (c.mul P (dAI P B A p.y p.pu p.omk H.j)),
    (c.mul P (dKI P A B K p H)).neg)

/-- The three partial derivatives on the box, with the shared quantities of the box and the
corner enclosure of `Hint` and `HintK`. -/
def gradBox (P : ℕ) (c A B K : Ivl) : Ivl × Ivl × Ivl :=
  gradI P c A B K (pre P A B K) (hintC P (pre P A B K).x (pre P A B K).y K)

/-- The test of first order: the box is in the overlap region and the value at the midpoint is
at least the bound of the loss. -/
def checkFirst (P : ℕ) (c A B K : Ivl) : Bool :=
  boxOk P A B K && preOk P (pre P A B K) && preOk P (pre P (midI A) (midI B) (midI K)) &&
    intLe (Int.ofNat (lossN P (gradBox P c A B K).1 (gradBox P c A B K).2.1
      (gradBox P c A B K).2.2 A B K)) (centreI P c A B K).lo

/-- The ordered formula `A + B - k * (x + y) - 1 + k`. -/
def ordI (P : ℕ) (A B K x y : Ivl) : Ivl :=
  (((A.add B).sub (K.mul P (x.add y))).sub (one P)).add K

/-- The factor `max (1 - A * w ^ (-k)) 0`, for `w` in `W`. -/
def facI (P : ℕ) (A K W : Ivl) : Ivl :=
  posPart ((one P).sub (A.mul P (expMul P K.neg (W.logI P))))

/-- An enclosure of `DAB A B k` on a box that may meet both regions: the ordered formula
`A + B - k * (x + y) - 1 + k`, and above it
`2 * (1 - k) * g * f₁ * f₂` with `g = max (1 - x - y) 0`, `f₁ = max (1 - A * (1 - y) ^ (-k)) 0`,
`f₂ = max (1 - B * (1 - x) ^ (-k)) 0`; on the part `x + y < 1` of the box, `1 - y` lies in
`[x.lo, (1 - y).hi]` and `1 - x` in `[y.lo, (1 - x).hi]`. -/
def zeroI (P : ℕ) (A B K : Ivl) : Ivl :=
  let x := rootI P (A.logI P) K
  let y := rootI P (B.logI P) K
  (ordI P A B K x y).add (dbl (((one P).sub K).mul P
    (((posPart (((one P).sub x).sub y)).mul P (facI P A K ⟨x.lo, ((one P).sub y).hi⟩)).mul P
      (facI P B K ⟨y.lo, ((one P).sub x).hi⟩))))

/-- The test of order zero. -/
def checkZero (P : ℕ) (c A B K : Ivl) : Bool :=
  boxOk P A B K && posB (rootI P (A.logI P) K) && posB (rootI P (B.logI P) K) &&
    leB (c.mul P (zeroI P A B K)) (psiI P A B)

/-- The test for a box in the ordered region `1 ≤ x + y`, with `c ≤ 1`. -/
def checkOrdered (P : ℕ) (c A B K : Ivl) : Bool :=
  boxOk P A B K && intLe c.hi (one P).lo &&
    leB (one P) ((rootI P (A.logI P) K).add (rootI P (B.logI P) K))

/-- The test of the given kind on three intervals. -/
def checkIvl (P : ℕ) (c : Ivl) (kind : LeafKind) (A B K : Ivl) : Bool :=
  LeafKind.casesOn (motive := fun _ => Bool) kind (checkOrdered P c A B K) (checkZero P c A B K)
    (checkFirst P c A B K)

/-- The test on a box: `true` implies `c * DAB A B k ≤ psi A B` on the box. -/
def checkLeaf (P : ℕ) (c : ℚ) (kind : LeafKind) (b : Box) : Bool :=
  checkIvl P (Ivl.ofRat P c) kind (ratI P b.A) (ratI P b.B) (ratI P b.k)

/-- The test at a rational point of the overlap region: `true` implies
`psi a b ≤ c * DAB a b k`. -/
def checkUpper (P : ℕ) (c a b k : ℚ) : Bool :=
  boxOk P (Ivl.ofRat P a) (Ivl.ofRat P b) (Ivl.ofRat P k) &&
    preOk P (pre P (Ivl.ofRat P a) (Ivl.ofRat P b) (Ivl.ofRat P k)) &&
    leB (psiI P (Ivl.ofRat P a) (Ivl.ofRat P b))
      ((Ivl.ofRat P c).mul P (dabI P (Ivl.ofRat P a) (Ivl.ofRat P b) (Ivl.ofRat P k)
        (pre P (Ivl.ofRat P a) (Ivl.ofRat P b) (Ivl.ofRat P k))
        (hintI P (pre P (Ivl.ofRat P a) (Ivl.ofRat P b) (Ivl.ofRat P k)).x
          (pre P (Ivl.ofRat P a) (Ivl.ofRat P b) (Ivl.ofRat P k)).y
          (pre P (Ivl.ofRat P a) (Ivl.ofRat P b) (Ivl.ofRat P k)).u
          (pre P (Ivl.ofRat P a) (Ivl.ofRat P b) (Ivl.ofRat P k)).v (Ivl.ofRat P k)).j))

/-- The term `x / (k * A ^ 2) * (2 * B * (1 - x) ^ (-k) - 1)` of `antiS`, with `lu` an enclosure
of `log (1 - x)`. -/
def antiTerm (P : ℕ) (A B K x lu : Ivl) : Ivl :=
  (x.divPos P (K.mul P (A.sqr P))).mul P ((dbl (B.mul P (expMul P K.neg lu))).sub (one P))

/-- The antidiagonal curvature `antiS A B k`, with `H` an enclosure of `Hint x y k`. -/
def antiI (P : ℕ) (A B K : Ivl) (p : Pre) (H : Ivl) : Ivl :=
  ((dbl (dbl H)).add (antiTerm P A B K p.x p.lu)).add (antiTerm P B A K p.y p.lv)

/-- The test of the convexity condition on three intervals. -/
def checkAntiIvl (P : ℕ) (c A B K : Ivl) : Bool :=
  boxOk P A B K && preOk P (pre P A B K) && posB (K.mul P (A.sqr P)) &&
    posB (K.mul P (B.sqr P)) &&
    leB (natI P 4) ((c.mul P (pre P A B K).omk).mul P (antiI P A B K (pre P A B K)
      (hintC P (pre P A B K).x (pre P A B K).y K).j))

/-- The test on a box: `true` implies `4 ≤ c * (1 - k) * antiS A B k` and
`A ^ (1 / k) + B ^ (1 / k) < 1` on the box. -/
def checkAnti (P : ℕ) (c : ℚ) (b : Box) : Bool :=
  checkAntiIvl P (Ivl.ofRat P c) (ratI P b.A) (ratI P b.B) (ratI P b.k)

end Auctions.Scalar
