/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Eval.Leaf
import Auctions.Partnership.Scalar.Eval.Real
import Auctions.Partnership.Scalar.Antidiagonal

/-!
# Evaluator of the scalar problem: the enclosures of the formulas on a box

For intervals `A`, `B`, `K` that contain the real numbers `a`, `b`, `k`, the interval formulas
of `Auctions.Partnership.Scalar.Eval.Leaf` contain the real expressions they stand for: the
shared quantities (`pre_spec`), the integral `Hint` and its derivative (`hint_pre_sound`), the
denominator (`dabI_sound`), its partial derivatives (`dAI_sound`, `dKI_sound`), the
antidiagonal curvature (`antiI_sound`) and the enclosure of order zero (`zeroI_sound`).
-/

open Set

namespace Auctions.Scalar

open FixedPoint FixedPoint.Ivl Extremal

variable {P : ℕ} {A B K H : Ivl} {a b k r : ℝ}

/-- Proof: `Ivl.ofRat_sound` at both ends; the lower end of the enclosure of `q.1` is below
`q.1 * 2 ^ P ≤ r * 2 ^ P`, and likewise above (`mul_le_mul_of_nonneg_right`). -/
theorem ratI_sound {q : ℚ × ℚ} (h : r ∈ Icc (q.1 : ℝ) q.2) : (ratI P q).Contains P r := by
  sorry

/-- Proof: both ends are natural numbers; `natOf_eq`, `Int.toNat_of_nonneg` or
`Int.le_toNat`-style: `r * 2 ^ P ≤ a.hi ≤ max a.hi 0`. -/
theorem posPart_sound {a : Ivl} (h0 : 0 ≤ r) (h : r * 2 ^ P ≤ (a.hi : ℝ)) :
    (posPart a).Contains P r := by
  sorry

/-- The midpoint and the radius.  Proof: `midZ_mem` (with `Contains.lo_le_hi`), division by
`2 ^ P > 0` (`div_mul_cancel₀`), `abs_le` and `Int.cast_le`. -/
theorem midI_sound {a : Ivl} (ha : a.Contains P r) :
    (midI a).Contains P ((midZ a : ℝ) / 2 ^ P) ∧ a.Contains P ((midZ a : ℝ) / 2 ^ P) ∧
      |r - (midZ a : ℝ) / 2 ^ P| * 2 ^ P ≤ (radN a : ℝ) := by
  sorry

/-- The real content of `boxOk`.  Proof: `Bool.and_eq_true`, `posB_iff`, `intLe_iff`,
`iadd_eq`; `(one P).lo = (one P).hi = 2 ^ P` (`Nat.shiftLeft_eq`); divide the containments by
`2 ^ P > 0`. -/
theorem boxOk_real (h : boxOk P A B K = true) (hA : A.Contains P a) (hB : B.Contains P b)
    (hK : K.Contains P k) :
    a ∈ Ioc (0:ℝ) 1 ∧ b ∈ Ioc (0:ℝ) 1 ∧ k ∈ Ioo (0:ℝ) 1 ∧ 0 < A.lo ∧ 0 < B.lo ∧ 0 < K.lo ∧
      K.hi < 2 ^ P := by
  sorry

/-- What the shared quantities of a box enclose at a point `(a, b, k)`. -/
structure Pre.Spec (P : ℕ) (p : Pre) (a b k : ℝ) : Prop where
  lA : p.lA.Contains P (Real.log a)
  lB : p.lB.Contains P (Real.log b)
  x : p.x.Contains P (a ^ (1 / k))
  y : p.y.Contains P (b ^ (1 / k))
  u : p.u.Contains P (1 - a ^ (1 / k))
  v : p.v.Contains P (1 - b ^ (1 / k))
  lu : p.lu.Contains P (Real.log (1 - a ^ (1 / k)))
  lv : p.lv.Contains P (Real.log (1 - b ^ (1 / k)))
  omk : p.omk.Contains P (1 - k)
  pu : p.pu.Contains P ((1 - a ^ (1 / k)) ^ (1 - k))
  pv : p.pv.Contains P ((1 - b ^ (1 / k)) ^ (1 - k))
  xpos : 0 < p.x.lo
  ypos : 0 < p.y.lo
  upos : 0 < p.u.lo
  vpos : 0 < p.v.lo
  ov : a ^ (1 / k) + b ^ (1 / k) < 1

/-- The enclosures of `a ^ (1 / k)` and `b ^ (1 / k)`.  Proof: `boxOk_real`, `Ivl.log_sound`,
`rootI_sound`. -/
theorem root_sound (h : boxOk P A B K = true) (hA : A.Contains P a) (hB : B.Contains P b)
    (hK : K.Contains P k) :
    (rootI P (A.logI P) K).Contains P (a ^ (1 / k)) ∧
      (rootI P (B.logI P) K).Contains P (b ^ (1 / k)) := by
  sorry

/-- The shared quantities.  Proof: `root_sound`; `sub_sound` with `one_sound` for `u`, `v`,
`omk`; from `hp` (`Bool.and_eq_true`, `posB_iff`) the four lower ends are positive, so
`1 - x > 0`, `1 - y > 0` and `Ivl.log_sound`, `expMul_sound` give `lu`, `lv`, `pu`, `pv`;
`lt_of_ltB` with `add_sound`, `one_sound` gives the overlap condition. -/
theorem pre_spec (h : boxOk P A B K = true) (hp : preOk P (pre P A B K) = true)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    (pre P A B K).Spec P a b k := by
  sorry

/-- The enclosures of `Hint` and `HintK`.  Proof: `hintI_sound` with the fields of `hs`,
`boxOk_real` and `hs.ov.le`. -/
theorem hint_pre_sound {p : Pre} (h : boxOk P A B K = true) (hs : p.Spec P a b k)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    (hintI P p.x p.y p.u p.v K).j.Contains P (Hint (a ^ (1 / k)) (b ^ (1 / k)) k) ∧
      (hintI P p.x p.y p.u p.v K).jk.Contains P (HintK (a ^ (1 / k)) (b ^ (1 / k)) k) := by
  sorry

/-- The enclosure of the denominator on the overlap region.  Proof:
`DAB_eq_of_overlap hk.ne' ha.le hb.le hs.ov`, unfold `DABov` and `dabI`; `add_sound`,
`sub_sound`, `mul_sound`, `dbl_sound` with the fields of `hs`; `ring_nf` to match the
association. -/
theorem dabI_sound {p : Pre} (hs : p.Spec P a b k) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k)
    (hH : H.Contains P (Hint (a ^ (1 / k)) (b ^ (1 / k)) k)) :
    (dabI P A B K p H).Contains P (DAB a b k) := by
  sorry

/-- The enclosure of the formula of the derivative in an atom mass, from enclosures of its
parts.  Proof: `add_sound`, `sub_sound`, `mul_sound`, `dbl_sound`, `one_sound`,
`divPos_sound hx hA h0`. -/
theorem dAI_sound {x pv omk : Ivl} {xr pr hr : ℝ} (hA : A.Contains P a) (hB : B.Contains P b)
    (hx : x.Contains P xr) (hpv : pv.Contains P pr) (homk : omk.Contains P (1 - k))
    (hH : H.Contains P hr) (h0 : 0 < A.lo) :
    (dAI P A B x pv omk H).Contains P (1 + xr / a - 2 * pr + 2 * (1 - k) * b * hr) := by
  sorry

/-- The enclosure of the derivative in `k`.  Proof: `DABk_eq`; `add_sound`, `sub_sound`,
`mul_sound`, `dbl_sound`, `one_sound`, `divPos_sound` (with `h0`) and the fields of `hs`;
`ring_nf` to match the association. -/
theorem dKI_sound {p : Pre} {HH : JPair} (hs : p.Spec P a b k) (hA : A.Contains P a)
    (hB : B.Contains P b) (hK : K.Contains P k) (h0 : 0 < K.lo)
    (hH : HH.j.Contains P (Hint (a ^ (1 / k)) (b ^ (1 / k)) k) ∧
      HH.jk.Contains P (HintK (a ^ (1 / k)) (b ^ (1 / k)) k)) :
    (dKI P A B K p HH).Contains P (DABk a b k) := by
  sorry

/-- The enclosure of the antidiagonal curvature.  Proof: unfold `antiS`, `antiI`, `antiTerm`;
`(1 - x) ^ (-k)` is enclosed by `expMul P K.neg p.lu` (`expMul_sound`, `neg_sound`, with
`0 < 1 - x` from `hs.upos`), `k * a ^ 2` by `K.mul P (A.sqr P)` (`sqr_sound`), and the
quotients by `divPos_sound` with `h1`, `h2` (`posB_iff`). -/
theorem antiI_sound {p : Pre} (hs : p.Spec P a b k) (hA : A.Contains P a) (hB : B.Contains P b)
    (hK : K.Contains P k) (h1 : posB (K.mul P (A.sqr P)) = true)
    (h2 : posB (K.mul P (B.sqr P)) = true)
    (hH : H.Contains P (Hint (a ^ (1 / k)) (b ^ (1 / k)) k)) :
    (antiI P A B K p H).Contains P (antiS a b k) := by
  sorry

/-- The enclosure of order zero contains the denominator at every point of the box, on both
regions.  Proof: `boxOk_real`, `root_sound`, `DAB_eq_ordered_add`.  The ordered formula is
enclosed by the first summand (`add_sound`, `sub_sound`, `mul_sound`, `one_sound`).  If
`1 ≤ x + y` the second summand contains `0` (its factors `g`, `f₁`, `f₂` have lower end `0`,
`mul_sound` with `0`).  If `x + y < 1`: `g` by `posPart_sound`; `1 - y ∈ [x.lo, (1 - y).hi]`
because `x < 1 - y`, so `expMul_sound`, `Ivl.log_sound` (lower end `x.lo > 0` by `hx`) enclose
`(1 - y) ^ (-k)`, and `posPart_sound` gives `f₁`; likewise `f₂`. -/
theorem zeroI_sound (h : boxOk P A B K = true) (hx : posB (rootI P (A.logI P) K) = true)
    (hy : posB (rootI P (B.logI P) K) = true) (hA : A.Contains P a) (hB : B.Contains P b)
    (hK : K.Contains P k) : (zeroI P A B K).Contains P (DAB a b k) := by
  sorry

end Auctions.Scalar
