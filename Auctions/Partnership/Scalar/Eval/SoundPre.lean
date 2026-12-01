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
shared quantities (`pre_spec`), the integral `Hint` and its derivative in `k` (`hint_pre_sound`
for the natural enclosure, `hintC_sound` and `hintC_pre_sound` for the enclosure from two
corners of a box), the denominator (`dabI_sound`), its partial derivatives (`dAI_sound`,
`dKI_sound`), the antidiagonal curvature (`antiI_sound`) and the enclosure of order zero
(`zeroI_sound`).
-/

open Set

namespace Auctions.Scalar

open FixedPoint FixedPoint.Ivl Extremal

variable {P : ℕ} {A B K H : Ivl} {a b k r : ℝ}

/-- Proof: `Ivl.ofRat_sound` at both ends; the lower end of the enclosure of `q.1` is below
`q.1 * 2 ^ P ≤ r * 2 ^ P`, and likewise above (`mul_le_mul_of_nonneg_right`). -/
theorem ratI_sound {q : ℚ × ℚ} (h : r ∈ Icc (q.1 : ℝ) q.2) : (ratI P q).Contains P r := by
  have hp : (0:ℝ) ≤ 2 ^ P := by positivity
  exact ⟨(Ivl.ofRat_sound (P := P) q.1).1.trans (mul_le_mul_of_nonneg_right h.1 hp),
    (mul_le_mul_of_nonneg_right h.2 hp).trans (Ivl.ofRat_sound (P := P) q.2).2⟩

/-- Both ends of `one P` are `2 ^ P`. -/
theorem one_lo_hi : (one P).lo = 2 ^ P ∧ (one P).hi = 2 ^ P := by
  have hs : Nat.shiftLeft 1 P = 2 ^ P := by
    rw [show Nat.shiftLeft 1 P = 1 <<< P from rfl, Nat.shiftLeft_eq, one_mul]
  simp only [one, hs, Int.ofNat_eq_natCast]
  push_cast
  exact ⟨rfl, rfl⟩

/-- The point interval of the integer `m` contains `m / 2 ^ P`. -/
theorem pt_sound (m : ℤ) : Ivl.Contains P ⟨m, m⟩ ((m : ℝ) / 2 ^ P) := by
  have h : (m : ℝ) / 2 ^ P * 2 ^ P = m := div_mul_cancel₀ _ (by positivity)
  exact ⟨h.ge, h.le⟩

/-- A real number between the two ends of an interval, read at the scale `2 ^ P`, is contained
in the interval. -/
theorem contains_of_mem_Icc {a : Ivl} (h : r ∈ Icc ((a.lo : ℝ) / 2 ^ P) ((a.hi : ℝ) / 2 ^ P)) :
    a.Contains P r :=
  ⟨(div_le_iff₀ (by positivity)).1 h.1, (le_div_iff₀ (by positivity)).1 h.2⟩

/-- A real number contained in an interval lies between its two ends, read at the scale
`2 ^ P`. -/
theorem mem_Icc_of_contains {a : Ivl} (h : a.Contains P r) :
    r ∈ Icc ((a.lo : ℝ) / 2 ^ P) ((a.hi : ℝ) / 2 ^ P) :=
  ⟨(div_le_iff₀ (by positivity)).2 h.1, (le_div_iff₀ (by positivity)).2 h.2⟩

/-- An interval that contains a real number contains every number equal to it. -/
theorem contains_of_eq {a : Ivl} {s : ℝ} (h : a.Contains P r) (e : r = s) : a.Contains P s :=
  e ▸ h

/-- Proof: both ends are natural numbers; `natOf_eq`, `Int.toNat_of_nonneg` or
`Int.le_toNat`-style: `r * 2 ^ P ≤ a.hi ≤ max a.hi 0`. -/
theorem posPart_sound {a : Ivl} (h0 : 0 ≤ r) (h : r * 2 ^ P ≤ (a.hi : ℝ)) :
    (posPart a).Contains P r := by
  have hle : a.hi ≤ ((natOf a.hi : ℕ) : ℤ) := by rw [natOf_eq]; exact Int.self_le_toNat a.hi
  have hle' : (a.hi : ℝ) ≤ ((natOf a.hi : ℕ) : ℝ) := by exact_mod_cast hle
  refine ⟨?_, ?_⟩
  · show ((Int.ofNat 0 : ℤ) : ℝ) ≤ _
    simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero]
    positivity
  · show _ ≤ ((Int.ofNat (natOf a.hi) : ℤ) : ℝ)
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
    exact h.trans hle'

/-- Proof: both ends of `posPart a` are natural numbers, the lower one is `0`
(`Int.ofNat_eq_natCast`, `Nat.cast_nonneg`, `zero_mul`). -/
theorem posPart_zero {a : Ivl} : (posPart a).Contains P 0 := by
  have hle : (0:ℤ) ≤ ((natOf a.hi : ℕ) : ℤ) := Int.natCast_nonneg _
  refine ⟨?_, ?_⟩
  · show ((Int.ofNat 0 : ℤ) : ℝ) ≤ _
    simp
  · show _ ≤ ((Int.ofNat (natOf a.hi) : ℤ) : ℝ)
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, zero_mul]
    exact Nat.cast_nonneg _

/-- The midpoint and the radius.  Proof: `midZ_mem` (with `Contains.lo_le_hi`), division by
`2 ^ P > 0` (`div_mul_cancel₀`), `abs_le` and `Int.cast_le`. -/
theorem midI_sound {a : Ivl} (ha : a.Contains P r) :
    (midI a).Contains P ((midZ a : ℝ) / 2 ^ P) ∧ a.Contains P ((midZ a : ℝ) / 2 ^ P) ∧
      |r - (midZ a : ℝ) / 2 ^ P| * 2 ^ P ≤ (radN a : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := midZ_mem ha.lo_le_hi
  have hp : (0:ℝ) < 2 ^ P := by positivity
  have r1 : (a.lo : ℝ) ≤ midZ a := by exact_mod_cast h1
  have r2 : (midZ a : ℝ) ≤ a.hi := by exact_mod_cast h2
  have r3 : (midZ a : ℝ) - a.lo ≤ radN a := by exact_mod_cast h3
  have r4 : (a.hi : ℝ) - midZ a ≤ radN a := by exact_mod_cast h4
  have e : (midZ a : ℝ) / 2 ^ P * 2 ^ P = midZ a := div_mul_cancel₀ _ hp.ne'
  refine ⟨pt_sound _, ⟨by rw [e]; exact r1, by rw [e]; exact r2⟩, ?_⟩
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, sub_mul, e, abs_le]
  obtain ⟨c1, c2⟩ := ha
  constructor <;> linarith

/-- The real content of `boxOk`.  Proof: `Bool.and_eq_true`, `posB_iff`, `intLe_iff`,
`iadd_eq`; `(one P).lo = (one P).hi = 2 ^ P` (`Nat.shiftLeft_eq`); divide the containments by
`2 ^ P > 0`. -/
theorem boxOk_real (h : boxOk P A B K = true) (hA : A.Contains P a) (hB : B.Contains P b)
    (hK : K.Contains P k) :
    a ∈ Ioc (0:ℝ) 1 ∧ b ∈ Ioc (0:ℝ) 1 ∧ k ∈ Ioo (0:ℝ) 1 ∧ 0 < A.lo ∧ 0 < B.lo ∧ 0 < K.lo ∧
      K.hi < 2 ^ P := by
  obtain ⟨o1, o2⟩ := (one_lo_hi (P := P))
  simp only [boxOk, Bool.and_eq_true, posB_iff, intLe_iff, iadd_eq, Int.ofNat_eq_natCast,
    Nat.cast_one] at h
  obtain ⟨⟨⟨⟨⟨hA0, hA1⟩, hB0⟩, hB1⟩, hK0⟩, hK1⟩ := h
  rw [o2] at hA1 hB1
  rw [o1] at hK1
  have hp : (0:ℝ) < 2 ^ P := by positivity
  have cA0 : (0:ℝ) < A.lo := by exact_mod_cast hA0
  have cB0 : (0:ℝ) < B.lo := by exact_mod_cast hB0
  have cK0 : (0:ℝ) < K.lo := by exact_mod_cast hK0
  have cA1 : (A.hi : ℝ) ≤ 2 ^ P := by exact_mod_cast hA1
  have cB1 : (B.hi : ℝ) ≤ 2 ^ P := by exact_mod_cast hB1
  have cK1 : (K.hi : ℝ) + 1 ≤ 2 ^ P := by exact_mod_cast hK1
  obtain ⟨a1, a2⟩ := hA
  obtain ⟨b1, b2⟩ := hB
  obtain ⟨k1, k2⟩ := hK
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hA0, hB0, hK0, by omega⟩
  · exact pos_of_mul_pos_left (cA0.trans_le a1) hp.le
  · exact le_of_mul_le_mul_right (by linarith) hp
  · exact pos_of_mul_pos_left (cB0.trans_le b1) hp.le
  · exact le_of_mul_le_mul_right (by linarith) hp
  · exact pos_of_mul_pos_left (cK0.trans_le k1) hp.le
  · exact lt_of_mul_lt_mul_right (by linarith) hp.le

/-- The test `boxOk` holds at the midpoint of a box on which it holds.  Proof: unfold `boxOk`,
`midI`; `Bool.and_eq_true`, `posB_iff`, `intLe_iff`, `iadd_eq`; by `midZ_mem` the three
midpoints lie between the ends, so each of the six integer inequalities follows from the one
for the box (`lt_of_lt_of_le`, `le_trans`, `omega`). -/
theorem boxOk_mid (h : boxOk P A B K = true) (hA : A.lo ≤ A.hi) (hB : B.lo ≤ B.hi)
    (hK : K.lo ≤ K.hi) : boxOk P (midI A) (midI B) (midI K) = true := by
  obtain ⟨a1, a2, -, -⟩ := midZ_mem hA
  obtain ⟨b1, b2, -, -⟩ := midZ_mem hB
  obtain ⟨k1, k2, -, -⟩ := midZ_mem hK
  simp only [boxOk, midI, Bool.and_eq_true, posB_iff, intLe_iff, iadd_eq,
    Int.ofNat_eq_natCast, Nat.cast_one] at h ⊢
  omega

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
  sum : p.x.hi + p.y.hi < 2 ^ P
  ov : a ^ (1 / k) + b ^ (1 / k) < 1

/-- The enclosures of `a ^ (1 / k)` and `b ^ (1 / k)`.  Proof: `boxOk_real`, `Ivl.log_sound`,
`rootI_sound`. -/
theorem root_sound (h : boxOk P A B K = true) (hA : A.Contains P a) (hB : B.Contains P b)
    (hK : K.Contains P k) :
    (rootI P (A.logI P) K).Contains P (a ^ (1 / k)) ∧
      (rootI P (B.logI P) K).Contains P (b ^ (1 / k)) := by
  obtain ⟨ha, hb, -, hA0, hB0, hK0, -⟩ := boxOk_real h hA hB hK
  exact ⟨rootI_sound ha.1 (Ivl.log_sound hA hA0) hK hK0,
    rootI_sound hb.1 (Ivl.log_sound hB hB0) hK hK0⟩

/-- A real number contained in an interval with positive lower end is positive. -/
theorem pos_of_contains {a : Ivl} (ha : a.Contains P r) (h0 : 0 < a.lo) : 0 < r := by
  have hp : (0:ℝ) < 2 ^ P := by positivity
  have h0' : (0:ℝ) < a.lo := by exact_mod_cast h0
  exact pos_of_mul_pos_left (h0'.trans_le ha.1) hp.le

/-- The shared quantities.  Proof: `root_sound`; `sub_sound` with `one_sound` for `u`, `v`,
`omk`; from `hp` (`Bool.and_eq_true`, `posB_iff`) the four lower ends are positive, so
`1 - x > 0`, `1 - y > 0` and `Ivl.log_sound`, `expMul_sound` give `lu`, `lv`, `pu`, `pv`;
the last test of `preOk` is `p.x.hi + p.y.hi + 1 ≤ 2 ^ P` (unfold `ltB`, `Ivl.add`, `one`;
`intLe_iff`, `iadd_eq`, `Nat.shiftLeft_eq`), which is the field `sum`, and `lt_of_ltB` with
`add_sound`, `one_sound` gives the overlap condition. -/
theorem pre_spec (h : boxOk P A B K = true) (hp : preOk P (pre P A B K) = true)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    (pre P A B K).Spec P a b k := by
  obtain ⟨-, -, -, hA0, hB0, -, -⟩ := boxOk_real h hA hB hK
  obtain ⟨hx, hy⟩ := root_sound h hA hB hK
  simp only [preOk, Bool.and_eq_true, posB_iff] at hp
  obtain ⟨⟨⟨⟨hx0, hy0⟩, hu0⟩, hv0⟩, hlt⟩ := hp
  have hu : (pre P A B K).u.Contains P (1 - a ^ (1 / k)) := sub_sound (one_sound (P := P)) hx
  have hv : (pre P A B K).v.Contains P (1 - b ^ (1 / k)) := sub_sound (one_sound (P := P)) hy
  have homk : (pre P A B K).omk.Contains P (1 - k) := sub_sound (one_sound (P := P)) hK
  have hlu : (pre P A B K).lu.Contains P (Real.log (1 - a ^ (1 / k))) := Ivl.log_sound hu hu0
  have hlv : (pre P A B K).lv.Contains P (Real.log (1 - b ^ (1 / k))) := Ivl.log_sound hv hv0
  have hsum : (pre P A B K).x.hi + (pre P A B K).y.hi < 2 ^ P := by
    have h' := (intLe_iff _ _).1 hlt
    simp only [Ivl.add, iadd_eq, Int.ofNat_eq_natCast, Nat.cast_one, (one_lo_hi (P := P)).1] at h'
    linarith
  exact ⟨Ivl.log_sound hA hA0, Ivl.log_sound hB hB0, hx, hy, hu, hv, hlu, hlv, homk,
    expMul_sound (pos_of_contains hu hu0) homk hlu, expMul_sound (pos_of_contains hv hv0) homk hlv,
    hx0, hy0, hu0, hv0, hsum, lt_of_ltB (add_sound hx hy) one_sound hlt⟩

/-- The natural enclosures of `Hint` and `HintK`: `hintI_sound` with the fields of `hs`. -/
theorem hint_pre_sound {p : Pre} (h : boxOk P A B K = true) (hs : p.Spec P a b k)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    (hintI P p.x p.y p.u p.v K).j.Contains P (Hint (a ^ (1 / k)) (b ^ (1 / k)) k) ∧
      (hintI P p.x p.y p.u p.v K).jk.Contains P (HintK (a ^ (1 / k)) (b ^ (1 / k)) k) := by
  obtain ⟨-, -, -, -, -, hK0, hK1⟩ := boxOk_real h hA hB hK
  exact hintI_sound hs.x hs.y hs.u hs.v hK hs.xpos hs.ypos hs.upos hs.vpos hK0 hK1 hs.ov.le

/-- The enclosures of `Hint` and `HintK` at a point with integer coordinates `m`, `n`, `κ` at
the scale `2 ^ P`.  Proof: `pt_sound` three times; `sub_sound one_sound` encloses `1 - m / 2 ^ P`
and `1 - n / 2 ^ P`, with lower ends `2 ^ P - m > 0` and `2 ^ P - n > 0` (unfold `Ivl.sub`,
`one`; `iadd_eq`, `ineg_eq`, `Nat.shiftLeft_eq`; from `hmn`, `hm`, `hn`);
`m / 2 ^ P + n / 2 ^ P ≤ 1` from `hmn` (`div_add_div_same`, `div_le_one`); `hintI_sound`. -/
theorem hintI_pt_sound {m n κ : ℤ} (hm : 0 < m) (hn : 0 < n) (hmn : m + n < 2 ^ P)
    (h0 : 0 < κ) (h1 : κ < 2 ^ P) :
    (hintI P ⟨m, m⟩ ⟨n, n⟩ ((one P).sub ⟨m, m⟩) ((one P).sub ⟨n, n⟩) ⟨κ, κ⟩).j.Contains P
        (Hint ((m : ℝ) / 2 ^ P) ((n : ℝ) / 2 ^ P) ((κ : ℝ) / 2 ^ P)) ∧
      (hintI P ⟨m, m⟩ ⟨n, n⟩ ((one P).sub ⟨m, m⟩) ((one P).sub ⟨n, n⟩) ⟨κ, κ⟩).jk.Contains P
        (HintK ((m : ℝ) / 2 ^ P) ((n : ℝ) / 2 ^ P) ((κ : ℝ) / 2 ^ P)) := by
  have hp : (0:ℝ) < 2 ^ P := by positivity
  have o1 := (one_lo_hi (P := P)).1
  have hu := sub_sound (one_sound (P := P)) (pt_sound (P := P) m)
  have hv := sub_sound (one_sound (P := P)) (pt_sound (P := P) n)
  have hu0 : 0 < ((one P).sub ⟨m, m⟩).lo := by
    show 0 < iadd (one P).lo (ineg m)
    rw [iadd_eq, ineg_eq, o1]
    linarith
  have hv0 : 0 < ((one P).sub ⟨n, n⟩).lo := by
    show 0 < iadd (one P).lo (ineg n)
    rw [iadd_eq, ineg_eq, o1]
    linarith
  have hxy : (m : ℝ) / 2 ^ P + (n : ℝ) / 2 ^ P ≤ 1 := by
    rw [← add_div, div_le_one hp]
    exact_mod_cast hmn.le
  exact hintI_sound (pt_sound m) (pt_sound n) hu hv (pt_sound κ) hm hn hu0 hv0 h0 h1 hxy

/-- The enclosures of `Hint` and `HintK` on a box from two corners.  Proof: with
`x⁻ = X.lo / 2 ^ P`, `x⁺ = X.hi / 2 ^ P` and likewise for `Y`, `K`
(`mem_Icc_of_contains`), `Hint_le_Hint` and `HintK_le_HintK` give
`Hint x⁺ y⁺ k⁻ ≤ Hint x y k ≤ Hint x⁻ y⁻ k⁺` and the same for `HintK` (`0 < x`, `0 < y`,
`x⁺ + y⁺ ≤ 1` from `hxy`, `k⁺ < 1` from `h1`).  `hintI_pt_sound` at `(X.hi, Y.hi, K.lo)` and at
`(X.lo, Y.lo, K.hi)` (`Contains.lo_le_hi` for the orders of the ends) bounds the two outer
values; unfold `hintC`, `ptLo`, `ptHi` and multiply by `2 ^ P`
(`mul_le_mul_of_nonneg_right`). -/
theorem hintC_sound {X Y : Ivl} {x y : ℝ} (hx : X.Contains P x) (hy : Y.Contains P y)
    (hk : K.Contains P k) (hx0 : 0 < X.lo) (hy0 : 0 < Y.lo) (hxy : X.hi + Y.hi < 2 ^ P)
    (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P) :
    (hintC P X Y K).j.Contains P (Hint x y k) ∧ (hintC P X Y K).jk.Contains P (HintK x y k) := by
  have hp : (0:ℝ) < 2 ^ P := by positivity
  have hxl := hx.lo_le_hi
  have hyl := hy.lo_le_hi
  have hkl := hk.lo_le_hi
  obtain ⟨x1, x2⟩ := mem_Icc_of_contains hx
  obtain ⟨y1, y2⟩ := mem_Icc_of_contains hy
  obtain ⟨k1, k2⟩ := mem_Icc_of_contains hk
  have Hhi := hintI_pt_sound (P := P) (m := X.hi) (n := Y.hi) (κ := K.lo) (by omega) (by omega)
    hxy h0 (by omega)
  have Hlo := hintI_pt_sound (P := P) (m := X.lo) (n := Y.lo) (κ := K.hi) hx0 hy0 (by omega)
    (by omega) h1
  have hxpos : (0:ℝ) < (X.lo : ℝ) / 2 ^ P := div_pos (by exact_mod_cast hx0) hp
  have hypos : (0:ℝ) < (Y.lo : ℝ) / 2 ^ P := div_pos (by exact_mod_cast hy0) hp
  have hsum : (X.hi : ℝ) / 2 ^ P + (Y.hi : ℝ) / 2 ^ P ≤ 1 := by
    rw [← add_div, div_le_one hp]
    exact_mod_cast hxy.le
  have hk1 : (K.hi : ℝ) / 2 ^ P < 1 := by
    rw [div_lt_one hp]
    exact_mod_cast h1
  have hx0' : 0 < x := hxpos.trans_le x1
  have hy0' : 0 < y := hypos.trans_le y1
  have hxy' : x + y ≤ 1 := by linarith
  have hkk : k < 1 := k2.trans_lt hk1
  have m1 := Hint_le_Hint hx0' x2 hy0' y2 hsum k1 hkk
  have m2 := Hint_le_Hint hxpos x1 hypos y1 hxy' k2 hk1
  have n1 := HintK_le_HintK hx0' x2 hy0' y2 hsum k1 hkk
  have n2 := HintK_le_HintK hxpos x1 hypos y1 hxy' k2 hk1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Hhi.1.1.trans (mul_le_mul_of_nonneg_right m1 hp.le)
  · exact (mul_le_mul_of_nonneg_right m2 hp.le).trans Hlo.1.2
  · exact Hhi.2.1.trans (mul_le_mul_of_nonneg_right n1 hp.le)
  · exact (mul_le_mul_of_nonneg_right n2 hp.le).trans Hlo.2.2

/-- The enclosures of `Hint` and `HintK` on a box from two corners, with the shared
quantities: `hintC_sound` with the fields of `hs`. -/
theorem hintC_pre_sound {p : Pre} (h : boxOk P A B K = true) (hs : p.Spec P a b k)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    (hintC P p.x p.y K).j.Contains P (Hint (a ^ (1 / k)) (b ^ (1 / k)) k) ∧
      (hintC P p.x p.y K).jk.Contains P (HintK (a ^ (1 / k)) (b ^ (1 / k)) k) := by
  obtain ⟨-, -, -, -, -, hK0, hK1⟩ := boxOk_real h hA hB hK
  exact hintC_sound hs.x hs.y hK hs.xpos hs.ypos hs.sum hK0 hK1

/-- The enclosure of the denominator on the overlap region.  Proof:
`DAB_eq_of_overlap hk.ne' ha.le hb.le hs.ov`, unfold `DABov` and `dabI`; `add_sound`,
`sub_sound`, `mul_sound`, `dbl_sound` with the fields of `hs`; `ring_nf` to match the
association. -/
theorem dabI_sound {p : Pre} (hs : p.Spec P a b k) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k)
    (hH : H.Contains P (Hint (a ^ (1 / k)) (b ^ (1 / k)) k)) :
    (dabI P A B K p H).Contains P (DAB a b k) := by
  have h := add_sound (sub_sound (sub_sound (add_sound (add_sound hs.omk
    (mul_sound hK (add_sound hs.x hs.y))) (add_sound hA hB)) (dbl_sound (mul_sound hA hs.pv)))
    (dbl_sound (mul_sound hB hs.pu))) (dbl_sound (mul_sound (mul_sound hs.omk (mul_sound hA hB)) hH))
  have e : DAB a b k = 1 - k + k * (a ^ (1 / k) + b ^ (1 / k)) + (a + b)
      - 2 * (a * (1 - b ^ (1 / k)) ^ (1 - k)) - 2 * (b * (1 - a ^ (1 / k)) ^ (1 - k))
      + 2 * ((1 - k) * (a * b) * Hint (a ^ (1 / k)) (b ^ (1 / k)) k) := by
    rw [DAB_eq_of_overlap hk.ne' ha.le hb.le hs.ov]
    unfold DABov
    ring
  rw [e]
  exact h

/-- The enclosure of the formula of the derivative in an atom mass, from enclosures of its
parts.  Proof: `add_sound`, `sub_sound`, `mul_sound`, `dbl_sound`, `one_sound`,
`divPos_sound hx hA h0`. -/
theorem dAI_sound {x pv omk : Ivl} {xr pr hr : ℝ} (hA : A.Contains P a) (hB : B.Contains P b)
    (hx : x.Contains P xr) (hpv : pv.Contains P pr) (homk : omk.Contains P (1 - k))
    (hH : H.Contains P hr) (h0 : 0 < A.lo) :
    (dAI P A B x pv omk H).Contains P (1 + xr / a - 2 * pr + 2 * (1 - k) * b * hr) := by
  have h := add_sound (sub_sound (add_sound (one_sound (P := P)) (divPos_sound hx hA h0))
    (dbl_sound hpv)) (dbl_sound (mul_sound (mul_sound homk hB) hH))
  have e : 1 + xr / a - 2 * pr + 2 * (1 - k) * b * hr =
      1 + xr / a - 2 * pr + 2 * ((1 - k) * b * hr) := by ring
  rw [e]
  exact h

/-- The enclosure of the derivative in `k`.  Proof: `DABk_eq`; `add_sound`, `sub_sound`,
`mul_sound`, `dbl_sound`, `one_sound`, `divPos_sound` (with `h0`) and the fields of `hs`;
`ring_nf` to match the association. -/
theorem dKI_sound {p : Pre} {HH : JPair} (hs : p.Spec P a b k) (hA : A.Contains P a)
    (hB : B.Contains P b) (hK : K.Contains P k) (h0 : 0 < K.lo)
    (hH : HH.j.Contains P (Hint (a ^ (1 / k)) (b ^ (1 / k)) k) ∧
      HH.jk.Contains P (HintK (a ^ (1 / k)) (b ^ (1 / k)) k)) :
    (dKI P A B K p HH).Contains P (DABk a b k) := by
  have h := add_sound (add_sound (add_sound (sub_sound (sub_sound (add_sound hs.x hs.y)
    (one_sound (P := P))) (divPos_sound (add_sound (mul_sound hs.x hs.lA) (mul_sound hs.y hs.lB))
    hK h0)) (dbl_sound (mul_sound (mul_sound hA hs.pv) hs.lv)))
    (dbl_sound (mul_sound (mul_sound hB hs.pu) hs.lu)))
    (dbl_sound (mul_sound (mul_sound hA hB) (sub_sound (mul_sound hs.omk hH.2) hH.1)))
  rw [DABk_eq]
  exact contains_of_eq h (by ring)

/-- The enclosure of the antidiagonal curvature.  Proof: unfold `antiS`, `antiI`, `antiTerm`;
`(1 - x) ^ (-k)` is enclosed by `expMul P K.neg p.lu` (`expMul_sound`, `neg_sound`, with
`0 < 1 - x` from `hs.upos`), `k * a ^ 2` by `K.mul P (A.sqr P)` (`sqr_sound`), and the
quotients by `divPos_sound` with `h1`, `h2` (`posB_iff`). -/
theorem antiI_sound {p : Pre} (hs : p.Spec P a b k) (hA : A.Contains P a) (hB : B.Contains P b)
    (hK : K.Contains P k) (h1 : posB (K.mul P (A.sqr P)) = true)
    (h2 : posB (K.mul P (B.sqr P)) = true)
    (hH : H.Contains P (Hint (a ^ (1 / k)) (b ^ (1 / k)) k)) :
    (antiI P A B K p H).Contains P (antiS a b k) := by
  have hu := expMul_sound (pos_of_contains hs.u hs.upos) (neg_sound hK) hs.lu
  have hv := expMul_sound (pos_of_contains hs.v hs.vpos) (neg_sound hK) hs.lv
  have t1 := mul_sound (divPos_sound hs.x (mul_sound hK (sqr_sound hA)) (posB_iff.1 h1))
    (sub_sound (dbl_sound (mul_sound hB hu)) (one_sound (P := P)))
  have t2 := mul_sound (divPos_sound hs.y (mul_sound hK (sqr_sound hB)) (posB_iff.1 h2))
    (sub_sound (dbl_sound (mul_sound hA hv)) (one_sound (P := P)))
  have h := add_sound (add_sound (dbl_sound (dbl_sound hH)) t1) t2
  unfold antiS
  exact contains_of_eq h (by ring)

/-- The enclosure of the ordered formula, from enclosures `X`, `Y` of `x`, `y`. -/
theorem ordI_sound {X Y : Ivl} {x y : ℝ} (hA : A.Contains P a) (hB : B.Contains P b)
    (hK : K.Contains P k) (hX : X.Contains P x) (hY : Y.Contains P y) :
    (ordI P A B K X Y).Contains P (a + b - k * (x + y) - 1 + k) :=
  add_sound (sub_sound (sub_sound (add_sound hA hB) (mul_sound hK (add_sound hX hY))) one_sound)
    hK

/-- A factor of the bound of order zero: if `W` contains `w > 0` and
`0 ≤ f ≤ 1 - a * w ^ (-k)`, then `facI P A K W` contains `f`.  Proof: `0 < w` from `hW0`;
`Ivl.log_sound`, `neg_sound hK` and `expMul_sound` enclose `w ^ (-k)`; `mul_sound`,
`sub_sound one_sound` enclose `1 - a * w ^ (-k)`, whose upper end bounds `f * 2 ^ P`
(`mul_le_mul_of_nonneg_right`); `posPart_sound hf0`. -/
theorem facI_sound {W : Ivl} {w f : ℝ} (hA : A.Contains P a) (hK : K.Contains P k)
    (hW : W.Contains P w) (hW0 : 0 < W.lo) (hf0 : 0 ≤ f) (hf : f ≤ 1 - a * w ^ (-k)) :
    (facI P A K W).Contains P f := by
  have hp : (0:ℝ) < 2 ^ P := by positivity
  have he := expMul_sound (pos_of_contains hW hW0) (neg_sound hK) (Ivl.log_sound hW hW0)
  have hs := sub_sound (one_sound (P := P)) (mul_sound hA he)
  exact posPart_sound hf0 ((mul_le_mul_of_nonneg_right hf hp.le).trans hs.2)

/-- The enclosure of order zero contains the denominator at every point of the box, on both
regions.  Proof: `boxOk_real`, `root_sound` (enclosures `X`, `Y` of `x = a ^ (1 / k)`,
`y = b ^ (1 / k)`), `DAB_eq_ordered_add`; unfold `zeroI`.  The ordered formula is enclosed by
`ordI_sound`.  If `1 ≤ x + y`, the three factors of the second summand contain `0`
(`posPart_zero`, unfold `facI`), so the summand contains `2 * ((1 - k) * (0 * 0 * 0)) = 0`
(`mul_sound`, `dbl_sound`, `sub_sound one_sound`).  If `x + y < 1`: `g` by `posPart_sound`
(`g * 2 ^ P ≤ (1 - x - y) * 2 ^ P` is at most the upper end of the enclosure of `1 - x - y`);
`1 - y` is contained in `⟨X.lo, ((one P).sub Y).hi⟩` because `x < 1 - y`, and the lower end
`X.lo` is positive by `hx` (`posB_iff`), so `facI_sound` gives `f₁`; likewise `f₂`;
`2 * (1 - k) * (g * f₁ * f₂) = 2 * ((1 - k) * (g * f₁ * f₂))` (`ring`). -/
theorem zeroI_sound (h : boxOk P A B K = true) (hx : posB (rootI P (A.logI P) K) = true)
    (hy : posB (rootI P (B.logI P) K) = true) (hA : A.Contains P a) (hB : B.Contains P b)
    (hK : K.Contains P k) : (zeroI P A B K).Contains P (DAB a b k) := by
  have hp : (0:ℝ) < 2 ^ P := by positivity
  obtain ⟨ha, hb, hk, -, -, -, -⟩ := boxOk_real h hA hB hK
  obtain ⟨hX, hY⟩ := root_sound h hA hB hK
  have hord := ordI_sound hA hB hK hX hY
  have homk := sub_sound (one_sound (P := P)) hK
  rcases DAB_eq_ordered_add ha.1 hb.1 hk with ⟨-, he⟩ |
    ⟨hlt, g, f₁, f₂, hg0, hg, hf10, hf1, hf20, hf2, he⟩
  · have h0 : (zeroI P A B K).Contains P (a + b - k * (a ^ (1 / k) + b ^ (1 / k)) - 1 + k +
        2 * ((1 - k) * (0 * 0 * 0))) :=
      add_sound hord (dbl_sound (mul_sound homk (mul_sound (mul_sound
        (posPart_zero (P := P)) (posPart_zero (P := P))) (posPart_zero (P := P)))))
    rw [he]
    exact contains_of_eq h0 (by ring)
  · have hG := posPart_sound hg0 ((mul_le_mul_of_nonneg_right hg hp.le).trans
      (sub_sound (sub_sound (one_sound (P := P)) hX) hY).2)
    have hW1 : Ivl.Contains P ⟨(rootI P (A.logI P) K).lo, ((one P).sub (rootI P (B.logI P) K)).hi⟩
        (1 - b ^ (1 / k)) :=
      ⟨hX.1.trans (mul_le_mul_of_nonneg_right (by linarith) hp.le),
        (sub_sound (one_sound (P := P)) hY).2⟩
    have hW2 : Ivl.Contains P ⟨(rootI P (B.logI P) K).lo, ((one P).sub (rootI P (A.logI P) K)).hi⟩
        (1 - a ^ (1 / k)) :=
      ⟨hY.1.trans (mul_le_mul_of_nonneg_right (by linarith) hp.le),
        (sub_sound (one_sound (P := P)) hX).2⟩
    have hF1 := facI_sound hA hK hW1 (posB_iff.1 hx) hf10 hf1
    have hF2 := facI_sound hB hK hW2 (posB_iff.1 hy) hf20 hf2
    have h0 := add_sound hord (dbl_sound (mul_sound homk (mul_sound (mul_sound hG hF1) hF2)))
    rw [he]
    exact contains_of_eq h0 (by ring)

end Auctions.Scalar
