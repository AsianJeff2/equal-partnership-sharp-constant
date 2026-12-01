/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Eval.Formula
import Auctions.Partnership.Scalar.JSeriesK

/-!
# Evaluator of the scalar problem: the incomplete beta integral and its derivative in `k`

One loop (`jLoop`, written with `Nat.rec`) carries the coefficient `binomCoeff k n`, the sum
`harm k n`, the power `z ^ n` and the partial sums of the two series of
`Auctions.Partnership.Scalar.JSeries` and `Auctions.Partnership.Scalar.JSeriesK`.  `jI` adds the
remainders of `Extremal.J_upper` and `Extremal.JK_upper` and multiplies by `z ^ (1 - k)`; it
encloses `Extremal.J z k` and `Extremal.JK z k` for `z ≤ 1 / 2`.  The number of terms is chosen
from the size of `z` (`jTerms`); the statements hold for every number of terms.  `hintI`
encloses `Extremal.Hint x y k` and `Extremal.HintK x y k` on the overlap region by the
reflection rules of `Auctions.Partnership.Scalar.JBasic` and
`Auctions.Partnership.Scalar.JKBasic`.

The two components of a `JPair` are computed from separate accumulators, so an evaluation that
uses only the first component never computes the second.
-/

namespace Auctions.Scalar

open FixedPoint FixedPoint.Ivl Extremal

/-- Enclosures of `J` and of its derivative `JK` in `k` (or of `Hint` and `HintK`). -/
structure JPair where
  /-- The enclosure of the integral. -/
  j : Ivl
  /-- The enclosure of its derivative in `k`. -/
  jk : Ivl

/-- The difference, componentwise. -/
def JPair.sub (a b : JPair) : JPair := ⟨a.j.sub b.j, a.jk.sub b.jk⟩

/-- Twice a pair. -/
def JPair.dbl (a : JPair) : JPair := ⟨Scalar.dbl a.j, Scalar.dbl a.jk⟩

/-- The hull, componentwise. -/
def JPair.hull (a b : JPair) : JPair := ⟨Scalar.hull a.j b.j, Scalar.hull a.jk b.jk⟩

/-- The state of the loop before the term `n`: the coefficient `c n`, the sum `h n`, the power
`z ^ n` and the two partial sums. -/
structure JState where
  /-- `binomCoeff k n`. -/
  c : Ivl
  /-- `harm k n`. -/
  h : Ivl
  /-- `z ^ n`. -/
  zn : Ivl
  /-- `∑ i < n, c i * z ^ i / (i + 1 - k)`. -/
  sj : Ivl
  /-- `∑ i < n, c i * z ^ i / (i + 1 - k) * (h i + 1 / (i + 1 - k) - log z)`. -/
  sk : Ivl

/-- One term: from the state before the term `n` to the state before the term `n + 1`;
`lz` encloses `log z`. -/
def jStep (P : ℕ) (Z K lz : Ivl) (n : ℕ) (s : JState) : JState :=
  let inv := (one P).divPos P ((natI P (Nat.succ n)).sub K)
  let t := (s.c.mul P s.zn).mul P inv
  let kn := K.add (natI P n)
  ⟨(s.c.mul P kn).divPos P (natI P (Nat.succ n)), s.h.add ((one P).divPos P kn), s.zn.mul P Z,
    s.sj.add t, s.sk.add (t.mul P ((s.h.add inv).sub lz))⟩

/-- `N` terms from the state `s` before the term `n`. -/
def jLoop (P : ℕ) (Z K lz : Ivl) (N n : ℕ) (s : JState) : JState :=
  Nat.rec (motive := fun _ => ℕ → JState → JState) (fun _ s => s)
    (fun _ ih n s => ih (Nat.succ n) (jStep P Z K lz n s)) N n s

/-- The state before the term `0`. -/
def jInit (P : ℕ) : JState := ⟨one P, zero, one P, zero, zero⟩

/-- The number of terms: if `z ≤ 2 ^ (-m)` then `(P + 8) / m + 1` terms. -/
def jTerms (P : ℕ) (Z : Ivl) : ℕ :=
  Nat.succ (Nat.div (Nat.add P 8) (Nat.sub P (Nat.succ (Nat.log2 (Nat.pred (natOf Z.hi))))))

/-- The enclosures of `J z k` and `JK z k` with `N` terms, for `z` in `Z` with `z ≤ 1 / 2`. -/
def jWith (P N : ℕ) (Z K : Ivl) : JPair :=
  let lz := Z.logI P
  let s := jLoop P Z K lz N 0 (jInit P)
  let zp := expMul P ((one P).sub K) lz
  let inv := (one P).divPos P ((natI P (Nat.succ N)).sub K)
  let tj := (dbl s.zn).mul P inv
  let tk := tj.mul P ((((one P).divPos P K).add (natI P (Nat.succ N))).add (inv.sub lz))
  ⟨zp.mul P ⟨s.sj.lo, iadd s.sj.hi tj.hi⟩, zp.mul P ⟨s.sk.lo, iadd s.sk.hi tk.hi⟩⟩

/-- The enclosures of `J z k` and `JK z k` for `z` in `Z` with `z ≤ 1 / 2`: the upper end of `Z`
is first lowered to `1 / 2`. -/
def jI (P : ℕ) (Z K : Ivl) : JPair :=
  jWith P (jTerms P (capHi Z (halfI P).hi)) (capHi Z (halfI P).hi) K

/-- The enclosures of `J z k` and `JK z k` for `z` in `Z ⊆ (0, 1)`, with `u` an enclosure of
`1 - z` and `Jh` the pair at `1 / 2`: the series if `Z` is below `1 / 2`, and otherwise the hull
of the series on the part below `1 / 2` and of `2 * Jh` minus the series at `1 - z`. -/
def jAny (P : ℕ) (Z u K : Ivl) (Jh : JPair) : JPair :=
  bif intLe Z.hi (halfI P).lo then jI P Z K else (jI P Z K).hull (Jh.dbl.sub (jI P u K))

/-- The enclosures of `Hint x y k` and `HintK x y k` for `x + y ≤ 1`; `u`, `v` enclose `1 - x`,
`1 - y`.  If `1 / 2 ≤ x` the rule is `J (1 - x) - J y`, if `1 / 2 ≤ y` it is `J (1 - y) - J x`,
and otherwise `2 * J (1 / 2) - J x - J y`. -/
def hintI (P : ℕ) (x y u v K : Ivl) : JPair :=
  bif intLe (halfI P).hi x.lo then (jI P u K).sub (jI P y K)
  else bif intLe (halfI P).hi y.lo then (jI P v K).sub (jI P x K)
  else ((jI P (halfI P) K).dbl.sub (jAny P x u K (jI P (halfI P) K))).sub
    (jAny P y v K (jI P (halfI P) K))

/-- The invariant of the loop: the state before the term `n` encloses the five real numbers. -/
structure JState.Inv (P : ℕ) (z k : ℝ) (n : ℕ) (s : JState) : Prop where
  c : s.c.Contains P (binomCoeff k n)
  h : s.h.Contains P (harm k n)
  zn : s.zn.Contains P (z ^ n)
  sj : s.sj.Contains P (∑ i ∈ Finset.range n, binomCoeff k i * z ^ i / (i + 1 - k))
  sk : s.sk.Contains P (∑ i ∈ Finset.range n, binomCoeff k i * z ^ i / (i + 1 - k) *
    (harm k i + 1 / (i + 1 - k) - Real.log z))

variable {P : ℕ} {Z K lz : Ivl} {z k : ℝ}

theorem jLoop_zero (n : ℕ) (s : JState) : jLoop P Z K lz 0 n s = s := rfl

theorem jLoop_succ (N n : ℕ) (s : JState) :
    jLoop P Z K lz (N + 1) n s = jLoop P Z K lz N (n + 1) (jStep P Z K lz n s) := rfl

/-- Proof: `one_sound`, `zero_sound`, `binomCoeff_zero`, `harm_zero`, `pow_zero`,
`Finset.sum_range_zero`. -/
theorem jInit_inv : (jInit P).Inv P z k 0 := by
  sorry

/-- One step preserves the invariant.  Proof: `n + 1 - k` and `k + n` are enclosed by
`(natI P (n + 1)).sub K` and `K.add (natI P n)` (`natI_sound`, `sub_sound`, `add_sound`,
`Nat.cast_succ`), with positive lower ends `2 ^ P * (n + 1) - K.hi` and `K.lo + 2 ^ P * n`
(from `h0`, `h1`), so `divPos_sound` applies.  The five fields: `binomCoeff_succ'`,
`harm_succ`, `pow_succ`, and `Finset.sum_range_succ` twice, with `mul_sound`, `add_sound`,
`sub_sound`, `one_sound`; `c n * z ^ n / (n + 1 - k) = c n * z ^ n * (1 / (n + 1 - k))`. -/
theorem jStep_inv {n : ℕ} {s : JState} (hz : Z.Contains P z) (hk : K.Contains P k)
    (hl : lz.Contains P (Real.log z)) (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P)
    (hs : s.Inv P z k n) : (jStep P Z K lz n s).Inv P z k (n + 1) := by
  sorry

/-- The loop preserves the invariant.  Proof: induction on `N` for all `n` and `s`, with
`jLoop_zero`, `jLoop_succ`, `jStep_inv` and `Nat.add_succ`, `Nat.succ_add`. -/
theorem jLoop_inv {n : ℕ} {s : JState} (hz : Z.Contains P z) (hk : K.Contains P k)
    (hl : lz.Contains P (Real.log z)) (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P) (N : ℕ)
    (hs : s.Inv P z k n) : (jLoop P Z K lz N n s).Inv P z k (n + N) := by
  sorry

/-- The enclosure of `J z k`, for every number of terms.  Proof: `0 < z` from `hz0`;
`log_sound`, `jLoop_inv` from `jInit_inv` give enclosures `S` of the partial sum `σ` and of
`z ^ N`; `expMul_sound` encloses `z ^ (1 - k)`; the interval `tj` encloses the remainder
`τ = 2 * z ^ N / (N + 1 - k) ≥ 0`.  By `J_lower` and `J_upper`, `q = J z k / z ^ (1 - k)` has
`σ ≤ q ≤ σ + τ`, so `⟨S.lo, S.hi + tj.hi⟩` contains `q` (`iadd_eq`), and `mul_sound` with
`z ^ (1 - k) * q = J z k` (`mul_div_cancel₀`, `Real.rpow_pos_of_pos`). -/
theorem jWith_sound_j (N : ℕ) (hz : Z.Contains P z) (hk : K.Contains P k) (hz0 : 0 < Z.lo)
    (hz2 : z ≤ 1 / 2) (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P) :
    (jWith P N Z K).j.Contains P (J z k) := by
  sorry

/-- The enclosure of `JK z k`, for every number of terms.  Proof: as `jWith_sound_j`, with the
second partial sum, `JK_lower`, `JK_upper` and the remainder
`2 * z ^ N / (N + 1 - k) * (1 / k + N + 1 + 1 / (N + 1 - k) - log z) ≥ 0` (`Real.log_nonpos`,
`0 < k < 1`), enclosed by `tk` (`mul_sound`, `add_sound`, `sub_sound`, `divPos_sound`,
`natI_sound`). -/
theorem jWith_sound_jk (N : ℕ) (hz : Z.Contains P z) (hk : K.Contains P k) (hz0 : 0 < Z.lo)
    (hz2 : z ≤ 1 / 2) (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P) :
    (jWith P N Z K).jk.Contains P (JK z k) := by
  sorry

/-- The enclosures of `J z k` and `JK z k` for `z ≤ 1 / 2`.  Proof: `capHi_sound` with
`z * 2 ^ P ≤ (halfI P).hi` (`halfI_sound`), then `jWith_sound_j`, `jWith_sound_jk`; the lower
end is unchanged by `capHi`. -/
theorem jI_sound (hz : Z.Contains P z) (hk : K.Contains P k) (hz0 : 0 < Z.lo)
    (hz2 : z ≤ 1 / 2) (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P) :
    (jI P Z K).j.Contains P (J z k) ∧ (jI P Z K).jk.Contains P (JK z k) := by
  sorry

/-- The enclosures of `J z k` and `JK z k` for `z ∈ (0, 1)`.  Proof: if the test holds then
`z ≤ 1 / 2` (`intLe_iff`, `halfI_sound`) and `jI_sound` applies.  Otherwise split on
`z ≤ 1 / 2`: the first interval of the hull by `jI_sound`; for `1 / 2 ≤ z`,
`J z k = 2 * J (1 / 2) k - J (1 - z) k` (`J_one_sub`, `J_one`, with `z = 1 - (1 - z)`) and
`JK z k = 2 * JK (1 / 2) k - JK (1 - z) k` (`JK_one_sub`, `JK_one`), enclosed by the second
interval (`dbl_sound`, `sub_sound`, `jI_sound` for `1 - z ≤ 1 / 2`); `hull_sound`. -/
theorem jAny_sound {u : Ivl} {Jh : JPair} (hz : Z.Contains P z) (hu : u.Contains P (1 - z))
    (hk : K.Contains P k) (hz0 : 0 < Z.lo) (hu0 : 0 < u.lo) (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P)
    (hJh : Jh.j.Contains P (J (1 / 2) k) ∧ Jh.jk.Contains P (JK (1 / 2) k)) :
    (jAny P Z u K Jh).j.Contains P (J z k) ∧ (jAny P Z u K Jh).jk.Contains P (JK z k) := by
  sorry

/-- The enclosures of `Hint x y k` and `HintK x y k` on `x + y ≤ 1`.  Proof: by cases on the two
tests.  First case: `1 / 2 ≤ x`, so `Hint_eq_of_half_le`, `HintK_eq_of_half_le` and `jI_sound`
at `1 - x ≤ 1 / 2` and `y ≤ 1 - x ≤ 1 / 2`.  Second case: the same with `Hint_eq_of_half_le'`,
`HintK_eq_of_half_le'`.  Third case: `Hint_eq_two_mul_J_half_sub` and its analogue for `HintK`
(`HintK_eq_JK_sub_JK`, `JK_one_sub`, `JK_one`), `jI_sound` at `1 / 2` (`halfI_sound`; its lower
end `2 ^ (P - 1)` is positive because `h0`, `h1` and `hk` force `1 ≤ P`) and `jAny_sound`
twice. -/
theorem hintI_sound {X Y u v : Ivl} {x y : ℝ} (hx : X.Contains P x) (hy : Y.Contains P y)
    (hu : u.Contains P (1 - x)) (hv : v.Contains P (1 - y)) (hk : K.Contains P k)
    (hx0 : 0 < X.lo) (hy0 : 0 < Y.lo) (hu0 : 0 < u.lo) (hv0 : 0 < v.lo) (h0 : 0 < K.lo)
    (h1 : K.hi < 2 ^ P) (hxy : x + y ≤ 1) :
    (hintI P X Y u v K).j.Contains P (Hint x y k) ∧
      (hintI P X Y u v K).jk.Contains P (HintK x y k) := by
  sorry

example : jTerms 64 (halfI 64) = 73 ∧ jTerms 64 ⟨1, 2 ^ 54⟩ = 8 ∧ jTerms 40 ⟨1, 2 ^ 20⟩ = 3 := by
  decide +kernel

/-- `J (1 / 4) (1 / 2) = π / 3 = 1.0471975…` and `J (1 / 2) (1 / 2) = π / 2 = 1.5707963…`, at
`P = 30` (`π / 3 * 2 ^ 30 = 1124419808.7…`, `π / 2 * 2 ^ 30 = 1686629713.1…`). -/
example : (jI 30 (Ivl.ofRat 30 (1 / 4)) (halfI 30)).j = ⟨1124419802, 1124419818⟩ ∧
    (jI 30 (halfI 30) (halfI 30)).j = ⟨1686629702, 1686629735⟩ := by
  decide +kernel

end Auctions.Scalar
