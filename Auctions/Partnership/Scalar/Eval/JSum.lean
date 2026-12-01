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
`Auctions.Partnership.Scalar.JKBasic`.  On a box, `hintC` takes the lower ends of the two
enclosures from the corner `(x.hi, y.hi, k.lo)` and the upper ends from `(x.lo, y.lo, k.hi)`,
because both integrals decrease in `x` and `y` and increase in `k`; its statement is
`Scalar.hintC_sound` in `Auctions.Partnership.Scalar.Eval.SoundPre`.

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

/-- The enclosures of `Hint x y k` and `HintK x y k` on a box with `x + y ≤ 1`, from two
evaluations of `hintI` at points: the lower ends at `(x.hi, y.hi, k.lo)` and the upper ends at
`(x.lo, y.lo, k.hi)`. -/
def hintC (P : ℕ) (x y K : Ivl) : JPair :=
  ⟨⟨(hintI P (ptHi x) (ptHi y) ((one P).sub (ptHi x)) ((one P).sub (ptHi y)) (ptLo K)).j.lo,
      (hintI P (ptLo x) (ptLo y) ((one P).sub (ptLo x)) ((one P).sub (ptLo y)) (ptHi K)).j.hi⟩,
    ⟨(hintI P (ptHi x) (ptHi y) ((one P).sub (ptHi x)) ((one P).sub (ptHi y)) (ptLo K)).jk.lo,
      (hintI P (ptLo x) (ptLo y) ((one P).sub (ptLo x)) ((one P).sub (ptLo y)) (ptHi K)).jk.hi⟩⟩

/-- The invariant of the loop: the state before the term `n` encloses the five real numbers. -/
structure JState.Inv (P : ℕ) (z k : ℝ) (n : ℕ) (s : JState) : Prop where
  c : s.c.Contains P (binomCoeff k n)
  h : s.h.Contains P (harm k n)
  zn : s.zn.Contains P (z ^ n)
  sj : s.sj.Contains P (∑ i ∈ Finset.range n, binomCoeff k i * z ^ i / (i + 1 - k))
  sk : s.sk.Contains P (∑ i ∈ Finset.range n, binomCoeff k i * z ^ i / (i + 1 - k) *
    (harm k i + 1 / (i + 1 - k) - Real.log z))

variable {P : ℕ} {Z K lz : Ivl} {z k : ℝ}

/-- A number in an interval with a positive lower end is positive. -/
private theorem pos_of_contains_lo {a : Ivl} {r : ℝ} (ha : a.Contains P r) (h0 : 0 < a.lo) :
    0 < r := by
  have h2 : (0 : ℝ) < 2 ^ P := by positivity
  have h3 : (0 : ℝ) < a.lo := by exact_mod_cast h0
  by_contra hr
  nlinarith [ha.1, not_lt.mp hr]

/-- A number in an interval with upper end below `2 ^ P` is below `1`. -/
private theorem lt_one_of_contains_hi {a : Ivl} {r : ℝ} (ha : a.Contains P r)
    (h1 : a.hi < 2 ^ P) : r < 1 := by
  have h2 : (0 : ℝ) < 2 ^ P := by positivity
  have h3 : (a.hi : ℝ) < 2 ^ P := by exact_mod_cast h1
  by_contra hr
  nlinarith [ha.2, not_lt.mp hr]

/-- The shift as a product. -/
private theorem shiftLeft_eq_mul (n P : ℕ) : Nat.shiftLeft n P = n * 2 ^ P := Nat.shiftLeft_eq n P

/-- Containment is preserved by rewriting the real number. -/
private theorem contains_of_eq {a : Ivl} {r s : ℝ} (ha : a.Contains P r) (e : r = s) :
    a.Contains P s :=
  e ▸ ha

theorem jLoop_zero (n : ℕ) (s : JState) : jLoop P Z K lz 0 n s = s := rfl

theorem jLoop_succ (N n : ℕ) (s : JState) :
    jLoop P Z K lz (N + 1) n s = jLoop P Z K lz N (n + 1) (jStep P Z K lz n s) := rfl

/-- Proof: `one_sound`, `zero_sound`, `binomCoeff_zero`, `harm_zero`, `pow_zero`,
`Finset.sum_range_zero`. -/
theorem jInit_inv : (jInit P).Inv P z k 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (one P).Contains P _
    rw [binomCoeff_zero]; exact one_sound
  · show zero.Contains P _
    rw [harm_zero]; exact zero_sound
  · show (one P).Contains P _
    rw [pow_zero]; exact one_sound
  · show zero.Contains P _
    rw [Finset.sum_range_zero]; exact zero_sound
  · show zero.Contains P _
    rw [Finset.sum_range_zero]; exact zero_sound

/-- The enclosure of `1 / (n + 1 - k)`.  Proof: `(natI P (n + 1)).sub K` contains `n + 1 - k`
(`natI_sound`, `sub_sound`, `Nat.cast_succ`) and its lower end `(n + 1) * 2 ^ P - K.hi` is
positive by `h1` (unfold `natI`, `Ivl.sub`; `Nat.shiftLeft_eq`, `iadd_eq`, `ineg_eq`);
`divPos_sound` with `one_sound`. -/
theorem inv_succ_sub_sound (n : ℕ) (hk : K.Contains P k) (h1 : K.hi < 2 ^ P) :
    ((one P).divPos P ((natI P (Nat.succ n)).sub K)).Contains P (1 / ((n : ℝ) + 1 - k)) := by
  have hn : (natI P (Nat.succ n)).Contains P ((n : ℝ) + 1) := by
    have := natI_sound (P := P) (Nat.succ n)
    rwa [Nat.cast_succ] at this
  have hpos : 0 < ((natI P (Nat.succ n)).sub K).lo := by
    have h2 : (1 : ℤ) ≤ 2 ^ P := one_le_pow₀ (by norm_num)
    show 0 < iadd (Int.ofNat (Nat.shiftLeft (Nat.succ n) P)) (ineg K.hi)
    rw [iadd_eq, ineg_eq, shiftLeft_eq_mul, Int.ofNat_eq_natCast]
    push_cast
    nlinarith
  exact divPos_sound one_sound (sub_sound hn hk) hpos

/-- The enclosure of `1 / (k + n)`.  Proof: `K.add (natI P n)` contains `k + n` (`add_sound`,
`natI_sound`) and its lower end `K.lo + n * 2 ^ P` is positive by `h0`; `divPos_sound` with
`one_sound`. -/
theorem inv_add_nat_sound (n : ℕ) (hk : K.Contains P k) (h0 : 0 < K.lo) :
    ((one P).divPos P (K.add (natI P n))).Contains P (1 / (k + (n : ℝ))) ∧
      0 < (K.add (natI P n)).lo := by
  have hpos : 0 < (K.add (natI P n)).lo := by
    show 0 < iadd K.lo (Int.ofNat (Nat.shiftLeft n P))
    rw [iadd_eq, shiftLeft_eq_mul, Int.ofNat_eq_natCast]
    push_cast
    positivity
  exact ⟨divPos_sound one_sound (add_sound hk (natI_sound n)) hpos, hpos⟩

/-- One step preserves the invariant.  Proof: `inv_succ_sub_sound` and `inv_add_nat_sound`
enclose `1 / (n + 1 - k)` and `1 / (k + n)`; `(natI P (n + 1))` has the positive lower end
`(n + 1) * 2 ^ P`, so `divPos_sound` applies to the quotient by `n + 1`.  The five fields:
`binomCoeff_succ'`, `harm_succ`, `pow_succ`, and `Finset.sum_range_succ` twice, with
`mul_sound`, `add_sound`, `sub_sound`;
`c n * z ^ n / (n + 1 - k) = c n * z ^ n * (1 / (n + 1 - k))`. -/
theorem jStep_inv {n : ℕ} {s : JState} (hz : Z.Contains P z) (hk : K.Contains P k)
    (hl : lz.Contains P (Real.log z)) (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P)
    (hs : s.Inv P z k n) : (jStep P Z K lz n s).Inv P z k (n + 1) := by
  obtain ⟨hc, hh, hzn, hsj, hsk⟩ := hs
  have hinv := inv_succ_sub_sound (P := P) n hk h1
  obtain ⟨hkn, -⟩ := inv_add_nat_sound (P := P) n hk h0
  have hknI : (K.add (natI P n)).Contains P (k + n) := add_sound hk (natI_sound n)
  have hn1 : (natI P (Nat.succ n)).Contains P ((n : ℝ) + 1) := by
    have := natI_sound (P := P) (Nat.succ n)
    rwa [Nat.cast_succ] at this
  have hn1pos : 0 < (natI P (Nat.succ n)).lo := by
    show 0 < Int.ofNat (Nat.shiftLeft (Nat.succ n) P)
    rw [shiftLeft_eq_mul, Int.ofNat_eq_natCast]
    positivity
  have ht : ((s.c.mul P s.zn).mul P ((one P).divPos P ((natI P (Nat.succ n)).sub K))).Contains P
      (binomCoeff k n * z ^ n / ((n : ℝ) + 1 - k)) :=
    contains_of_eq (mul_sound (mul_sound hc hzn) hinv) (mul_one_div _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ((s.c.mul P (K.add (natI P n))).divPos P (natI P (Nat.succ n))).Contains P _
    rw [binomCoeff_succ, ← mul_div_assoc]
    exact divPos_sound (mul_sound hc hknI) hn1 hn1pos
  · show (s.h.add ((one P).divPos P (K.add (natI P n)))).Contains P _
    rw [harm_succ]
    exact add_sound hh hkn
  · show (s.zn.mul P Z).Contains P _
    rw [pow_succ]
    exact mul_sound hzn hz
  · show (s.sj.add ((s.c.mul P s.zn).mul P ((one P).divPos P ((natI P (Nat.succ n)).sub K)))).Contains P _
    rw [Finset.sum_range_succ]
    exact add_sound hsj ht
  · show (s.sk.add (((s.c.mul P s.zn).mul P ((one P).divPos P ((natI P (Nat.succ n)).sub K))).mul P
      ((s.h.add ((one P).divPos P ((natI P (Nat.succ n)).sub K))).sub lz))).Contains P _
    rw [Finset.sum_range_succ]
    exact add_sound hsk (mul_sound ht (sub_sound (add_sound hh hinv) hl))

/-- The loop preserves the invariant.  Proof: induction on `N` for all `n` and `s`, with
`jLoop_zero`, `jLoop_succ`, `jStep_inv` and `Nat.add_succ`, `Nat.succ_add`. -/
theorem jLoop_inv {n : ℕ} {s : JState} (hz : Z.Contains P z) (hk : K.Contains P k)
    (hl : lz.Contains P (Real.log z)) (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P) (N : ℕ)
    (hs : s.Inv P z k n) : (jLoop P Z K lz N n s).Inv P z k (n + N) := by
  induction N generalizing n s with
  | zero => rw [jLoop_zero]; exact hs
  | succ N ih =>
    rw [jLoop_succ, show n + (N + 1) = n + 1 + N by omega]
    exact ih (jStep_inv hz hk hl h0 h1 hs)

/-- A partial sum with a remainder: if `S` contains `σ`, `T` contains `τ` and
`σ ≤ q ≤ σ + τ`, then `⟨S.lo, S.hi + T.hi⟩` contains `q`.  Proof: `iadd_eq`, `Int.cast_add`;
`S.lo ≤ σ * 2 ^ P ≤ q * 2 ^ P` and `q * 2 ^ P ≤ (σ + τ) * 2 ^ P ≤ S.hi + T.hi`
(`mul_le_mul_of_nonneg_right`, `add_mul`). -/
theorem widen_sound {S T : Ivl} {σ τ q : ℝ} (hS : S.Contains P σ) (hT : T.Contains P τ)
    (h1 : σ ≤ q) (h2 : q ≤ σ + τ) : Ivl.Contains P ⟨S.lo, iadd S.hi T.hi⟩ q := by
  have hP : (0 : ℝ) ≤ 2 ^ P := by positivity
  refine ⟨hS.1.trans (mul_le_mul_of_nonneg_right h1 hP), ?_⟩
  show q * 2 ^ P ≤ ((iadd S.hi T.hi : ℤ) : ℝ)
  rw [iadd_eq, Int.cast_add]
  have h4 : q * 2 ^ P ≤ (σ + τ) * 2 ^ P := mul_le_mul_of_nonneg_right h2 hP
  linarith [hS.2, hT.2, add_mul σ τ ((2 : ℝ) ^ P)]

/-- The enclosure of the remainder `2 * z ^ N / (N + 1 - k)` of the series of `J`.  Proof:
`dbl_sound hzn`, `inv_succ_sub_sound`, `mul_sound`, and
`2 * z ^ N * (1 / (N + 1 - k)) = 2 * z ^ N / (N + 1 - k)` (`mul_one_div`). -/
theorem tj_sound (N : ℕ) {zn : Ivl} (hzn : zn.Contains P (z ^ N)) (hk : K.Contains P k)
    (h1 : K.hi < 2 ^ P) :
    ((dbl zn).mul P ((one P).divPos P ((natI P (Nat.succ N)).sub K))).Contains P
      (2 * z ^ N / ((N : ℝ) + 1 - k)) := by
  exact contains_of_eq (mul_sound (dbl_sound hzn) (inv_succ_sub_sound N hk h1)) (mul_one_div _ _)

/-- The enclosure of the remainder of the series of `JK`.  Proof: `tj_sound` for the first
factor; the second factor `1 / k + (N + 1) + (1 / (N + 1 - k) - log z)` by `divPos_sound`
(`one_sound`, `hk`, `h0`), `natI_sound` (`Nat.cast_succ`), `inv_succ_sub_sound`, `sub_sound`,
`add_sound`; `mul_sound` and `ring_nf` for the association. -/
theorem tk_sound (N : ℕ) {zn : Ivl} (hzn : zn.Contains P (z ^ N)) (hk : K.Contains P k)
    (hl : lz.Contains P (Real.log z)) (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P) :
    (((dbl zn).mul P ((one P).divPos P ((natI P (Nat.succ N)).sub K))).mul P
      ((((one P).divPos P K).add (natI P (Nat.succ N))).add
        (((one P).divPos P ((natI P (Nat.succ N)).sub K)).sub lz))).Contains P
      (2 * z ^ N / ((N : ℝ) + 1 - k) *
        (1 / k + N + 1 + 1 / ((N : ℝ) + 1 - k) - Real.log z)) := by
  have hn1 : (natI P (Nat.succ N)).Contains P ((N : ℝ) + 1) := by
    have := natI_sound (P := P) (Nat.succ N)
    rwa [Nat.cast_succ] at this
  refine contains_of_eq (mul_sound (tj_sound N hzn hk h1)
    (add_sound (add_sound (divPos_sound one_sound hk h0) hn1)
      (sub_sound (inv_succ_sub_sound N hk h1) hl))) ?_
  ring

/-- The enclosure of `J z k`, for every number of terms.  Proof: `0 < z` from `hz0`;
`log_sound`, `jLoop_inv` from `jInit_inv` give enclosures `S` of the partial sum `σ` and of
`z ^ N`; `expMul_sound` encloses `z ^ (1 - k)`; `tj_sound` encloses the remainder
`τ = 2 * z ^ N / (N + 1 - k)`.  By `J_lower` and `J_upper`, `q = J z k / z ^ (1 - k)` has
`σ ≤ q ≤ σ + τ` (`le_div_iff₀`, `div_le_iff₀` with `Real.rpow_pos_of_pos`), so
`widen_sound` applies, and `mul_sound` with `z ^ (1 - k) * q = J z k` (`mul_div_cancel₀`). -/
theorem jWith_sound_j (N : ℕ) (hz : Z.Contains P z) (hk : K.Contains P k) (hz0 : 0 < Z.lo)
    (hz2 : z ≤ 1 / 2) (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P) :
    (jWith P N Z K).j.Contains P (J z k) := by
  have hzpos : 0 < z := pos_of_contains_lo hz hz0
  have hkpos : 0 < k := pos_of_contains_lo hk h0
  have hk1 : k < 1 := lt_one_of_contains_hi hk h1
  have hl := Ivl.log_sound hz hz0
  have hs := jLoop_inv hz hk hl h0 h1 N (jInit_inv (P := P) (z := z) (k := k))
  rw [Nat.zero_add] at hs
  have hzp := expMul_sound hzpos (sub_sound (one_sound (P := P)) hk) hl
  have hzp0 : 0 < z ^ (1 - k) := Real.rpow_pos_of_pos hzpos _
  have hlow := J_lower ⟨hzpos.le, hz2⟩ ⟨hkpos.le, hk1⟩ N
  have hup := J_upper ⟨hzpos.le, hz2⟩ ⟨hkpos.le, hk1⟩ N
  have hw := widen_sound hs.sj (tj_sound N hs.zn hk h1) (q := J z k / z ^ (1 - k))
    ((le_div_iff₀' hzp0).2 hlow) ((div_le_iff₀' hzp0).2 hup)
  exact contains_of_eq (mul_sound hzp hw) (mul_div_cancel₀ _ hzp0.ne')

/-- The enclosure of `JK z k`, for every number of terms.  Proof: as `jWith_sound_j`, with the
second partial sum, `JK_lower`, `JK_upper`, the remainder
`2 * z ^ N / (N + 1 - k) * (1 / k + N + 1 + 1 / (N + 1 - k) - log z)` enclosed by `tk_sound`,
and `widen_sound`. -/
theorem jWith_sound_jk (N : ℕ) (hz : Z.Contains P z) (hk : K.Contains P k) (hz0 : 0 < Z.lo)
    (hz2 : z ≤ 1 / 2) (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P) :
    (jWith P N Z K).jk.Contains P (JK z k) := by
  have hzpos : 0 < z := pos_of_contains_lo hz hz0
  have hkpos : 0 < k := pos_of_contains_lo hk h0
  have hk1 : k < 1 := lt_one_of_contains_hi hk h1
  have hl := Ivl.log_sound hz hz0
  have hs := jLoop_inv hz hk hl h0 h1 N (jInit_inv (P := P) (z := z) (k := k))
  rw [Nat.zero_add] at hs
  have hzp := expMul_sound hzpos (sub_sound (one_sound (P := P)) hk) hl
  have hzp0 : 0 < z ^ (1 - k) := Real.rpow_pos_of_pos hzpos _
  have hlow := JK_lower ⟨hzpos.le, hz2⟩ ⟨hkpos, hk1⟩ N
  have hup := JK_upper ⟨hzpos.le, hz2⟩ ⟨hkpos, hk1⟩ N
  have hw := widen_sound hs.sk (tk_sound N hs.zn hk hl h0 h1) (q := JK z k / z ^ (1 - k))
    ((le_div_iff₀' hzp0).2 hlow) ((div_le_iff₀' hzp0).2 hup)
  exact contains_of_eq (mul_sound hzp hw) (mul_div_cancel₀ _ hzp0.ne')

/-- The enclosures of `J z k` and `JK z k` for `z ≤ 1 / 2`.  Proof: `capHi_sound` with
`z * 2 ^ P ≤ (halfI P).hi` (`halfI_sound`), then `jWith_sound_j`, `jWith_sound_jk`; the lower
end is unchanged by `capHi`. -/
theorem jI_sound (hz : Z.Contains P z) (hk : K.Contains P k) (hz0 : 0 < Z.lo)
    (hz2 : z ≤ 1 / 2) (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P) :
    (jI P Z K).j.Contains P (J z k) ∧ (jI P Z K).jk.Contains P (JK z k) := by
  have hm : z * 2 ^ P ≤ ((halfI P).hi : ℝ) := by
    have h2 : (0 : ℝ) ≤ 2 ^ P := by positivity
    exact (mul_le_mul_of_nonneg_right hz2 h2).trans (halfI_sound (P := P)).2
  have hc := capHi_sound hz hm
  exact ⟨jWith_sound_j _ hc hk hz0 hz2 h0 h1, jWith_sound_jk _ hc hk hz0 hz2 h0 h1⟩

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
  have hk1 : k < 1 := lt_one_of_contains_hi hk h1
  have hu1 : 0 < 1 - z := pos_of_contains_lo hu hu0
  unfold jAny
  cases h : intLe Z.hi (halfI P).lo
  · simp only [Bool.cond_false]
    by_cases hz2 : z ≤ 1 / 2
    · have hj := jI_sound hz hk hz0 hz2 h0 h1
      exact ⟨hull_sound (Or.inl hj.1), hull_sound (Or.inl hj.2)⟩
    · have hu2 : 1 - z ≤ 1 / 2 := by linarith
      have hj := jI_sound hu hk hu0 hu2 h0 h1
      have hz1 : 1 - z ∈ Set.Icc (0 : ℝ) 1 := ⟨hu1.le, by linarith⟩
      have eJ : J z k = 2 * J (1 / 2) k - J (1 - z) k := by
        have := J_one_sub hk1 hz1
        rw [sub_sub_cancel, J_one hk1] at this
        exact this
      have eK : JK z k = 2 * JK (1 / 2) k - JK (1 - z) k := by
        have := JK_one_sub hk1 hz1
        rw [sub_sub_cancel, JK_one hk1] at this
        exact this
      refine ⟨hull_sound (Or.inr ?_), hull_sound (Or.inr ?_)⟩
      · rw [eJ]; exact sub_sound (dbl_sound hJh.1) hj.1
      · rw [eK]; exact sub_sound (dbl_sound hJh.2) hj.2
  · simp only [Bool.cond_true]
    exact jI_sound hz hk hz0 (le_half_of_intLe h hz) h0 h1

/-- The pair at `1 / 2`.  Proof: `halfI_sound`, `halfI_lo_pos` with `one_le_prec h0
hk.lo_le_hi h1`, and `jI_sound` at `z = 1 / 2`. -/
theorem jHalf_sound (hk : K.Contains P k) (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P) :
    (jI P (halfI P) K).j.Contains P (J (1 / 2) k) ∧
      (jI P (halfI P) K).jk.Contains P (JK (1 / 2) k) := by
  exact jI_sound halfI_sound hk (halfI_lo_pos (one_le_prec h0 hk.lo_le_hi h1)) le_rfl h0 h1

/-- The first rule of `hintI`, for `1 / 2 ≤ x`.  Proof: `k < 1` from `h1`, `0 < y` from `hy0`,
so `x ≤ 1`; `Hint_eq_of_half_le` and `HintK_eq_of_half_le` give `J (1 - x) - J y` and
`JK (1 - x) - JK y`; `jI_sound` at `1 - x ≤ 1 / 2` and at `y ≤ 1 - x ≤ 1 / 2`; `sub_sound`
(unfold `JPair.sub`). -/
theorem hintI_left_sound {Y u : Ivl} {x y : ℝ} (hy : Y.Contains P y)
    (hu : u.Contains P (1 - x)) (hk : K.Contains P k) (hy0 : 0 < Y.lo) (hu0 : 0 < u.lo)
    (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P) (hx2 : 1 / 2 ≤ x) (hxy : x + y ≤ 1) :
    ((jI P u K).sub (jI P Y K)).j.Contains P (Hint x y k) ∧
      ((jI P u K).sub (jI P Y K)).jk.Contains P (HintK x y k) := by
  have hk1 : k < 1 := lt_one_of_contains_hi hk h1
  have hy' : 0 < y := pos_of_contains_lo hy hy0
  have hu2 : 1 - x ≤ 1 / 2 := by linarith
  have hju := jI_sound hu hk hu0 hu2 h0 h1
  have hjy := jI_sound hy hk hy0 (by linarith) h0 h1
  rw [Hint_eq_of_half_le ⟨hx2, by linarith⟩ hy'.le hxy hk1,
    HintK_eq_of_half_le ⟨hx2, by linarith⟩ hy'.le hxy hk1]
  exact ⟨sub_sound hju.1 hjy.1, sub_sound hju.2 hjy.2⟩

/-- The second rule of `hintI`, for `1 / 2 ≤ y`.  Proof: as `hintI_left_sound`, with
`Hint_eq_of_half_le'` and `HintK_eq_of_half_le'`. -/
theorem hintI_right_sound {X v : Ivl} {x y : ℝ} (hx : X.Contains P x)
    (hv : v.Contains P (1 - y)) (hk : K.Contains P k) (hx0 : 0 < X.lo) (hv0 : 0 < v.lo)
    (h0 : 0 < K.lo) (h1 : K.hi < 2 ^ P) (hy2 : 1 / 2 ≤ y) (hxy : x + y ≤ 1) :
    ((jI P v K).sub (jI P X K)).j.Contains P (Hint x y k) ∧
      ((jI P v K).sub (jI P X K)).jk.Contains P (HintK x y k) := by
  have hk1 : k < 1 := lt_one_of_contains_hi hk h1
  have hx' : 0 < x := pos_of_contains_lo hx hx0
  have hv2 : 1 - y ≤ 1 / 2 := by linarith
  have hjv := jI_sound hv hk hv0 hv2 h0 h1
  have hjx := jI_sound hx hk hx0 (by linarith) h0 h1
  rw [Hint_eq_of_half_le' ⟨hy2, by linarith⟩ hx'.le hxy hk1,
    HintK_eq_of_half_le' ⟨hy2, by linarith⟩ hx'.le hxy hk1]
  exact ⟨sub_sound hjv.1 hjx.1, sub_sound hjv.2 hjx.2⟩

/-- The third rule of `hintI`, for `x, y ∈ (0, 1)`.  Proof: `x, y ∈ (0, 1)` from the four
positive lower ends; `Hint_eq_two_mul_J_half_sub` and its analogue
`HintK x y k = 2 * JK (1 / 2) k - JK x k - JK y k` (`HintK_eq_JK_sub_JK`, `JK_one_sub`,
`JK_one`); `jHalf_sound`, `jAny_sound` twice, `dbl_sound`, `sub_sound` (unfold `JPair.sub`,
`JPair.dbl`). -/
theorem hintI_mid_sound {X Y u v : Ivl} {x y : ℝ} (hx : X.Contains P x) (hy : Y.Contains P y)
    (hu : u.Contains P (1 - x)) (hv : v.Contains P (1 - y)) (hk : K.Contains P k)
    (hx0 : 0 < X.lo) (hy0 : 0 < Y.lo) (hu0 : 0 < u.lo) (hv0 : 0 < v.lo) (h0 : 0 < K.lo)
    (h1 : K.hi < 2 ^ P) :
    (((jI P (halfI P) K).dbl.sub (jAny P X u K (jI P (halfI P) K))).sub
        (jAny P Y v K (jI P (halfI P) K))).j.Contains P (Hint x y k) ∧
      (((jI P (halfI P) K).dbl.sub (jAny P X u K (jI P (halfI P) K))).sub
        (jAny P Y v K (jI P (halfI P) K))).jk.Contains P (HintK x y k) := by
  have hk1 : k < 1 := lt_one_of_contains_hi hk h1
  have hx' : 0 < x := pos_of_contains_lo hx hx0
  have hy' : 0 < y := pos_of_contains_lo hy hy0
  have hu' : 0 < 1 - x := pos_of_contains_lo hu hu0
  have hv' : 0 < 1 - y := pos_of_contains_lo hv hv0
  have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx'.le, by linarith⟩
  have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy'.le, by linarith⟩
  have hJh := jHalf_sound hk h0 h1
  have hax := jAny_sound hx hu hk hx0 hu0 h0 h1 hJh
  have hay := jAny_sound hy hv hk hy0 hv0 h0 h1 hJh
  have eK : HintK x y k = 2 * JK (1 / 2) k - JK x k - JK y k := by
    rw [HintK_eq_JK_sub_JK hxI hyI hk1, JK_one_sub hk1 hyI, JK_one hk1]
    ring
  rw [Hint_eq_two_mul_J_half_sub hxI hyI hk1, eK]
  exact ⟨sub_sound (sub_sound (dbl_sound hJh.1) hax.1) hay.1,
    sub_sound (sub_sound (dbl_sound hJh.2) hax.2) hay.2⟩

/-- The enclosures of `Hint x y k` and `HintK x y k` on `x + y ≤ 1`: by cases on the two tests
of `hintI`, the three rules `hintI_left_sound`, `hintI_right_sound`, `hintI_mid_sound`. -/
theorem hintI_sound {X Y u v : Ivl} {x y : ℝ} (hx : X.Contains P x) (hy : Y.Contains P y)
    (hu : u.Contains P (1 - x)) (hv : v.Contains P (1 - y)) (hk : K.Contains P k)
    (hx0 : 0 < X.lo) (hy0 : 0 < Y.lo) (hu0 : 0 < u.lo) (hv0 : 0 < v.lo) (h0 : 0 < K.lo)
    (h1 : K.hi < 2 ^ P) (hxy : x + y ≤ 1) :
    (hintI P X Y u v K).j.Contains P (Hint x y k) ∧
      (hintI P X Y u v K).jk.Contains P (HintK x y k) := by
  unfold hintI
  cases h1' : intLe (halfI P).hi X.lo
  · cases h2' : intLe (halfI P).hi Y.lo
    · exact hintI_mid_sound hx hy hu hv hk hx0 hy0 hu0 hv0 h0 h1
    · exact hintI_right_sound hx hv hk hx0 hv0 h0 h1 (half_le_of_intLe h2' hy) hxy
  · exact hintI_left_sound hy hu hk hy0 hu0 h0 h1 (half_le_of_intLe h1' hx) hxy

example : jTerms 64 (halfI 64) = 73 ∧ jTerms 64 ⟨1, 2 ^ 54⟩ = 8 ∧ jTerms 40 ⟨1, 2 ^ 20⟩ = 3 := by
  decide +kernel

/-- `J (1 / 4) (1 / 2) = π / 3 = 1.0471975…` and `J (1 / 2) (1 / 2) = π / 2 = 1.5707963…`, at
`P = 30` (`π / 3 * 2 ^ 30 = 1124419808.7…`, `π / 2 * 2 ^ 30 = 1686629713.1…`). -/
example : (jI 30 (Ivl.ofRat 30 (1 / 4)) (halfI 30)).j = ⟨1124419802, 1124419818⟩ ∧
    (jI 30 (halfI 30) (halfI 30)).j = ⟨1686629702, 1686629735⟩ := by
  decide +kernel

end Auctions.Scalar
