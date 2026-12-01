/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Eval.SoundPre

/-!
# Evaluator of the scalar problem: soundness of the tests

If a test of `Auctions.Partnership.Scalar.Eval.Leaf` evaluates to `true`, the real inequality
it stands for holds at every point of the box.

## Main statements

* `Scalar.checkLeaf_sound`: `checkLeaf P c kind b = true` implies `c * DAB A B k ≤ psi A B`
  for all `(A, B, k)` in the box `b`, for each of the three kinds of test.
* `Scalar.checkUpper_sound`: `checkUpper P c a b k = true` implies `psi a b ≤ c * DAB a b k`.
* `Scalar.checkAnti_sound`: `checkAnti P c b = true` implies
  `4 ≤ c * (1 - k) * antiS A B k` and `A ^ (1 / k) + B ^ (1 / k) < 1` on the box `b`.

The statements hold for every precision `P`; the precision only decides whether a test
succeeds.
-/

open Set

namespace Auctions.Scalar

open FixedPoint FixedPoint.Ivl Extremal

variable {P : ℕ} {c A B K : Ivl} {cr a b k : ℝ}

/-- The test for the ordered region.  Proof: `Bool.and_eq_true`; `boxOk_real`; `cr ≤ 1` from
`intLe_iff` and `hc` (`(one P).lo = 2 ^ P`); `1 ≤ a ^ (1 / k) + b ^ (1 / k)` from `le_of_leB`
with `one_sound`, `add_sound`, `root_sound`; then `mul_DAB_le_psi_of_ordered`. -/
theorem checkOrdered_sound (h : checkOrdered P c A B K = true) (hc : c.Contains P cr)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    cr * DAB a b k ≤ psi a b := by
  sorry

/-- The test of order zero.  Proof: `Bool.and_eq_true`; `zeroI_sound`, `mul_sound hc`,
`psiI_sound hA hB` and `le_of_leB`. -/
theorem checkZero_sound (h : checkZero P c A B K = true) (hc : c.Contains P cr)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    cr * DAB a b k ≤ psi a b := by
  sorry

/-- The three components of `gradI` enclose the three partial derivatives of `gap` at every
point of the box.  Proof: `dAI_sound` twice (for the second, the roles of `a` and `b` are
exchanged and `Hint_comm` rewrites the integral), `dKI_sound`, with `mul_sound hc`,
`sub_sound`, `neg_sound`, `dbl_sound`, `one_sound`. -/
theorem gradI_sound {p : Pre} {HH : JPair} (hs : p.Spec P a b k) (hc : c.Contains P cr)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) (hA0 : 0 < A.lo)
    (hB0 : 0 < B.lo) (hK0 : 0 < K.lo)
    (hH : HH.j.Contains P (Hint (a ^ (1 / k)) (b ^ (1 / k)) k) ∧
      HH.jk.Contains P (HintK (a ^ (1 / k)) (b ^ (1 / k)) k)) :
    (gradI P c A B K p HH).1.Contains P (2 * b - 1 - cr * (1 + a ^ (1 / k) / a
        - 2 * (1 - b ^ (1 / k)) ^ (1 - k) + 2 * (1 - k) * b * Hint (a ^ (1 / k)) (b ^ (1 / k)) k)) ∧
      (gradI P c A B K p HH).2.1.Contains P (2 * a - 1 - cr * (1 + b ^ (1 / k) / b
        - 2 * (1 - a ^ (1 / k)) ^ (1 - k) + 2 * (1 - k) * a * Hint (a ^ (1 / k)) (b ^ (1 / k)) k)) ∧
      (gradI P c A B K p HH).2.2.Contains P (-(cr * DABk a b k)) := by
  sorry

/-- The enclosure of the value at the midpoint.  Proof: the three midpoints are contained in
`midI A`, `midI B`, `midI K` and in `A`, `B`, `K` (`midI_sound`), so `boxOk_real` gives their
ranges; `pre_spec` at the point intervals (the test `boxOk` holds for them because their ends
lie between the ends of `A`, `B`, `K`), `hint_pre_sound`, `dabI_sound`, `psiI_sound`,
`mul_sound hc`, `sub_sound`; unfold `gap`. -/
theorem centreI_sound (h : boxOk P A B K = true)
    (hp : preOk P (pre P (midI A) (midI B) (midI K)) = true) (hc : c.Contains P cr)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    (centreI P c A B K).Contains P
      (gap cr ((midZ A : ℝ) / 2 ^ P) ((midZ B : ℝ) / 2 ^ P) ((midZ K : ℝ) / 2 ^ P)) := by
  sorry

/-- The integer inequality of the test of first order gives the real one.  Proof: divide by
`2 ^ P`: `le_shrUp_mul` bounds the sum of the three products by `lossN * 2 ^ P`, and for each
coordinate `G * |r - m| * 2 ^ P * 2 ^ P ≤ magN * radN` with `G = magN / 2 ^ P`. -/
theorem loss_le {GA GB GK F : Ivl} {f dA dB dK : ℝ}
    (h : intLe (Int.ofNat (lossN P GA GB GK A B K)) F.lo = true) (hF : F.Contains P f)
    (hdA : dA * 2 ^ P ≤ (radN A : ℝ)) (hdB : dB * 2 ^ P ≤ (radN B : ℝ))
    (hdK : dK * 2 ^ P ≤ (radN K : ℝ)) (h0 : 0 ≤ dA ∧ 0 ≤ dB ∧ 0 ≤ dK) :
    (magN GA : ℝ) / 2 ^ P * dA + (magN GB : ℝ) / 2 ^ P * dB + (magN GK : ℝ) / 2 ^ P * dK ≤ f := by
  sorry

/-- The test of first order.  Proof: `Bool.and_eq_true`; the box `[A.lo, A.hi] / 2 ^ P` and its
analogues satisfy the hypotheses of `gap_centred_bound` with `GA = magN (…) / 2 ^ P` etc.:
every point of the integer box is contained in the three intervals, so `boxOk_real`,
`pre_spec` (overlap), `hint_pre_sound`, `gradI_sound` and `abs_mul_le_magN` give the bounds of
the derivatives; the midpoint is in the box and its distances to `(a, b, k)` are at most the
radii (`midI_sound`); `centreI_sound` and `loss_le` give `0 ≤ gap cr a b k`. -/
theorem checkFirst_sound (h : checkFirst P c A B K = true) (hc : c.Contains P cr)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    cr * DAB a b k ≤ psi a b := by
  sorry

/-- The test of each kind on three intervals. -/
theorem checkIvl_sound {kind : LeafKind} (h : checkIvl P c kind A B K = true)
    (hc : c.Contains P cr) (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    cr * DAB a b k ≤ psi a b := by
  cases kind
  · exact checkOrdered_sound h hc hA hB hK
  · exact checkZero_sound h hc hA hB hK
  · exact checkFirst_sound h hc hA hB hK

/-- **Headline** Soundness of the evaluator of the scalar inequality: if the test of any kind
evaluates to `true` on a box, then `c * DAB A B k ≤ psi A B` at every point of the box. -/
theorem checkLeaf_sound {P : ℕ} {c : ℚ} {b : Box} {kind : LeafKind}
    (h : checkLeaf P c kind b = true) :
    ∀ A ∈ Icc (b.A.1 : ℝ) b.A.2, ∀ B ∈ Icc (b.B.1 : ℝ) b.B.2, ∀ k ∈ Icc (b.k.1 : ℝ) b.k.2,
      (c : ℝ) * Extremal.DAB A B k ≤ Extremal.psi A B :=
  fun _ hA _ hB _ hk =>
    checkIvl_sound h (Ivl.ofRat_sound c) (ratI_sound hA) (ratI_sound hB) (ratI_sound hk)

/-- **Headline** Soundness of the test at a rational point: if it evaluates to `true`, then
`psi a b ≤ c * DAB a b k`.

Proof sketch: `Bool.and_eq_true`; `Ivl.ofRat_sound` for the four numbers; `boxOk_real`,
`pre_spec`, `hint_pre_sound`, `dabI_sound`, `psiI_sound`, `mul_sound` and `le_of_leB`. -/
theorem checkUpper_sound {P : ℕ} {c a b k : ℚ} (h : checkUpper P c a b k = true) :
    Extremal.psi (a : ℝ) b ≤ (c : ℝ) * Extremal.DAB a b k := by
  sorry

/-- The test of the convexity condition on three intervals.  Proof: `Bool.and_eq_true`;
`boxOk_real`, `pre_spec` (which contains the overlap condition), `hint_pre_sound`,
`antiI_sound`, `mul_sound` twice (`cr * (1 - k) * antiS`), `natI_sound 4` and `le_of_leB`. -/
theorem checkAntiIvl_sound (h : checkAntiIvl P c A B K = true) (hc : c.Contains P cr)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    4 ≤ cr * (1 - k) * antiS a b k ∧ a ^ (1 / k) + b ^ (1 / k) < 1 := by
  sorry

/-- **Headline** Soundness of the test of the convexity condition along antidiagonals: if it
evaluates to `true` on a box, then `4 ≤ c * (1 - k) * antiS A B k` and
`A ^ (1 / k) + B ^ (1 / k) < 1` at every point of the box. -/
theorem checkAnti_sound {P : ℕ} {c : ℚ} {b : Box} (h : checkAnti P c b = true) :
    ∀ A ∈ Icc (b.A.1 : ℝ) b.A.2, ∀ B ∈ Icc (b.B.1 : ℝ) b.B.2, ∀ k ∈ Icc (b.k.1 : ℝ) b.k.2,
      4 ≤ (c : ℝ) * (1 - k) * Extremal.antiS A B k ∧ A ^ (1 / k) + B ^ (1 / k) < 1 :=
  fun _ hA _ hB _ hk =>
    checkAntiIvl_sound h (Ivl.ofRat_sound c) (ratI_sound hA) (ratI_sound hB) (ratI_sound hk)

/-- Sanity check: a box of the first-order kind near the minimizer, a box of order zero that
meets the surface `x + y = 1`, and a box in the ordered region, at `c = 9687 / 10 ^ 4`. -/
example : checkLeaf 48 (9687 / 10000) .first
      ⟨(107 / 128, 215 / 256), (107 / 128, 215 / 256), (11881 / 131072, 5993 / 65536)⟩ = true ∧
    checkLeaf 48 (9687 / 10000) .zero
      ⟨(125 / 128, 63 / 64), (125 / 128, 63 / 64), (1 / 32, 33 / 1024)⟩ = true ∧
    checkLeaf 48 (9687 / 10000) .ordered ⟨(63 / 64, 1), (63 / 64, 1), (1 / 4, 5 / 16)⟩ = true := by
  decide +kernel

/-- Sanity check: at the point `(A, A, k)` with `A = 1903315921165105 / 2 ^ 51` and
`k = 5588413287807867 / 2 ^ 56` the test `psi ≤ c * DAB` succeeds for
`c = 968579669717 / 10 ^ 12` and fails for `c = 968579669716 / 10 ^ 12`; the convexity test
succeeds at `c = 7 / 8` on a box near that point and fails near `(7 / 10, 7 / 10, 3 / 10)`. -/
example : checkUpper 64 (968579669717 / 10 ^ 12) (1903315921165105 / 2 ^ 51)
      (1903315921165105 / 2 ^ 51) (5588413287807867 / 2 ^ 56) = true ∧
    checkUpper 64 (968579669716 / 10 ^ 12) (1903315921165105 / 2 ^ 51)
      (1903315921165105 / 2 ^ 51) (5588413287807867 / 2 ^ 56) = false ∧
    checkAnti 48 (7 / 8) ⟨(107 / 128, 215 / 256), (107 / 128, 215 / 256), (5 / 64, 21 / 256)⟩
      = true ∧
    checkAnti 48 (7 / 8) ⟨(7 / 10, 71 / 100), (7 / 10, 71 / 100), (3 / 10, 31 / 100)⟩ = false := by
  decide +kernel

end Auctions.Scalar
