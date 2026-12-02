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

/-- The test for the ordered region: `c ≤ 1` and `1 ≤ a ^ (1 / k) + b ^ (1 / k)` from the two
integer comparisons, then `mul_DAB_le_psi_of_ordered`. -/
theorem checkOrdered_sound (h : checkOrdered P c A B K = true) (hc : c.Contains P cr)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    cr * DAB a b k ≤ psi a b := by
  unfold checkOrdered at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hb, hc1⟩, hl⟩ := h
  obtain ⟨ha, hb', hk, -⟩ := boxOk_real hb hA hB hK
  obtain ⟨hx, hy⟩ := root_sound hb hA hB hK
  have h1 : cr ≤ 1 := le_of_leB hc one_sound hc1
  exact mul_DAB_le_psi_of_ordered h1 ⟨ha.1.le, ha.2⟩ ⟨hb'.1.le, hb'.2⟩ hk
    (le_of_leB one_sound (add_sound hx hy) hl)

/-- The test of order zero: `zeroI_sound`, `psiI_sound` and the comparison of the two
intervals. -/
theorem checkZero_sound (h : checkZero P c A B K = true) (hc : c.Contains P cr)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    cr * DAB a b k ≤ psi a b := by
  unfold checkZero at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hb, hx⟩, hy⟩, hl⟩ := h
  exact le_of_leB (mul_sound hc (zeroI_sound hb hx hy hA hB hK)) (psiI_sound hA hB) hl

/-- The three components of `gradI` enclose the three partial derivatives of `gap` at every
point of the box: `dAI_sound` twice (for the second, the roles of `a` and `b` are exchanged)
and `dKI_sound`. -/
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
  exact ⟨sub_sound (sub_sound (dbl_sound hB) one_sound)
      (mul_sound hc (dAI_sound hA hB hs.x hs.pv hs.omk hH.1 hA0)),
    sub_sound (sub_sound (dbl_sound hA) one_sound)
      (mul_sound hc (dAI_sound hB hA hs.y hs.pu hs.omk hH.1 hB0)),
    neg_sound (mul_sound hc (dKI_sound hs hA hB hK hK0 hH))⟩

/-- The enclosure of the value at the midpoint: the three midpoints are contained in the
point intervals `midI A`, `midI B`, `midI K` (`midI_sound`), on which `boxOk` holds
(`boxOk_mid`); then `pre_spec`, `hint_pre_sound`, `dabI_sound` and `psiI_sound` at these point
intervals. -/
theorem centreI_sound (h : boxOk P A B K = true)
    (hp : preOk P (pre P (midI A) (midI B) (midI K)) = true) (hc : c.Contains P cr)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    (centreI P c A B K).Contains P
      (gap cr ((midZ A : ℝ) / 2 ^ P) ((midZ B : ℝ) / 2 ^ P) ((midZ K : ℝ) / 2 ^ P)) := by
  have mA := (midI_sound hA).1
  have mB := (midI_sound hB).1
  have mK := (midI_sound hK).1
  have hm := boxOk_mid h hA.lo_le_hi hB.lo_le_hi hK.lo_le_hi
  obtain ⟨ha, hb, hk, -⟩ := boxOk_real hm mA mB mK
  have hs := pre_spec hm hp mA mB mK
  exact sub_sound (psiI_sound mA mB)
    (mul_sound hc (dabI_sound hs ha.1 hb.1 hk.1 mA mB mK (hint_pre_sound hm hs mA mB mK).1))

/-- The integer inequality of the test of first order gives the real one.  Proof: divide by
`2 ^ P`: `le_shrUp_mul` bounds the sum of the three products by `lossN * 2 ^ P`, and for each
coordinate `G * |r - m| * 2 ^ P * 2 ^ P ≤ magN * radN` with `G = magN / 2 ^ P`. -/
theorem loss_le {GA GB GK F : Ivl} {f dA dB dK : ℝ}
    (h : intLe (Int.ofNat (lossN P GA GB GK A B K)) F.lo = true) (hF : F.Contains P f)
    (hdA : dA * 2 ^ P ≤ (radN A : ℝ)) (hdB : dB * 2 ^ P ≤ (radN B : ℝ))
    (hdK : dK * 2 ^ P ≤ (radN K : ℝ)) (h0 : 0 ≤ dA ∧ 0 ≤ dB ∧ 0 ≤ dK) :
    (magN GA : ℝ) / 2 ^ P * dA + (magN GB : ℝ) / 2 ^ P * dB + (magN GK : ℝ) / 2 ^ P * dK ≤ f := by
  obtain ⟨-, -, -⟩ := h0
  have hq : (0:ℝ) < 2 ^ P := by positivity
  have hS := le_shrUp_mul (magN GA * radN A + magN GB * radN B + magN GK * radN K) P
  have hS' : ((magN GA : ℝ) * radN A + magN GB * radN B + magN GK * radN K) ≤
      (lossN P GA GB GK A B K : ℝ) * 2 ^ P := by
    exact_mod_cast hS
  have hL : ((lossN P GA GB GK A B K : ℤ) : ℝ) ≤ (F.lo : ℝ) := by
    exact_mod_cast (intLe_iff _ _).1 h
  push_cast at hL
  have hf := hF.1
  have e : ((magN GA : ℝ) / 2 ^ P * dA + (magN GB : ℝ) / 2 ^ P * dB
      + (magN GK : ℝ) / 2 ^ P * dK) * 2 ^ P * 2 ^ P =
      (magN GA : ℝ) * (dA * 2 ^ P) + magN GB * (dB * 2 ^ P) + magN GK * (dK * 2 ^ P) := by
    field_simp
  have hmA : (0:ℝ) ≤ magN GA := Nat.cast_nonneg _
  have hmB : (0:ℝ) ≤ magN GB := Nat.cast_nonneg _
  have hmK : (0:ℝ) ≤ magN GK := Nat.cast_nonneg _
  have key : ((magN GA : ℝ) / 2 ^ P * dA + (magN GB : ℝ) / 2 ^ P * dB
      + (magN GK : ℝ) / 2 ^ P * dK) * 2 ^ P * 2 ^ P ≤ f * 2 ^ P * 2 ^ P := by
    rw [e]
    have := mul_le_mul_of_nonneg_left hdA hmA
    have := mul_le_mul_of_nonneg_left hdB hmB
    have := mul_le_mul_of_nonneg_left hdK hmK
    have := mul_le_mul_of_nonneg_right (hL.trans hf) hq.le
    linarith
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right key hq) hq

/-- The bounds of the three partial derivatives of `gap` at a point of the box:
`gradI_sound` with the corner enclosure of `Hint` and `HintK` (`hintC_pre_sound`), and
`abs_mul_le_magN` divided by `2 ^ P`. -/
theorem gradBox_bounds (h : boxOk P A B K = true) (hp : preOk P (pre P A B K) = true)
    (hc : c.Contains P cr) (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    |2 * b - 1 - cr * (1 + a ^ (1 / k) / a - 2 * (1 - b ^ (1 / k)) ^ (1 - k)
        + 2 * (1 - k) * b * Hint (a ^ (1 / k)) (b ^ (1 / k)) k)| ≤
        (magN (gradBox P c A B K).1 : ℝ) / 2 ^ P ∧
      |2 * a - 1 - cr * (1 + b ^ (1 / k) / b - 2 * (1 - a ^ (1 / k)) ^ (1 - k)
        + 2 * (1 - k) * a * Hint (a ^ (1 / k)) (b ^ (1 / k)) k)| ≤
        (magN (gradBox P c A B K).2.1 : ℝ) / 2 ^ P ∧
      |cr * DABk a b k| ≤ (magN (gradBox P c A B K).2.2 : ℝ) / 2 ^ P := by
  obtain ⟨-, -, -, hA0, hB0, hK0, -⟩ := boxOk_real h hA hB hK
  have hs := pre_spec h hp hA hB hK
  obtain ⟨g1, g2, g3⟩ :=
    gradI_sound hs hc hA hB hK hA0 hB0 hK0 (hintC_pre_sound h hs hA hB hK)
  have hp2 : (0:ℝ) < 2 ^ P := by positivity
  have h3 := (le_div_iff₀ hp2).2 (abs_mul_le_magN g3)
  rw [abs_neg] at h3
  exact ⟨(le_div_iff₀ hp2).2 (abs_mul_le_magN g1), (le_div_iff₀ hp2).2 (abs_mul_le_magN g2), h3⟩

/-- The value at the midpoint is at least the bound of the loss at every point of the box:
`centreI_sound`, `loss_le` and the distances to the midpoint (`midI_sound`). -/
theorem centre_ge_loss (h : checkFirst P c A B K = true) (hc : c.Contains P cr)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    (magN (gradBox P c A B K).1 : ℝ) / 2 ^ P * |a - (midZ A : ℝ) / 2 ^ P| +
        (magN (gradBox P c A B K).2.1 : ℝ) / 2 ^ P * |b - (midZ B : ℝ) / 2 ^ P| +
        (magN (gradBox P c A B K).2.2 : ℝ) / 2 ^ P * |k - (midZ K : ℝ) / 2 ^ P| ≤
      gap cr ((midZ A : ℝ) / 2 ^ P) ((midZ B : ℝ) / 2 ^ P) ((midZ K : ℝ) / 2 ^ P) := by
  unfold checkFirst at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hb, -⟩, hm⟩, hl⟩ := h
  exact loss_le hl (centreI_sound hb hm hc hA hB hK) (midI_sound hA).2.2 (midI_sound hB).2.2
    (midI_sound hK).2.2 ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _⟩

/-- The test of first order: `gap_centred_bound` on the box `[A.lo, A.hi] / 2 ^ P` and its
analogues, every point of which is contained in the three intervals
(`contains_of_mem_Icc`), with the bounds of the derivatives of `gradBox_bounds`, the overlap
condition of `pre_spec` and the midpoint as the centre; `centre_ge_loss` then gives
`0 ≤ gap cr a b k`. -/
theorem checkFirst_sound (h : checkFirst P c A B K = true) (hc : c.Contains P cr)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    cr * DAB a b k ≤ psi a b := by
  have hl := centre_ge_loss h hc hA hB hK
  unfold checkFirst at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hb, hp⟩, -⟩, -⟩ := h
  obtain ⟨-, -, -, hA0, hB0, hK0, hK1⟩ := boxOk_real hb hA hB hK
  have hp2 : (0:ℝ) < 2 ^ P := by positivity
  have key := gap_centred_bound (c := cr)
    (GA := (magN (gradBox P c A B K).1 : ℝ) / 2 ^ P)
    (GB := (magN (gradBox P c A B K).2.1 : ℝ) / 2 ^ P)
    (GK := (magN (gradBox P c A B K).2.2 : ℝ) / 2 ^ P)
    (div_pos (by exact_mod_cast hA0) hp2) (div_pos (by exact_mod_cast hB0) hp2)
    (div_pos (by exact_mod_cast hK0) hp2) ((div_lt_one hp2).2 (by exact_mod_cast hK1))
    (fun _ ha' _ hb' _ hk' => (pre_spec hb hp (contains_of_mem_Icc ha')
      (contains_of_mem_Icc hb') (contains_of_mem_Icc hk')).ov)
    (fun _ ha' _ hb' _ hk' => (gradBox_bounds hb hp hc (contains_of_mem_Icc ha')
      (contains_of_mem_Icc hb') (contains_of_mem_Icc hk')).1)
    (fun _ ha' _ hb' _ hk' => (gradBox_bounds hb hp hc (contains_of_mem_Icc ha')
      (contains_of_mem_Icc hb') (contains_of_mem_Icc hk')).2.1)
    (fun _ ha' _ hb' _ hk' => (gradBox_bounds hb hp hc (contains_of_mem_Icc ha')
      (contains_of_mem_Icc hb') (contains_of_mem_Icc hk')).2.2)
    (mem_Icc_of_contains (midI_sound hA).2.1) (mem_Icc_of_contains (midI_sound hB).2.1)
    (mem_Icc_of_contains (midI_sound hK).2.1)
    (mem_Icc_of_contains hA) (mem_Icc_of_contains hB) (mem_Icc_of_contains hK)
  have h0 : 0 ≤ gap cr a b k := by linarith
  unfold gap at h0
  linarith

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
`psi a b ≤ c * DAB a b k`. -/
theorem checkUpper_sound {P : ℕ} {c a b k : ℚ} (h : checkUpper P c a b k = true) :
    Extremal.psi (a : ℝ) b ≤ (c : ℝ) * Extremal.DAB a b k := by
  unfold checkUpper at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hb, hp⟩, hl⟩ := h
  have hA := Ivl.ofRat_sound (P := P) a
  have hB := Ivl.ofRat_sound (P := P) b
  have hK := Ivl.ofRat_sound (P := P) k
  obtain ⟨ha, hb', hk, -⟩ := boxOk_real hb hA hB hK
  have hs := pre_spec hb hp hA hB hK
  exact le_of_leB (psiI_sound hA hB) (mul_sound (Ivl.ofRat_sound c)
    (dabI_sound hs ha.1 hb'.1 hk.1 hA hB hK (hint_pre_sound hb hs hA hB hK).1)) hl

/-- The test of the convexity condition on three intervals: `pre_spec` (which contains the
overlap condition), `hintC_pre_sound`, `antiI_sound` and the comparison with `4`. -/
theorem checkAntiIvl_sound (h : checkAntiIvl P c A B K = true) (hc : c.Contains P cr)
    (hA : A.Contains P a) (hB : B.Contains P b) (hK : K.Contains P k) :
    4 ≤ cr * (1 - k) * antiS a b k ∧ a ^ (1 / k) + b ^ (1 / k) < 1 := by
  unfold checkAntiIvl at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hb, hp⟩, h1⟩, h2⟩, hl⟩ := h
  have hs := pre_spec hb hp hA hB hK
  have h4 := le_of_leB (natI_sound (P := P) 4) (mul_sound (mul_sound hc hs.omk)
    (antiI_sound hs hA hB hK h1 h2 (hintC_pre_sound hb hs hA hB hK).1)) hl
  exact ⟨by exact_mod_cast h4, hs.ov⟩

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
