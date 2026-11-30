/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.MonotonePairRefined
import Auctions.Analysis.SevenEighthsCubic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A monotone and an antitone function on an interval: the scalar inequality

In the setting of `MonotonePair a b X Y M` (so `a < b`, `X` is nondecreasing and `Y` nonincreasing
on `ℝ`, both with values in `[0, 1]` on `(a, b)`), with `J = ∫ u in a..b, X u * Y u`:
`7 * J - 8 * M ≤ b - a`.

The pointwise bounds of `Auctions.Analysis.MonotonePair` and
`Auctions.Analysis.MonotonePairRefined` are integrated with the substitution
`Auctions.integral_comp_primitive_mul` over the three pieces of `[a, b]` on which the cumulative
product `V` is at most `M / 2`, between `M / 2` and `J - M / 2`, and at least `J - M / 2`.  The
resulting lower bound for `M ^ 2 * (b - a)` is compared with `M ^ 2 * (7 * J - 8 * M)` through
two cubic inequalities.

## Main statements

* `MonotonePair.quadratic_weight_integral_le`: a pointwise bound with a quadratic weight in `V`,
  integrated.
* `MonotonePair.two_thirds_cube_le`: `2/3 * J ^ 3 ≤ M ^ 2 * (b - a)`.
* `MonotonePair.lowEnd_le`, `MonotonePair.middle_le`, `MonotonePair.highEnd_le`,
  `MonotonePair.exists_cuts`, `MonotonePair.three_pieces`.
* `MonotonePair.seven_mul_sub_eight_mul_le`.
-/

open MeasureTheory Set

namespace Auctions

namespace MonotonePair

variable {a b M : ℝ} {X Y : ℝ → ℝ} (h : MonotonePair a b X Y M)

/-- `V a = 0`. -/
theorem cum_self : cum X Y a a = 0 := intervalIntegral.integral_same

include h

/-- Integrating a pointwise bound with a quadratic weight: if
`(d₀ + d₁ * V z + d₂ * V z ^ 2) * (X z * Y z) ≤ C` on `(z₁, z₂)` with `z₁ ≤ z₂`, then the
primitive `Φ v = d₀ * v + d₁ * v ^ 2 / 2 + d₂ * v ^ 3 / 3` of the weight satisfies
`Φ (V z₂) - Φ (V z₁) ≤ C * (z₂ - z₁)`. -/
theorem quadratic_weight_integral_le {d₀ d₁ d₂ C z₁ z₂ : ℝ} (h12 : z₁ ≤ z₂)
    (hw : ∀ z ∈ Ioo z₁ z₂,
      (d₀ + d₁ * cum X Y a z + d₂ * cum X Y a z ^ 2) * (X z * Y z) ≤ C) :
    (d₀ * cum X Y a z₂ + d₁ * cum X Y a z₂ ^ 2 / 2 + d₂ * cum X Y a z₂ ^ 3 / 3) -
        (d₀ * cum X Y a z₁ + d₁ * cum X Y a z₁ ^ 2 / 2 + d₂ * cum X Y a z₁ ^ 3 / 3) ≤
      C * (z₂ - z₁) := by
  set φ : ℝ → ℝ := fun v => d₀ + d₁ * v + d₂ * v ^ 2 with hφdef
  set Φ : ℝ → ℝ := fun v => d₀ * v + d₁ * v ^ 2 / 2 + d₂ * v ^ 3 / 3 with hΦdef
  have hΦ : ∀ x, HasDerivAt Φ (φ x) x := by
    intro x
    have hx : HasDerivAt (fun v : ℝ => v) 1 x := hasDerivAt_id' x
    have h1 := ((HasDerivAt.const_mul d₀ hx).add
      ((HasDerivAt.const_mul d₁ (hx.pow 2)).div_const 2)).add
      ((HasDerivAt.const_mul d₂ (hx.pow 3)).div_const 3)
    convert h1 using 1
    simp only [hφdef]
    norm_num
    ring
  have hφc : Continuous φ := by fun_prop
  have hsub := integral_comp_primitive_mul (a := a) h.measurable_mul h.intervalIntegrable_mul
    h.countable_not_continuousAt hΦ hφc h12
  have hint : IntervalIntegrable
      (fun z => φ (∫ u in a..z, X u * Y u) * (X z * Y z)) volume z₁ z₂ :=
    (h.intervalIntegrable_mul z₁ z₂).continuousOn_mul
      ((hφc.comp (intervalIntegral.continuous_primitive h.intervalIntegrable_mul a)).continuousOn)
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo h12 hint
    (intervalIntegrable_const (c := C)) hw
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have : Φ (cum X Y a z₂) - Φ (cum X Y a z₁) ≤ (z₂ - z₁) * C := hsub ▸ hmono
  simp only [hΦdef] at this
  linarith

/-- `2/3 * J ^ 3 ≤ M ^ 2 * (b - a)`.

Proof sketch.  Integrate `h.four_mul_cum_mul_le` over `a..b`
(`intervalIntegral.integral_mono_ae_restrict`; the end points are null;
`intervalIntegral.integral_const`).  The left integral is `integral_comp_primitive_mul` with
`φ v = 4 * v * (J - v)`, `Φ v = 2 * J * v ^ 2 - 4 / 3 * v ^ 3`, equal to `Φ J - Φ 0 = 2/3 * J ^ 3`
(`cum X Y a a = 0`). -/
theorem two_thirds_cube_le : 2 / 3 * cum X Y a b ^ 3 ≤ M ^ 2 * (b - a) := by
  have key := h.quadratic_weight_integral_le (d₀ := 0) (d₁ := 4 * cum X Y a b) (d₂ := -4)
    (C := M ^ 2) h.lt.le (fun z hz => le_of_eq_of_le (by ring) (h.four_mul_cum_mul_le hz))
  rw [cum_self] at key
  linarith

/-- The lower piece: if `V z₁ = M / 2` and the weighted bound with the factor `κ` on the refined
term holds on `(a, z₁)`, then
`M ^ 4 / 2 + 2/3 * (J - M) * M ^ 3 + κ * (M * ((J - M) ^ 3 - (J - 3/2 * M) ^ 3) / 6)
  ≤ M ^ 3 * (z₁ - a)`.

Proof sketch.  Integrate `hw` over `a..z₁` (`intervalIntegral.integral_mono_ae_restrict`,
`intervalIntegral.integral_const`).  The left integral is `integral_comp_primitive_mul` with
`φ v = M ^ 3 + (J - M) * (M ^ 2 + M * v + v ^ 2) + κ * (M * (J - M - v) ^ 2 / 2)` and
`Φ v = M ^ 3 * v + (J - M) * (M ^ 2 * v + M * v ^ 2 / 2 + v ^ 3 / 3)
  - κ * (M * (J - M - v) ^ 3 / 6)`;
evaluate at `V z₁ = M / 2` and `V a = 0` and `ring`. -/
theorem lowEnd_le {κ z₁ : ℝ} (hz₁ : z₁ ∈ Icc a b) (hv : cum X Y a z₁ = M / 2)
    (hw : ∀ z ∈ Ioo a z₁,
      (M ^ 3 + (cum X Y a b - M) * (M ^ 2 + M * cum X Y a z + cum X Y a z ^ 2) +
        κ * (M * (cum X Y a b - M - cum X Y a z) ^ 2 / 2)) * (X z * Y z) ≤ M ^ 3) :
    M ^ 4 / 2 + 2 / 3 * (cum X Y a b - M) * M ^ 3 +
        κ * (M * ((cum X Y a b - M) ^ 3 - (cum X Y a b - 3 / 2 * M) ^ 3) / 6) ≤
      M ^ 3 * (z₁ - a) := by
  have key := h.quadratic_weight_integral_le
    (d₀ := M ^ 3 + (cum X Y a b - M) * M ^ 2 + κ * M * (cum X Y a b - M) ^ 2 / 2)
    (d₁ := (cum X Y a b - M) * M - κ * M * (cum X Y a b - M))
    (d₂ := (cum X Y a b - M) + κ * M / 2) (C := M ^ 3) hz₁.1
    (fun z hz => le_of_eq_of_le (by ring) (hw z hz))
  rw [hv, cum_self] at key
  linarith

/-- The upper piece: if `V z₂ = J - M / 2` and the weighted bound with the factor `κ` on the
refined term holds on `(z₂, b)`, the bound of `lowEnd_le` holds for `M ^ 3 * (b - z₂)`.

Proof sketch.  As `lowEnd_le` on `z₂..b`, with
`φ v = M ^ 3 + (J - M) * (M ^ 2 + M * (J - v) + (J - v) ^ 2) + κ * (M * (v - M) ^ 2 / 2)` and
`Φ v = -(M ^ 3 * (J - v) + (J - M) * (M ^ 2 * (J - v) + M * (J - v) ^ 2 / 2 + (J - v) ^ 3 / 3))
  + κ * (M * (v - M) ^ 3 / 6)`; evaluate at `V b = J` and `V z₂ = J - M / 2`. -/
theorem highEnd_le {κ z₂ : ℝ} (hz₂ : z₂ ∈ Icc a b) (hv : cum X Y a z₂ = cum X Y a b - M / 2)
    (hw : ∀ z ∈ Ioo z₂ b,
      (M ^ 3 + (cum X Y a b - M) *
          (M ^ 2 + M * (cum X Y a b - cum X Y a z) + (cum X Y a b - cum X Y a z) ^ 2) +
        κ * (M * (cum X Y a z - M) ^ 2 / 2)) * (X z * Y z) ≤ M ^ 3) :
    M ^ 4 / 2 + 2 / 3 * (cum X Y a b - M) * M ^ 3 +
        κ * (M * ((cum X Y a b - M) ^ 3 - (cum X Y a b - 3 / 2 * M) ^ 3) / 6) ≤
      M ^ 3 * (b - z₂) := by
  have key := h.quadratic_weight_integral_le
    (d₀ := M ^ 3 + (cum X Y a b - M) * (M ^ 2 + M * cum X Y a b + cum X Y a b ^ 2) +
      κ * M ^ 3 / 2)
    (d₁ := (cum X Y a b - M) * (-M - 2 * cum X Y a b) - κ * M ^ 2)
    (d₂ := (cum X Y a b - M) + κ * M / 2) (C := M ^ 3) hz₂.2
    (fun z hz => le_of_eq_of_le (by ring) (hw z hz))
  rw [hv] at key
  linarith

/-- The middle piece: if `V z₁ = M / 2` and `V z₂ = J - M / 2` with `a ≤ z₁ ≤ z₂ ≤ b`, then
`2/3 * J ^ 3 - J * M ^ 2 + M ^ 3 / 3 ≤ M ^ 2 * (z₂ - z₁)`.

Proof sketch.  Integrate `h.four_mul_cum_mul_le` over `z₁..z₂` as in `two_thirds_cube_le`;
`Φ (J - M / 2) - Φ (M / 2) = 2/3 * J ^ 3 - J * M ^ 2 + M ^ 3 / 3` (`ring`). -/
theorem middle_le {z₁ z₂ : ℝ} (hz₁ : a ≤ z₁) (h12 : z₁ ≤ z₂) (hz₂ : z₂ ≤ b)
    (hv₁ : cum X Y a z₁ = M / 2) (hv₂ : cum X Y a z₂ = cum X Y a b - M / 2) :
    2 / 3 * cum X Y a b ^ 3 - cum X Y a b * M ^ 2 + M ^ 3 / 3 ≤ M ^ 2 * (z₂ - z₁) := by
  have key := h.quadratic_weight_integral_le (d₀ := 0) (d₁ := 4 * cum X Y a b) (d₂ := -4)
    (C := M ^ 2) h12 (fun z hz => le_of_eq_of_le (by ring)
      (h.four_mul_cum_mul_le ⟨hz₁.trans_lt hz.1, hz.2.trans_le hz₂⟩))
  rw [hv₁, hv₂] at key
  linarith

/-- The two cut points: for `0 < M ≤ J` there are `z₁ ≤ z₂` in `[a, b]` with `V z₁ = M / 2` and
`V z₂ = J - M / 2`; then `V ≤ M / 2` on `(a, z₁)` and `J - M / 2 ≤ V` on `(z₂, b)`.

Proof sketch.  `exists_primitive_eq` with `h.intervalIntegrable_mul` gives `z₁ ∈ Icc a b` with
`V z₁ = M / 2` (`V a = 0 ≤ M / 2 ≤ J`) and then `z₂ ∈ Icc z₁ b` with `V z₂ = J - M / 2`
(`M / 2 ≤ J - M / 2 ≤ J`).  The two bounds follow from `monotoneOn_primitive` (the product is
nonnegative on `Ioo a b` by `h.X_mem`, `h.Y_mem`). -/
theorem exists_cuts (hM : 0 < M) (hMJ : M ≤ cum X Y a b) :
    ∃ z₁ ∈ Icc a b, ∃ z₂ ∈ Icc z₁ b, cum X Y a z₁ = M / 2 ∧
      cum X Y a z₂ = cum X Y a b - M / 2 ∧ (∀ z ∈ Ioo a z₁, cum X Y a z ≤ M / 2) ∧
        ∀ z ∈ Ioo z₂ b, cum X Y a b - M / 2 ≤ cum X Y a z := by
  have hg := h.intervalIntegrable_mul
  obtain ⟨z₁, hz₁, hv₁⟩ := exists_primitive_eq (a := a) hg h.lt.le (v := M / 2)
    (by rw [intervalIntegral.integral_same]; linarith)
    (by change M / 2 ≤ cum X Y a b; linarith)
  obtain ⟨z₂, hz₂, hv₂⟩ := exists_primitive_eq (a := a) hg hz₁.2 (v := cum X Y a b - M / 2)
    (by rw [hv₁]; linarith) (by change cum X Y a b - M / 2 ≤ cum X Y a b; linarith)
  have hmono := monotoneOn_primitive (a := a) (b := b) hg
    (fun z hz => mul_nonneg (h.X_mem z hz).1 (h.Y_mem z hz).1)
  have hz₂' : z₂ ∈ Icc a b := ⟨hz₁.1.trans hz₂.1, hz₂.2⟩
  refine ⟨z₁, hz₁, z₂, hz₂, hv₁, hv₂, fun z hz => ?_, fun z hz => ?_⟩
  · have := hmono ⟨hz.1.le, hz.2.le.trans hz₁.2⟩ hz₁ hz.2.le
    change cum X Y a z ≤ cum X Y a z₁ at this
    change cum X Y a z₁ = M / 2 at hv₁
    linarith
  · have := hmono hz₂' ⟨hz₂'.1.trans hz.1.le, hz.2.le⟩ hz.1.le
    change cum X Y a z₂ ≤ cum X Y a z at this
    change cum X Y a z₂ = cum X Y a b - M / 2 at hv₂
    linarith

/-- The three pieces added: if `V z₁ = M / 2`, `V z₂ = J - M / 2` with `a ≤ z₁ ≤ z₂ ≤ b` and the
weighted bounds with the factor `κ` on the refined term hold on `(a, z₁)` and on `(z₂, b)`, then
`2 * J ^ 3 + J * M ^ 2 + κ * ((J - M) ^ 3 - (J - 3/2 * M) ^ 3) ≤ 3 * M ^ 2 * (b - a)`.

Proof.  Add `lowEnd_le`, `highEnd_le` and `M` times `middle_le`: the sum of the left sides is
`M / 3` times the left side of the claim, and the sum of the right sides is `M ^ 3 * (b - a)`. -/
theorem three_pieces {κ z₁ z₂ : ℝ} (hM : 0 < M) (hz₁ : z₁ ∈ Icc a b) (hz₂ : z₂ ∈ Icc z₁ b)
    (hv₁ : cum X Y a z₁ = M / 2) (hv₂ : cum X Y a z₂ = cum X Y a b - M / 2)
    (hw_low : ∀ z ∈ Ioo a z₁,
      (M ^ 3 + (cum X Y a b - M) * (M ^ 2 + M * cum X Y a z + cum X Y a z ^ 2) +
        κ * (M * (cum X Y a b - M - cum X Y a z) ^ 2 / 2)) * (X z * Y z) ≤ M ^ 3)
    (hw_high : ∀ z ∈ Ioo z₂ b,
      (M ^ 3 + (cum X Y a b - M) *
          (M ^ 2 + M * (cum X Y a b - cum X Y a z) + (cum X Y a b - cum X Y a z) ^ 2) +
        κ * (M * (cum X Y a z - M) ^ 2 / 2)) * (X z * Y z) ≤ M ^ 3) :
    2 * cum X Y a b ^ 3 + cum X Y a b * M ^ 2 +
        κ * ((cum X Y a b - M) ^ 3 - (cum X Y a b - 3 / 2 * M) ^ 3) ≤
      3 * M ^ 2 * (b - a) := by
  have h1 := h.lowEnd_le hz₁ hv₁ hw_low
  have h2 := h.highEnd_le ⟨hz₁.1.trans hz₂.1, hz₂.2⟩ hv₂ hw_high
  have h3 := h.middle_le hz₁.1 hz₂.1 hz₂.2 hv₁ hv₂
  have h4 := mul_le_mul_of_nonneg_left h3 hM.le
  have hM3 : (0 : ℝ) < M / 3 := by positivity
  refine le_of_mul_le_mul_left ?_ hM3
  linarith

/-- The scalar inequality when `0 < M ≤ J`.

Proof.  Take the cut points of `exists_cuts`.  If `3 * M ≤ 2 * J`, `three_pieces` with `κ = 1`
(`lowEnd_refined_weight_le`, `highEnd_refined_weight_le`) and `seven_mul_sub_le_of_refined`;
otherwise `three_pieces` with `κ = 0` (`lowEnd_weight_le`, `highEnd_weight_le`) and
`seven_mul_sub_le_of_plain`. -/
theorem seven_mul_sub_eight_mul_le_of_pos (hM : 0 < M) (hMJ : M ≤ cum X Y a b) :
    7 * cum X Y a b - 8 * M ≤ b - a := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hv₁, hv₂, hlow, hhigh⟩ := h.exists_cuts hM hMJ
  have hin₁ : ∀ z ∈ Ioo a z₁, z ∈ Ioo a b := fun z hz => ⟨hz.1, hz.2.trans_le hz₁.2⟩
  have hin₂ : ∀ z ∈ Ioo z₂ b, z ∈ Ioo a b := fun z hz =>
    ⟨(hz₁.1.trans hz₂.1).trans_lt hz.1, hz.2⟩
  rcases le_or_gt (3 * M) (2 * cum X Y a b) with h32 | h32
  · refine seven_mul_sub_le_of_refined hM hMJ ?_
    have key := h.three_pieces (κ := 1) hM hz₁ hz₂ hv₁ hv₂
      (fun z hz => by
        simpa only [one_mul] using h.lowEnd_refined_weight_le (hin₁ z hz) hM h32 (hlow z hz))
      (fun z hz => by
        simpa only [one_mul] using h.highEnd_refined_weight_le (hin₂ z hz) hM h32 (hhigh z hz))
    simpa only [one_mul] using key
  · refine seven_mul_sub_le_of_plain hM (hM.le.trans hMJ) h32.le ?_
    have key := h.three_pieces (κ := 0) hM hz₁ hz₂ hv₁ hv₂
      (fun z hz => by
        simpa only [zero_mul, add_zero] using h.lowEnd_weight_le (hin₁ z hz) hM hMJ (hlow z hz))
      (fun z hz => by
        simpa only [zero_mul, add_zero] using
          h.highEnd_weight_le (hin₂ z hz) hM hMJ (hhigh z hz))
    simpa only [zero_mul, add_zero] using key

/-- **Headline.**  Let `a < b`, let `X` be nondecreasing and `Y` nonincreasing on `ℝ`, both with
values in `[0, 1]` on `(a, b)`, and let `M` bound
`Y z * ∫ u in a..z, X u + X z * ∫ u in z..b, Y u` for all `z ∈ (a, b)`.  Then
`7 * ∫ u in a..b, X u * Y u - 8 * M ≤ b - a`.

Proof.  `J ≥ 0` (`h.cum_mem`) and `M ≥ 0` (`h.M_nonneg`).  If `J ≤ M` the left side is
`≤ 0 < b - a`.  Otherwise `0 < J`, and `M = 0` is excluded by `h.two_thirds_cube_le`
(`2/3 * J ^ 3 ≤ 0`), so `0 < M` and `seven_mul_sub_eight_mul_le_of_pos` applies. -/
theorem seven_mul_sub_eight_mul_le : 7 * cum X Y a b - 8 * M ≤ b - a := by
  have hJ := (h.cum_mem (right_mem_Icc.2 h.lt.le)).1
  have hM0 := h.M_nonneg
  have hba := sub_pos.2 h.lt
  rcases le_or_gt (cum X Y a b) M with hJM | hJM
  · linarith
  · have hM : 0 < M := by
      rcases hM0.eq_or_lt with h0 | h0
      · have h2 := h.two_thirds_cube_le
        rw [← h0] at h2
        have hJ3 : 0 < cum X Y a b ^ 3 := pow_pos (by linarith) 3
        nlinarith
      · exact h0
    exact h.seven_mul_sub_eight_mul_le_of_pos hM hJM.le

end MonotonePair

end Auctions
