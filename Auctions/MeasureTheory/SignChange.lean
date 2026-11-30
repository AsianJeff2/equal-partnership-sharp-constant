/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Integrals of a function that changes sign once

If `f` is nonnegative on `[0, x]` and nonpositive on `[x, w]`, then no measurable subset of
`[0, w]` carries a larger integral of `f` than `[0, x]` does.  In an auction this says that a
bidder whose gain from winning against a rival of type `y` is positive exactly for `y < x`
cannot do better than to win against exactly those rivals, whatever the bid and the tie rule.

## Main statements

* `Auctions.setIntegral_le_intervalIntegral_of_sign`
-/

open Set MeasureTheory intervalIntegral Filter

namespace Auctions

/-- If `f` is continuous on `[0, w]`, nonnegative on `[0, x]` and nonpositive on `[x, w]`, then
`∫ y in S, f y ≤ ∫ y in 0..x, f y` for every measurable `S ⊆ [0, w]`.  Proof: split `S` into
`S ∩ [0, x]`, where the integral is at most that over `[0, x]`, and `S \ [0, x]`, where it is
nonpositive. -/
theorem setIntegral_le_intervalIntegral_of_sign {w x : ℝ} {f : ℝ → ℝ} (hx : x ∈ Icc 0 w)
    (hf : ContinuousOn f (Icc 0 w)) (hlo : ∀ y ∈ Icc 0 x, 0 ≤ f y) (hhi : ∀ y ∈ Icc x w, f y ≤ 0)
    {S : Set ℝ} (hS : MeasurableSet S) (hSw : S ⊆ Icc 0 w) :
    ∫ y in S, f y ≤ ∫ y in (0:ℝ)..x, f y := by
  have hfi : IntegrableOn f (Icc 0 w) := hf.integrableOn_Icc
  have h1 : ∫ y in S, f y = (∫ y in S ∩ Icc 0 x, f y) + ∫ y in S \ Icc 0 x, f y :=
    (integral_inter_add_sdiff measurableSet_Icc (hfi.mono_set hSw)).symm
  have h2 : ∫ y in S \ Icc 0 x, f y ≤ 0 :=
    setIntegral_nonpos (hS.diff measurableSet_Icc) fun y hy =>
      hhi y ⟨le_of_not_ge fun hyx => hy.2 ⟨(hSw hy.1).1, hyx⟩, (hSw hy.1).2⟩
  have h3 : ∫ y in S ∩ Icc 0 x, f y ≤ ∫ y in Icc 0 x, f y :=
    setIntegral_mono_set (hfi.mono_set (Icc_subset_Icc_right hx.2))
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hlo))
      (Eventually.of_forall inter_subset_right)
  rw [integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc]
  linarith

end Auctions
