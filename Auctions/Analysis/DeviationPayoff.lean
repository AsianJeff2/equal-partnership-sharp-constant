/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# The value of a deviation: monotonicity from the sign of a derivative

Fix real functions `a`, `k`, `b` and put
`deviationValue a k b z = (∫ t in 0..z, a t) - b z * ∫ t in 0..z, k t`.
In a first-price auction, with `a t = v x t * h x t`, `k t = h x t` and `b` the equilibrium
strategy, this is (up to a positive factor) the expected payoff of a bidder with signal `x` who
bids as if the signal were `z`.  If `a` and `k` are continuous on `[0, w]` and `b` has
derivative `b' z` on the open interval, then the derivative of the deviation value at `z` is
`a z - (b' z * ∫ t in 0..z, k t + b z * k z)`, and the sign of this expression on `(0, x)` or
on `(x, w)` gives monotonicity on the closed interval.  No derivative is taken at an endpoint.

## Main statements

* `Auctions.hasDerivAt_deviationValue`, `Auctions.continuousOn_deviationValue`
* `Auctions.monotoneOn_deviationValue`, `Auctions.antitoneOn_deviationValue`,
  `Auctions.strictMonoOn_deviationValue`
-/

open Set MeasureTheory intervalIntegral

namespace Auctions

/-- The value of deviating to `z`: `(∫ t in 0..z, a t) - b z * ∫ t in 0..z, k t`. -/
noncomputable def deviationValue (a k b : ℝ → ℝ) (z : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..z, a t) - b z * ∫ t in (0:ℝ)..z, k t

variable {w x : ℝ} {a k b b' : ℝ → ℝ}

@[simp] theorem deviationValue_zero : deviationValue a k b 0 = 0 := by simp [deviationValue]

/-- The derivative of the deviation value at an interior point, by the fundamental theorem of
calculus (`intervalIntegral.integral_hasDerivAt_right`) and the product rule. -/
theorem hasDerivAt_deviationValue (ha : ContinuousOn a (Icc 0 w)) (hk : ContinuousOn k (Icc 0 w))
    (hb' : ∀ z ∈ Ioo 0 w, HasDerivAt b (b' z) z) {z : ℝ} (hz : z ∈ Ioo 0 w) :
    HasDerivAt (deviationValue a k b)
      (a z - (b' z * (∫ t in (0:ℝ)..z, k t) + b z * k z)) z := by
  unfold deviationValue
  have hI : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 w) →
      HasDerivAt (fun u => ∫ t in (0:ℝ)..u, f t) (f z) z := fun {f} hf =>
    integral_hasDerivAt_right
      ((hf.mono (by
        rw [uIcc_of_le hz.1.le]; exact Icc_subset_Icc_right hz.2.le)).intervalIntegrable)
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo z hz)
      (hf.continuousAt (Icc_mem_nhds hz.1 hz.2))
  exact (hI ha).sub ((hb' z hz).mul (hI hk))

/-- The deviation value is continuous on `[0, w]` (`continuousOn_primitive_interval`). -/
theorem continuousOn_deviationValue (hw : 0 ≤ w) (ha : ContinuousOn a (Icc 0 w)) (hk : ContinuousOn
    k (Icc 0 w))
    (hb : ContinuousOn b (Icc 0 w)) :
    ContinuousOn (deviationValue a k b) (Icc 0 w) := by
  unfold deviationValue
  have hI : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 w) →
      ContinuousOn (fun u => ∫ t in (0:ℝ)..u, f t) (Icc 0 w) := fun {f} hf => by
    have := continuousOn_primitive_interval (μ := volume) (f := f) (a := 0) (b := w)
      (by rw [uIcc_of_le hw]; exact hf.integrableOn_Icc)
    rwa [uIcc_of_le hw] at this
  exact (hI ha).sub (hb.mul (hI hk))

/-- If the derivative of the deviation value is nonnegative on `(0, x)`, the deviation value is
nondecreasing on `[0, x]` (`monotoneOn_of_hasDerivWithinAt_nonneg`). -/
theorem monotoneOn_deviationValue (hx : x ∈ Icc 0 w) (ha : ContinuousOn a (Icc 0 w))
    (hk : ContinuousOn k (Icc 0 w)) (hb : ContinuousOn b (Icc 0 w))
    (hb' : ∀ z ∈ Ioo 0 w, HasDerivAt b (b' z) z)
    (hlo : ∀ z ∈ Ioo 0 x, b' z * (∫ t in (0:ℝ)..z, k t) + b z * k z ≤ a z) :
    MonotoneOn (deviationValue a k b) (Icc 0 x) := by
  unfold deviationValue
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
    ((continuousOn_deviationValue (hx.1.trans hx.2) ha hk hb).mono (Icc_subset_Icc_right hx.2))
    (f' := fun z => a z - (b' z * (∫ t in (0:ℝ)..z, k t) + b z * k z)) ?_ ?_
  · intro z hz
    rw [interior_Icc] at hz
    exact (hasDerivAt_deviationValue ha hk hb' ⟨hz.1, hz.2.trans_le hx.2⟩).hasDerivWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    exact sub_nonneg.2 (hlo z hz)

/-- If the derivative of the deviation value is nonpositive on `(x, w)`, the deviation value is
nonincreasing on `[x, w]` (`antitoneOn_of_hasDerivWithinAt_nonpos`). -/
theorem antitoneOn_deviationValue (hx : x ∈ Icc 0 w) (ha : ContinuousOn a (Icc 0 w))
    (hk : ContinuousOn k (Icc 0 w)) (hb : ContinuousOn b (Icc 0 w))
    (hb' : ∀ z ∈ Ioo 0 w, HasDerivAt b (b' z) z)
    (hhi : ∀ z ∈ Ioo x w, a z ≤ b' z * (∫ t in (0:ℝ)..z, k t) + b z * k z) :
    AntitoneOn (deviationValue a k b) (Icc x w) := by
  unfold deviationValue
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x w)
    ((continuousOn_deviationValue (hx.1.trans hx.2) ha hk hb).mono (Icc_subset_Icc_left hx.1))
    (f' := fun z => a z - (b' z * (∫ t in (0:ℝ)..z, k t) + b z * k z)) ?_ ?_
  · intro z hz
    rw [interior_Icc] at hz
    exact (hasDerivAt_deviationValue ha hk hb' ⟨hx.1.trans_lt hz.1, hz.2⟩).hasDerivWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    exact sub_nonpos.2 (hhi z hz)

/-- If the derivative of the deviation value is positive on `(0, x)`, the deviation value is
strictly increasing on `[0, x]`.  Proof: as `monotoneOn_deviationValue`, with
`strictMonoOn_of_hasDerivWithinAt_pos`, `convex_Icc`, `interior_Icc`,
`continuousOn_deviationValue` and `hasDerivAt_deviationValue`. -/
theorem strictMonoOn_deviationValue (hx : x ∈ Icc 0 w) (ha : ContinuousOn a (Icc 0 w))
    (hk : ContinuousOn k (Icc 0 w)) (hb : ContinuousOn b (Icc 0 w))
    (hb' : ∀ z ∈ Ioo 0 w, HasDerivAt b (b' z) z)
    (hlo : ∀ z ∈ Ioo 0 x, b' z * (∫ t in (0:ℝ)..z, k t) + b z * k z < a z) :
    StrictMonoOn (deviationValue a k b) (Icc 0 x) := by
  unfold deviationValue
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 x)
    ((continuousOn_deviationValue (hx.1.trans hx.2) ha hk hb).mono (Icc_subset_Icc_right hx.2))
    (f' := fun z => a z - (b' z * (∫ t in (0:ℝ)..z, k t) + b z * k z)) ?_ ?_
  · intro z hz
    rw [interior_Icc] at hz ⊢
    exact (hasDerivAt_deviationValue ha hk hb' ⟨hz.1, hz.2.trans_le hx.2⟩).hasDerivWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    exact sub_pos.2 (hlo z hz)

end Auctions
