/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Defs

/-!
# The incomplete beta integral `Hint`: symmetry and derivatives along curves

`Extremal.Hint x y k = ∫ t in x..(1 - y), t ^ (-k) * (1 - t) ^ (-k)` is the integral in the
closed form of `Extremal.Dxy`.  This file contains the facts about it that the derivatives of
`Extremal.DAB` use:

* `continuousOn_hintIntegrand`, `intervalIntegrable_hintIntegrand_of_mem`: the integrand is continuous
  on `(0, 1)` and interval integrable between any two points of `(0, 1)`;
* `Hint_comm`: `Hint x y k = Hint y x k` (substitute `t ↦ 1 - t`);
* `hasDerivAt_Hint_comp`: for differentiable curves `u`, `v` with values in `(0, 1)` at `s`,
  the derivative of `r ↦ Hint (u r) (v r) k` at `s` is
  `-(u s ^ (-k) * (1 - u s) ^ (-k)) * u' - (1 - v s) ^ (-k) * v s ^ (-k) * v'`;
* `rpow_one_div_mem_Ioo`, `rpow_one_div_rpow`, `rpow_one_div_rpow_neg`,
  `hasDerivAt_rpow_one_div_comp`: the change of variable `x = A ^ (1 / k)` between an atom mass
  `A` and the lower end `x` of the support, with `x ^ k = A`, `x ^ (-k) = A⁻¹` and
  `dx / dA = x / (k * A)`;
* `hasDerivAt_Hint_rpow_comp`: the derivative of `r ↦ Hint (a r ^ (1 / k)) (b r ^ (1 / k)) k`
  along curves `a`, `b` of atom masses.

Nothing here needs `x + y < 1`: the interval integral is oriented.
-/

open MeasureTheory Set Filter

open scoped Topology

namespace Auctions

namespace Extremal

/-- The integrand `t ↦ t ^ (-k) * (1 - t) ^ (-k)` of `Hint` is continuous on `(0, 1)`.

Proof sketch.  Both factors are real powers of functions that are continuous and nonzero on
`(0, 1)`: `ContinuousOn.rpow_const` with `Or.inl` of `t ≠ 0` and of `1 - t ≠ 0`, then
`ContinuousOn.mul`. -/
theorem continuousOn_hintIntegrand (k : ℝ) :
    ContinuousOn (fun t : ℝ => t ^ (-k) * (1 - t) ^ (-k)) (Ioo (0:ℝ) 1) := by
  refine ContinuousOn.mul (continuousOn_id.rpow_const fun t ht => Or.inl ht.1.ne')
    ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht => Or.inl ?_)
  exact (sub_pos.2 ht.2).ne'

/-- The integrand of `Hint` is interval integrable between any two points of `(0, 1)`.

Proof sketch.  `ContinuousOn.intervalIntegrable` applied to the restriction of
`continuousOn_hintIntegrand` to `uIcc a b = Icc (min a b) (max a b)`, which is contained in
`Ioo 0 1` because both endpoints are (`lt_min`, `max_lt`). -/
theorem intervalIntegrable_hintIntegrand_of_mem {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (k : ℝ) : IntervalIntegrable (fun t : ℝ => t ^ (-k) * (1 - t) ^ (-k)) volume a b := by
  refine ((continuousOn_hintIntegrand k).mono fun t ht => ?_).intervalIntegrable
  rw [uIcc, mem_Icc] at ht
  exact ⟨(lt_min ha.1 hb.1).trans_le ht.1, ht.2.trans_lt (max_lt ha.2 hb.2)⟩

/-- `Hint` is symmetric in its first two arguments, for all real arguments.

Proof sketch.  Unfold `Hint`.  With `f t = t ^ (-k) * (1 - t) ^ (-k)`,
`intervalIntegral.integral_comp_sub_left f 1` gives
`∫ t in y..(1 - x), f (1 - t) = ∫ t in (1 - (1 - x))..(1 - y), f t`; the lower limit is `x`
(`sub_sub_cancel`), and `f (1 - t) = f t` by `sub_sub_cancel` and `mul_comm`
(`intervalIntegral.integral_congr` or `simp` under the integral). -/
theorem Hint_comm (x y k : ℝ) : Hint x y k = Hint y x k := by
  unfold Hint
  have h := intervalIntegral.integral_comp_sub_left (a := y) (b := 1 - x)
    (fun t : ℝ => t ^ (-k) * (1 - t) ^ (-k)) 1
  simp only [sub_sub_cancel] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun t _ => mul_comm _ _

/-- The derivative of `Hint` along a pair of curves: if `u` and `v` are differentiable at `s`
with `u s`, `v s ∈ (0, 1)`, then `r ↦ Hint (u r) (v r) k` has derivative
`-(u s ^ (-k) * (1 - u s) ^ (-k)) * u' - (1 - v s) ^ (-k) * v s ^ (-k) * v'` at `s`: minus the
integrand at the lower limit times `u'`, plus the integrand at the upper limit `1 - v s` times
`-v'`.

Proof sketch.  Let `f t = t ^ (-k) * (1 - t) ^ (-k)`.  By `intervalIntegral.integral_hasFDerivAt`
(interval integrability from `intervalIntegrable_hintIntegrand_of_mem`; continuity at the two limits
from `continuousOn_hintIntegrand` and `IsOpen.continuousOn_iff` or `ContinuousOn.continuousAt`
with `Ioo_mem_nhds`; `StronglyMeasurableAtFilter` from
`ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo`) the map
`p ↦ ∫ t in p.1..p.2, f t` has Fréchet derivative
`(snd ℝ ℝ ℝ).smulRight (f (1 - v s)) - (fst ℝ ℝ ℝ).smulRight (f (u s))` at `(u s, 1 - v s)`.
Compose with `r ↦ (u r, 1 - v r)`, whose derivative is `(u', -v')`
(`HasDerivAt.prodMk`, `HasDerivAt.const_sub`), by `HasFDerivAt.comp_hasDerivAt`; evaluate the
linear map (`simp`) and use `1 - (1 - v s) = v s`. -/
theorem hasDerivAt_Hint_comp {k : ℝ} {u v : ℝ → ℝ} {u' v' s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s)
    (hus : u s ∈ Ioo (0:ℝ) 1) (hvs : v s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => Hint (u r) (v r) k)
      (-(u s ^ (-k) * (1 - u s) ^ (-k)) * u' - (1 - v s) ^ (-k) * v s ^ (-k) * v') s := by
  have hw : (1 - v s) ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.2 hvs.2, by linarith [hvs.1]⟩
  have hint := intervalIntegrable_hintIntegrand_of_mem hus hw k
  have hcu := (continuousOn_hintIntegrand k).continuousAt (Ioo_mem_nhds hus.1 hus.2)
  have hcw := (continuousOn_hintIntegrand k).continuousAt (Ioo_mem_nhds hw.1 hw.2)
  have hmu := (continuousOn_hintIntegrand k).stronglyMeasurableAtFilter (μ := volume)
    isOpen_Ioo _ hus
  have hmw := (continuousOn_hintIntegrand k).stronglyMeasurableAtFilter (μ := volume)
    isOpen_Ioo _ hw
  have hF := intervalIntegral.integral_hasFDerivAt hint hmu hmw hcu hcw
  have hg : HasDerivAt (fun r => (u r, 1 - v r)) (u', -v') s := hu.prodMk (hv.const_sub 1)
  have h := hF.comp_hasDerivAt s hg
  have h' : HasDerivAt (fun r => Hint (u r) (v r) k) _ s := h
  convert h' using 1
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul, sub_sub_cancel]
  ring

/-- For `0 < k` and an atom mass `A ∈ (0, 1)`, the lower end `A ^ (1 / k)` of the support lies
in `(0, 1)`.

Proof sketch.  `Real.rpow_pos_of_pos` and `Real.rpow_lt_one` (base in `[0, 1)`, exponent
`1 / k > 0`). -/
theorem rpow_one_div_mem_Ioo {A k : ℝ} (hk : 0 < k) (hA : A ∈ Ioo (0:ℝ) 1) :
    A ^ (1 / k) ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos hA.1 _, Real.rpow_lt_one hA.1.le hA.2 (one_div_pos.2 hk)⟩

/-- `(A ^ (1 / k)) ^ k = A` for `0 ≤ A` and `k ≠ 0`.

Proof sketch.  `← Real.rpow_mul hA`, `one_div_mul_cancel hk`, `Real.rpow_one`. -/
theorem rpow_one_div_rpow {A k : ℝ} (hk : k ≠ 0) (hA : 0 ≤ A) : (A ^ (1 / k)) ^ k = A := by
  rw [← Real.rpow_mul hA, one_div_mul_cancel hk, Real.rpow_one]

/-- `(A ^ (1 / k)) ^ (-k) = A⁻¹` for `0 ≤ A` and `k ≠ 0`.

Proof sketch.  `Real.rpow_neg (Real.rpow_nonneg hA _)` and `rpow_one_div_rpow`. -/
theorem rpow_one_div_rpow_neg {A k : ℝ} (hk : k ≠ 0) (hA : 0 ≤ A) :
    (A ^ (1 / k)) ^ (-k) = A⁻¹ := by
  rw [Real.rpow_neg (Real.rpow_nonneg hA _), rpow_one_div_rpow hk hA]

/-- The derivative of `x = a ^ (1 / k)` along a curve `a` of positive atom masses is
`x / (k * a) * a'`.

Proof sketch.  `HasDerivAt.rpow_const` (with `Or.inl has.ne'`) gives the derivative
`a' * (1 / k) * a s ^ (1 / k - 1)`; `Real.rpow_sub has` and `Real.rpow_one` turn the power into
`a s ^ (1 / k) / a s`; the two expressions agree by `field_simp` (for `k = 0` both are `0`:
split this case off with `rcases eq_or_ne k 0` and `simp`). -/
theorem hasDerivAt_rpow_one_div_comp {k : ℝ} {a : ℝ → ℝ} {a' s : ℝ}
    (ha : HasDerivAt a a' s) (has : 0 < a s) :
    HasDerivAt (fun r => a r ^ (1 / k)) (a s ^ (1 / k) / (k * a s) * a') s := by
  have h := ha.rpow_const (p := 1 / k) (Or.inl has.ne')
  convert h using 1
  rw [Real.rpow_sub has, Real.rpow_one]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · field_simp

/-- The derivative of `Hint` along a pair of curves of atom masses: with `x = a s ^ (1 / k)`
and `y = b s ^ (1 / k)`, the function `r ↦ Hint (a r ^ (1 / k)) (b r ^ (1 / k)) k` has
derivative `-((1 - x) ^ (-k) * x / (k * a s ^ 2)) * a' - (1 - y) ^ (-k) * y / (k * b s ^ 2) * b'`
at `s`.

Proof sketch.  `hasDerivAt_Hint_comp` with `u r = a r ^ (1 / k)`, `v r = b r ^ (1 / k)`,
whose derivatives are `x / (k * a s) * a'` and `y / (k * b s) * b'`
(`hasDerivAt_rpow_one_div_comp`) and whose values at `s` lie in `(0, 1)`
(`rpow_one_div_mem_Ioo`).  Rewrite `x ^ (-k) = (a s)⁻¹` and `y ^ (-k) = (b s)⁻¹`
(`rpow_one_div_rpow_neg`), then `convert … using 1` and `field_simp`. -/
theorem hasDerivAt_Hint_rpow_comp {k : ℝ} (hk : 0 < k) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (has : a s ∈ Ioo (0:ℝ) 1) (hbs : b s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => Hint (a r ^ (1 / k)) (b r ^ (1 / k)) k)
      (-((1 - a s ^ (1 / k)) ^ (-k) * a s ^ (1 / k) / (k * a s ^ 2)) * a'
        - (1 - b s ^ (1 / k)) ^ (-k) * b s ^ (1 / k) / (k * b s ^ 2) * b') s := by
  have hx := rpow_one_div_mem_Ioo hk has
  have hy := rpow_one_div_mem_Ioo hk hbs
  have h := hasDerivAt_Hint_comp (k := k) (hasDerivAt_rpow_one_div_comp (k := k) ha has.1)
    (hasDerivAt_rpow_one_div_comp (k := k) hb hbs.1) hx hy
  rw [rpow_one_div_rpow_neg hk.ne' has.1.le, rpow_one_div_rpow_neg hk.ne' hbs.1.le] at h
  convert h using 1
  have h1 := has.1.ne'
  have h2 := hbs.1.ne'
  have h3 := hk.ne'
  field_simp

/-- Sanity check: `Hint x (1 - x) k` is an integral over a degenerate interval. -/
example (x k : ℝ) : Hint x (1 - x) k = 0 := by
  simp [Hint]

/-- Sanity check: at `k = 0` the integrand is `1` and `Hint x y 0 = 1 - y - x`. -/
example (x y : ℝ) : Hint x y 0 = 1 - y - x := by
  simp [Hint]

end Extremal

end Auctions
