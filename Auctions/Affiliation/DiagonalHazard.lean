/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Affiliation.StochasticOrder
import Auctions.Analysis.IntegratingFactor

/-!
# The reverse hazard rate on the diagonal

`h.diagHazard t = g(t | t) / G(t | t) = h t t / ∫ u in 0..t, h t u` is the coefficient of the
differential equation for the first-price equilibrium strategy.  It is continuous and positive
on `(0, hi]`.

Under affiliation it is not integrable at `0`, which is what makes `L(y | x) → 0` as `y → 0`:
the diagonal rate dominates the rate `g(t | 0) / G(t | 0)` of the lowest type
(`SignalDensity.IsAffiliated.revHazard_mono`), whose integral over `[y, hi]` is
`-log G(y | 0)`, so `L(y | hi) ≤ G(y | 0) → 0` as `y → 0`
(`SignalDensity.IsAffiliated.integratingFactor_diagHazard_le`,
`SignalDensity.IsAffiliated.tendsto_integratingFactor_diagHazard`).  No lower bound on the
density is needed, so the density may vanish on the edge `y = 0`, as it does with three or more
bidders.

The last part compares the diagonal rate with the rate of another type, the other way
affiliation enters the first-price equilibrium and the revenue ranking:
`h.diagHazard z * cum x z ≤ h x z` for `z ≤ x`, the reverse for `x ≤ z`, with equality for
independent signals and strict inequality under strict affiliation.
-/

open Set Function MeasureTheory intervalIntegral Filter Topology

namespace Auctions

namespace SignalDensity

variable (h : SignalDensity) {x y z t : ℝ}

/-! ### Continuity -/

/-- The diagonal reverse hazard rate is continuous on `(0, hi]`.  Proof: it is the quotient of
`t ↦ h t t` and `t ↦ cum t t`, both continuous on `[0, hi]` (`continuousOn_pdf_diag`,
`continuousOn_cum_diag`, `ContinuousOn.mono` with `Ioc_subset_Icc_self`), and the denominator
is positive on `(0, hi]` (`cum_pos`); `ContinuousOn.div`. -/
theorem continuousOn_diagHazard : ContinuousOn h.diagHazard (Ioc 0 h.hi) := by
  show ContinuousOn (fun t => h.pdf t t / h.cum t t) (Ioc 0 h.hi)
  exact (h.continuousOn_pdf_diag.mono Ioc_subset_Icc_self).div
    (h.continuousOn_cum_diag.mono Ioc_subset_Icc_self)
    fun t ht => (h.cum_pos ⟨ht.1.le, ht.2⟩ ht).ne'

variable {h}

/-! ### The integrating factor has no atom at zero -/

/-- Under affiliation, Krishna's `L(y | hi) = exp (-∫ t in y..hi, g(t | t) / G(t | t))` is at
most `G(y | 0)`, the conditional distribution function of the lowest type: the diagonal rate
dominates the rate of the lowest type (`IsAffiliated.revHazard_mono`), whose integral is
`log (marginal 0) - log (cum 0 y)` (`integral_revHazard`). -/
theorem IsAffiliated.integratingFactor_diagHazard_le (haff : h.IsAffiliated)
    (hy : y ∈ Ioc 0 h.hi) : integratingFactor h.diagHazard h.hi y ≤ h.condCdf 0 y := by
  have h0 : (0:ℝ) ∈ Icc 0 h.hi := ⟨le_rfl, h.hi_pos.le⟩
  have hsub : uIcc y h.hi ⊆ Ioc 0 h.hi := by
    rw [uIcc_of_le hy.2]; exact fun t ht => ⟨hy.1.trans_le ht.1, ht.2⟩
  have hle : ∫ t in y..h.hi, h.revHazard 0 t ≤ ∫ t in y..h.hi, h.diagHazard t := by
    refine integral_mono_on hy.2 ((h.continuousOn_revHazard h0).mono hsub).intervalIntegrable
      (h.continuousOn_diagHazard.mono hsub).intervalIntegrable fun t ht => ?_
    have ht' : t ∈ Icc 0 h.hi := ⟨(hy.1.trans_le ht.1).le, ht.2⟩
    exact haff.revHazard_mono h0 ht' ht'.1 ht'
  rw [h.integral_revHazard h0 hy.1 hy.2 le_rfl] at hle
  have hc : 0 < h.cum 0 y := h.cum_pos h0 hy
  have hm : 0 < h.marginal 0 := h.marginal_pos h0
  calc integratingFactor h.diagHazard h.hi y
      ≤ Real.exp (-(Real.log (h.cum 0 h.hi) - Real.log (h.cum 0 y))) := by
        rw [integratingFactor, Real.exp_le_exp]; linarith
    _ = h.condCdf 0 y := by
        rw [neg_sub, Real.exp_sub, Real.exp_log hc, cum_hi, Real.exp_log hm, condCdf]

/-- Under affiliation `L(y | hi) → 0` as `y → 0` from the right: the diagonal reverse hazard
rate is not integrable at `0`, and `L(· | x)` has no atom there. -/
theorem IsAffiliated.tendsto_integratingFactor_diagHazard (haff : h.IsAffiliated) :
    Tendsto (integratingFactor h.diagHazard h.hi) (𝓝[>] 0) (𝓝 0) := by
  have h0 : (0:ℝ) ∈ Icc 0 h.hi := ⟨le_rfl, h.hi_pos.le⟩
  have h1 : Tendsto (h.condCdf 0) (𝓝[>] 0) (𝓝 0) := by
    have := (((h.continuousOn_cum h0).div_const (h.marginal 0)) 0 h0).tendsto
    simp only [cum_zero, zero_div] at this
    exact this.mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioc_mem_nhdsGT h.hi_pos) Ioc_subset_Icc_self))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun y => (integratingFactor_pos _ _ _).le) ?_
  filter_upwards [Ioc_mem_nhdsGT h.hi_pos] with y hy using haff.integratingFactor_diagHazard_le hy

/-! ### Comparison with the rate of another type -/

/-- For a type `x` above `z`, the diagonal rate at `z` is at most the rate of `x`:
`h.diagHazard z * cum x z ≤ h x z`.  Proof: `IsAffiliated.pdf_mul_cum_le` with the types
`z ≤ x` and `y = s = z` gives `h z z * cum x z ≤ h x z * cum z z`; divide by `cum z z > 0`
(`diagHazard`, `revHazard`, `div_mul_eq_mul_div`, `div_le_iff₀`). -/
theorem IsAffiliated.diagHazard_mul_cum_le (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi)
    (hz : z ∈ Ioc 0 h.hi) (hzx : z ≤ x) : h.diagHazard z * h.cum x z ≤ h.pdf x z := by
  have hz' : z ∈ Icc 0 h.hi := ⟨hz.1.le, hz.2⟩
  have hc : 0 < h.cum z z := h.cum_pos hz' hz
  rw [diagHazard, revHazard, div_mul_eq_mul_div, div_le_iff₀ hc]
  exact haff.pdf_mul_cum_le hz' hx hzx hz.1.le le_rfl hz.2

/-- For a type `x` below `z`, the diagonal rate at `z` is at least the rate of `x`:
`h x z ≤ h.diagHazard z * cum x z`.  Proof: `IsAffiliated.pdf_mul_cum_le` with the types
`x ≤ z` and `y = s = z` gives `h x z * cum z z ≤ h z z * cum x z`; divide by `cum z z > 0`
(`le_div_iff₀`). -/
theorem IsAffiliated.pdf_le_diagHazard_mul_cum (haff : h.IsAffiliated) (hx : x ∈ Icc 0 h.hi)
    (hz : z ∈ Ioc 0 h.hi) (hxz : x ≤ z) : h.pdf x z ≤ h.diagHazard z * h.cum x z := by
  have hz' : z ∈ Icc 0 h.hi := ⟨hz.1.le, hz.2⟩
  have hc : 0 < h.cum z z := h.cum_pos hz' hz
  rw [diagHazard, revHazard, div_mul_eq_mul_div, le_div_iff₀ hc]
  exact haff.pdf_mul_cum_le hx hz' hxz hz.1.le le_rfl hz.2

/-- For independent signals `h x s * cum x' y = h x' s * cum x y` for all points of the square.
Proof: with `h x y = α x * β y` on the square, both sides equal
`α x * α x' * β s * ∫ t in 0..y, β t`: rewrite the integrands with
`intervalIntegral.integral_congr` (the interval `[0, y]` lies in `[0, hi]`), pull out the
constants (`intervalIntegral.integral_const_mul`) and `ring`. -/
theorem IsProduct.pdf_mul_cum_eq (hp : h.IsProduct) {x' y s : ℝ} (hx : x ∈ Icc 0 h.hi)
    (hx' : x' ∈ Icc 0 h.hi) (hy : y ∈ Icc 0 h.hi) (hs : s ∈ Icc 0 h.hi) :
    h.pdf x s * h.cum x' y = h.pdf x' s * h.cum x y := by
  obtain ⟨α, β, hαβ⟩ := hp
  have hcum : ∀ w ∈ Icc 0 h.hi, h.cum w y = α w * ∫ t in (0:ℝ)..y, β t := by
    intro w hw
    rw [cum, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    exact hαβ w hw t (uIcc_subset_Icc ⟨le_rfl, h.hi_pos.le⟩ hy ht)
  rw [hcum x' hx', hcum x hx, hαβ x hx s hs, hαβ x' hx' s hs]
  ring

/-- For independent signals the diagonal rate equals the rate of every type:
`h.diagHazard z * cum x z = h x z`.  Proof: `IsProduct.pdf_mul_cum_eq` with `y = s = z` and the
types `z`, `x`; divide by `cum z z > 0` (`div_mul_eq_mul_div`, `div_eq_iff`). -/
theorem IsProduct.diagHazard_mul_cum_eq (hp : h.IsProduct) (hx : x ∈ Icc 0 h.hi)
    (hz : z ∈ Ioc 0 h.hi) : h.diagHazard z * h.cum x z = h.pdf x z := by
  have hz' : z ∈ Icc 0 h.hi := ⟨hz.1.le, hz.2⟩
  have hc : 0 < h.cum z z := h.cum_pos hz' hz
  rw [diagHazard, revHazard, div_mul_eq_mul_div, div_eq_iff hc.ne']
  exact hp.pdf_mul_cum_eq hz' hx hz' hz'

/-- The strict workhorse: under strict affiliation, for `x < x'` and `0 < y ≤ s ≤ hi`,
`h x s * cum x' y < h x' s * cum x y`.  Proof: the difference of the two sides is
`∫ t in 0..y, (h x' s * h x t - h x s * h x' t)` (`intervalIntegral.integral_const_mul`,
`intervalIntegral.integral_sub`, `intervalIntegrable_pdf`); the integrand is positive on
`Ioo 0 y` by strict TP2 at `0 < t < s`, so `intervalIntegral_pos_of_pos_on` applies. -/
theorem IsStrictlyAffiliated.pdf_mul_cum_lt (hst : h.IsStrictlyAffiliated) {x' y s : ℝ}
    (hx : x ∈ Icc 0 h.hi) (hx' : x' ∈ Icc 0 h.hi) (hxx : x < x') (hy : 0 < y) (hys : y ≤ s)
    (hs : s ≤ h.hi) : h.pdf x s * h.cum x' y < h.pdf x' s * h.cum x y := by
  have h0 : (0:ℝ) ∈ Icc 0 h.hi := ⟨le_rfl, h.hi_pos.le⟩
  have hyI : y ∈ Icc 0 h.hi := ⟨hy.le, hys.trans hs⟩
  have hsI : s ∈ Ioc 0 h.hi := ⟨hy.trans_le hys, hs⟩
  have hpos : 0 < ∫ t in (0:ℝ)..y, (h.pdf x' s * h.pdf x t - h.pdf x s * h.pdf x' t) := by
    refine intervalIntegral_pos_of_pos_on
      (((h.intervalIntegrable_pdf hx h0 hyI).const_mul _).sub
        ((h.intervalIntegrable_pdf hx' h0 hyI).const_mul _)) (fun t ht => ?_) hy
    have := hst x hx x' hx' t ⟨ht.1, ht.2.le.trans (hys.trans hs)⟩ s hsI hxx
      (ht.2.trans_le hys)
    linarith [mul_comm (h.pdf x' s) (h.pdf x t)]
  rw [intervalIntegral.integral_sub ((h.intervalIntegrable_pdf hx h0 hyI).const_mul _)
    ((h.intervalIntegrable_pdf hx' h0 hyI).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hpos
  unfold cum
  linarith

/-- Under strict affiliation the diagonal rate at `z` is strictly below the rate of a type
`x > z`: `h.diagHazard z * cum x z < h x z`.  Proof: `IsStrictlyAffiliated.pdf_mul_cum_lt`
with the types `z < x` and `y = s = z`; divide by `cum z z > 0` (`div_mul_eq_mul_div`,
`div_lt_iff₀`). -/
theorem IsStrictlyAffiliated.diagHazard_mul_cum_lt (hst : h.IsStrictlyAffiliated)
    (hx : x ∈ Icc 0 h.hi) (hz : 0 < z) (hzx : z < x) :
    h.diagHazard z * h.cum x z < h.pdf x z := by
  have hz' : z ∈ Icc 0 h.hi := ⟨hz.le, hzx.le.trans hx.2⟩
  have hc : 0 < h.cum z z := h.cum_pos hz' ⟨hz, hz'.2⟩
  rw [diagHazard, revHazard, div_mul_eq_mul_div, div_lt_iff₀ hc]
  exact hst.pdf_mul_cum_lt hz' hx hzx hz le_rfl hz'.2

end SignalDensity

end Auctions
