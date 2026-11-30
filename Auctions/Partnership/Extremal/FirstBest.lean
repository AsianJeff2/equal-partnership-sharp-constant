/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Extremal.Cdf
import Auctions.Partnership.Extremal.Moments

/-!
# An explicit family of pairs of value laws: the first best

For the family of `Auctions.Partnership.Extremal.Law` with `0 < x < 1 / 2` and `0 < k < 1`, the
first best at the share `q` of partner `0` is `FB q x k = (1 - q) * meanGap x k + revGains x k`
(`Extremal.firstBest_family`), and it is positive for `q ∈ [0, 1]` (`Extremal.FB_pos`).

The file first records two statements for arbitrary value laws:
`LawTwoPartner.firstBest_one_eq_integral_cdf`, the first best at the share `1` as the integral of
`P(v₀ ≤ u) * P(v₁ > u)`, and `LawTwoPartner.firstBest_zero_eq`, the first best at the share `0`
as the difference of the means plus the first best at the share `1`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (L₀ L₁ : ValueLaw)

/-- Independence: the probability that both valuations are at most `u` is the product of the two
distribution functions.

Proof sketch.  The set is `{θ | θ 0 ≤ u ∧ θ 1 ≤ u}` (`max_le_iff`), a measurable set
(`measurableSet_le`, `measurable_pi_apply`), so its real measure is the integral of its
indicator (`integral_indicator_one`/`integral_indicator_const`, or `measureReal_def` with
`Measure.pi_pi` on `Set.pi univ ![Iic u, Iic u]`).  The indicator is the product
`(Iic u).indicator 1 (θ 0) * (Iic u).indicator 1 (θ 1)`; apply `integral_prior_mul` and
`integral_indicator_one measurableSet_Iic` for each law (`ValueLaw.cdf` is `law.real (Iic u)`). -/
theorem prior_real_max_le (u : ℝ) :
    (prior L₀ L₁).real {θ | max (θ 0) (θ 1) ≤ u} = L₀.cdf u * L₁.cdf u := by
  have hset : {θ : Fin 2 → ℝ | max (θ 0) (θ 1) ≤ u} = Set.univ.pi fun _ => Iic u := by
    ext θ
    simp only [mem_ofPred_eq, mem_univ_pi, mem_Iic, max_le_iff, Fin.forall_fin_two]
  rw [measureReal_def, hset, prior, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
  rfl

/-- The expected highest valuation of two independent laws carried by `[a, b]` (only the lower
bound of `L₀` is needed below): `b - ∫ u in a..b, L₀.cdf u * L₁.cdf u`.

Proof sketch.  `integral_eq_sub_intervalIntegral_measureReal (prior L₀ L₁)` for
`X θ = max (θ 0) (θ 1)` (measurable; almost surely `a ≤ θ 0 ≤ X θ` and `X θ ≤ b`, from
`Environment.ae_mem_typeBox (env 0 L₀ L₁)` and `mem_typeBox_iff`).  For each `u`, the
probability of `{θ | max (θ 0) (θ 1) ≤ u}` is `L₀.cdf u * L₁.cdf u` by `prior_real_max_le`.
Conclude with `intervalIntegral.integral_congr`. -/
theorem integral_max_prior {a b : ℝ} (ha : a ≤ L₀.lo) (hb₀ : L₀.hi ≤ b) (hb₁ : L₁.hi ≤ b) :
    ∫ θ, max (θ 0) (θ 1) ∂prior L₀ L₁ = b - ∫ u in a..b, L₀.cdf u * L₁.cdf u := by
  have hae : ∀ᵐ θ ∂prior L₀ L₁, θ ∈ (env 0 L₀ L₁).typeBox := (env 0 L₀ L₁).ae_mem_typeBox
  rw [integral_eq_sub_intervalIntegral_measureReal (prior L₀ L₁)
    ((measurable_pi_apply 0).max (measurable_pi_apply 1)) (a := a) (b := b) ?_ ?_]
  · congr 1
    exact intervalIntegral.integral_congr fun u _ => prior_real_max_le L₀ L₁ u
  · filter_upwards [hae] with θ hθ
    obtain ⟨h0, -⟩ := mem_typeBox_iff.1 hθ
    exact ha.trans (h0.1.trans (le_max_left _ _))
  · filter_upwards [hae] with θ hθ
    obtain ⟨h0, h1⟩ := mem_typeBox_iff.1 hθ
    exact max_le (h0.2.trans hb₀) (h1.2.trans hb₁)

/-- The first best at the share `1`, `E[(v₁ - v₀)⁺]`, is the integral of
`P(v₀ ≤ u) * P(v₁ > u)`.

Proof sketch.  `firstBest 1 L₀ L₁ = ∫ θ, max (θ 0) (θ 1) ∂prior - ∫ θ, θ 0 ∂prior`
(unfold, `integral_sub`; integrability by `Environment.integrable_of_abs_le_on_typeBox`).  The
first term is `integral_max_prior`.  The second is `L₀.mean`
(`integral_prior_add_eval` with `g = 0`, or `measurePreserving_eval`), and
`L₀.mean = b - ∫ u in a..b, L₀.cdf u` by `integral_eq_sub_intervalIntegral_measureReal L₀.law
measurable_id` with the bounds `a` and `b` (`L₀.ae_mem_Icc`).  Subtract, using
`intervalIntegral.integral_sub` (monotone functions are interval integrable:
`Monotone.intervalIntegrable`, `ValueLaw.monotone_cdf`; the product is measurable and bounded)
and `mul_sub`, `mul_one`. -/
theorem firstBest_one_eq_integral_cdf {a b : ℝ} (ha : a ≤ L₀.lo) (hb₀ : L₀.hi ≤ b)
    (hb₁ : L₁.hi ≤ b) :
    firstBest 1 L₀ L₁ = ∫ u in a..b, L₀.cdf u * (1 - L₁.cdf u) := by
  have hae : ∀ᵐ θ ∂prior L₀ L₁, θ ∈ (env 0 L₀ L₁).typeBox := (env 0 L₀ L₁).ae_mem_typeBox
  have hmax : Integrable (fun θ : Fin 2 → ℝ => max (θ 0) (θ 1)) (prior L₀ L₁) :=
    (env 0 L₀ L₁).integrable_of_abs_le_on_typeBox
      (B := max |L₀.lo| |L₀.hi| + max |L₁.lo| |L₁.hi|)
      ((measurable_pi_apply 0).max (measurable_pi_apply 1)) fun θ hθ => by
        obtain ⟨h0, h1⟩ := mem_typeBox_iff.1 hθ
        refine (abs_max_le_max_abs_abs).trans (max_le ?_ ?_)
        · linarith [abs_le_max_abs_abs h0.1 h0.2, le_max_left |L₁.lo| |L₁.hi|, abs_nonneg L₁.lo]
        · linarith [abs_le_max_abs_abs h1.1 h1.2, le_max_left |L₀.lo| |L₀.hi|, abs_nonneg L₀.lo]
  have h0 : Integrable (fun θ : Fin 2 → ℝ => θ 0) (prior L₀ L₁) :=
    (env 0 L₀ L₁).integrable_of_abs_le_on_typeBox (B := max |L₀.lo| |L₀.hi|)
      (measurable_pi_apply 0) fun θ hθ => by
        obtain ⟨h0, -⟩ := mem_typeBox_iff.1 hθ
        exact abs_le_max_abs_abs h0.1 h0.2
  have e1 : firstBest 1 L₀ L₁ = ∫ θ, (max (θ 0) (θ 1) - θ 0) ∂prior L₀ L₁ := by
    unfold firstBest
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only
    ring
  have e2 : ∫ θ, θ 0 ∂prior L₀ L₁ = L₀.mean := by
    have h := integral_prior_mul L₀ L₁ (fun s => s) (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
    exact h
  have e3 : L₀.mean = b - ∫ u in a..b, L₀.cdf u :=
    integral_eq_sub_intervalIntegral_measureReal L₀.law measurable_id
      (L₀.ae_mem_Icc.mono fun _ h => ha.trans h.1) (L₀.ae_mem_Icc.mono fun _ h => h.2.trans hb₀)
  have hF : IntervalIntegrable L₀.cdf volume a b := L₀.monotone_cdf.intervalIntegrable
  have hFF : IntervalIntegrable (fun u => L₀.cdf u * L₁.cdf u) volume a b :=
    Monotone.intervalIntegrable fun s t hst =>
      mul_le_mul (L₀.monotone_cdf hst) (L₁.monotone_cdf hst) (L₁.cdf_nonneg _) (L₀.cdf_nonneg _)
  rw [e1, integral_sub hmax h0, integral_max_prior L₀ L₁ ha hb₀ hb₁, e2, e3]
  have e4 : ∫ u in a..b, L₀.cdf u * (1 - L₁.cdf u) =
      ∫ u in a..b, (L₀.cdf u - L₀.cdf u * L₁.cdf u) :=
    intervalIntegral.integral_congr fun u _ => by ring
  rw [e4, intervalIntegral.integral_sub hF hFF]
  ring

/-- The first best at the share `0` is the difference of the means plus the first best at the
share `1`: `E[(v₀ - v₁)⁺] = E[v₀] - E[v₁] + E[(v₁ - v₀)⁺]`.

Proof sketch.  Pointwise
`max a b - (0 * a + (1 - 0) * b) = (a - b) + (max a b - (1 * a + (1 - 1) * b))` (`ring`).
Unfold `firstBest`, split with `integral_add` (`integrable_firstBest 1 L₀ L₁`, and the
difference of the coordinates, integrable by `integrable_prior_add_eval` with the identity,
which is integrable for each law by `Integrable.of_bound` and `ValueLaw.ae_mem_Icc`), and
evaluate `∫ θ, (θ 0 + -θ 1) ∂prior = L₀.mean - L₁.mean` with `integral_prior_add_eval`,
`integral_neg`. -/
theorem firstBest_zero_eq :
    firstBest 0 L₀ L₁ = L₀.mean - L₁.mean + firstBest 1 L₀ L₁ := by
  have hid : ∀ L : ValueLaw, Integrable (fun u : ℝ => u) L.law := fun L =>
    Integrable.of_bound measurable_id.aestronglyMeasurable (max |L.lo| |L.hi|)
      (L.ae_mem_Icc.mono fun u hu => by
        rw [Real.norm_eq_abs]
        exact abs_le_max_abs_abs hu.1 hu.2)
  have hd : Integrable (fun θ : Fin 2 → ℝ => θ 0 + -θ 1) (prior L₀ L₁) :=
    integrable_prior_add_eval L₀ L₁ (f := fun u => u) (g := fun v => -v) (hid L₀) (hid L₁).neg
  have h1 := integrable_firstBest 1 L₀ L₁
  have e : firstBest 0 L₀ L₁ = ∫ θ, ((θ 0 + -θ 1) +
      (max (θ 0) (θ 1) - (1 * θ 0 + (1 - 1) * θ 1))) ∂prior L₀ L₁ := by
    unfold firstBest
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only
    ring
  rw [e, integral_add hd h1,
    integral_prior_add_eval L₀ L₁ (f := fun u => u) (g := fun v => -v) (hid L₀) (hid L₁).neg,
    integral_neg]
  show _ = ∫ u, u ∂L₀.law - ∫ u, u ∂L₁.law +
    ∫ θ, (max (θ 0) (θ 1) - (1 * θ 0 + (1 - 1) * θ 1)) ∂prior L₀ L₁
  ring

end LawTwoPartner

namespace Extremal

open LawTwoPartner

/-- `∫ τ in x..(1 - x), τ ^ (-k) = ((1 - x) ^ (1 - k) - x ^ (1 - k)) / (1 - k)` for `k < 1`. -/
theorem integral_rpow_neg (x : ℝ) {k : ℝ} (hk1 : k < 1) :
    ∫ τ in x..(1 - x), τ ^ (-k) = ((1 - x) ^ (1 - k) - x ^ (1 - k)) / (1 - k) := by
  rw [integral_rpow (Or.inl (by linarith))]
  rw [show -k + 1 = 1 - k by ring]

/-- The mirror image of `integral_rpow_neg`:
`∫ τ in x..(1 - x), (1 - τ) ^ (-k) = ((1 - x) ^ (1 - k) - x ^ (1 - k)) / (1 - k)` for `k < 1`. -/
theorem integral_one_sub_rpow_neg (x : ℝ) {k : ℝ} (hk1 : k < 1) :
    ∫ τ in x..(1 - x), (1 - τ) ^ (-k) = ((1 - x) ^ (1 - k) - x ^ (1 - k)) / (1 - k) := by
  have h := intervalIntegral.integral_comp_sub_left (a := x) (b := 1 - x)
    (fun τ : ℝ => τ ^ (-k)) 1
  rw [h, sub_sub_cancel]
  exact integral_rpow_neg x hk1

/-- On `[x, 1 - x]` with `0 < x`, the integrand `(1 - (x / τ) ^ k) * (1 - (x / (1 - τ)) ^ k)` is
`1 - x ^ k * τ ^ (-k) - x ^ k * (1 - τ) ^ (-k) + (x ^ k) ^ 2 * (τ ^ (-k) * (1 - τ) ^ (-k))`. -/
theorem revIntegrand_eq {x k τ : ℝ} (hx : 0 < x) (hτ : τ ∈ Icc x (1 - x)) :
    (1 - (x / τ) ^ k) * (1 - (x / (1 - τ)) ^ k) =
      1 - x ^ k * τ ^ (-k) - x ^ k * (1 - τ) ^ (-k) +
        (x ^ k) ^ 2 * (τ ^ (-k) * (1 - τ) ^ (-k)) := by
  have hτ0 : 0 < τ := hx.trans_le hτ.1
  have hτ1 : 0 < 1 - τ := by linarith [hτ.2]
  rw [Real.div_rpow hx.le hτ0.le, Real.div_rpow hx.le hτ1.le, Real.rpow_neg hτ0.le,
    Real.rpow_neg hτ1.le]
  ring

/-- The integral of `(1 - (x / τ) ^ k) * (1 - (x / (1 - τ)) ^ k)` over `[x, 1 - x]` is
`revGains x k`.

Proof sketch.  `intervalIntegral.integral_congr` with `revIntegrand_eq` (on
`uIcc x (1 - x) = Icc x (1 - x)`, `uIcc_of_le`).  Integrate term by term
(`intervalIntegral.integral_add`, `integral_sub`, `integral_const_mul`, `integral_const`); the
interval integrability of the pieces is `intervalIntegrable_of_continuousOn_Icc` applied to
`continuousOn_rpow_neg`, `continuousOn_one_sub_rpow_neg`, `continuousOn_betaIntegrand`
(multiplied by constants: `ContinuousOn.const_mul`/`IntervalIntegrable.const_mul`).  The values:
`integral_rpow_neg`, `integral_one_sub_rpow_neg`, and the last term is `betaInt x k` by
definition.  Unfold `revGains`; `ring`. -/
theorem integral_revGains {x k : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k) (hk1 : k < 1) :
    ∫ τ in x..(1 - x), (1 - (x / τ) ^ k) * (1 - (x / (1 - τ)) ^ k) = revGains x k := by
  have hle : x ≤ 1 - x := by linarith
  have hx2' : x ≤ 1 / 2 := hx2.le
  rw [intervalIntegral.integral_congr (g := fun τ => 1 - x ^ k * τ ^ (-k) - x ^ k * (1 - τ) ^ (-k) +
      (x ^ k) ^ 2 * (τ ^ (-k) * (1 - τ) ^ (-k))) fun τ hτ => by
    rw [uIcc_of_le hle] at hτ
    exact revIntegrand_eq hx hτ]
  have i1 := intervalIntegrable_of_continuousOn_Icc hx2' (continuousOn_rpow_neg hx k)
  have i2 := intervalIntegrable_of_continuousOn_Icc hx2' (continuousOn_one_sub_rpow_neg hx k)
  have i3 := intervalIntegrable_betaIntegrand hx hx2' k
  have ic : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume x (1 - x) := intervalIntegrable_const
  rw [intervalIntegral.integral_add ((ic.sub (i1.const_mul _)).sub (i2.const_mul _))
      (i3.const_mul _),
    intervalIntegral.integral_sub (ic.sub (i1.const_mul _)) (i2.const_mul _),
    intervalIntegral.integral_sub ic (i1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow_neg x hk1, integral_one_sub_rpow_neg x hk1,
    intervalIntegral.integral_const, smul_eq_mul]
  unfold revGains betaInt
  ring

/-- `revGains x k` is positive for `0 < x < 1 / 2` and `0 < k < 1`.

Proof sketch.  Rewrite with `integral_revGains`.  The integrand is continuous on `[x, 1 - x]`
and positive on `(x, 1 - x)`: there `x / τ < 1` and `x / (1 - τ) < 1`, so both powers are less
than `1` (`Real.rpow_lt_one` with a nonnegative base and `0 < k`).  Conclude with
`intervalIntegral.intervalIntegral_pos_of_pos_on` (`x < 1 - x`). -/
theorem revGains_pos {x k : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k) (hk1 : k < 1) :
    0 < revGains x k := by
  rw [← integral_revGains hx hx2 hk hk1]
  have hlt : x < 1 - x := by linarith
  have hc : ContinuousOn (fun τ : ℝ => (1 - (x / τ) ^ k) * (1 - (x / (1 - τ)) ^ k))
      (Icc x (1 - x)) := by
    refine (continuousOn_const.sub ?_).mul (continuousOn_const.sub ?_)
    · exact (continuousOn_const.div continuousOn_id fun τ (hτ : τ ∈ Icc x (1 - x)) =>
        (hx.trans_le hτ.1).ne').rpow_const
        fun _ _ => Or.inr hk.le
    · exact (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun τ hτ => by
        have := hτ.2
        show (1 : ℝ) - τ ≠ 0
        linarith).rpow_const fun _ _ => Or.inr hk.le
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_of_continuousOn_Icc hx2.le hc) (fun τ hτ => ?_) hlt
  have hτ0 : 0 < τ := hx.trans hτ.1
  have hτ1 : 0 < 1 - τ := by linarith [hτ.2]
  have a1 : (x / τ) ^ k < 1 :=
    Real.rpow_lt_one (div_nonneg hx.le hτ0.le) ((div_lt_one hτ0).2 hτ.1) hk
  have a2 : (x / (1 - τ)) ^ k < 1 :=
    Real.rpow_lt_one (div_nonneg hx.le hτ1.le) ((div_lt_one hτ1).2 (by linarith [hτ.2])) hk
  exact mul_pos (by linarith) (by linarith)

variable {x k : ℝ} (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k)

local notation "L₀" => buyerLaw hx hx1 hk

local notation "L₁" => sellerLaw hx hx1 hk

/-- The first best of the family at the share `1`, `E[(v₁ - v₀)⁺]`, as an integral over
`[x, 1 - x]`.

Proof sketch.  `firstBest_one_eq_integral_cdf L₀ L₁` with `a = x`, `b = 1` (the hypotheses are
`le_rfl`, `le_rfl` and `1 - x ≤ 1`).  Split `∫ u in x..1 = ∫ u in x..(1 - x) + ∫ u in (1 - x)..1`
(`intervalIntegral.integral_add_adjacent_intervals`; both pieces are interval integrable, the
integrand being measurable and bounded).  On `[1 - x, 1]`, `L₁.cdf u = 1`
(`ValueLaw.cdf_of_hi_le`), so the second piece is `0` (`intervalIntegral.integral_congr`,
`intervalIntegral.integral_zero`).  On `[x, 1 - x]`, `buyerLaw_cdf` (as `1 - x < 1`) and
`sellerLaw_cdf` (as `0 < x`) give the stated integrand. -/
theorem firstBest_one_family (hx2 : x < 1 / 2) :
    firstBest 1 L₀ L₁ =
      ∫ τ in x..(1 - x), (1 - (x / τ) ^ k) * (1 - (x / (1 - τ)) ^ k) := by
  have hb₁ : (sellerLaw hx hx1 hk).hi ≤ 1 := by
    show 1 - x ≤ 1
    linarith
  rw [firstBest_one_eq_integral_cdf L₀ L₁ (a := x) (b := 1) le_rfl le_rfl hb₁]
  set F₀ := (buyerLaw hx hx1 hk).cdf
  set F₁ := (sellerLaw hx hx1 hk).cdf
  have hfun : (fun u => F₀ u * (1 - F₁ u)) = fun u => F₀ u - F₀ u * F₁ u := by
    funext u
    ring
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => F₀ u * (1 - F₁ u)) volume a b := by
    intro a b
    rw [hfun]
    exact (buyerLaw hx hx1 hk).monotone_cdf.intervalIntegrable.sub
      (Monotone.intervalIntegrable fun s t hst =>
        mul_le_mul ((buyerLaw hx hx1 hk).monotone_cdf hst)
          ((sellerLaw hx hx1 hk).monotone_cdf hst) ((sellerLaw hx hx1 hk).cdf_nonneg _)
          ((buyerLaw hx hx1 hk).cdf_nonneg _))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint x (1 - x)) (hint (1 - x) 1)]
  have hz : ∫ u in (1 - x)..1, F₀ u * (1 - F₁ u) = 0 := by
    rw [← intervalIntegral.integral_zero (a := 1 - x) (b := 1) (μ := volume)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    rw [show F₁ u = 1 from ValueLaw.cdf_of_hi_le _ (show (sellerLaw hx hx1 hk).hi ≤ u from hu.1)]
    ring
  rw [hz, add_zero]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le (by linarith)] at hu
  rw [show F₀ u = _ from buyerLaw_cdf hx hx1 hk ⟨hu.1, by linarith [hu.2]⟩,
    show F₁ u = _ from sellerLaw_cdf hx hx1 hk ⟨by linarith [hu.1], hu.2⟩]

/-- The first best of the family at the share `0` is at least the probability `(x ^ k) ^ 2` that
both partners are at their atoms.

Proof sketch.  `firstBest_zero`; for every `θ`,
`buyerAtom (θ 0) * sellerAtom (θ 1) ≤ max (θ 0 - θ 1) 0` (if `θ 0 = 1` and `θ 1 = 0` both sides
are `1`, otherwise the left side is `0`).  `integral_mono` (left side integrable by
`integrable_prior_mul`, right side as in `integrable_firstBest 0`), and the left integral is
`x ^ k * x ^ k` by `integral_prior_mul`, `integral_buyerAtom`, `integral_sellerAtom`. -/
theorem sq_le_firstBest_zero : (x ^ k) ^ 2 ≤ firstBest 0 L₀ L₁ := by
  rw [firstBest_zero]
  have hA : Integrable buyerAtom (buyerLaw hx hx1 hk).law :=
    Integrable.of_bound measurable_buyerAtom.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]
        exact abs_buyerAtom_le_one t)
  have hB : Integrable sellerAtom (sellerLaw hx hx1 hk).law :=
    Integrable.of_bound measurable_sellerAtom.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]
        exact abs_sellerAtom_le_one t)
  have hI : Integrable (fun θ : Fin 2 → ℝ => max (θ 0 - θ 1) 0) (prior L₀ L₁) := by
    refine (integrable_firstBest 0 L₀ L₁).congr (Filter.Eventually.of_forall fun θ => ?_)
    simp only
    rcases le_total (θ 0) (θ 1) with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.2 h)]
      ring
    · rw [max_eq_left h, max_eq_left (sub_nonneg.2 h)]
      ring
  calc (x ^ k) ^ 2 = ∫ θ, buyerAtom (θ 0) * sellerAtom (θ 1) ∂prior L₀ L₁ := by
        rw [integral_prior_mul, buyerLaw_law, sellerLaw_law, integral_buyerAtom hx hx1 hk,
          integral_sellerAtom hx hx1 hk]
        ring
    _ ≤ ∫ θ, max (θ 0 - θ 1) 0 ∂prior L₀ L₁ :=
        integral_mono (integrable_prior_mul L₀ L₁ hA hB) hI fun θ => by
          unfold buyerAtom sellerAtom
          split_ifs <;> simp_all

/-- **Headline.**  For `0 < x < 1 / 2` and `0 < k < 1`, the first-best gains of the family at
every share `q` of partner `0` are
`FB q x k = (1 - q) * meanGap x k + revGains x k`. -/
theorem firstBest_family (hx2 : x < 1 / 2) (hk1 : k < 1) (q : ℝ) :
    firstBest q L₀ L₁ = FB q x k := by
  rw [firstBest_eq, firstBest_zero_eq, mean_buyerLaw hx hx1 hk hk1, mean_sellerLaw hx hx1 hk hk1,
    firstBest_one_family hx hx1 hk hx2, integral_revGains hx hx2 hk hk1]
  unfold FB meanGap
  ring

/-- For `0 < x < 1 / 2`, `0 < k < 1` and `q ∈ [0, 1]` the closed form of the first best is
positive.

Proof sketch.  `FB q x k = q * revGains x k + (1 - q) * FB 0 x k` (unfold `FB`, `ring`).
`revGains_pos` gives the first factor; `FB 0 x k = firstBest 0 L₀ L₁` by `firstBest_family`, at
least `(x ^ k) ^ 2 > 0` by `sq_le_firstBest_zero` and `Real.rpow_pos_of_pos hx`.  A convex
combination of two positive numbers is positive (`nlinarith`, or split `q = 0`). -/
theorem FB_pos (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k) (hk1 : k < 1) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) : 0 < FB q x k := by
  have hx1 : x < 1 := by linarith
  have h1 := revGains_pos hx hx2 hk hk1
  have h0 : 0 < FB 0 x k := by
    rw [← firstBest_family hx hx1 hk hx2 hk1 0]
    exact lt_of_lt_of_le (pow_pos (Real.rpow_pos_of_pos hx k) 2) (sq_le_firstBest_zero hx hx1 hk)
  have e : FB q x k = q * revGains x k + (1 - q) * FB 0 x k := by
    unfold FB
    ring
  rw [e]
  obtain ⟨hq0, hq1⟩ := hq
  rcases eq_or_lt_of_le hq0 with rfl | hq0'
  · simpa using h0
  · have : 0 ≤ (1 - q) * FB 0 x k := mul_nonneg (by linarith) h0.le
    have : 0 < q * revGains x k := mul_pos hq0' h1
    linarith

end Extremal

end Auctions
