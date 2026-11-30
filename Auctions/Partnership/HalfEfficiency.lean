/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.LowerBoundAll
import Auctions.HalfEfficiency.LowerBoundRegular
import Auctions.Partnership.TwoLot
import Auctions.Partnership.UniformBound

/-!
# Half efficiency of dissolving a two-person partnership

For a partnership with shares `r` and `1 - r` and valuations drawn independently from `D₀` and
`D₁` (`TwoPartner.env r D₀ D₁`), the first best splits into two bilateral first bests
(`TwoPartner.firstBest_eq`) and the second best is at least the same combination of the two
bilateral second bests (`TwoPartner.secondBest_ge`).  So any lower bound of one half for the two
bilateral problems (partner `0` selling to partner `1`, and partner `1` selling to partner `0`)
gives the same bound for the partnership, at every `r ∈ [0, 1]`.

With the library's bilateral bound for all pairs
(`BilateralTrade.half_firstBest_le_secondBest`), applied to both directions, the bound holds for
every pair of value distributions and every share (`TwoPartner.half_firstBest_le_secondBest`).
The earlier special case of two partners whose virtual costs `Dᵢ.virtualCost 1` are
nondecreasing on their supports uses only the bilateral bound for regular sellers
(`BilateralTrade.half_firstBest_le_secondBest_of_monotoneOn`), since each partner is the seller of
one of the two bilateral problems.

## A larger constant for unequal shares

Write `R = max r (1 - r)` for the larger share.  When `R ≥ 3 / 4` the second best is at least
`1 / (2 * R)` times the first best.  The argument is that of
`Auctions.Partnership.UniformBound`, with a larger constant at the endpoint.  Take an efficient
share `p` (`TwoPartner.exists_efficientShare`), so `secondBest p = firstBest p`, and suppose
`p ≤ r` (otherwise exchange the partners).  Write `G₁ = BilateralTrade.firstBest D₀ D₁` and
`G₀ = BilateralTrade.firstBest D₁ D₀`.  At `r = 1` the second best is at least `c * G₁` with
`c = max (1 / 2) (1 - p)`: the `1 / 2` from the bilateral bound for all pairs, the `1 - p` from
the posted price at the common quantile.  Concavity of the second best in the share then gives
`(1 - p) * k * firstBest r ≤ (1 - p) * secondBest r` for every `k ≤ 1` with
`k * r * (1 - p) ≤ (1 - r) * p + (r - p) * c`.

* For `r ≥ 3 / 4` take `k = 1 / (2 * r)`; the condition reads
  `(1 - p) / 2 ≤ (1 - r) * p + (r - p) * c`.  For `p ≥ 1 / 2` use `c ≥ 1 / 2`: the difference is
  `(1 - r) * (p - 1 / 2) ≥ 0`.  For `p ≤ 1 / 2` use `c ≥ 1 - p`: the difference is
  `(1 / 2 - p) * (2 * r - 1 - p) ≥ 0`, since `2 * r - 1 ≥ 1 / 2`.
* For `r ≤ 1 / 4` (so `R = 1 - r ≥ 3 / 4`) take `k = 1 / (2 * (1 - r)) ≤ 2 / 3` and `c ≥ 1 - p`:
  `(1 - r) * p + (r - p) * (1 - p) - 2 / 3 * r * (1 - p) = (p - 2 * r / 3) ^ 2 + r * (3 - 4 * r) / 9`.

## Main statements

* `TwoPartner.half_firstBest_le_secondBest_of_bilateral`: the reduction.
* `TwoPartner.half_firstBest_le_secondBest_of_monotoneOn`: the bound for two partners with
  nondecreasing virtual costs.
* `TwoPartner.half_firstBest_le_secondBest`: the bound for every pair of value distributions.
* `TwoPartner.firstBest_div_two_mul_max_le_secondBest`: the constant `1 / (2 * R)` when
  `R ≥ 3 / 4`.
* `TwoPartner.max_lowerRatio_half_mul_firstBest_le_secondBest`: the larger of the uniform
  constant of `Auctions.Partnership.UniformBound` and `1 / 2`, at every share.
-/

open Set

namespace Auctions

namespace TwoPartner

variable {r : ℝ} {D₀ D₁ : ValueDistribution}

/-- **Headline.**  Let `r ∈ [0, 1]`.  If the second-best gains from trade are at least half of the
first-best gains both for partner `0` selling to partner `1` (seller `D₀`, buyer `D₁`) and for
partner `1` selling to partner `0` (seller `D₁`, buyer `D₀`), then the second-best gains of
dissolving the partnership with shares `r` and `1 - r` are at least half of its first-best
gains. -/
theorem half_firstBest_le_secondBest_of_bilateral (hr : r ∈ Icc (0 : ℝ) 1)
    (h₀₁ : BilateralTrade.firstBest D₀ D₁ / 2 ≤ BilateralTrade.secondBest D₀ D₁)
    (h₁₀ : BilateralTrade.firstBest D₁ D₀ / 2 ≤ BilateralTrade.secondBest D₁ D₀) :
    firstBest r D₀ D₁ / 2 ≤ secondBest r D₀ D₁ := by
  refine le_trans ?_ (secondBest_ge D₀ D₁ hr)
  rw [firstBest_eq]
  have h1 := mul_le_mul_of_nonneg_left h₀₁ hr.1
  have h2 := mul_le_mul_of_nonneg_left h₁₀ (sub_nonneg.2 hr.2)
  linarith

/-- **Headline.**  If both partners' virtual costs `D₀.virtualCost 1` and `D₁.virtualCost 1` are
nondecreasing on their supports `[D₀.lo, D₀.hi]` and `[D₁.lo, D₁.hi]`, then for every
`r ∈ [0, 1]` the second-best gains of dissolving the partnership with shares `r` and `1 - r` are
at least half of its first-best gains. -/
theorem half_firstBest_le_secondBest_of_monotoneOn (hr : r ∈ Icc (0 : ℝ) 1)
    (h₀ : MonotoneOn (D₀.virtualCost 1) (Icc D₀.lo D₀.hi))
    (h₁ : MonotoneOn (D₁.virtualCost 1) (Icc D₁.lo D₁.hi)) :
    firstBest r D₀ D₁ / 2 ≤ secondBest r D₀ D₁ :=
  half_firstBest_le_secondBest_of_bilateral hr
    (BilateralTrade.half_firstBest_le_secondBest_of_monotoneOn h₀)
    (BilateralTrade.half_firstBest_le_secondBest_of_monotoneOn h₁)

/-- **Headline.**  For every share `r ∈ [0, 1]` of partner `0` and every pair of value
distributions `D₀`, `D₁`, with no regularity assumption, the second-best gains of dissolving the
partnership with shares `r` and `1 - r` are at least half of its first-best gains. -/
theorem half_firstBest_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1) :
    firstBest r D₀ D₁ / 2 ≤ secondBest r D₀ D₁ :=
  half_firstBest_le_secondBest_of_bilateral hr
    (BilateralTrade.half_firstBest_le_secondBest D₀ D₁)
    (BilateralTrade.half_firstBest_le_secondBest D₁ D₀)

/-! ### A larger constant for unequal shares -/

/-- The arithmetic of the bound with the endpoint constant `c`.  Let `r ∈ [0, 1]`, `p ≤ r`,
`p < 1` and `G₀, G₁ ≥ 0`.  If `c * G₁ ≤ T₁`,
`(1 - r) * (p * G₁ + (1 - p) * G₀) + (r - p) * T₁ ≤ (1 - p) * T`, `k ≤ 1` and
`k * (r * (1 - p)) ≤ (1 - r) * p + (r - p) * c`, then `k * (r * G₁ + (1 - r) * G₀) ≤ T`.

Here `G₁`, `G₀` stand for the two bilateral first bests, `T₁` for the second best at share `1`
and `T` for the second best at share `r`. -/
theorem mul_le_of_interp {p G₀ G₁ T T₁ c k : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hpr : p ≤ r)
    (hp : p < 1) (hG₀ : 0 ≤ G₀) (hG₁ : 0 ≤ G₁) (h₁ : c * G₁ ≤ T₁)
    (h : (1 - r) * (p * G₁ + (1 - p) * G₀) + (r - p) * T₁ ≤ (1 - p) * T) (hk₁ : k ≤ 1)
    (hk : k * (r * (1 - p)) ≤ (1 - r) * p + (r - p) * c) :
    k * (r * G₁ + (1 - r) * G₀) ≤ T := by
  have ha := mul_le_mul_of_nonneg_right hk hG₁
  have hb := mul_le_mul_of_nonneg_right hk₁
    (mul_nonneg (mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 hp.le)) hG₀)
  have hc := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hpr)
  have key : (1 - p) * (k * (r * G₁ + (1 - r) * G₀)) ≤ (1 - p) * T := by
    linarith
  exact le_of_mul_le_mul_left key (sub_pos.2 hp)

/-- On one side of an efficient share: let `D₁.cdf m = p`, `D₀.cdf m = 1 - p` and `p ≤ r ≤ 1`.  If
`k ≤ 1` and `k * (r * (1 - p)) ≤ (1 - r) * p + (r - p) * max (1 / 2) (1 - p)`, then
`k * firstBest r D₀ D₁ ≤ secondBest r D₀ D₁`.  At the share `1` the second best is at least
`max (1 / 2) (1 - p)` times the first best of bilateral trade with seller `D₀` and buyer `D₁`
(the bound for all pairs, and the posted price `m`). -/
theorem mul_firstBest_le_secondBest_of_le {m p k : ℝ} (h₁ : D₁.cdf m = p)
    (h₀ : D₀.cdf m = 1 - p) (hpr : p ≤ r) (hr : r ≤ 1) (hk₁ : k ≤ 1)
    (hk : k * (r * (1 - p)) ≤ (1 - r) * p + (r - p) * max (1 / 2) (1 - p)) :
    k * firstBest r D₀ D₁ ≤ secondBest r D₀ D₁ := by
  have hp : p ∈ Icc (0 : ℝ) 1 := ⟨h₁ ▸ D₁.cdf_nonneg m, h₁ ▸ D₁.cdf_le_one m⟩
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hpr, hr⟩
  rcases hpr.eq_or_lt with heq | hlt
  · rw [← heq, secondBest_eq_firstBest_of_cdf_eq h₁ h₀]
    exact mul_le_of_le_one_left (firstBest_nonneg D₀ D₁ hp) hk₁
  · have hint := secondBest_interp D₀ D₁ hp ⟨zero_le_one, le_rfl⟩ hpr hr
    rw [secondBest_eq_firstBest_of_cdf_eq h₁ h₀, firstBest_eq] at hint
    rw [firstBest_eq]
    have hG₁ := BilateralTrade.firstBest_nonneg D₀ D₁
    have hend : max (1 / 2) (1 - p) * BilateralTrade.firstBest D₀ D₁ ≤ secondBest 1 D₀ D₁ := by
      rw [max_mul_of_nonneg _ _ hG₁]
      refine max_le ?_ (mul_firstBest_le_secondBest_one h₁ h₀)
      rw [secondBest_one]
      linarith [BilateralTrade.half_firstBest_le_secondBest D₀ D₁]
    exact mul_le_of_interp hr' hpr (hlt.trans_le hr) (BilateralTrade.firstBest_nonneg D₁ D₀) hG₁
      hend hint hk₁ hk

/-- On one side of an efficient share: if `D₁.cdf m = p`, `D₀.cdf m = 1 - p`, `p ≤ r ≤ 1` and the
larger share `max r (1 - r)` is at least `3 / 4`, then
`firstBest r D₀ D₁ / (2 * max r (1 - r)) ≤ secondBest r D₀ D₁`. -/
theorem firstBest_div_two_mul_max_le_secondBest_of_le {m p : ℝ} (h₁ : D₁.cdf m = p)
    (h₀ : D₀.cdf m = 1 - p) (hpr : p ≤ r) (hr : r ≤ 1) (hR : 3 / 4 ≤ max r (1 - r)) :
    firstBest r D₀ D₁ / (2 * max r (1 - r)) ≤ secondBest r D₀ D₁ := by
  have hp : p ∈ Icc (0 : ℝ) 1 := ⟨h₁ ▸ D₁.cdf_nonneg m, h₁ ▸ D₁.cdf_le_one m⟩
  have hr0 : 0 ≤ r := hp.1.trans hpr
  have hc₁ : 1 / 2 ≤ max (1 / 2 : ℝ) (1 - p) := le_max_left _ _
  have hc₂ : 1 - p ≤ max (1 / 2 : ℝ) (1 - p) := le_max_right _ _
  have hrp : 0 ≤ r - p := sub_nonneg.2 hpr
  rw [div_eq_inv_mul]
  rcases le_or_gt (3 / 4) r with h34 | h34
  · rw [max_eq_left (show 1 - r ≤ r by linarith)]
    refine mul_firstBest_le_secondBest_of_le h₁ h₀ hpr hr
      (inv_le_one_of_one_le₀ (by linarith)) ?_
    have hr0' : r ≠ 0 := (show (0 : ℝ) < r by linarith).ne'
    have hkr : (2 * r)⁻¹ * (r * (1 - p)) = (1 - p) / 2 := by
      field_simp
    rw [hkr]
    rcases le_total (1 / 2) p with hp2 | hp2
    · nlinarith [mul_le_mul_of_nonneg_left hc₁ hrp,
        mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hp2)]
    · nlinarith [mul_le_mul_of_nonneg_left hc₂ hrp,
        mul_nonneg (sub_nonneg.2 hp2) (show 0 ≤ 2 * r - 1 - p by linarith)]
  · have hr1 : r ≤ 1 - r := by
      by_contra hc
      rw [max_eq_left (not_le.1 hc).le] at hR
      linarith
    rw [max_eq_right hr1] at hR ⊢
    refine mul_firstBest_le_secondBest_of_le h₁ h₀ hpr hr
      (inv_le_one_of_one_le₀ (by linarith)) ?_
    have hk : (2 * (1 - r))⁻¹ ≤ 2 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith [show ((2 : ℝ) / 3)⁻¹ = 3 / 2 by norm_num]
    have hX : 0 ≤ r * (1 - p) := mul_nonneg hr0 (sub_nonneg.2 hp.2)
    nlinarith [mul_le_mul_of_nonneg_right hk hX, mul_le_mul_of_nonneg_left hc₂ hrp,
      sq_nonneg (p - 2 * r / 3), mul_nonneg hr0 (show 0 ≤ 3 - 4 * r by linarith)]

/-- **Headline.**  For every share `r ∈ [0, 1]` of partner `0` such that the larger share
`max r (1 - r)` is at least `3 / 4`, and every pair of value distributions `D₀`, `D₁`, the
second-best gains of dissolving the partnership are at least `1 / (2 * max r (1 - r))` times its
first-best gains. -/
theorem firstBest_div_two_mul_max_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1)
    (hR : 3 / 4 ≤ max r (1 - r)) :
    firstBest r D₀ D₁ / (2 * max r (1 - r)) ≤ secondBest r D₀ D₁ := by
  obtain ⟨m, p, -, h₁, h₀, -⟩ := exists_efficientShare D₀ D₁
  rcases le_total p r with hpr | hrp
  · exact firstBest_div_two_mul_max_le_secondBest_of_le h₁ h₀ hpr hr.2 hR
  · have hmax : max (1 - r) (1 - (1 - r)) = max r (1 - r) := by
      rw [sub_sub_cancel, max_comm]
    have h := firstBest_div_two_mul_max_le_secondBest_of_le (D₀ := D₁) (D₁ := D₀) (r := 1 - r)
      (p := 1 - p) (m := m) h₀ (by rw [h₁]; ring) (by linarith) (by linarith [hr.1])
      (by rw [hmax]; exact hR)
    rwa [hmax, firstBest_relabel, secondBest_relabel] at h

/-- For every share `r ∈ [0, 1]` and every pair of value distributions, with `R = max r (1 - r)`,
the second-best gains are at least `max (lowerRatio R) (1 / 2)` times the first-best gains, where
`lowerRatio R = 2 * √(1 - R) / (1 + √(1 - R))` is the constant of
`TwoPartner.lowerRatio_mul_firstBest_le_secondBest`. -/
theorem max_lowerRatio_half_mul_firstBest_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1) :
    max (lowerRatio (max r (1 - r))) (1 / 2) * firstBest r D₀ D₁ ≤ secondBest r D₀ D₁ := by
  rw [max_mul_of_nonneg _ _ (firstBest_nonneg D₀ D₁ hr)]
  refine max_le (lowerRatio_max_mul_firstBest_le_secondBest hr) ?_
  linarith [half_firstBest_le_secondBest (D₀ := D₀) (D₁ := D₁) hr]

/-- Sanity check: at the larger share `3 / 4` the two constants agree,
`lowerRatio (3 / 4) = 1 / (2 * (3 / 4)) = 2 / 3`. -/
example : lowerRatio (3 / 4) = 1 / (2 * (3 / 4)) := by
  have h : √(1 - 3 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  rw [lowerRatio, h]
  norm_num

end TwoPartner

end Auctions
