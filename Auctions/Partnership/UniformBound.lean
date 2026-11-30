/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.PostedPrice
import Auctions.Partnership.EfficientShare
import Auctions.Partnership.Mixing
import Auctions.Partnership.Relabel

/-!
# A uniform lower bound on the efficiency of dissolving a two-person partnership

Partner `0` owns the share `r` and has value distribution `D₀`; partner `1` owns `1 - r` and has
value distribution `D₁`.  Write `R = max r (1 - r)`.  For every `r ∈ [0, 1]` and every pair
`D₀`, `D₁`,

`2 * √(1 - R) / (1 + √(1 - R)) * firstBest r D₀ D₁ ≤ secondBest r D₀ D₁`

(`TwoPartner.lowerRatio_mul_firstBest_le_secondBest`); at equal shares the constant is
`2 * √2 - 2` (`TwoPartner.sqrt_two_mul_firstBest_le_secondBest`).  The proof uses no lower bound
for bilateral trade other than the gains of one posted price.

## The argument

Take a point `m` and a share `p` with `D₁.cdf m = p` and `D₀.cdf m = 1 - p`
(`TwoPartner.exists_efficientShare`), so `secondBest p = firstBest p`.  Write
`G₁ = BilateralTrade.firstBest D₀ D₁` and `G₀ = BilateralTrade.firstBest D₁ D₀`, so
`firstBest r = r * G₁ + (1 - r) * G₀`.

* At `r = 1` the problem is bilateral trade with seller `D₀` and buyer `D₁`, and the posted price
  `m` gives `(1 - p) * G₁ ≤ secondBest 1` (`mul_firstBest_le_secondBest_one`).
* For `p ≤ r ≤ 1`, concavity of the second best in the share (`secondBest_interp`) gives
  `(1 - r) * secondBest p + (r - p) * secondBest 1 ≤ (1 - p) * secondBest r`, hence
  `(1 - r) * (1 - p) * G₀ + (r * (1 - p) - p * (r - p)) * G₁ ≤ (1 - p) * secondBest r`.
* With `s = √(1 - r)` and `c = 2 * s / (1 + s)`, the identity
  `(1 - c) * r * (1 - p) - p * (r - p) = (p - (1 - s)) ^ 2` shows
  `c * r * (1 - p) ≤ r * (1 - p) - p * (r - p)` (`lowerRatio_mul_le`), and `c ≤ 1`; so
  `c * firstBest r ≤ secondBest r` (`lowerRatio_mul_le_of_interp`,
  `lowerRatio_mul_firstBest_le_secondBest_of_le`).
* For `r ≤ p` exchange the partners (`secondBest_relabel`, `firstBest_relabel`), which replaces
  `r`, `p` by `1 - r`, `1 - p`.
* `x ↦ 2 * √(1 - x) / (1 + √(1 - x))` is nonincreasing, and `r, 1 - r ≤ R`.

## Main definitions

* `TwoPartner.lowerRatio x = 2 * √(1 - x) / (1 + √(1 - x))`.

## Main statements

* `TwoPartner.mul_gains_postedRule_mem_feasibleGains`: a posted price for partner `0`'s share is
  feasible at every share.
* `TwoPartner.mul_firstBest_le_secondBest_of_cdf_eq`,
  `TwoPartner.mul_firstBest_swap_le_secondBest_of_cdf_eq`: at every share, the posted price at a
  common quantile with share `p` secures the fraction `1 - p` of the first-best gains from
  partner `0` selling, and the fraction `p` of those from partner `1` selling.
* `TwoPartner.lowerRatio_mul_firstBest_le_secondBest`: the uniform bound.
* `TwoPartner.sqrt_two_mul_firstBest_le_secondBest`: the bound at equal shares.
-/

open Set

namespace Auctions

namespace TwoPartner

variable {r p m : ℝ} {D₀ D₁ : ValueDistribution}

/-! ### Posted prices -/

/-- Selling partner `0`'s share `r` to partner `1` at the unit price `q` when
`θ 0 ≤ q ≤ θ 1` is feasible at every share `r ∈ [0, 1]`: its gains, `r` times the gains of the
posted price `q` in bilateral trade with seller `D₀` and buyer `D₁`, are attained by a Bayesian
incentive compatible, interim individually rational, ex post budget balanced dissolution
mechanism (the two-lot mechanism of the posted price and of no trade). -/
theorem mul_gains_postedRule_mem_feasibleGains (hr : r ∈ Icc (0 : ℝ) 1) (q : ℝ) :
    r * BilateralTrade.gains D₀ D₁ (BilateralTrade.postedRule q) ∈ feasibleGains r D₀ D₁ := by
  have h := add_mem_feasibleGains hr (BilateralTrade.gains_postedRule_mem_feasibleGains D₀ D₁ q)
    (BilateralTrade.zero_mem_feasibleGains D₁ D₀)
  simpa using h

/-- At a common quantile `m` (`D₁.cdf m = p`, `D₀.cdf m = 1 - p`), the posted price `m` for
partner `0` selling to partner `1` secures the fraction `1 - p` of the first-best gains in that
direction; with `r = 1` this bounds the second best of the partnership. -/
theorem mul_firstBest_le_secondBest_one (h₁ : D₁.cdf m = p) (h₀ : D₀.cdf m = 1 - p) :
    (1 - p) * BilateralTrade.firstBest D₀ D₁ ≤ secondBest 1 D₀ D₁ := by
  rw [secondBest_one]
  exact BilateralTrade.mul_firstBest_le_secondBest_of_cdf (p := m)
    (by linarith [D₁.cdf_le_one m]) h₀.ge (by rw [h₁])

/-- At a common quantile `m` (`D₁.cdf m = p`, `D₀.cdf m = 1 - p`), the posted price `m` for
partner `1` selling to partner `0` secures the fraction `p` of the first-best gains in that
direction; with `r = 0` this bounds the second best of the partnership. -/
theorem mul_firstBest_le_secondBest_zero (h₁ : D₁.cdf m = p) (h₀ : D₀.cdf m = 1 - p) :
    p * BilateralTrade.firstBest D₁ D₀ ≤ secondBest 0 D₀ D₁ := by
  rw [secondBest_zero]
  exact BilateralTrade.mul_firstBest_le_secondBest_of_cdf (p := m)
    (h₁ ▸ D₁.cdf_nonneg m) h₁.ge (by rw [h₀]; linarith)

/-- At a common quantile `m` (`D₁.cdf m = p`, `D₀.cdf m = 1 - p`) and at every share
`r ∈ [0, 1]`, selling partner `0`'s share to partner `1` at the price `m` secures the fraction
`1 - p` of the first-best gains in that direction, `r * BilateralTrade.firstBest D₀ D₁`. -/
theorem mul_firstBest_le_secondBest_of_cdf_eq (hr : r ∈ Icc (0 : ℝ) 1) (h₁ : D₁.cdf m = p)
    (h₀ : D₀.cdf m = 1 - p) :
    (1 - p) * (r * BilateralTrade.firstBest D₀ D₁) ≤ secondBest r D₀ D₁ := by
  have h := BilateralTrade.mul_firstBest_le_gains_postedRule (S := D₀) (B := D₁) (p := m)
    (c := 1 - p) (by linarith [D₁.cdf_le_one m]) h₀.ge (by rw [h₁])
  have h' := mul_le_mul_of_nonneg_left h hr.1
  have h'' : r * BilateralTrade.gains D₀ D₁ (BilateralTrade.postedRule m) ≤ secondBest r D₀ D₁ :=
    le_csSup (bddAbove_feasibleGains D₀ D₁ hr) (mul_gains_postedRule_mem_feasibleGains hr m)
  calc (1 - p) * (r * BilateralTrade.firstBest D₀ D₁)
      = r * ((1 - p) * BilateralTrade.firstBest D₀ D₁) := by ring
    _ ≤ secondBest r D₀ D₁ := h'.trans h''

/-- At a common quantile `m` (`D₁.cdf m = p`, `D₀.cdf m = 1 - p`) and at every share
`r ∈ [0, 1]`, selling partner `1`'s share to partner `0` at the price `m` secures the fraction
`p` of the first-best gains in that direction, `(1 - r) * BilateralTrade.firstBest D₁ D₀`. -/
theorem mul_firstBest_swap_le_secondBest_of_cdf_eq (hr : r ∈ Icc (0 : ℝ) 1) (h₁ : D₁.cdf m = p)
    (h₀ : D₀.cdf m = 1 - p) :
    p * ((1 - r) * BilateralTrade.firstBest D₁ D₀) ≤ secondBest r D₀ D₁ := by
  have h := mul_firstBest_le_secondBest_of_cdf_eq (D₀ := D₁) (D₁ := D₀) (r := 1 - r)
    (p := 1 - p) (m := m) ⟨by linarith [hr.2], by linarith [hr.1]⟩ h₀ (by rw [h₁]; ring)
  rw [secondBest_relabel] at h
  simpa using h

/-! ### The constant -/

/-- The constant of the uniform bound, as a function of the larger share:
`lowerRatio x = 2 * √(1 - x) / (1 + √(1 - x))`. -/
noncomputable def lowerRatio (x : ℝ) : ℝ :=
  2 * √(1 - x) / (1 + √(1 - x))

theorem lowerRatio_nonneg (x : ℝ) : 0 ≤ lowerRatio x :=
  div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    (add_nonneg zero_le_one (Real.sqrt_nonneg _))

/-- Proof sketch.  With `s = √(1 - x)`, `s ≤ 1` because `1 - x ≤ 1` (`Real.sqrt_le_one` or
`Real.sqrt_le_sqrt` and `Real.sqrt_one`); then `div_le_one (by positivity)` reduces the claim to
`2 * s ≤ 1 + s`. -/
theorem lowerRatio_le_one {x : ℝ} (hx : 0 ≤ x) : lowerRatio x ≤ 1 := by
  have hs : √(1 - x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hs0 := Real.sqrt_nonneg (1 - x)
  unfold lowerRatio
  rw [div_le_one (by positivity)]
  linarith

/-- The constant is nonincreasing in the share.

Proof sketch.  For `x ≤ y`, `s = √(1 - y) ≤ t = √(1 - x)` by `Real.sqrt_le_sqrt`, both
nonnegative.  `div_le_div_iff₀` (positive denominators `1 + s`, `1 + t`) reduces
`2 * s / (1 + s) ≤ 2 * t / (1 + t)` to `2 * s * (1 + t) ≤ 2 * t * (1 + s)`, that is `s ≤ t`. -/
theorem lowerRatio_anti : Antitone lowerRatio := by
  intro x y hxy
  have hst : √(1 - y) ≤ √(1 - x) := Real.sqrt_le_sqrt (by linarith)
  have hs := Real.sqrt_nonneg (1 - y)
  have ht := Real.sqrt_nonneg (1 - x)
  unfold lowerRatio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The algebraic core of the bound: for `r ∈ [0, 1]` and every `p`,
`lowerRatio r * (r * (1 - p)) ≤ r * (1 - p) - p * (r - p)`.

Proof sketch.  Let `s = √(1 - r)`, so `0 ≤ s` and `s ^ 2 = 1 - r` (`Real.sq_sqrt`,
`sub_nonneg.2 hr.2`), that is `r = (1 - s) * (1 + s)`.  Then
`lowerRatio r * r = 2 * s * (1 - s)` (`div_mul_eq_mul_div`, `div_eq_iff`, `1 + s ≠ 0`), and
`r * (1 - p) - p * (r - p) - 2 * s * (1 - s) * (1 - p) = (p - (1 - s)) ^ 2 ≥ 0`
(`nlinarith [sq_nonneg (p - (1 - s))]` after substituting `r = 1 - s ^ 2`). -/
theorem lowerRatio_mul_le (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    lowerRatio r * (r * (1 - p)) ≤ r * (1 - p) - p * (r - p) := by
  set s := √(1 - r) with hs_def
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.2 hr.2)
  have hrs : r = (1 - s) * (1 + s) := by nlinarith
  have hc : lowerRatio r * r = 2 * s * (1 - s) := by
    unfold lowerRatio
    rw [← hs_def, div_mul_eq_mul_div, div_eq_iff (by positivity), hrs]
    ring
  have : lowerRatio r * (r * (1 - p)) = 2 * s * (1 - s) * (1 - p) := by
    rw [← hc]; ring
  rw [this, hrs]
  nlinarith [sq_nonneg (p - (1 - s))]

/-- At equal shares the constant is `2 * √2 - 2`.

Proof sketch.  Let `s = √(1 / 2)`; then `√2 = 2 * s` (`Real.sqrt_eq_iff_mul_self_eq` or
`Real.sqrt_eq_iff_sq_eq`: `(2 * s) ^ 2 = 4 * (1 / 2) = 2`, `0 ≤ 2 * s`).  Unfold `lowerRatio`
(`norm_num` turns `1 - 1 / 2` into `1 / 2`), `div_eq_iff` with `1 + s ≠ 0`, and
`(2 * (2 * s) - 2) * (1 + s) = 2 * s + 4 * s ^ 2 - 2 = 2 * s` by `s ^ 2 = 1 / 2`
(`Real.sq_sqrt`); `nlinarith` or `linear_combination`. -/
theorem lowerRatio_half : lowerRatio (1 / 2) = 2 * √2 - 2 := by
  have hs : 0 ≤ √(1 / 2 : ℝ) := Real.sqrt_nonneg _
  have hs2 : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h2 : √2 = 2 * √(1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith
  unfold lowerRatio
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h2, div_eq_iff (by positivity)]
  nlinarith

/-! ### The bound -/

/-- The arithmetic of the bound.  Let `r ∈ [0, 1]`, `p ≤ r`, `p < 1` and `G₀, G₁ ≥ 0`.  If
`(1 - p) * G₁ ≤ T₁` and
`(1 - r) * (p * G₁ + (1 - p) * G₀) + (r - p) * T₁ ≤ (1 - p) * T`, then
`lowerRatio r * (r * G₁ + (1 - r) * G₀) ≤ T`.

Here `G₁`, `G₀` stand for the two bilateral first bests, `T₁` for the second best at share `1`
and `T` for the second best at share `r`. -/
theorem lowerRatio_mul_le_of_interp {G₀ G₁ T T₁ : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hpr : p ≤ r)
    (hp : p < 1) (hG₀ : 0 ≤ G₀) (hG₁ : 0 ≤ G₁) (h₁ : (1 - p) * G₁ ≤ T₁)
    (h : (1 - r) * (p * G₁ + (1 - p) * G₀) + (r - p) * T₁ ≤ (1 - p) * T) :
    lowerRatio r * (r * G₁ + (1 - r) * G₀) ≤ T := by
  have hc := mul_le_mul_of_nonneg_right (lowerRatio_mul_le hr p) hG₁
  have hc1 := mul_le_mul_of_nonneg_right (lowerRatio_le_one hr.1)
    (mul_nonneg (mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 hp.le)) hG₀)
  have h2 := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hpr)
  have key : (1 - p) * (lowerRatio r * (r * G₁ + (1 - r) * G₀)) ≤ (1 - p) * T := by
    linarith
  exact le_of_mul_le_mul_left key (sub_pos.2 hp)

/-- The bound on one side of an efficient share: if `D₁.cdf m = p`, `D₀.cdf m = 1 - p` and
`p ≤ r ≤ 1`, then `lowerRatio r * firstBest r D₀ D₁ ≤ secondBest r D₀ D₁`. -/
theorem lowerRatio_mul_firstBest_le_secondBest_of_le (h₁ : D₁.cdf m = p)
    (h₀ : D₀.cdf m = 1 - p) (hpr : p ≤ r) (hr : r ≤ 1) :
    lowerRatio r * firstBest r D₀ D₁ ≤ secondBest r D₀ D₁ := by
  have hp : p ∈ Icc (0 : ℝ) 1 := ⟨h₁ ▸ D₁.cdf_nonneg m, h₁ ▸ D₁.cdf_le_one m⟩
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hpr, hr⟩
  rcases hpr.eq_or_lt with heq | hlt
  · rw [← heq, secondBest_eq_firstBest_of_cdf_eq h₁ h₀]
    exact mul_le_of_le_one_left (firstBest_nonneg D₀ D₁ hp) (lowerRatio_le_one hp.1)
  · have hint := secondBest_interp D₀ D₁ hp ⟨zero_le_one, le_rfl⟩ hpr hr
    rw [secondBest_eq_firstBest_of_cdf_eq h₁ h₀, firstBest_eq] at hint
    rw [firstBest_eq]
    exact lowerRatio_mul_le_of_interp hr' hpr (hlt.trans_le hr)
      (BilateralTrade.firstBest_nonneg D₁ D₀) (BilateralTrade.firstBest_nonneg D₀ D₁)
      (mul_firstBest_le_secondBest_one h₁ h₀) hint

/-- The uniform bound with the constant written as `lowerRatio (max r (1 - r))`. -/
theorem lowerRatio_max_mul_firstBest_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1) :
    lowerRatio (max r (1 - r)) * firstBest r D₀ D₁ ≤ secondBest r D₀ D₁ := by
  obtain ⟨m, p, -, h₁, h₀, -⟩ := exists_efficientShare D₀ D₁
  have hFB := firstBest_nonneg D₀ D₁ hr
  rcases le_total p r with hpr | hrp
  · exact (mul_le_mul_of_nonneg_right (lowerRatio_anti (le_max_left _ _)) hFB).trans
      (lowerRatio_mul_firstBest_le_secondBest_of_le h₁ h₀ hpr hr.2)
  · have h := lowerRatio_mul_firstBest_le_secondBest_of_le (D₀ := D₁) (D₁ := D₀) (r := 1 - r)
      (p := 1 - p) (m := m) h₀ (by rw [h₁]; ring) (by linarith) (by linarith [hr.1])
    rw [firstBest_relabel, secondBest_relabel] at h
    exact (mul_le_mul_of_nonneg_right (lowerRatio_anti (le_max_right _ _)) hFB).trans h

/-- **Headline.**  For every share `r ∈ [0, 1]` of partner `0` and every pair of value
distributions `D₀`, `D₁`, with `R = max r (1 - r)` the larger share, the second-best gains of
dissolving the partnership are at least `2 * √(1 - R) / (1 + √(1 - R))` times the first-best
gains.  No lower bound for bilateral trade is assumed. -/
theorem lowerRatio_mul_firstBest_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1) :
    2 * √(1 - max r (1 - r)) / (1 + √(1 - max r (1 - r))) * firstBest r D₀ D₁ ≤
      secondBest r D₀ D₁ :=
  lowerRatio_max_mul_firstBest_le_secondBest hr

variable (D₀ D₁) in
/-- **Headline.**  With equal shares, for every pair of value distributions `D₀`, `D₁`, the
second-best gains of dissolving the partnership are at least `2 * √2 - 2` times the first-best
gains. -/
theorem sqrt_two_mul_firstBest_le_secondBest :
    (2 * √2 - 2) * firstBest (1 / 2) D₀ D₁ ≤ secondBest (1 / 2) D₀ D₁ := by
  have h := lowerRatio_max_mul_firstBest_le_secondBest (D₀ := D₀) (D₁ := D₁) (r := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  rwa [show max (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num, lowerRatio_half] at h

/-- Sanity check: `lowerRatio 0 = 1` and `lowerRatio 1 = 0`.  The second is the constant of the
one-owner case `R = 1`, where the bound says only that the second best is nonnegative; the first
is not the constant of any share, since the larger share is at least `1 / 2`. -/
example : lowerRatio 0 = 1 := by
  norm_num [lowerRatio]

example : lowerRatio 1 = 0 := by
  norm_num [lowerRatio]

/-- Sanity check: the headline's constant is `lowerRatio` at the larger share. -/
example (r : ℝ) :
    2 * √(1 - max r (1 - r)) / (1 + √(1 - max r (1 - r))) = lowerRatio (max r (1 - r)) :=
  rfl

end TwoPartner

end Auctions
