/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.FirstBest
import Auctions.Partnership.Law.Density
import Auctions.Partnership.Law.UniformBound

/-!
# The worst-case ratio of second-best to first-best gains

For a share `r` of partner `0`, `LawTwoPartner.rho r` is the infimum, over all pairs of value
laws `(L₀, L₁)` with positive first best at the share `r`, of
`secondBest r L₀ L₁ / firstBest r L₀ L₁`.  The pairs range over all `ValueLaw`s: arbitrary
probability laws on compact intervals, atoms allowed.

The set of ratios is nonempty for every `r` (`ratioSet_nonempty`), and for `r ∈ [0, 1]` every
ratio lies in `[0, 1]` (`ratio_nonneg`, `ratio_le_one`), so the infimum is that of a nonempty set
of real numbers bounded below.  Equivalently, for `r ∈ [0, 1]`, `rho r` is the largest constant
`c` with `c * firstBest r L₀ L₁ ≤ secondBest r L₀ L₁` for all pairs (`le_rho_iff`).

The second best is that of `Auctions.Partnership.Law.Basic`: the incentive and participation
constraints are imposed on the whole interval `[Lᵢ.lo, Lᵢ.hi]` of each law, which contains the
support, and the interval is part of the data of a `ValueLaw`.  A mechanism satisfying the
constraints on the intervals satisfies them on the supports, so every lower bound for `rho r`
is also a lower bound for the worst-case ratio with the constraints imposed on the supports
only.  `rho r` is meaningful for `r ∈ [0, 1]`, and the bounds are stated there; for other `r`
the status quo is not a mechanism, and nothing is claimed about the value of `rho r` beyond
`rho_one_sub`.

## Main definitions

* `LawTwoPartner.ratioSet r`, `LawTwoPartner.rho r`.

## Main statements

* `LawTwoPartner.lowerRatio_le_rho`: `lowerRatio (max r (1 - r)) ≤ rho r` for `r ∈ [0, 1]`.
* `LawTwoPartner.sqrt_two_le_rho_half`: `2 * √2 - 2 ≤ rho (1 / 2)`.
* `LawTwoPartner.rho_le_one`: `rho r ≤ 1` for `r ∈ [0, 1]`.
* `LawTwoPartner.rho_one_sub`: `rho (1 - r) = rho r`.
* `LawTwoPartner.min_rho_le_rho_mix`: `rho` is quasi-concave on `[0, 1]`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

open TwoPartner (lowerRatio)

variable {r : ℝ}

/-- The ratios of second-best to first-best gains at the share `r`, over the pairs of value laws
whose first best at the share `r` is positive.  The second best is `LawTwoPartner.secondBest`,
with the constraints on the whole interval of each law. -/
def ratioSet (r : ℝ) : Set ℝ :=
  {x | ∃ L₀ L₁ : ValueLaw,
    0 < firstBest r L₀ L₁ ∧ secondBest r L₀ L₁ / firstBest r L₀ L₁ = x}

/-- The worst-case ratio at the share `r`: the infimum over pairs of value laws with positive
first best of `secondBest r L₀ L₁ / firstBest r L₀ L₁`.

The incentive and participation constraints behind `secondBest` are imposed on the whole
interval of each law (see `Auctions.Partnership.Law.Basic`), so every lower bound for `rho r` is
also a lower bound for the worst case with the constraints imposed on the supports only.

Meaningful for `r ∈ [0, 1]`; the bounds are stated there.  For `r` outside `[0, 1]` the set of
feasible gains and the set of ratios are not shown to be bounded, and nothing is claimed about
the value beyond `rho_one_sub`. -/
noncomputable def rho (r : ℝ) : ℝ :=
  sInf (ratioSet r)

/-! ### The set of ratios -/

/-- Some pair of laws has a positive first best at every share, so the set of ratios is
nonempty.

Proof sketch.  Take both laws uniform on `[0, 1]`:
`U := ValueDistribution.uniform 0 1 one_pos`, as `U.toValueLaw`.  By `firstBest_toValueLaw` and
`TwoPartner.firstBest_eq`,
`firstBest r U.toValueLaw U.toValueLaw =
  r * BilateralTrade.firstBest U U + (1 - r) * BilateralTrade.firstBest U U`, which equals
`BilateralTrade.firstBest U U` (`ring`), positive by `BilateralTrade.firstBest_pos_iff`
(`U.lo_lt_hi`).  The witness is `⟨_, U.toValueLaw, U.toValueLaw, h, rfl⟩`. -/
theorem ratioSet_nonempty (r : ℝ) : (ratioSet r).Nonempty := by
  set U := ValueDistribution.uniform 0 1 one_pos
  have hU : 0 < BilateralTrade.firstBest U U :=
    (BilateralTrade.firstBest_pos_iff U U).2 U.lo_lt_hi
  have h : 0 < firstBest r U.toValueLaw U.toValueLaw := by
    rw [firstBest_toValueLaw, TwoPartner.firstBest_eq]
    convert hU using 1
    ring
  exact ⟨_, U.toValueLaw, U.toValueLaw, h, rfl⟩

theorem ratio_nonneg (hr : r ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ ratioSet r) : 0 ≤ x := by
  obtain ⟨L₀, L₁, h, rfl⟩ := hx
  exact div_nonneg (secondBest_nonneg L₀ L₁ hr) h.le

theorem ratio_le_one (hr : r ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ ratioSet r) : x ≤ 1 := by
  obtain ⟨L₀, L₁, h, rfl⟩ := hx
  exact (div_le_one h).2 (secondBest_le_firstBest L₀ L₁ hr)

/-- For `r ∈ [0, 1]` the set of ratios is bounded below, by `0`. -/
theorem bddBelow_ratioSet (hr : r ∈ Icc (0 : ℝ) 1) : BddBelow (ratioSet r) :=
  ⟨0, fun _ hx => ratio_nonneg hr hx⟩

/-- Exchanging the partners: the ratios at the share `1 - r` are the ratios at the share `r`. -/
theorem ratioSet_one_sub (r : ℝ) : ratioSet (1 - r) = ratioSet r := by
  ext x
  constructor
  · rintro ⟨L₀, L₁, h, rfl⟩
    exact ⟨L₁, L₀, by rwa [firstBest_relabel] at h, by rw [firstBest_relabel, secondBest_relabel]⟩
  · rintro ⟨L₀, L₁, h, rfl⟩
    exact ⟨L₁, L₀, by rwa [firstBest_relabel], by rw [firstBest_relabel, secondBest_relabel]⟩

/-! ### The worst-case ratio as the best constant -/

theorem rho_nonneg (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ rho r :=
  le_csInf (ratioSet_nonempty r) fun _ hx => ratio_nonneg hr hx

/-- For `r ∈ [0, 1]` the worst-case ratio is at most the ratio of every pair of laws with
positive first best. -/
theorem rho_le_ratio (hr : r ∈ Icc (0 : ℝ) 1) (L₀ L₁ : ValueLaw) (h : 0 < firstBest r L₀ L₁) :
    rho r ≤ secondBest r L₀ L₁ / firstBest r L₀ L₁ :=
  csInf_le (bddBelow_ratioSet hr) ⟨L₀, L₁, h, rfl⟩

/-- For `r ∈ [0, 1]` and every pair of laws, the second best is at least `rho r` times the first
best (also when the first best is `0`). -/
theorem rho_mul_firstBest_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1) (L₀ L₁ : ValueLaw) :
    rho r * firstBest r L₀ L₁ ≤ secondBest r L₀ L₁ := by
  rcases (firstBest_nonneg L₀ L₁ hr).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact secondBest_nonneg L₀ L₁ hr
  · exact (le_div_iff₀ h).1 (rho_le_ratio hr L₀ L₁ h)

/-- A constant `c` with `c * firstBest ≤ secondBest` for all pairs of laws is at most the
worst-case ratio. -/
theorem le_rho {c : ℝ} (h : ∀ L₀ L₁ : ValueLaw, c * firstBest r L₀ L₁ ≤ secondBest r L₀ L₁) :
    c ≤ rho r :=
  le_csInf (ratioSet_nonempty r) (by
    rintro x ⟨L₀, L₁, hF, rfl⟩
    exact (le_div_iff₀ hF).2 (h L₀ L₁))

/-- For `r ∈ [0, 1]`, the worst-case ratio is the largest constant `c` with
`c * firstBest r L₀ L₁ ≤ secondBest r L₀ L₁` for all pairs of laws. -/
theorem le_rho_iff (hr : r ∈ Icc (0 : ℝ) 1) {c : ℝ} :
    c ≤ rho r ↔ ∀ L₀ L₁ : ValueLaw, c * firstBest r L₀ L₁ ≤ secondBest r L₀ L₁ :=
  ⟨fun h L₀ L₁ => (mul_le_mul_of_nonneg_right h (firstBest_nonneg L₀ L₁ hr)).trans
    (rho_mul_firstBest_le_secondBest hr L₀ L₁), le_rho⟩

/-! ### Bounds and shape -/

/-- **Headline.**  For every share `r ∈ [0, 1]`, the worst-case ratio of second-best to
first-best gains over all pairs of value laws is at least `lowerRatio (max r (1 - r))`, that is
`2 * √(1 - R) / (1 + √(1 - R))` with `R = max r (1 - r)`. -/
theorem lowerRatio_le_rho (hr : r ∈ Icc (0 : ℝ) 1) : lowerRatio (max r (1 - r)) ≤ rho r :=
  le_rho fun _ _ => lowerRatio_max_mul_firstBest_le_secondBest hr

/-- **Headline.**  With equal shares the worst-case ratio over all pairs of value laws is at
least `2 * √2 - 2`. -/
theorem sqrt_two_le_rho_half : 2 * √2 - 2 ≤ rho (1 / 2) :=
  le_rho fun L₀ L₁ => sqrt_two_mul_firstBest_le_secondBest L₀ L₁

/-- **Headline.**  For every share `r ∈ [0, 1]` the worst-case ratio is at most `1`. -/
theorem rho_le_one (hr : r ∈ Icc (0 : ℝ) 1) : rho r ≤ 1 := by
  obtain ⟨x, hx⟩ := ratioSet_nonempty r
  exact (csInf_le (bddBelow_ratioSet hr) hx).trans (ratio_le_one hr hx)

/-- **Headline.**  The worst-case ratio is symmetric in the two shares: `rho (1 - r) = rho r`,
for every real `r`. -/
theorem rho_one_sub (r : ℝ) : rho (1 - r) = rho r := by
  rw [rho, rho, ratioSet_one_sub]

/-- **Headline.**  The worst-case ratio is quasi-concave on `[0, 1]`: for `a`, `r'`, `r''` in
`[0, 1]`, `min (rho r') (rho r'') ≤ rho (a * r' + (1 - a) * r'')`.

Proof sketch.  By `le_rho` it suffices to show, for every pair of laws,
`min (rho r') (rho r'') * firstBest (a * r' + (1 - a) * r'') ≤ secondBest (a * r' + (1 - a) * r'')`.
With `τ := min (rho r') (rho r'')`: `τ * firstBest r' ≤ rho r' * firstBest r' ≤ secondBest r'`
(`min_le_left`, `mul_le_mul_of_nonneg_right` with `firstBest_nonneg`,
`rho_mul_firstBest_le_secondBest`), likewise at `r''`.  Rewrite the first best with
`firstBest_mix`, and conclude with `secondBest_mix_le` and `nlinarith` (multiply the two
inequalities by `a ≥ 0` and `1 - a ≥ 0`). -/
theorem min_rho_le_rho_mix {a r' r'' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1)
    (hr'' : r'' ∈ Icc (0 : ℝ) 1) :
    min (rho r') (rho r'') ≤ rho (a * r' + (1 - a) * r'') := by
  refine le_rho fun L₀ L₁ => ?_
  set τ := min (rho r') (rho r'')
  have h' : τ * firstBest r' L₀ L₁ ≤ secondBest r' L₀ L₁ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (firstBest_nonneg L₀ L₁ hr')).trans
      (rho_mul_firstBest_le_secondBest hr' L₀ L₁)
  have h'' : τ * firstBest r'' L₀ L₁ ≤ secondBest r'' L₀ L₁ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (firstBest_nonneg L₀ L₁ hr'')).trans
      (rho_mul_firstBest_le_secondBest hr'' L₀ L₁)
  have hmix := secondBest_mix_le L₀ L₁ ha hr' hr''
  rw [firstBest_mix]
  have ha0 : 0 ≤ a := ha.1
  have ha1 : 0 ≤ 1 - a := sub_nonneg.2 ha.2
  nlinarith [mul_le_mul_of_nonneg_left h' ha0, mul_le_mul_of_nonneg_left h'' ha1]

/-- For every share `r ∈ [0, 1]` the worst-case ratio is largest at equal shares.

Proof sketch.  `min_rho_le_rho_mix` with `a = 1 / 2`, `r' = r`, `r'' = 1 - r`; by `rho_one_sub`
and `min_self` the left side is `rho r`, and `1 / 2 * r + (1 - 1 / 2) * (1 - r) = 1 / 2`
(`ring`). -/
theorem rho_le_rho_half (hr : r ∈ Icc (0 : ℝ) 1) : rho r ≤ rho (1 / 2) := by
  have h := min_rho_le_rho_mix (a := 1 / 2) (r' := r) (r'' := 1 - r)
    ⟨by norm_num, by norm_num⟩ hr ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [rho_one_sub, min_self] at h
  convert h using 2
  ring

/-- Sanity check: the definition unfolds to an infimum of quotients, and a pair of laws with
positive first best contributes its quotient. -/
example (L₀ L₁ : ValueLaw) (h : 0 < firstBest r L₀ L₁) :
    secondBest r L₀ L₁ / firstBest r L₀ L₁ ∈ ratioSet r :=
  ⟨L₀, L₁, h, rfl⟩

/-- Sanity check: at equal shares the worst-case ratio lies between `2 * √2 - 2` and `1`. -/
example : 2 * √2 - 2 ≤ rho (1 / 2) ∧ rho (1 / 2) ≤ 1 :=
  ⟨sqrt_two_le_rho_half, rho_le_one ⟨by norm_num, by norm_num⟩⟩

end LawTwoPartner

end Auctions
