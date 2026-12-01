/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Ratio
import Auctions.Partnership.Law.SurplusSlater
import Auctions.Partnership.Sharp.CoarseRent

/-!
# From laws with finite support to all value laws

A value law (`Auctions.ValueLaw`) is a probability law on `ℝ` that gives mass one to a bounded
interval `[lo, hi]`; the interval is part of the data and may be larger than the support, and the
mechanisms behind `LawTwoPartner.secondBest` are incentive compatible and individually rational
at every value of the two intervals.

Fix a share `r ∈ (0, 1)` and a constant `c ≥ 0`.  If `c * firstBest ≤ secondBest` holds for all
pairs of value laws with finite support, it holds for all pairs of value laws.

The proof rounds valuations down to a grid of width `w = 1 / (N + 1)`
(`Auctions.Partnership.Sharp.Cells`).  The coarsened laws live on the same intervals and have
finite support.  A feasible mechanism for the coarsened laws has a measurable rule with monotone
interim slopes and nonnegative surplus (`exists_surplus_nonneg_of_mem_feasibleGains`); applied
to the rounded profile it is a rule for the given laws with monotone interim slopes, gains
lower by at most `w` and surplus at least `-7 w` (`Auctions.Partnership.Sharp.CoarseRent`), so
its gains are at most the second best plus a constant times `w`
(`exists_const_sub_le_secondBest`).  The first best falls by at most `w` under rounding
(`firstBest_le_firstBest_coarsen_add`).  Letting `N → ∞` gives the claim.

## Main statements

* `LawTwoPartner.exists_secondBest_coarsen_le`: the second best of the coarsened laws is at most
  the second best of the laws plus `C / (N + 1)`, with `C` independent of `N`.
* `LawTwoPartner.mul_firstBest_le_secondBest_of_forall_finiteSupport_of_mem_Ioo`: the reduction
  for a share `r ∈ (0, 1)`.
* `LawTwoPartner.mul_firstBest_le_secondBest_of_forall_finiteSupport`: the reduction at equal
  shares.
-/

open MeasureTheory Function Set Filter Topology

namespace Auctions

/-- A real number that is at most `y + K / (N + 1)` for every `N : ℕ` is at most `y`.

Proof sketch.  `fun N : ℕ => y + K / ((N : ℝ) + 1)` tends to `y`: write
`K / ((N : ℝ) + 1) = K * (1 / ((N : ℝ) + 1))` (`mul_one_div`) and use
`tendsto_one_div_add_atTop_nhds_zero_nat`, `Tendsto.const_mul`, `Tendsto.const_add` (`mul_zero`,
`add_zero`).  Conclude with `ge_of_tendsto'`. -/
theorem le_of_forall_nat_le_add_div {x y K : ℝ} (h : ∀ N : ℕ, x ≤ y + K / ((N : ℝ) + 1)) :
    x ≤ y := by
  have ht : Tendsto (fun N : ℕ => y + K / ((N : ℝ) + 1)) atTop (𝓝 y) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K).const_add y
    simp only [mul_zero, add_zero, mul_one_div] at h1
    exact h1
  exact ge_of_tendsto' ht h

namespace LawTwoPartner

variable (r : ℝ) (L₀ L₁ : ValueLaw)

variable {r} in
/-- Let `C` be a constant such that every measurable rule for `L₀`, `L₁` with monotone interim
slopes and surplus at least `-δ` has gains at most the second best plus `C * δ`.  Then every
feasible gain for the coarsened laws of width `1 / (N + 1)` is at most the second best of
`L₀`, `L₁` plus `(1 + 7 * C) / (N + 1)`.

Proof sketch.  `exists_surplus_nonneg_of_mem_feasibleGains r (L₀.coarsen N) (L₁.coarsen N) hg`
gives a measurable `y` with monotone interim slopes, `0 ≤ surplus` and gains `g` for the
coarsened laws.  Let `z := coarseRule L₀ L₁ N y`: it is measurable (`measurable_coarseRule`),
has monotone interim slopes (`isInterimMonotone_coarseRule`) and
`-(7 / (N + 1)) ≤ surplus r L₀ L₁ z` (`surplus_coarseRule_ge`).  So `hC z _ _ (7 / (N + 1))`
(`positivity`) gives `gains r L₀ L₁ z - C * (7 / (N + 1)) ≤ secondBest r L₀ L₁`, and
`g ≤ gains r L₀ L₁ z + 1 / (N + 1)` by `abs_gains_coarseRule_sub_le` (`abs_le`).  Finish with
`(1 + 7 * C) / (N + 1) = 1 / (N + 1) + C * (7 / (N + 1))` (`ring`) and `linarith`. -/
theorem le_secondBest_add_of_mem_feasibleGains_coarsen (hr : r ∈ Icc (0 : ℝ) 1) {C : ℝ}
    (hC : ∀ y, Measurable y → IsInterimMonotone r L₀ L₁ y → ∀ δ : ℝ, 0 ≤ δ →
      -δ ≤ surplus r L₀ L₁ y → gains r L₀ L₁ y - C * δ ≤ secondBest r L₀ L₁)
    (N : ℕ) {g : ℝ} (hg : g ∈ feasibleGains r (L₀.coarsen N) (L₁.coarsen N)) :
    g ≤ secondBest r L₀ L₁ + (1 + 7 * C) / ((N : ℝ) + 1) := by
  obtain ⟨y, hy, hm, hs, hgy⟩ :=
    exists_surplus_nonneg_of_mem_feasibleGains r (L₀.coarsen N) (L₁.coarsen N) hg
  have hz := measurable_coarseRule L₀ L₁ N hy
  have hmz := isInterimMonotone_coarseRule (r := r) L₀ L₁ N hy hm
  have hsz := surplus_coarseRule_ge L₀ L₁ N hr hy hm
  have hδ : (0 : ℝ) ≤ 7 / ((N : ℝ) + 1) := by positivity
  have h1 := hC _ hz hmz _ hδ (by linarith)
  have h2 := (abs_le.1 (abs_gains_coarseRule_sub_le L₀ L₁ N hr hy)).1
  have e : (1 + 7 * C) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) + C * (7 / ((N : ℝ) + 1)) := by
    ring
  rw [e]
  linarith

/-- For `r ∈ (0, 1)` and value laws `L₀`, `L₁` there is a constant `C ≥ 0` such that, for every
`N`, the second best of the laws coarsened to the grid of width `1 / (N + 1)` is at most the
second best of `L₀`, `L₁` plus `C / (N + 1)`. -/
theorem exists_secondBest_coarsen_le (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      secondBest r (L₀.coarsen N) (L₁.coarsen N) ≤
        secondBest r L₀ L₁ + C / ((N : ℝ) + 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_const_sub_le_secondBest r L₀ L₁ hr
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  refine ⟨1 + 7 * C, by positivity, fun N => ?_⟩
  exact csSup_le (feasibleGains_nonempty _ _ hr') fun g hg =>
    le_secondBest_add_of_mem_feasibleGains_coarsen L₀ L₁ hr' hC N hg

variable {r} in
/-- **Headline.**  Let `r ∈ (0, 1)` and `c ≥ 0`.  If `c * firstBest r L₀ L₁ ≤ secondBest r L₀ L₁`
for all pairs of value laws with finite support, the same inequality holds for all pairs of value
laws.  A value law is a probability law on `ℝ` that gives mass one to a bounded interval, which
is part of the data; the mechanisms behind the second best satisfy the incentive and
participation constraints at every value of the two intervals. -/
theorem mul_firstBest_le_secondBest_of_forall_finiteSupport_of_mem_Ioo {c : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hc : 0 ≤ c)
    (h : ∀ L₀ L₁ : ValueLaw, L₀.HasFiniteSupport → L₁.HasFiniteSupport →
      c * firstBest r L₀ L₁ ≤ secondBest r L₀ L₁) (L₀ L₁ : ValueLaw) :
    c * firstBest r L₀ L₁ ≤ secondBest r L₀ L₁ := by
  obtain ⟨C, -, hC⟩ := exists_secondBest_coarsen_le r L₀ L₁ hr
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  refine le_of_forall_nat_le_add_div (K := c + C) fun N => ?_
  have h1 := mul_le_mul_of_nonneg_left (firstBest_le_firstBest_coarsen_add L₀ L₁ N hr') hc
  have h2 := h (L₀.coarsen N) (L₁.coarsen N) (L₀.hasFiniteSupport_coarsen N)
    (L₁.hasFiniteSupport_coarsen N)
  have h3 := hC N
  have e : (c + C) / ((N : ℝ) + 1) = c * (1 / ((N : ℝ) + 1)) + C / ((N : ℝ) + 1) := by ring
  rw [e]
  linarith [mul_add c (firstBest r (L₀.coarsen N) (L₁.coarsen N)) (1 / ((N : ℝ) + 1))]

/-- **Headline.**  Equal shares.  Let `c ∈ [0, 1]`.  If
`c * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁` for all pairs of value laws with finite
support, the same inequality holds for all pairs of value laws.  A value law is a probability
law on `ℝ` that gives mass one to a bounded interval, which is part of the data; the mechanisms
behind the second best satisfy the incentive and participation constraints at every value of the
two intervals. -/
theorem mul_firstBest_le_secondBest_of_forall_finiteSupport {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1)
    (h : ∀ L₀ L₁ : ValueLaw, L₀.HasFiniteSupport → L₁.HasFiniteSupport →
      c * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁) (L₀ L₁ : ValueLaw) :
    c * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁ :=
  mul_firstBest_le_secondBest_of_forall_finiteSupport_of_mem_Ioo
    ⟨by norm_num, by norm_num⟩ hc.1 h L₀ L₁

/-! ### Sanity checks -/

/-- Sanity check: a bound for all pairs of laws with finite support at equal shares is a lower
bound for the worst-case ratio `rho (1 / 2)`. -/
example {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (h : ∀ L₀ L₁ : ValueLaw, L₀.HasFiniteSupport → L₁.HasFiniteSupport →
      c * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁) : c ≤ rho (1 / 2) :=
  le_rho (mul_firstBest_le_secondBest_of_forall_finiteSupport hc h)

/-- Sanity check: with `c = 0` the hypothesis holds (the second best is nonnegative) and the
conclusion is `0 ≤ secondBest`. -/
example : (0 : ℝ) * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁ :=
  mul_firstBest_le_secondBest_of_forall_finiteSupport ⟨le_rfl, zero_le_one⟩
    (fun M₀ M₁ _ _ => by
      rw [zero_mul]
      exact secondBest_nonneg M₀ M₁ ⟨by norm_num, by norm_num⟩) L₀ L₁

/-- Sanity check: the hypothesis of the reduction applies to the coarsened laws. -/
example (N : ℕ) : (L₀.coarsen N).HasFiniteSupport ∧ (L₁.coarsen N).HasFiniteSupport :=
  ⟨L₀.hasFiniteSupport_coarsen N, L₁.hasFiniteSupport_coarsen N⟩

end LawTwoPartner

end Auctions
