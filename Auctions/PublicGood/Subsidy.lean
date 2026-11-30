/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.PublicGood.MailathPostlewaite

/-!
# Per-capita subsidies: the Corollary of Mailath and Postlewaite, first part

A subsidy of `s` per agent, paid when the good is provided, turns the cost `C` of an economy
with `n` agents into `C - n * s` (Mailath and Postlewaite 1990, p. 358: "a total subsidy of
`n s(n)` implies a cost of provision for the `n`-agent economy of `C(n) - n s(n)`").  The first
part of their Corollary to Theorem 2 says: if the maximum provision probability `r*(n, s(n))`
does not converge to zero, then `lim sup (s(n) - (C(n) - ∑ i, v̲_i^n) / n) ≥ 0`: the subsidy
per agent must come arbitrarily close to the whole gap between the cost per agent and the
average lowest value, infinitely often.

Here the conclusion is stated without a `limsup`: for every `δ > 0`, frequently
`(C n - ∑ i, (F n i).lo) / n - δ < s n`.  This is equivalent to the printed inequality read
in the extended reals.  It implies the printed inequality for mathlib's real `limsup`, but is
not implied by it: that `limsup` is `0` by convention for sequences that are unbounded above
or tend to `-∞`, and the statement here avoids that convention.  Only condition (ii) of Theorem 2 is assumed (densities
at least `κ > 0`), for continuous densities; conditions (i), (iii) and (iv) are not.

The second part of the Corollary (the efficient rule can be implemented with a subsidy close
to that gap) is not formalized: it needs the sufficiency half of their Theorem 1.

## Main statements

* `tendsto_provisionProb_zero_of_subsidy`, `tendsto_maxProvisionProb_zero_of_subsidy`: if the
  subsidy stays below the gap by a margin `δ`, provision vanishes.
* `frequently_lt_subsidy_of_not_tendsto`: the Corollary, first part, in the printed direction.
-/

open MeasureTheory Filter Topology Set

namespace Auctions

namespace PublicGood

variable {F : ∀ n : ℕ, Fin n → ValueDistribution} {C s : ℕ → ℝ} {κ δ : ℝ}

/-- For large `n` the subsidised cost keeps a gap of `n * δ` over the sum of the lowest values
when the subsidy per agent stays `δ` below the gap per agent.

Proof sketch. `filter_upwards [h, eventually_gt_atTop 0]`; for `0 < n` multiply
`s n + δ ≤ (C n - ∑ i, (F n i).lo) / n` by `n` (`le_div_iff₀` with `Nat.cast_pos`) and
rearrange with `linarith`/`nlinarith`. -/
theorem eventually_sum_lo_add_le_sub_subsidy
    (h : ∀ᶠ n : ℕ in atTop, s n + δ ≤ (C n - ∑ i, (F n i).lo) / n) :
    ∀ᶠ n : ℕ in atTop, ∑ i, (F n i).lo + n * δ ≤ C n - n * s n := by
  filter_upwards [h, eventually_gt_atTop 0] with n hn hpos
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
  rw [le_div_iff₀ hn'] at hn
  linarith

/-- If the subsidy per agent stays below the gap between the cost per agent and the average
lowest value by a margin `δ > 0`, then along every sequence of incentive compatible,
individually rational mechanisms that cover the subsidised cost `C n - n * s n` the provision
probability tends to zero.  Densities are at least `κ > 0`.

Proof sketch. `tendsto_provisionProb_zero_of_le_pdf` with the cost `fun n => C n - n * s n`,
`ε = δ` and the gap of `eventually_sum_lo_add_le_sub_subsidy`. -/
theorem tendsto_provisionProb_zero_of_subsidy {M : ∀ n : ℕ, Mechanism (env (F n))}
    (hκ : 0 < κ) (hpdf : ∀ n i, ∀ v ∈ Icc (F n i).lo (F n i).hi, κ ≤ (F n i).pdf v)
    (hδ : 0 < δ) (h : ∀ᶠ n : ℕ in atTop, s n + δ ≤ (C n - ∑ i, (F n i).lo) / n)
    (hBIC : ∀ n, (M n).IsBIC) (hIR : ∀ n, (M n).IsIR)
    (hcost : ∀ n, CoversCost (M n) (C n - n * s n)) :
    Tendsto (fun n : ℕ => provisionProb (F n) (M n).alloc) atTop (𝓝 0) := by
  exact tendsto_provisionProb_zero_of_le_pdf hκ hpdf hδ
    (eventually_sum_lo_add_le_sub_subsidy h) hBIC hIR hcost

/-- The same for the maximum provision probability `r*(n, s(n))` with a subsidy `s n` per
agent.

Proof sketch. `tendsto_maxProvisionProb_zero_of_le_pdf` with the cost
`fun n => C n - n * s n`, `ε = δ` and `eventually_sum_lo_add_le_sub_subsidy`. -/
theorem tendsto_maxProvisionProb_zero_of_subsidy (hκ : 0 < κ)
    (hpdf : ∀ n i, ∀ v ∈ Icc (F n i).lo (F n i).hi, κ ≤ (F n i).pdf v) (hδ : 0 < δ)
    (h : ∀ᶠ n : ℕ in atTop, s n + δ ≤ (C n - ∑ i, (F n i).lo) / n) :
    Tendsto (fun n : ℕ => maxProvisionProb (F n) (C n - n * s n)) atTop (𝓝 0) := by
  exact tendsto_maxProvisionProb_zero_of_le_pdf hκ hpdf hδ
    (eventually_sum_lo_add_le_sub_subsidy h)

/-- **Headline.** The Corollary to Theorem 2 of Mailath and Postlewaite (1990, p. 358), first
part, for continuous densities bounded below by `κ > 0`.  Let `s n` be a subsidy per agent in
the `n`-agent economy, so that mechanisms must cover the cost `C n - n * s n`.  If the maximum
provision probability `r*(n, s n)` does not converge to zero, then for every `δ > 0` the
subsidy exceeds `(C n - ∑ i, (F n i).lo) / n - δ` for infinitely many `n`: this is
`lim sup (s n - (C n - ∑ i, (F n i).lo) / n) ≥ 0`, stated without a `limsup`.

Conditions (i), (iii) and (iv) of Theorem 2 are not assumed.  The second part of the Corollary
is not covered.

Proof sketch. By contradiction: `Filter.not_frequently` and `not_lt` give
`∀ᶠ n, s n ≤ (C n - ∑ i, (F n i).lo) / n - δ`, hence (`Filter.Eventually.mono`, `linarith`)
the hypothesis of `tendsto_maxProvisionProb_zero_of_subsidy`, which contradicts `h`. -/
theorem frequently_lt_subsidy_of_not_tendsto (hκ : 0 < κ)
    (hpdf : ∀ n i, ∀ v ∈ Icc (F n i).lo (F n i).hi, κ ≤ (F n i).pdf v)
    (h : ¬ Tendsto (fun n : ℕ => maxProvisionProb (F n) (C n - n * s n)) atTop (𝓝 0)) :
    ∀ δ > 0, ∃ᶠ n : ℕ in atTop, (C n - ∑ i, (F n i).lo) / n - δ < s n := by
  intro δ hδ
  by_contra hfr
  rw [Filter.not_frequently] at hfr
  have h' : ∀ᶠ n : ℕ in atTop, s n + δ / 2 ≤ (C n - ∑ i, (F n i).lo) / n :=
    hfr.mono fun n hn => by rw [not_lt] at hn; linarith
  exact h (tendsto_maxProvisionProb_zero_of_subsidy hκ hpdf (half_pos hδ) h')

end PublicGood

end Auctions
