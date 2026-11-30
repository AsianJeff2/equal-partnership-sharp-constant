/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.DensityBound
import Auctions.PublicGood.Constant
import Auctions.PublicGood.Limit

/-!
# Theorem 2 of Mailath and Postlewaite, first part, as printed

Theorem 2 of Mailath and Postlewaite (1990, p. 357) considers a sequence of economies
`{C(n), F^n}`, the `n`-th with `n` agents whose values are independent with distribution
functions `F_1^n, ..., F_n^n`, under the conditions, for all `i` and `n`,

* (i) the virtual value `v - (1 - F v) / f v` is strictly increasing;
* (ii) there is `κ > 0` with `f_i^n > κ`;
* (iii) there is `v*` with `v̄_i^n < v*`;
* (iv) there is `ε > 0` with `∑ j, v̲_j^n + n ε < C(n)`.

Its first part says that `r(n)`, the supremum of the probability of provision over the
incentive compatible, individually rational, ex ante budget balanced mechanisms of the `n`-th
economy, tends to zero.  This file proves that statement from (ii) and (iv) alone, for
continuous densities: `tendsto_maxProvisionProb_zero_of_lt_pdf`.  Conditions (i) and (iii) are
not assumed, values and payments may be negative, and the bound is explicit:
`r(n) ≤ 1 / (κ ^ 2 * ε ^ 2 * n)`.

The step from (ii) to the library's hypothesis is
`ValueDistribution.variance_virtualValue_one_le_of_le_pdf`: a density bounded below by `κ`
gives a virtual value of variance at most `1 / κ ^ 2`.

Three differences from the printed theorem remain.  Densities are continuous on the closed
interval here (`ValueDistribution`), while Mailath and Postlewaite ask only for positivity, so
their example with a step density (p. 356) is outside the class.  A `Mechanism` carries the
measurability and integrability of payments that the paper leaves implicit.  And the supremum
is over a larger class of mechanisms than theirs, whose taxes are nonnegative and paid only on
provision; the conclusion is the stronger for it.  Conditions (ii) and (iv) are asked for
`n ≥ 1` only: the sequence is indexed by `n : ℕ`, and at `n = 0` condition (iv) would read
`0 < C 0`, against condition (v) of the second part, which would read `C 0 < 0`.

## Main definitions

* `PublicGood.feasibleProvisionProbs F C`: the provision probabilities of the incentive
  compatible, individually rational mechanisms that cover the cost `C`.
* `PublicGood.maxProvisionProb F C`: their supremum, the analogue of the `r(n)` of Mailath and
  Postlewaite over a class of mechanisms that contains theirs.

## Main statements

* `provisionProb_le_of_le_pdf`, `maxProvisionProb_le_of_le_pdf`: the bound for one economy.
* `tendsto_provisionProb_zero_of_le_pdf`: the limit along any sequence of mechanisms.
* `tendsto_maxProvisionProb_zero_of_lt_pdf`: Theorem 2, first part, as printed.
-/

open MeasureTheory Filter Topology Set
open scoped ProbabilityTheory

namespace Auctions

namespace PublicGood

section Fixed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → ValueDistribution} {C κ ε : ℝ}

/-- The bound on the provision probability when the densities are bounded below by `κ > 0`
(condition (ii) of Mailath and Postlewaite) and the cost exceeds the sum of the lowest values
by at least `card ι * ε`: every incentive compatible, individually rational mechanism that
covers the cost provides the good with probability at most `1 / κ ^ 2 / (card ι * ε ^ 2)`. -/
theorem provisionProb_le_of_le_pdf [Nonempty ι] {M : Mechanism (env F)} (hBIC : M.IsBIC)
    (hIR : M.IsIR) (hcost : CoversCost M C) (hκ : 0 < κ)
    (hpdf : ∀ i, ∀ v ∈ Icc (F i).lo (F i).hi, κ ≤ (F i).pdf v) (hε : 0 < ε)
    (hgap : Fintype.card ι * ε ≤ C - ∑ i, (F i).lo) :
    provisionProb F M.alloc ≤ 1 / κ ^ 2 / (Fintype.card ι * ε ^ 2) :=
  provisionProb_le_of_variance_le hBIC hIR hcost
    (fun i => (F i).variance_virtualValue_one_le_of_le_pdf hκ (hpdf i)) hε hgap

variable (F C)

/-- The provision probabilities that can be achieved when the good costs `C`: those of the
incentive compatible, individually rational mechanisms whose expected payments cover the
expected cost. -/
def feasibleProvisionProbs : Set ℝ :=
  {p | ∃ M : Mechanism (env F), M.IsBIC ∧ M.IsIR ∧ CoversCost M C ∧ provisionProb F M.alloc = p}

/-- The maximum probability that the public good is provided when it costs `C`: the supremum
of the provision probability over the incentive compatible, individually rational mechanisms
whose expected payments cover the expected cost.  This is the analogue of `r(n)` in Theorem 2
of Mailath and Postlewaite (1990, p. 357) over a class of mechanisms that contains theirs:
their taxes are nonnegative and paid only when the good is provided, while payments here may
be negative or collected without provision.  So this supremum is at least theirs, and its
convergence to zero implies theirs; the two are not shown to be equal.  The supremum is over a
nonempty set bounded by `1` (`zero_mem_feasibleProvisionProbs`,
`feasibleProvisionProbs_subset_Icc`). -/
noncomputable def maxProvisionProb : ℝ :=
  sSup (feasibleProvisionProbs F C)

variable {F C}

theorem mem_feasibleProvisionProbs {p : ℝ} :
    p ∈ feasibleProvisionProbs F C ↔
      ∃ M : Mechanism (env F), M.IsBIC ∧ M.IsIR ∧ CoversCost M C ∧ provisionProb F M.alloc = p :=
  Iff.rfl

theorem provisionProb_mem_feasibleProvisionProbs {M : Mechanism (env F)} (hBIC : M.IsBIC)
    (hIR : M.IsIR) (hcost : CoversCost M C) :
    provisionProb F M.alloc ∈ feasibleProvisionProbs F C :=
  ⟨M, hBIC, hIR, hcost, rfl⟩

variable (F C) in
/-- Never providing the good is feasible at every cost, so the set of feasible provision
probabilities is not empty. -/
theorem zero_mem_feasibleProvisionProbs : 0 ∈ feasibleProvisionProbs F C :=
  ⟨nullMechanism F, isBIC_nullMechanism F, isIR_nullMechanism F, coversCost_nullMechanism F C,
    provisionProb_nullMechanism F⟩

variable (F C) in
/-- Feasible provision probabilities are probabilities.

Proof sketch. For `p = provisionProb F M.alloc` use `provisionProb_nonneg` and
`provisionProb_le_one`. -/
theorem feasibleProvisionProbs_subset_Icc : feasibleProvisionProbs F C ⊆ Icc 0 1 := by
  rintro _ ⟨M, -, -, -, rfl⟩
  exact ⟨provisionProb_nonneg F _, provisionProb_le_one F _⟩

variable (F C) in
theorem bddAbove_feasibleProvisionProbs : BddAbove (feasibleProvisionProbs F C) :=
  ⟨1, fun _ hp => (feasibleProvisionProbs_subset_Icc F C hp).2⟩

/-- The provision probability of a feasible mechanism is at most the maximum.

Proof sketch. `le_csSup (bddAbove_feasibleProvisionProbs F C)
(provisionProb_mem_feasibleProvisionProbs hBIC hIR hcost)`. -/
theorem le_maxProvisionProb {M : Mechanism (env F)} (hBIC : M.IsBIC) (hIR : M.IsIR)
    (hcost : CoversCost M C) : provisionProb F M.alloc ≤ maxProvisionProb F C :=
  le_csSup (bddAbove_feasibleProvisionProbs F C)
    (provisionProb_mem_feasibleProvisionProbs hBIC hIR hcost)

/-- A bound valid for every feasible mechanism bounds the maximum provision probability.

Proof sketch. `csSup_le ⟨0, zero_mem_feasibleProvisionProbs F C⟩`; a member of the set is
`provisionProb F M.alloc` for a feasible `M` (`rintro _ ⟨M, hBIC, hIR, hcost, rfl⟩`). -/
theorem maxProvisionProb_le {b : ℝ}
    (h : ∀ M : Mechanism (env F), M.IsBIC → M.IsIR → CoversCost M C →
      provisionProb F M.alloc ≤ b) :
    maxProvisionProb F C ≤ b :=
  csSup_le ⟨0, zero_mem_feasibleProvisionProbs F C⟩ (by
    rintro _ ⟨M, hBIC, hIR, hcost, rfl⟩
    exact h M hBIC hIR hcost)

variable (F C) in
/-- Proof sketch. `le_csSup (bddAbove_feasibleProvisionProbs F C)
(zero_mem_feasibleProvisionProbs F C)`. -/
theorem maxProvisionProb_nonneg : 0 ≤ maxProvisionProb F C :=
  le_csSup (bddAbove_feasibleProvisionProbs F C) (zero_mem_feasibleProvisionProbs F C)

variable (F C) in
/-- Proof sketch. `maxProvisionProb_le` with `provisionProb_le_one`. -/
theorem maxProvisionProb_le_one : maxProvisionProb F C ≤ 1 :=
  maxProvisionProb_le fun M _ _ _ => provisionProb_le_one F M.alloc

/-- The maximum provision probability is nonincreasing in the cost.

Proof sketch. `maxProvisionProb_le`: a mechanism that covers `C'` covers `C ≤ C'`
(`CoversCost.mono`), so `le_maxProvisionProb` applies at the cost `C`. -/
theorem maxProvisionProb_anti {C' : ℝ} (hC : C ≤ C') :
    maxProvisionProb F C' ≤ maxProvisionProb F C :=
  maxProvisionProb_le fun _M hBIC hIR hcost => le_maxProvisionProb hBIC hIR (hcost.mono hC)

/-- If the cost is at most the sum of the lowest values, the good can be provided with
probability one, so the gap in condition (iv) cannot be dropped.

Proof sketch. `le_antisymm (maxProvisionProb_le_one F C)`; the mechanism of
`exists_isBIC_isIR_coversCost_provisionProb_eq_one hC` has provision probability `1`, which
is at most the maximum by `le_maxProvisionProb`. -/
theorem maxProvisionProb_eq_one (hC : C ≤ ∑ i, (F i).lo) : maxProvisionProb F C = 1 := by
  obtain ⟨M, hBIC, hIR, hcost, h1⟩ := exists_isBIC_isIR_coversCost_provisionProb_eq_one F hC
  exact le_antisymm (maxProvisionProb_le_one F C) (h1 ▸ le_maxProvisionProb hBIC hIR hcost)

/-- The bound on the maximum provision probability of one economy, under conditions (ii) and
(iv) of Mailath and Postlewaite in their non-strict forms: `r ≤ 1 / κ ^ 2 / (n * ε ^ 2)`, with
`n` the number of agents.

Proof sketch. `maxProvisionProb_le` and `provisionProb_le_of_le_pdf`. -/
theorem maxProvisionProb_le_of_le_pdf [Nonempty ι] (hκ : 0 < κ)
    (hpdf : ∀ i, ∀ v ∈ Icc (F i).lo (F i).hi, κ ≤ (F i).pdf v) (hε : 0 < ε)
    (hgap : Fintype.card ι * ε ≤ C - ∑ i, (F i).lo) :
    maxProvisionProb F C ≤ 1 / κ ^ 2 / (Fintype.card ι * ε ^ 2) :=
  maxProvisionProb_le fun _M hBIC hIR hcost =>
    provisionProb_le_of_le_pdf hBIC hIR hcost hκ hpdf hε hgap

example : maxProvisionProb F C ∈ Icc (0 : ℝ) 1 :=
  ⟨maxProvisionProb_nonneg F C, maxProvisionProb_le_one F C⟩

end Fixed

section Limit

variable {F : ∀ n : ℕ, Fin n → ValueDistribution} {C : ℕ → ℝ} {κ ε : ℝ}

/-- The free-rider theorem for densities bounded below, along a sequence of mechanisms.  For
each `n` let the values of the `n` agents be independent with distributions `F n i` whose
densities are at least `κ > 0` on their intervals, and let the good cost `C n`, where for
large `n` the cost exceeds the sum of the lowest values by at least `n * ε`, with `ε > 0`.
For any sequence of incentive compatible, individually rational mechanisms whose expected
payments cover the expected cost, the probability of provision tends to zero.

Proof sketch. `tendsto_provisionProb_zero_of_variance_le` with `V = 1 / κ ^ 2` and `δ = ε`:
the variance bound is `ValueDistribution.variance_virtualValue_one_le_of_le_pdf`, and the gap
`n * ε ≤ C n - ∑ i, (F n i).lo` follows from `hgap` by `Filter.Eventually.mono` and
`linarith`. -/
theorem tendsto_provisionProb_zero_of_le_pdf {M : ∀ n : ℕ, Mechanism (env (F n))}
    (hκ : 0 < κ) (hpdf : ∀ n i, ∀ v ∈ Icc (F n i).lo (F n i).hi, κ ≤ (F n i).pdf v)
    (hε : 0 < ε) (hgap : ∀ᶠ n : ℕ in atTop, ∑ i, (F n i).lo + n * ε ≤ C n)
    (hBIC : ∀ n, (M n).IsBIC) (hIR : ∀ n, (M n).IsIR)
    (hcost : ∀ n, CoversCost (M n) (C n)) :
    Tendsto (fun n : ℕ => provisionProb (F n) (M n).alloc) atTop (𝓝 0) :=
  tendsto_provisionProb_zero_of_variance_le hε hBIC hIR hcost
    (fun n i => (F n i).variance_virtualValue_one_le_of_le_pdf hκ (hpdf n i))
    (hgap.mono fun n hn => by linarith)

/-- The maximum provision probability tends to zero when the densities are at least `κ > 0`
and, for large `n`, the cost exceeds the sum of the lowest values by at least `n * ε`.  This
is the first part of Theorem 2 of Mailath and Postlewaite with conditions (ii) and (iv) in
their non-strict forms, (iv) only for large `n`.

Proof sketch. `squeeze_zero'` between `0` (`maxProvisionProb_nonneg`) and
`1 / κ ^ 2 / ε ^ 2 / n`, which tends to `0` by `tendsto_const_div_atTop_nhds_zero_nat`.  The
upper bound holds eventually: `filter_upwards [hgap, eventually_gt_atTop 0]`, then
`maxProvisionProb_le_of_le_pdf` for `Fin n` (nonempty when `0 < n`) with `Fintype.card_fin`
and `div_div`, `div_right_comm`, as in `tendsto_provisionProb_zero_of_variance_le_of_eventually`. -/
theorem tendsto_maxProvisionProb_zero_of_le_pdf (hκ : 0 < κ)
    (hpdf : ∀ n i, ∀ v ∈ Icc (F n i).lo (F n i).hi, κ ≤ (F n i).pdf v) (hε : 0 < ε)
    (hgap : ∀ᶠ n : ℕ in atTop, ∑ i, (F n i).lo + n * ε ≤ C n) :
    Tendsto (fun n : ℕ => maxProvisionProb (F n) (C n)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => maxProvisionProb_nonneg (F n) (C n))
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (1 / κ ^ 2 / ε ^ 2))
  filter_upwards [hgap, eventually_gt_atTop 0] with n hgapn hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb := maxProvisionProb_le_of_le_pdf hκ (hpdf n) hε
    (by rw [Fintype.card_fin]; linarith)
  rwa [Fintype.card_fin, ← div_div, div_right_comm] at hb

/-- **Headline.** Theorem 2 of Mailath and Postlewaite (1990, p. 357), first part, as printed,
for continuous densities.  Let `{C n, F n}` be a sequence of economies, the `n`-th with `n`
agents whose values are independent with distributions `F n i`, such that for all `i` and all
`n ≥ 1` (the paper's economies have at least one agent; at `n = 0` nothing is assumed)

* (ii) the densities exceed a constant `κ > 0` on their intervals, and
* (iv) `∑ j, (F n j).lo + n * ε < C n` for a constant `ε > 0`.

Then the maximum probability that the public good is provided, the supremum `r(n)` over the
incentive compatible, interim individually rational, ex ante budget balanced mechanisms of the
`n`-agent economy, converges to zero as `n` goes to infinity.

The supremum is over a class of mechanisms that contains the paper's (see `maxProvisionProb`),
so this limit implies the printed one.

Conditions (i) (a strictly increasing virtual value) and (iii) (values below a common bound
`v*`) of the printed theorem are not assumed, and neither are nonnegative values or
nonnegative taxes.  The densities are continuous on the closed intervals, which the printed
theorem does not require.

Proof sketch. `tendsto_maxProvisionProb_zero_of_le_pdf hκ (fun n i v hv => (hpdf n i v hv).le)
hε ((eventually_gt_atTop 0).mono fun n hn => (hgap n hn).le)`. -/
theorem tendsto_maxProvisionProb_zero_of_lt_pdf (hκ : 0 < κ)
    (hpdf : ∀ n i, ∀ v ∈ Icc (F n i).lo (F n i).hi, κ < (F n i).pdf v) (hε : 0 < ε)
    (hgap : ∀ n : ℕ, 0 < n → ∑ i, (F n i).lo + n * ε < C n) :
    Tendsto (fun n : ℕ => maxProvisionProb (F n) (C n)) atTop (𝓝 0) :=
  tendsto_maxProvisionProb_zero_of_le_pdf hκ (fun n i v hv => (hpdf n i v hv).le) hε
    ((eventually_gt_atTop 0).mono fun n hn => (hgap n hn).le)

end Limit

end PublicGood

end Auctions
