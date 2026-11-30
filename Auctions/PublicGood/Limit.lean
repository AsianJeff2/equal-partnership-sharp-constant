/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.PublicGood.Bound

/-!
# The free-rider theorem: provision vanishes in large economies

Fix a distribution `F` of values and a cost `c > F.lo` per agent.  For each `n` let `M n` be a
mechanism for `n` agents with independent values of distribution `F` that is incentive
compatible, individually rational and covers the expected cost `n * c` of the public good.
Then the probability that the good is provided tends to zero as `n` grows
(`tendsto_provisionProb_zero`); by `provisionProb_le_perCapita` it is at most
`Var[ψ] / (n * (c - F.lo) ^ 2)`.

Nothing is assumed about the mean value.  In particular the theorem covers `c < F.mean`, where
providing the good is efficient with probability tending to one
(`Auctions.PublicGood.tendsto_provisionProb_thresholdRule` in
`Auctions.PublicGood.Efficient`).  This is the first part of Theorem 2 of Mailath and
Postlewaite, *Asymmetric information bargaining problems with many agents* (1990, p. 357), for
continuous densities: `tendsto_provisionProb_zero_of_variance_le` needs neither their condition
(i) (regularity) nor (iii) (a uniform upper bound on the values), replaces their density bound
(ii) by a bound on the variances of the virtual values (which (ii) implies), and needs their
cost condition (iv) only for large `n`.  Their densities need not be continuous; that case is
not covered.  The theorem with their condition (ii) itself, for the supremum `r(n)` of the
provision probability, is `Auctions.PublicGood.tendsto_maxProvisionProb_zero_of_lt_pdf`, and
the second part of their theorem (efficient provision has probability tending to one), for
different distributions, is in `Auctions.PublicGood.EfficientHeterogeneous`.  Rob, *Pollution
claim settlements under private information* (1989), studies the profit-maximizing settlement
mechanism of a firm that must compensate residents for pollution.  His setting becomes a
public-good problem by a change of sign (values `-x i`, cost `-n * r`); what this gives for his
Theorems 2 and 3 is in `Auctions.PublicGood.Settlement.Bound` and the modules after it.

The values need not be identically distributed, the distributions may change with `n`, and the
cost need not be exactly proportional to `n` (`tendsto_provisionProb_zero_of_variance_le`): it
is enough that the variances of the virtual values are bounded by one constant `V` and that,
for large `n`, the cost `C n` exceeds the sum of the lowest values by at least `n * δ` for one
`δ > 0`.  The provision probability is then at most `V / (n * δ ^ 2)`
(`provisionProb_le_of_variance_le`).  The identically distributed case is `V = Var[ψ]`,
`δ = c - F.lo` and `C n = n * c`.

## Main statements

* `tendsto_provisionProb_zero_of_variance_le`: the limit theorem for a triangular array of
  distributions and a general sequence of costs.
* `tendsto_provisionProb_zero`: the limit theorem for identically distributed values and a
  cost of `c` per agent.
* `tendsto_provisionProb_zero_of_variance_le_of_eventually`,
  `tendsto_provisionProb_zero_of_eventually`: the same with hypotheses for large `n` only.
-/

open MeasureTheory Filter Topology
open scoped ProbabilityTheory

namespace Auctions

namespace PublicGood

section Heterogeneous

variable {F : ∀ n : ℕ, Fin n → ValueDistribution} {M : ∀ n : ℕ, Mechanism (env (F n))}
  {C : ℕ → ℝ} {V δ : ℝ}

/-- The provision probability tends to zero along a sequence of economies in which, for large
`n`, the mechanism is incentive compatible, individually rational and covers the cost `C n`,
the variances of the virtual values are at most `V`, and the cost exceeds the sum of the
lowest values by at least `n * δ`.

Proof sketch. `squeeze_zero'` between `0` (`provisionProb_nonneg`,
`Filter.Eventually.of_forall`) and `V / δ ^ 2 / n`, which tends to `0` by
`tendsto_const_div_atTop_nhds_zero_nat`.  The upper bound holds eventually:
`filter_upwards [h, hV, hgap, eventually_gt_atTop 0]`, then `provisionProb_le_of_variance_le`
for `Fin n`, which is nonempty when `0 < n`, with `Fintype.card_fin`; finally
`V / (n * δ ^ 2) = V / δ ^ 2 / n` by `div_div` and `mul_comm`. -/
theorem tendsto_provisionProb_zero_of_variance_le_of_eventually (hδ : 0 < δ)
    (h : ∀ᶠ n : ℕ in atTop, (M n).IsBIC ∧ (M n).IsIR ∧ CoversCost (M n) (C n))
    (hV : ∀ᶠ n : ℕ in atTop, ∀ i, Var[(F n i).virtualValue 1; (F n i).law] ≤ V)
    (hgap : ∀ᶠ n : ℕ in atTop, n * δ ≤ C n - ∑ i, (F n i).lo) :
    Tendsto (fun n : ℕ => provisionProb (F n) (M n).alloc) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => provisionProb_nonneg _ _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (V / δ ^ 2))
  filter_upwards [h, hV, hgap, eventually_gt_atTop 0] with n ⟨hBIC, hIR, hcost⟩ hVn hgapn hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb := provisionProb_le_of_variance_le hBIC hIR hcost hVn hδ
    (by rwa [Fintype.card_fin])
  rwa [Fintype.card_fin, ← div_div, div_right_comm] at hb

/-- **Headline.** The free-rider theorem for agents with different distributions.  For each
`n` let the values of the `n` agents be independent with distributions `F n i`, whose virtual
values have variance at most `V`, and let the public good cost `C n`, where for large `n` the
cost exceeds the sum of the lowest values by at least `n * δ`, with `δ > 0`.  For any sequence
of incentive compatible, individually rational mechanisms whose expected payments cover the
expected cost, the probability that the good is provided tends to zero as `n` tends to
infinity. -/
theorem tendsto_provisionProb_zero_of_variance_le (hδ : 0 < δ) (hBIC : ∀ n, (M n).IsBIC)
    (hIR : ∀ n, (M n).IsIR) (hcost : ∀ n, CoversCost (M n) (C n))
    (hV : ∀ n i, Var[(F n i).virtualValue 1; (F n i).law] ≤ V)
    (hgap : ∀ᶠ n : ℕ in atTop, n * δ ≤ C n - ∑ i, (F n i).lo) :
    Tendsto (fun n : ℕ => provisionProb (F n) (M n).alloc) atTop (𝓝 0) :=
  tendsto_provisionProb_zero_of_variance_le_of_eventually hδ
    (Eventually.of_forall fun n => ⟨hBIC n, hIR n, hcost n⟩) (Eventually.of_forall hV) hgap

end Heterogeneous

section Iid

variable {F : ValueDistribution} {c : ℝ} {M : ∀ n : ℕ, Mechanism (env fun _ : Fin n => F)}

/-- The provision probability tends to zero along a sequence of mechanisms for identically
distributed values that are eventually incentive compatible, individually rational and cover
the cost `n * c`. -/
theorem tendsto_provisionProb_zero_of_eventually (hc : F.lo < c)
    (h : ∀ᶠ n : ℕ in atTop, (M n).IsBIC ∧ (M n).IsIR ∧ CoversCost (M n) (n * c)) :
    Tendsto (fun n : ℕ => provisionProb (fun _ : Fin n => F) (M n).alloc) atTop (𝓝 0) :=
  tendsto_provisionProb_zero_of_variance_le_of_eventually (F := fun _ _ => F)
    (C := fun n => n * c) (sub_pos.2 hc) h (Eventually.of_forall fun _ _ => le_rfl)
    (Eventually.of_forall fun n => by simp [mul_sub])

/-- **Headline.** The free-rider theorem of Mailath and Postlewaite (the first part of their
Theorem 2), identically distributed case.  Let the values of the
agents be independent with distribution `F` and let a public good cost `c > F.lo` per agent.
For any sequence of incentive compatible, individually rational mechanisms, one for each
number `n` of agents, whose expected payments cover the expected cost `n * c`, the probability
that the good is provided tends to zero as `n` tends to infinity. -/
theorem tendsto_provisionProb_zero (hc : F.lo < c) (hBIC : ∀ n, (M n).IsBIC)
    (hIR : ∀ n, (M n).IsIR) (hcost : ∀ n : ℕ, CoversCost (M n) (n * c)) :
    Tendsto (fun n : ℕ => provisionProb (fun _ : Fin n => F) (M n).alloc) atTop (𝓝 0) :=
  tendsto_provisionProb_zero_of_eventually hc
    (Eventually.of_forall fun n => ⟨hBIC n, hIR n, hcost n⟩)

end Iid

end PublicGood

end Auctions
