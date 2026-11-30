/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Balanced
import Auctions.Mechanism.VCG

/-!
# The Krishna–Perry theorems on efficient mechanisms

Setting: an environment `E : Auctions.Environment ι A` with independent real types on
intervals (arbitrary probability laws, atoms allowed), a measurable space of alternatives and
values affine in the own type.

The *generalized VCG mechanism* `Environment.generalizedVCG E k hk` of an efficient allocation
rule `k` is the VCG mechanism whose basis is the profile of worst-off types
(`Environment.worstOffType`).

## Main statements

* `Environment.generalizedVCG_maximizes_expectedPayment` (Krishna, *Auction Theory*, 2nd ed.,
  Proposition 5.5; Krishna and Perry 1998; Williams 1999): the generalized VCG mechanism is
  efficient, Bayesian incentive compatible and interim individually rational, and among all
  mechanisms with these three properties it maximizes the total expected payment, and the
  expected payment of every agent whose expected value is not larger than in the generalized
  VCG mechanism.
* `Environment.generalizedVCG_maximizes_expectedPayment_of_hasUniqueEfficientValue`: when ties
  among efficient alternatives almost surely do not affect the agents' values
  (`Environment.HasUniqueEfficientValue`), the generalized VCG mechanism maximizes the expected
  payment of every agent among all efficient, Bayesian incentive compatible and interim
  individually rational mechanisms.  This is Proposition 5.5 as Krishna states it.
* `Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff` (Krishna, Proposition 5.6):
  with at least two agents, an efficient, Bayesian incentive compatible, interim individually
  rational and ex post budget balanced mechanism exists if and only if the generalized VCG
  mechanism runs an expected surplus.
* `Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus`: the same
  statement without reference to a particular efficient rule, in terms of
  `Environment.vcgSurplus`.

The corollaries for a finite set of alternatives are in `Auctions.Mechanism.Finite`, and the
single-object case with atomless type distributions is in `Auctions.Mechanism.SingleObject`.

## A remark on ties

Krishna states Proposition 5.5 agent by agent.  Whenever two efficient allocation rules differ
with positive probability, an agent's expected *value* can differ between them, and then the
agent-by-agent comparison of expected payments fails across different efficient rules.  Ties
of positive probability occur with atoms in the type distributions (two agents with
deterministic types and two alternatives worth `(1, 0)` and `(0, 1)`), but also for atomless
type distributions: two alternatives with the same welfare at every profile that split it
differently between the agents (say `q ≡ 1` for both agents and both alternatives, and
intercepts `(0, 1)` and `(1, 0)`) give two efficient rules, and the generalized VCG mechanism
of the second collects exactly `1` more from the first agent than that of the first.

The agent-by-agent statement is therefore made for mechanisms in which agent `i`'s expected
value is at most that under `k` (`expectedPayment_le_generalizedVCG_of_integral_le`).  This
covers mechanisms that give agent `i` the same value as `k` almost surely, in particular
mechanisms with allocation rule `k` (`Mechanism.expectedPayment_le_generalizedVCG`), and all
efficient mechanisms when ties almost surely do not affect agent `i`'s value
(`expectedPayment_le_generalizedVCG_of_hasUniqueEfficientValue`), as the sources assume.  The
comparison of total expected payments holds for all efficient mechanisms.

## Relation to the sources

The theorems are the one-dimensional form of the Krishna–Perry results, as in Williams and in
Krishna's book: types are real numbers and values are affine in the own type.  As we read
their paper (to be checked against the printed text), Krishna and Perry allow types in a compact convex subset of `ℝ ^ K` with a full-support density, and a
finite set of alternatives; here the type is one-dimensional, but the set of alternatives is
any measurable space and the type laws are arbitrary (atoms and gaps are allowed, no density
is needed).

The outside option is worth `0` to every type (`Mechanism.IsIR`), as in Krishna's book.
Krishna and Perry allow a type-dependent break-even payoff; an outside option that is affine in
the type is covered by subtracting it from the values (as `Auctions.Partnership.env` does with
the value `rᵢ vᵢ` of the initial share).

## References

* V. Krishna, *Auction Theory*, 2nd ed., Academic Press, 2010, Section 5.3.
* V. Krishna and M. Perry, *Efficient mechanism design*, 1998.
* S. R. Williams, *A characterization of efficient, Bayesian incentive compatible mechanisms*,
  Economic Theory 14 (1999).
-/

open MeasureTheory Function Set

namespace Auctions

namespace Environment

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A] (E : Environment ι A)
  {k : (ι → ℝ) → A} (hk : Measurable k)

/-- The generalized VCG mechanism of the allocation rule `k`: the VCG mechanism whose basis is
the profile of worst-off types. -/
noncomputable def generalizedVCG (k : (ι → ℝ) → A) (hk : Measurable k) : Mechanism E :=
  E.vcgMechanism k hk E.worstOffType

@[simp]
theorem alloc_generalizedVCG : (E.generalizedVCG k hk).alloc = k :=
  rfl

variable {E}

theorem generalizedVCG_isEfficient (hkeff : E.IsEfficient k) :
    (E.generalizedVCG k hk).IsEfficient :=
  hkeff

theorem generalizedVCG_isDSIC (hkeff : E.IsEfficient k) : (E.generalizedVCG k hk).IsDSIC :=
  vcgMechanism_isDSIC hk _ hkeff

theorem generalizedVCG_isBIC (hkeff : E.IsEfficient k) : (E.generalizedVCG k hk).IsBIC :=
  vcgMechanism_isBIC hk _ hkeff

theorem generalizedVCG_isIR (hkeff : E.IsEfficient k) : (E.generalizedVCG k hk).IsIR :=
  vcgMechanism_isIR hk _ hkeff E.isMinOn_worstOffType

/-- Expected payment of agent `i` in the generalized VCG mechanism of an efficient rule. -/
theorem expectedPayment_generalizedVCG (hkeff : E.IsEfficient k) (i : ι) :
    (E.generalizedVCG k hk).expectedPayment i =
      E.minInterimWelfare i - E.expectedMaxWelfare + ∫ θ, E.value i (k θ) (θ i) ∂E.prior := by
  rw [generalizedVCG, expectedPayment_vcgMechanism hk _ hkeff, interimWelfare_worstOffType]

/-- The generalized VCG mechanism of an efficient rule collects the VCG surplus in
expectation; in particular total expected VCG payments do not depend on the efficient rule. -/
theorem sum_expectedPayment_generalizedVCG (hkeff : E.IsEfficient k) :
    ∑ i, (E.generalizedVCG k hk).expectedPayment i = E.vcgSurplus := by
  rw [generalizedVCG, sum_expectedPayment_vcgMechanism hk _ hkeff]
  simp only [interimWelfare_worstOffType, vcgSurplus]

/-- Agent-by-agent payment bound against the generalized VCG mechanism of an efficient rule
`k`, for a mechanism in which agent `i`'s expected value is at most that under `k`. -/
theorem expectedPayment_le_generalizedVCG_of_integral_le (hkeff : E.IsEfficient k)
    {M : Mechanism E} (hEff : M.IsEfficient) (hBIC : M.IsBIC) (hIR : M.IsIR) {i : ι}
    (h : ∫ θ, E.value i (M.alloc θ) (θ i) ∂E.prior ≤ ∫ θ, E.value i (k θ) (θ i) ∂E.prior) :
    M.expectedPayment i ≤ (E.generalizedVCG k hk).expectedPayment i := by
  have h1 := M.expectedPayment_le hEff hBIC hIR i
  rw [expectedPayment_generalizedVCG hk hkeff]
  linarith

/-- Agent-by-agent payment bound against the generalized VCG mechanism of an efficient rule
`k`, for a mechanism that gives agent `i` the same value as `k` almost surely. -/
theorem expectedPayment_le_generalizedVCG_of_ae_eq (hkeff : E.IsEfficient k) {M : Mechanism E}
    (hEff : M.IsEfficient) (hBIC : M.IsBIC) (hIR : M.IsIR) {i : ι}
    (h : ∀ᵐ θ ∂E.prior, E.value i (M.alloc θ) (θ i) = E.value i (k θ) (θ i)) :
    M.expectedPayment i ≤ (E.generalizedVCG k hk).expectedPayment i :=
  expectedPayment_le_generalizedVCG_of_integral_le hk hkeff hEff hBIC hIR
    (integral_congr_ae h).le

/-- Agent-by-agent payment bound against the generalized VCG mechanism of an efficient rule
`k`, for all efficient mechanisms, when ties among efficient alternatives almost surely do not
affect agent `i`'s value. -/
theorem expectedPayment_le_generalizedVCG_of_hasUniqueEfficientValue (hkeff : E.IsEfficient k)
    {M : Mechanism E} (hEff : M.IsEfficient) (hBIC : M.IsBIC) (hIR : M.IsIR) {i : ι}
    (h : E.HasUniqueEfficientValue i) :
    M.expectedPayment i ≤ (E.generalizedVCG k hk).expectedPayment i :=
  expectedPayment_le_generalizedVCG_of_ae_eq hk hkeff hEff hBIC hIR (h.ae_value_eq hEff hkeff)

/-- Among efficient, Bayesian incentive compatible and interim individually rational
mechanisms with a given allocation rule, the generalized VCG mechanism maximizes the expected
payment of each agent. -/
theorem _root_.Auctions.Mechanism.expectedPayment_le_generalizedVCG {M : Mechanism E}
    (hEff : M.IsEfficient) (hBIC : M.IsBIC) (hIR : M.IsIR) (i : ι) :
    M.expectedPayment i ≤ (E.generalizedVCG M.alloc M.measurable_alloc).expectedPayment i :=
  expectedPayment_le_generalizedVCG_of_integral_le M.measurable_alloc hEff hEff hBIC hIR le_rfl

/-- **Headline** (Krishna, Proposition 5.5; Krishna–Perry; Williams).  Let `k` be a measurable
efficient allocation rule.  The generalized VCG mechanism of `k` is efficient, Bayesian
incentive compatible (indeed dominant-strategy incentive compatible) and interim individually
rational.  Every mechanism `M` with these three properties collects at most as much in total
expected payments, and at most as much from each agent `i` whose expected value in `M` is at
most the expected value under `k` (for instance when `M.alloc = k`, or when ties among
efficient alternatives almost surely do not affect agent `i`'s value; see
`generalizedVCG_maximizes_expectedPayment_of_hasUniqueEfficientValue`). -/
theorem generalizedVCG_maximizes_expectedPayment (hkeff : E.IsEfficient k) :
    ((E.generalizedVCG k hk).IsEfficient ∧ (E.generalizedVCG k hk).IsBIC ∧
        (E.generalizedVCG k hk).IsIR) ∧
      ∀ M : Mechanism E, M.IsEfficient → M.IsBIC → M.IsIR →
        (∑ i, M.expectedPayment i ≤ ∑ i, (E.generalizedVCG k hk).expectedPayment i) ∧
          ∀ i, (∫ θ, E.value i (M.alloc θ) (θ i) ∂E.prior
              ≤ ∫ θ, E.value i (k θ) (θ i) ∂E.prior) →
            M.expectedPayment i ≤ (E.generalizedVCG k hk).expectedPayment i := by
  refine ⟨⟨generalizedVCG_isEfficient hk hkeff, generalizedVCG_isBIC hk hkeff,
    generalizedVCG_isIR hk hkeff⟩, fun M hEff hBIC hIR => ⟨?_, fun i h => ?_⟩⟩
  · rw [sum_expectedPayment_generalizedVCG hk hkeff]
    exact Mechanism.sum_expectedPayment_le_vcgSurplus hEff hBIC hIR
  · exact expectedPayment_le_generalizedVCG_of_integral_le hk hkeff hEff hBIC hIR h

/-- **Headline** (Krishna, Proposition 5.5, as stated in the sources).  Let `k` be a measurable
efficient allocation rule, and suppose that ties among efficient alternatives almost surely do
not affect any agent's value (for instance, the efficient alternative is almost surely
unique).  Then the generalized VCG mechanism of `k` is efficient, Bayesian incentive compatible
and interim individually rational, and it maximizes the expected payment of each agent among
all mechanisms with these three properties. -/
theorem generalizedVCG_maximizes_expectedPayment_of_hasUniqueEfficientValue
    (hkeff : E.IsEfficient k) (h : ∀ i, E.HasUniqueEfficientValue i) :
    ((E.generalizedVCG k hk).IsEfficient ∧ (E.generalizedVCG k hk).IsBIC ∧
        (E.generalizedVCG k hk).IsIR) ∧
      ∀ M : Mechanism E, M.IsEfficient → M.IsBIC → M.IsIR →
        ∀ i, M.expectedPayment i ≤ (E.generalizedVCG k hk).expectedPayment i :=
  ⟨⟨generalizedVCG_isEfficient hk hkeff, generalizedVCG_isBIC hk hkeff,
    generalizedVCG_isIR hk hkeff⟩, fun _ hEff hBIC hIR i =>
      expectedPayment_le_generalizedVCG_of_hasUniqueEfficientValue hk hkeff hEff hBIC hIR (h i)⟩

include hk in
/-- **Sufficiency of a VCG surplus.** With at least two agents, a measurable efficient
allocation rule and a nonnegative VCG surplus, there is an efficient, Bayesian incentive
compatible, interim individually rational and ex post budget balanced mechanism: the AGV
mechanism with lump-sum adjustments, `Environment.balancedMechanism`. -/
theorem exists_isEfficient_isBIC_isIR_isBudgetBalanced [Nontrivial ι]
    (hkeff : E.IsEfficient k) (hS : 0 ≤ E.vcgSurplus) :
    ∃ M : Mechanism E, M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced :=
  ⟨E.balancedMechanism k hk, balancedMechanism_isEfficient hk hkeff,
    balancedMechanism_isBIC hk hkeff, balancedMechanism_isIR hk hkeff hS,
    balancedMechanism_isBudgetBalanced hk hkeff⟩

/-- **Headline** (Krishna, Proposition 5.6; Krishna–Perry).  Let there be at least two agents
and let `k` be a measurable efficient allocation rule.  An efficient, Bayesian incentive
compatible, interim individually rational and ex post budget balanced mechanism exists if and
only if the generalized VCG mechanism of `k` runs an expected surplus. -/
theorem exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff [Nontrivial ι]
    (hkeff : E.IsEfficient k) :
    (∃ M : Mechanism E, M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced) ↔
      0 ≤ ∑ i, (E.generalizedVCG k hk).expectedPayment i := by
  rw [sum_expectedPayment_generalizedVCG hk hkeff]
  exact ⟨fun ⟨_, hEff, hBIC, hIR, hBB⟩ => Mechanism.vcgSurplus_nonneg hEff hBIC hIR hBB,
    exists_isEfficient_isBIC_isIR_isBudgetBalanced hk hkeff⟩

variable (E) in
/-- **Headline** (Krishna, Proposition 5.6, in terms of the environment alone).  With at least
two agents, an efficient, Bayesian incentive compatible, interim individually rational and
ex post budget balanced mechanism exists if and only if a measurable efficient allocation rule
exists and the VCG surplus `Environment.vcgSurplus` is nonnegative. -/
theorem exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus [Nontrivial ι] :
    (∃ M : Mechanism E, M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced) ↔
      (∃ k : (ι → ℝ) → A, Measurable k ∧ E.IsEfficient k) ∧ 0 ≤ E.vcgSurplus :=
  ⟨fun ⟨M, hEff, hBIC, hIR, hBB⟩ =>
      ⟨⟨M.alloc, M.measurable_alloc, hEff⟩, Mechanism.vcgSurplus_nonneg hEff hBIC hIR hBB⟩,
    fun ⟨⟨_, hk, hkeff⟩, hS⟩ => exists_isEfficient_isBIC_isIR_isBudgetBalanced hk hkeff hS⟩

end Environment

end Auctions
