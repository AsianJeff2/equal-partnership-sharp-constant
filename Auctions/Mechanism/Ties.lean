/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.KrishnaPerry

/-!
# Ties among efficient alternatives and the agent-by-agent payment bound

Total expected payments of the generalized VCG mechanism do not depend on the efficient
allocation rule (`Environment.sum_expectedPayment_generalizedVCG`), but the payment of a single
agent does: by `Environment.expectedPayment_generalizedVCG` it moves one for one with the
agent's expected value.  This file records the consequences.

* `Environment.expectedPayment_generalizedVCG_sub`: the VCG payments of an agent under two
  efficient rules differ by the difference of the agent's expected values.
* `Environment.forall_expectedPayment_le_generalizedVCG_iff`: the generalized VCG mechanism of
  an efficient rule `k` collects the most from agent `i` among all efficient, incentive
  compatible, individually rational mechanisms if and only if `k` gives agent `i` the largest
  expected value among measurable efficient rules.
* `Environment.not_exists_forall_expectedPayment_le_of_integral_lt`: if two measurable
  efficient rules give some agent different expected values, then no efficient, incentive
  compatible, individually rational mechanism maximizes the expected payment of every agent.
  So the hypothesis `Environment.HasUniqueEfficientValue` cannot be removed from
  `Environment.generalizedVCG_maximizes_expectedPayment_of_hasUniqueEfficientValue` or from
  `Environment.exists_mechanism_maximizing_expectedPayment_of_hasUniqueEfficientValue`.

Environments in which two efficient rules do give an agent different expected values are in
`Auctions.Mechanism.Favorite` (several alternatives, arbitrary type laws) and
`Auctions.Examples.TiedAuction` and `Auctions.Examples.TiedAuctionPayments` (a single object,
type laws with an atom).
-/

open MeasureTheory Function Set

namespace Auctions

namespace Environment

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A] (E : Environment ι A)
  {k k' : (ι → ℝ) → A} (hk : Measurable k) (hk' : Measurable k')

/-- The expected payments of agent `i` in the generalized VCG mechanisms of two efficient
rules differ by the difference of agent `i`'s expected values under the two rules. -/
theorem expectedPayment_generalizedVCG_sub (hkeff : E.IsEfficient k)
    (hk'eff : E.IsEfficient k') (i : ι) :
    (E.generalizedVCG k hk).expectedPayment i - (E.generalizedVCG k' hk').expectedPayment i =
      ∫ θ, E.value i (k θ) (θ i) ∂E.prior - ∫ θ, E.value i (k' θ) (θ i) ∂E.prior := by
  rw [expectedPayment_generalizedVCG hk hkeff, expectedPayment_generalizedVCG hk' hk'eff]
  ring

/-- The generalized VCG mechanism of the efficient rule `k` collects at least as much from
agent `i` as every efficient, Bayesian incentive compatible, interim individually rational
mechanism if and only if `k` gives agent `i` the largest expected value among measurable
efficient rules.

Proof sketch. (←) `expectedPayment_le_generalizedVCG_of_integral_le` with the rule `M.alloc`
(`M.measurable_alloc`, and `hEff : M.IsEfficient` is `E.IsEfficient M.alloc`).  (→) apply the
hypothesis to `M = E.generalizedVCG k' hk'`, which is efficient, incentive compatible and
individually rational by `generalizedVCG_isEfficient`, `generalizedVCG_isBIC`,
`generalizedVCG_isIR`; then `expectedPayment_generalizedVCG_sub` and `linarith`. -/
theorem forall_expectedPayment_le_generalizedVCG_iff (hkeff : E.IsEfficient k) (i : ι) :
    (∀ M : Mechanism E, M.IsEfficient → M.IsBIC → M.IsIR →
        M.expectedPayment i ≤ (E.generalizedVCG k hk).expectedPayment i) ↔
      ∀ k' : (ι → ℝ) → A, Measurable k' → E.IsEfficient k' →
        ∫ θ, E.value i (k' θ) (θ i) ∂E.prior ≤ ∫ θ, E.value i (k θ) (θ i) ∂E.prior := by
  constructor
  · intro hM k' hk' hk'eff
    have h := hM (E.generalizedVCG k' hk') (generalizedVCG_isEfficient hk' hk'eff)
      (generalizedVCG_isBIC hk' hk'eff) (generalizedVCG_isIR hk' hk'eff)
    have hsub := E.expectedPayment_generalizedVCG_sub hk hk' hkeff hk'eff i
    linarith
  · intro hk' M hEff hBIC hIR
    exact expectedPayment_le_generalizedVCG_of_integral_le hk hkeff hEff hBIC hIR
      (hk' M.alloc M.measurable_alloc hEff)

include hk hk' in
/-- **Headline.**  If two measurable efficient allocation rules give some agent different
expected values, then no efficient, Bayesian incentive compatible and interim individually
rational mechanism collects from every agent at least as much as every other such mechanism.

Proof sketch. Let `V` be such a mechanism.  Comparing with the generalized VCG mechanisms of
`k'` and `k` gives `gVCG(k').expectedPayment j ≤ V.expectedPayment j` for every `j` and
`gVCG(k).expectedPayment i ≤ V.expectedPayment i`.  By
`Mechanism.sum_expectedPayment_le_vcgSurplus` and `sum_expectedPayment_generalizedVCG` the sum
of `V`'s payments is at most the sum of the payments of `gVCG(k')`, so
`Finset.sum_eq_sum_iff_of_le` gives equality at every `j`, in particular at `i`.  But
`expectedPayment_generalizedVCG_sub` and `h` give
`gVCG(k').expectedPayment i < gVCG(k).expectedPayment i`: contradiction (`linarith`). -/
theorem not_exists_forall_expectedPayment_le_of_integral_lt (hkeff : E.IsEfficient k)
    (hk'eff : E.IsEfficient k') {i : ι}
    (h : ∫ θ, E.value i (k' θ) (θ i) ∂E.prior < ∫ θ, E.value i (k θ) (θ i) ∂E.prior) :
    ¬ ∃ V : Mechanism E, V.IsEfficient ∧ V.IsBIC ∧ V.IsIR ∧
      ∀ M : Mechanism E, M.IsEfficient → M.IsBIC → M.IsIR →
        ∀ j, M.expectedPayment j ≤ V.expectedPayment j := by
  rintro ⟨V, hVeff, hVBIC, hVIR, hV⟩
  have h' := hV _ (generalizedVCG_isEfficient hk' hk'eff) (generalizedVCG_isBIC hk' hk'eff)
    (generalizedVCG_isIR hk' hk'eff)
  have hle : ∑ j, V.expectedPayment j ≤ ∑ j, (E.generalizedVCG k' hk').expectedPayment j := by
    rw [sum_expectedPayment_generalizedVCG hk' hk'eff]
    exact Mechanism.sum_expectedPayment_le_vcgSurplus hVeff hVBIC hVIR
  have heq := (Finset.sum_eq_sum_iff_of_le fun j _ => h' j).1
    (le_antisymm (Finset.sum_le_sum fun j _ => h' j) hle) i (Finset.mem_univ i)
  have hi := hV _ (generalizedVCG_isEfficient hk hkeff) (generalizedVCG_isBIC hk hkeff)
    (generalizedVCG_isIR hk hkeff) i
  have hsub := E.expectedPayment_generalizedVCG_sub hk hk' hkeff hk'eff i
  linarith

include hk hk' in
/-- If two measurable efficient rules give agent `i` different expected values, then ties
among efficient alternatives affect agent `i`'s value with positive probability.

Proof sketch. Contrapositive of `HasUniqueEfficientValue.ae_value_eq` (applied to `hk'eff` and
`hkeff`) with `integral_congr_ae`. -/
theorem not_hasUniqueEfficientValue_of_integral_lt (hkeff : E.IsEfficient k)
    (hk'eff : E.IsEfficient k') {i : ι}
    (h : ∫ θ, E.value i (k' θ) (θ i) ∂E.prior < ∫ θ, E.value i (k θ) (θ i) ∂E.prior) :
    ¬ E.HasUniqueEfficientValue i := by
  intro hu
  have := integral_congr_ae (hu.ae_value_eq hk'eff hkeff)
  linarith

end Environment

end Auctions
