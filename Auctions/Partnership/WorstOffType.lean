/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.InterimWelfare
import Auctions.Partnership.Basic
import Auctions.Probability.MaxExpectation

/-!
# Interim welfare and the worst-off valuation in a partnership

For a partner `i` of a partnership with `n` partners, let `G = P.rivalCdf` be the distribution
function of the highest valuation among the other `n - 1` partners, `G u = F u ^ (n - 1)`, and
`g = P.rivalPdf` its density.  The interim welfare of partner `i` at the valuation `s` is

`hi - ∫ u in s..hi, G u - share i * s - (1 - share i) * mean`,

a convex function of `s` whose slope is `G s - share i`.  It is therefore minimized at the
valuation `P.worstOffValue i` where `G` equals the share of partner `i`: a partner with this
valuation expects to be neither a buyer nor a seller.

## Main definitions

* `Partnership.rivalCdf`, `Partnership.rivalPdf`: the distribution function and the density of
  the highest valuation among a partner's rivals.
* `Partnership.worstOffValue`: the valuation `v` with `rivalCdf v = share i`.

## Main statements

* `Partnership.worstOffValue_spec`, `Partnership.eq_worstOffValue`: existence and uniqueness.
* `Partnership.interimWelfare_env`: the formula for interim welfare.
* `Partnership.isMinOn_interimWelfare_worstOffValue`: the worst-off valuation minimizes interim
  welfare.
* `Partnership.minInterimWelfare_env_eq_integral_rivalPdf`: the least interim welfare is
  `∫ u in worstOffValue i..hi, u * g u - (1 - share i) * mean`.
* `Partnership.expectedMaxWelfare_env`: the expected maximal welfare.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Partnership

variable {ι : Type*} [Fintype ι] (P : Partnership ι)

/-- The distribution function of the highest valuation among the rivals of a partner: with `n`
partners, `F u ^ (n - 1)`.  This is `G` in Cramton, Gibbons and Klemperer. -/
noncomputable def rivalCdf (u : ℝ) : ℝ :=
  P.dist.maxCdf (Fintype.card ι - 1) u

/-- The density of the highest valuation among the rivals of a partner: with `n` partners,
`(n - 1) * F u ^ (n - 2) * f u`. -/
noncomputable def rivalPdf (u : ℝ) : ℝ :=
  P.dist.maxPdf (Fintype.card ι - 1) u

theorem rivalCdf_eq (u : ℝ) : P.rivalCdf u = P.dist.cdf u ^ (Fintype.card ι - 1) :=
  rfl

theorem rivalPdf_eq (u : ℝ) :
    P.rivalPdf u =
      ((Fintype.card ι - 1 : ℕ) : ℝ) * P.dist.cdf u ^ (Fintype.card ι - 2) * P.dist.pdf u :=
  rfl

/-- With at least two partners, every partner has at least one rival. -/
theorem card_sub_one_ne_zero [Nontrivial ι] : Fintype.card ι - 1 ≠ 0 := by
  have := Fintype.one_lt_card (α := ι)
  omega

/-- The worst-off valuation of partner `i`: the valuation at which the probability that all
rivals have lower valuations equals the share of partner `i`.  This is `vᵢ*` in Cramton,
Gibbons and Klemperer. -/
noncomputable def worstOffValue (i : ι) : ℝ :=
  Classical.epsilon fun u => u ∈ Icc P.dist.lo P.dist.hi ∧ P.rivalCdf u = P.share i

/-- The worst-off valuation exists: it lies in the interval and solves
`rivalCdf v = share i` (intermediate value theorem). -/
theorem worstOffValue_spec [Nontrivial ι] (i : ι) :
    P.worstOffValue i ∈ Icc P.dist.lo P.dist.hi ∧ P.rivalCdf (P.worstOffValue i) = P.share i := by
  obtain ⟨u, hu, h⟩ := P.dist.exists_maxCdf_eq (card_sub_one_ne_zero (ι := ι)) (P.share_mem_Icc i)
  exact Classical.epsilon_spec
    (p := fun u => u ∈ Icc P.dist.lo P.dist.hi ∧ P.rivalCdf u = P.share i) ⟨u, hu, h⟩

theorem worstOffValue_mem [Nontrivial ι] (i : ι) :
    P.worstOffValue i ∈ Icc P.dist.lo P.dist.hi :=
  (P.worstOffValue_spec i).1

@[simp]
theorem rivalCdf_worstOffValue [Nontrivial ι] (i : ι) :
    P.rivalCdf (P.worstOffValue i) = P.share i :=
  (P.worstOffValue_spec i).2

/-- The worst-off valuation is the only solution of `rivalCdf v = share i` in the interval,
because `rivalCdf` is strictly increasing there. -/
theorem eq_worstOffValue [Nontrivial ι] {i : ι} {u : ℝ} (hu : u ∈ Icc P.dist.lo P.dist.hi)
    (h : P.rivalCdf u = P.share i) : u = P.worstOffValue i :=
  (P.dist.strictMonoOn_maxCdf (card_sub_one_ne_zero (ι := ι))).injOn hu (P.worstOffValue_mem i)
    (h.trans (P.rivalCdf_worstOffValue i).symm)

/-- A coordinate of the valuation profile is integrable for the prior. -/
theorem integrable_eval (j : ι) : Integrable (fun θ : ι → ℝ => θ j) P.env.prior :=
  P.env.integrable_of_abs_le_on_typeBox (measurable_pi_apply j) fun _ hθ =>
    abs_le_max_abs_abs ((P.mem_typeBox_env.1 hθ j).1) ((P.mem_typeBox_env.1 hθ j).2)

/-- The value of the status quo is integrable for the prior. -/
theorem integrable_sum_share_mul : Integrable (fun θ : ι → ℝ => ∑ j, P.share j * θ j) P.env.prior :=
  integrable_finsetSum _ fun j _ => (P.integrable_eval j).const_mul _

variable [DecidableEq ι]

/-- One term of the status quo, with the valuation of partner `i` frozen, is integrable. -/
theorem integrable_share_mul_update (i : ι) (s : ℝ) (j : ι) :
    Integrable (fun θ : ι → ℝ => P.share j * update θ i s j) P.env.prior := by
  refine Integrable.const_mul ?_ _
  by_cases h : j = i
  · subst h
    simp only [update_self]
    exact integrable_const _
  · simp only [update_of_ne h]
    exact P.integrable_eval j

/-- The value of the status quo, with the valuation of partner `i` frozen, is integrable. -/
theorem integrable_sum_share_mul_update (i : ι) (s : ℝ) :
    Integrable (fun θ : ι → ℝ => ∑ j, P.share j * update θ i s j) P.env.prior :=
  integrable_finsetSum _ fun j _ => P.integrable_share_mul_update i s j

/-- The expected value of the status quo when partner `i` has the valuation `s`.

Proof sketch. `MeasureTheory.integral_finsetSum`; each term is integrable because a coordinate
is integrable for the product law (bounded almost surely by
`ValueDistribution.ae_forall_mem_Icc`; `MeasureTheory.Integrable.of_bound`) or constant.  Split
off `j = i` with `Finset.add_sum_erase`: that term is the constant `P.share i * s`
(`Function.update_self`, `MeasureTheory.integral_const`, `MeasureTheory.probReal_univ`).  For
`j ≠ i` the term is `P.share j * ∫ θ, θ j = P.share j * P.dist.mean`
(`Function.update_of_ne`, `MeasureTheory.integral_const_mul`, `ValueDistribution.integral_eval`).
Finish with `Finset.sum_mul` and `sum_erase_share`. -/
theorem integral_sum_share_mul_update (i : ι) (s : ℝ) :
    ∫ θ, ∑ j, P.share j * update θ i s j ∂P.env.prior =
      P.share i * s + (1 - P.share i) * P.dist.mean := by
  rw [integral_finsetSum _ fun j _ => P.integrable_share_mul_update i s j,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h : ∀ j ∈ Finset.univ.erase i,
      ∫ θ, P.share j * update θ i s j ∂P.env.prior = P.share j * P.dist.mean := by
    intro j hj
    simp only [update_of_ne (Finset.ne_of_mem_erase hj), integral_const_mul, prior_env,
      P.dist.integral_eval]
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, P.sum_erase_share]
  simp

/-- **Interim welfare of a partner.**  At the valuation `s`, partner `i` expects the highest
valuation given the own valuation `s`, minus the expected value of the status quo.

Proof sketch. Unfold `Environment.interimWelfare` and `interim`; rewrite the integrand with
`env_maxWelfare` (the index type is nonempty because of `i`).  Split the integral with
`MeasureTheory.integral_sub`: the first part is `ValueDistribution.integral_iSup_update`
(with `prior_env` and `rivalCdf`), the second is `integral_sum_share_mul_update`.
Integrability: the status quo part as in `integral_sum_share_mul_update`; the supremum is
measurable (`Measurable.iSup`, `measurable_update_left`) and almost surely between `s` and
`P.dist.hi`. -/
theorem interimWelfare_env (i : ι) {s : ℝ} (hs : s ∈ Icc P.dist.lo P.dist.hi) :
    P.env.interimWelfare i s =
      P.dist.hi - (∫ u in s..P.dist.hi, P.rivalCdf u) - P.share i * s
        - (1 - P.share i) * P.dist.mean := by
  have : Nonempty ι := ⟨i⟩
  have hsq := P.integrable_sum_share_mul_update i s
  have hmw := P.env.integrable_maxWelfare_update i s
  simp only [P.env_maxWelfare] at hmw
  have hsup : Integrable (fun θ : ι → ℝ => ⨆ j, update θ i s j) P.env.prior :=
    (hmw.add hsq).congr (Filter.Eventually.of_forall fun θ => by simp)
  rw [Environment.interimWelfare, interim_def]
  simp only [P.env_maxWelfare]
  change ∫ θ, _ ∂P.env.prior = _
  rw [integral_sub hsup hsq, P.integral_sum_share_mul_update i s, prior_env,
    P.dist.integral_iSup_update i hs]
  simp only [rivalCdf_eq, ValueDistribution.maxCdf]
  ring

/-- **The worst-off valuation minimizes interim welfare.**

Proof sketch. Let `v = P.worstOffValue i` and `t` in the interval.  By `interimWelfare_env` at
`t` and at `v`, and additivity of the interval integral
(`intervalIntegral.integral_add_adjacent_intervals` with
`ValueDistribution.intervalIntegrable_maxCdf`),
`interimWelfare i t - interimWelfare i v = ∫ u in v..t, P.rivalCdf u - P.share i * (t - v)`.
Since `P.share i = P.rivalCdf v` (`rivalCdf_worstOffValue`) this is
`∫ u in v..t, (P.rivalCdf u - P.rivalCdf v)` (`intervalIntegral.integral_sub`,
`intervalIntegral.integral_const`), which is nonnegative by
`ValueDistribution.integral_maxCdf_sub_nonneg`. -/
theorem isMinOn_interimWelfare_worstOffValue [Nontrivial ι] (i : ι) :
    IsMinOn (P.env.interimWelfare i) (P.env.typeSet i) (P.worstOffValue i) := by
  intro t ht
  rw [P.env_typeSet] at ht
  set v := P.worstOffValue i
  have hv := P.worstOffValue_mem i
  show P.env.interimWelfare i v ≤ P.env.interimWelfare i t
  rw [P.interimWelfare_env i hv, P.interimWelfare_env i ht]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (P.dist.intervalIntegrable_maxCdf (Fintype.card ι - 1) v t)
    (P.dist.intervalIntegrable_maxCdf (Fintype.card ι - 1) t P.dist.hi)
  have hnn := P.dist.integral_maxCdf_sub_nonneg (Fintype.card ι - 1) v t
  rw [intervalIntegral.integral_sub (P.dist.intervalIntegrable_maxCdf _ v t)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hnn
  have hG : P.dist.maxCdf (Fintype.card ι - 1) v = P.share i := P.rivalCdf_worstOffValue i
  simp only [rivalCdf] at hadd ⊢
  rw [hG] at hnn
  nlinarith

/-- The least interim welfare of partner `i`, attained at the worst-off valuation. -/
theorem minInterimWelfare_env [Nontrivial ι] (i : ι) :
    P.env.minInterimWelfare i =
      P.dist.hi - (∫ u in P.worstOffValue i..P.dist.hi, P.rivalCdf u)
        - P.share i * P.worstOffValue i - (1 - P.share i) * P.dist.mean := by
  rw [← P.interimWelfare_env i (P.worstOffValue_mem i)]
  exact (Environment.interimWelfare_eq_minInterimWelfare (P.worstOffValue_mem i)
    (P.isMinOn_interimWelfare_worstOffValue i)).symm

/-- The least interim welfare of partner `i` in terms of the density of the highest rival
valuation: the expected highest rival valuation above the worst-off valuation, minus the
expected value of the other partners' shares. -/
theorem minInterimWelfare_env_eq_integral_rivalPdf [Nontrivial ι] (i : ι) :
    P.env.minInterimWelfare i =
      (∫ u in P.worstOffValue i..P.dist.hi, u * P.rivalPdf u)
        - (1 - P.share i) * P.dist.mean := by
  have h := P.dist.integral_id_mul_maxPdf (Fintype.card ι - 1) (P.worstOffValue_mem i)
  have h' : P.dist.maxCdf (Fintype.card ι - 1) (P.worstOffValue i) = P.share i :=
    P.rivalCdf_worstOffValue i
  rw [P.minInterimWelfare_env i]
  simp only [rivalPdf, rivalCdf, h, h']
  ring

omit [DecidableEq ι] in
/-- **Expected maximal welfare of a partnership**: the expected highest valuation minus the
expected value of the status quo, which is the mean valuation.

Proof sketch. Unfold `Environment.expectedMaxWelfare`, rewrite with `env_maxWelfare` and
`prior_env`, and split with `MeasureTheory.integral_sub`.  The first part is
`ValueDistribution.integral_iSup`.  The second is
`∑ i, P.share i * P.dist.mean = P.dist.mean` by `MeasureTheory.integral_finsetSum`,
`MeasureTheory.integral_const_mul`, `ValueDistribution.integral_eval`, `Finset.sum_mul` and
`P.sum_share`.  Integrability as in `interimWelfare_env`. -/
theorem expectedMaxWelfare_env [Nonempty ι] :
    P.env.expectedMaxWelfare =
      P.dist.hi - (∫ u in P.dist.lo..P.dist.hi, P.dist.maxCdf (Fintype.card ι) u)
        - P.dist.mean := by
  have hsq := P.integrable_sum_share_mul
  have hmw := P.env.integrable_maxWelfare
  have hsup : Integrable (fun θ : ι → ℝ => ⨆ j, θ j) P.env.prior :=
    (hmw.add hsq).congr (Filter.Eventually.of_forall fun θ => by simp [P.env_maxWelfare])
  rw [Environment.expectedMaxWelfare]
  simp only [P.env_maxWelfare]
  rw [integral_sub hsup hsq, integral_finsetSum _ fun j _ => (P.integrable_eval j).const_mul _]
  simp only [integral_const_mul, prior_env, P.dist.integral_eval, P.dist.integral_iSup]
  rw [← Finset.sum_mul, P.sum_share, one_mul]

end Partnership

end Auctions
