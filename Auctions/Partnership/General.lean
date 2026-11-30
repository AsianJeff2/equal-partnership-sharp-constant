/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.FewAgents
import Auctions.Partnership.Basic
import Auctions.Probability.ValueLaw

/-!
# Dissolving a partnership efficiently, for arbitrary value laws

Cramton, Gibbons and Klemperer characterize the partnerships that can be dissolved efficiently
when the valuations have a density.  This file states the characterization for an arbitrary
law of the valuations on `[lo, hi]` (`ValueLaw`: atoms allowed), with the condition written in
terms of the distribution function `F` alone.

With `n` partners let `G = F ^ (n - 1)`.  A valuation `v` in the interval is *worst-off* for
partner `i`, of share `rᵢ`, when `G ≤ rᵢ` below `v` and `rᵢ ≤ G` above `v`
(`LawPartnership.IsWorstOff`); the quantile `inf {u | rᵢ ≤ G u}` is one
(`LawPartnership.worstOffValue`), and so is every solution of `G v = rᵢ`.  For worst-off
valuations `vᵢ` the surplus of the generalized VCG mechanism is

`∑ i, (hi - vᵢ * rᵢ - ∫ u in vᵢ..hi, G u) - (n - 1) * (hi - ∫ u in lo..hi, F u ^ n)`

(`LawPartnership.vcgSurplus_env_of_isWorstOff`), which is the right side of
`Partnership.dissolutionSurplus_eq`, and an efficient, Bayesian incentive compatible, interim
individually rational, budget balanced mechanism exists if and only if this number is
nonnegative (`LawPartnership.exists_mechanism_iff`).  One partner is allowed.

The Stieltjes form of the condition in the paper (integrals against `dG`) is not stated.

## Main definitions

* `Auctions.LawPartnership`, `LawPartnership.env`.
* `LawPartnership.rivalCdf`, `LawPartnership.IsWorstOff`, `LawPartnership.worstOffValue`.
* `LawPartnership.cdfSurplusAt`, `LawPartnership.cdfSurplus`.

## Main statements

* `LawPartnership.IsWorstOff.isMinOn_interimWelfare`: a worst-off valuation minimizes interim
  welfare.
* `LawPartnership.vcgSurplus_env`: the VCG surplus is `cdfSurplus`.
* `LawPartnership.exists_mechanism_iff`: the characterization.

## References

* P. Cramton, R. Gibbons and P. Klemperer, *Dissolving a partnership efficiently*,
  Econometrica 55 (1987), Theorem 1.
-/

open MeasureTheory Function Set

namespace Auctions

/-- A partnership whose partners' valuations are independent draws from an arbitrary law on an
interval: ownership shares, nonnegative and summing to one, and the law. -/
structure LawPartnership (ι : Type*) [Fintype ι] where
  /-- The share of the asset initially owned by each partner. -/
  share : ι → ℝ
  /-- Shares are nonnegative. -/
  share_nonneg : ∀ i, 0 ≤ share i
  /-- Shares sum to one. -/
  sum_share : ∑ i, share i = 1
  /-- The common law of the partners' valuations. -/
  law : ValueLaw

namespace LawPartnership

variable {ι : Type*} [Fintype ι] (P : LawPartnership ι)

theorem share_le_one (i : ι) : P.share i ≤ 1 := by
  rw [← P.sum_share]
  exact Finset.single_le_sum (fun j _ => P.share_nonneg j) (Finset.mem_univ i)

/-- The environment of a partnership: the alternatives are the share vectors, partner `i` of
valuation `t` values the share vector `x`, net of the initial share, at `(x i - share i) * t`,
and valuations are independent with the common law. -/
noncomputable def env : Environment ι (shareSimplex ι) where
  lo _ := P.law.lo
  hi _ := P.law.hi
  μ _ := P.law.law
  isProbabilityMeasure_μ _ := inferInstance
  μ_Icc _ := P.law.law_Icc
  q i x := x.1 i - P.share i
  c _ _ := 0
  measurable_q i := ((measurable_pi_apply i).comp measurable_subtype_coe).sub_const _
  measurable_c _ := measurable_const
  bounded_q i := ⟨1 + |P.share i|, fun x => by
    have h0 : 0 ≤ x.1 i := x.2.1 i
    have h1 : x.1 i ≤ 1 := by
      rw [← x.2.2]
      exact Finset.single_le_sum (fun j _ => x.2.1 j) (Finset.mem_univ i)
    calc |x.1 i - P.share i| ≤ |x.1 i| + |P.share i| := abs_sub _ _
      _ ≤ 1 + |P.share i| := by rw [abs_of_nonneg h0]; linarith⟩
  bounded_c _ := ⟨0, fun _ => by simp⟩

theorem env_typeSet (i : ι) : P.env.typeSet i = Icc P.law.lo P.law.hi := rfl

theorem prior_env : P.env.prior = Measure.pi fun _ : ι => P.law.law := rfl

/-- A partner's value from a share vector, net of the initial share. -/
@[simp]
theorem env_value (i : ι) (x : shareSimplex ι) (t : ℝ) :
    P.env.value i x t = (x.1 i - P.share i) * t := by
  simp [Environment.value, env]

/-- Welfare from a share vector: the value of the new shares minus the value of the status
quo. -/
theorem env_welfare (x : shareSimplex ι) (θ : ι → ℝ) :
    P.env.welfare x θ = ∑ i, x.1 i * θ i - ∑ i, P.share i * θ i := by
  simp [Environment.welfare, sub_mul, Finset.sum_sub_distrib]

/-- The maximal welfare is the highest valuation minus the value of the status quo.

Proof sketch. As `Partnership.env_maxWelfare`, whose proof uses the shares only: welfare is
`∑ i, x i * θ i - ∑ i, share i * θ i`, at most `(⨆ i, θ i) - ∑ i, share i * θ i` by
`sum_mul_le_iSup`, with equality at `Partnership.vertex i` for a partner `i` of highest
valuation (`Partnership.sum_vertex_mul`). -/
theorem env_maxWelfare [Nonempty ι] (θ : ι → ℝ) :
    P.env.maxWelfare θ = (⨆ i, θ i) - ∑ i, P.share i * θ i := by
  classical
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := θ)
  have : Nonempty (shareSimplex ι) := ⟨Partnership.vertex i⟩
  refine le_antisymm (P.env.maxWelfare_le fun x => ?_) ?_
  · rw [env_welfare]
    linarith [Partnership.sum_mul_le_iSup x.2 θ]
  · have h := P.env.welfare_le_maxWelfare (Partnership.vertex i) θ
    rwa [env_welfare, Partnership.sum_vertex_mul, hi] at h

/-- A measurable efficient allocation rule exists: give the whole asset to a partner of
highest valuation.

Proof sketch. As `Partnership.exists_measurable_isEfficient`: `exists_measurable_argmax` for
`f i θ = θ i` with the discrete measurable space on `ι`, composed with `Partnership.vertex`;
efficiency because the welfare of `vertex i` at `θ` is `θ i - ∑ j, share j * θ j`
(`Partnership.sum_vertex_mul`), which is `env_maxWelfare` when `θ i` is the highest
valuation, and `Environment.welfare_le_maxWelfare`. -/
theorem exists_measurable_isEfficient [Nonempty ι] :
    ∃ k : (ι → ℝ) → shareSimplex ι, Measurable k ∧ P.env.IsEfficient k := by
  classical
  let : MeasurableSpace ι := ⊤
  obtain ⟨m, hm, hmax⟩ := exists_measurable_argmax (α := ι → ℝ) (β := ι)
    (f := fun i θ => θ i) fun i => measurable_pi_apply i
  refine ⟨fun θ => Partnership.vertex (m θ),
    (measurable_from_top (f := Partnership.vertex)).comp hm, fun θ _ x => ?_⟩
  rw [env_welfare, env_welfare, Partnership.sum_vertex_mul]
  have h1 := Partnership.sum_mul_le_iSup x.2 θ
  have h2 : (⨆ j, θ j) ≤ θ (m θ) := ciSup_le fun j => hmax θ j
  linarith

/-- The distribution function of the highest valuation among the rivals of a partner: with `n`
partners, `F u ^ (n - 1)`.  This is `G` in Cramton, Gibbons and Klemperer. -/
noncomputable def rivalCdf (u : ℝ) : ℝ :=
  P.law.cdf u ^ (Fintype.card ι - 1)

theorem rivalCdf_nonneg (u : ℝ) : 0 ≤ P.rivalCdf u :=
  pow_nonneg (P.law.cdf_nonneg u) _

theorem monotone_rivalCdf : Monotone P.rivalCdf := fun _ _ h =>
  pow_le_pow_left₀ (P.law.cdf_nonneg _) (P.law.monotone_cdf h) _

theorem rivalCdf_of_hi_le {u : ℝ} (hu : P.law.hi ≤ u) : P.rivalCdf u = 1 := by
  rw [rivalCdf, P.law.cdf_of_hi_le hu, one_pow]

/-- The valuation `v` of the interval is worst-off for partner `i`: the rivals' distribution
function is at most the share of `i` below `v` and at least the share above `v`.  That is, `v`
is a quantile of order `share i` of the highest valuation among the rivals. -/
def IsWorstOff (i : ι) (v : ℝ) : Prop :=
  v ∈ Icc P.law.lo P.law.hi ∧ (∀ u ∈ Icc P.law.lo P.law.hi, u < v → P.rivalCdf u ≤ P.share i) ∧
    ∀ u ∈ Icc P.law.lo P.law.hi, v < u → P.share i ≤ P.rivalCdf u

variable {P} in
theorem IsWorstOff.mem_Icc {i : ι} {v : ℝ} (h : P.IsWorstOff i v) :
    v ∈ Icc P.law.lo P.law.hi :=
  h.1

/-- A solution of `rivalCdf v = share i` in the interval is worst-off. -/
theorem isWorstOff_of_rivalCdf_eq {i : ι} {v : ℝ} (hv : v ∈ Icc P.law.lo P.law.hi)
    (h : P.rivalCdf v = P.share i) : P.IsWorstOff i v :=
  ⟨hv, fun _ _ hu => h ▸ P.monotone_rivalCdf hu.le, fun _ _ hu => h ▸ P.monotone_rivalCdf hu.le⟩

/-- The least valuation at which the rivals' distribution function reaches the share of
partner `i`.  When the law has no atoms it solves `rivalCdf v = share i`. -/
noncomputable def worstOffValue (i : ι) : ℝ :=
  sInf {u | u ∈ Icc P.law.lo P.law.hi ∧ P.share i ≤ P.rivalCdf u}

/-- The quantile `worstOffValue i` is worst-off.

Proof sketch. The set `S = {u ∈ Icc lo hi | share i ≤ rivalCdf u}` contains `hi`
(`rivalCdf_of_hi_le`, `share_le_one`) and is bounded below by `lo`.  So `sInf S ∈ Icc lo hi`
(`le_csInf`, `csInf_le`).  A point `u < sInf S` of the interval is not in `S`
(`notMem_of_lt_csInf`), so `rivalCdf u < share i`.  For `sInf S < u` there is `w ∈ S` with
`w < u` (`exists_lt_of_csInf_lt`), and `share i ≤ rivalCdf w ≤ rivalCdf u`
(`monotone_rivalCdf`). -/
theorem isWorstOff_worstOffValue (i : ι) : P.IsWorstOff i (P.worstOffValue i) := by
  set S := {u | u ∈ Icc P.law.lo P.law.hi ∧ P.share i ≤ P.rivalCdf u} with hS
  have hhi : P.law.hi ∈ S :=
    ⟨⟨P.law.lo_le_hi, le_rfl⟩, by rw [P.rivalCdf_of_hi_le le_rfl]; exact P.share_le_one i⟩
  have hne : S.Nonempty := ⟨_, hhi⟩
  have hbdd : BddBelow S := ⟨P.law.lo, fun u hu => hu.1.1⟩
  have hmem : P.worstOffValue i ∈ Icc P.law.lo P.law.hi :=
    ⟨le_csInf hne fun u hu => hu.1.1, csInf_le hbdd hhi⟩
  refine ⟨hmem, fun u hu hlt => ?_, fun u hu hlt => ?_⟩
  · have hnot : u ∉ S := notMem_of_lt_csInf hlt hbdd
    simp only [hS, mem_ofPred_eq, not_and, not_le] at hnot
    exact (hnot hu).le
  · obtain ⟨w, hw, hwu⟩ := exists_lt_of_csInf_lt hne hlt
    exact hw.2.trans (P.monotone_rivalCdf hwu.le)

theorem worstOffValue_mem (i : ι) : P.worstOffValue i ∈ Icc P.law.lo P.law.hi :=
  (P.isWorstOff_worstOffValue i).mem_Icc

/-- A coordinate of the valuation profile is integrable for the prior. -/
theorem integrable_eval (j : ι) : Integrable (fun θ : ι → ℝ => θ j) P.env.prior :=
  P.env.integrable_of_abs_le_on_typeBox (measurable_pi_apply j) fun _ hθ =>
    abs_le_max_abs_abs ((Environment.mem_typeBox.1 hθ j).1) ((Environment.mem_typeBox.1 hθ j).2)

/-- The value of the status quo is integrable for the prior. -/
theorem integrable_sum_share_mul :
    Integrable (fun θ : ι → ℝ => ∑ j, P.share j * θ j) P.env.prior :=
  integrable_finsetSum _ fun j _ => (P.integrable_eval j).const_mul _

variable [DecidableEq ι]

/-- The shares of the partners other than `i` sum to `1 - share i`. -/
theorem sum_erase_share (i : ι) : ∑ j ∈ Finset.univ.erase i, P.share j = 1 - P.share i := by
  rw [← P.sum_share, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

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

/-- The expected value of the status quo when partner `i` has the valuation `s`. -/
theorem integral_sum_share_mul_update (i : ι) (s : ℝ) :
    ∫ θ, ∑ j, P.share j * update θ i s j ∂P.env.prior =
      P.share i * s + (1 - P.share i) * P.law.mean := by
  rw [integral_finsetSum _ fun j _ => P.integrable_share_mul_update i s j,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h : ∀ j ∈ Finset.univ.erase i,
      ∫ θ, P.share j * update θ i s j ∂P.env.prior = P.share j * P.law.mean := by
    intro j hj
    simp only [update_of_ne (Finset.ne_of_mem_erase hj), integral_const_mul, prior_env,
      P.law.integral_eval]
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, P.sum_erase_share]
  simp

/-- **Interim welfare of a partner.**

Proof sketch. As `Partnership.interimWelfare_env`: by `env_maxWelfare`,
`maxWelfare (update θ i s) = (⨆ j, update θ i s j) - ∑ j, share j * update θ i s j`.  The
first term integrates to `hi - ∫ u in s..hi, rivalCdf u` (`ValueLaw.integral_iSup_update`);
the second to `share i * s + (1 - share i) * mean` (`integral_finsetSum`,
`Finset.add_sum_erase`, `update_self`, `update_of_ne`, `ValueLaw.integral_eval`, and
`∑ j ∈ univ.erase i, share j = 1 - share i`).  Integrability: both terms are bounded on the
type box (`Environment.integrable_maxWelfare_update` for the sum of the two). -/
theorem interimWelfare_env (i : ι) {s : ℝ} (hs : s ∈ Icc P.law.lo P.law.hi) :
    P.env.interimWelfare i s =
      P.law.hi - (∫ u in s..P.law.hi, P.rivalCdf u) - P.share i * s
        - (1 - P.share i) * P.law.mean := by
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
    P.law.integral_iSup_update i hs]
  simp only [rivalCdf]
  ring

/-- A worst-off valuation minimizes interim welfare.

Proof sketch. For `t` in the interval, by `interimWelfare_env` twice and
`intervalIntegral.integral_interval_sub_left` (`Monotone.intervalIntegrable`), the difference
`interimWelfare i t - interimWelfare i v` is `∫ u in v..t, (rivalCdf u - share i)`.  If
`v ≤ t` the integrand is nonnegative on `Ioc v t` (`intervalIntegral.integral_nonneg` after
`integral_of_le` and `setIntegral_nonneg`).  If `t < v` the integral is
`∫ u in t..v, (share i - rivalCdf u)`, and the integrand is nonnegative on `Ioo t v`
(`integral_Ioc_eq_integral_Ioo`). -/
theorem IsWorstOff.isMinOn_interimWelfare {i : ι} {v : ℝ} (h : P.IsWorstOff i v) :
    IsMinOn (P.env.interimWelfare i) (P.env.typeSet i) v := by
  intro t ht
  rw [P.env_typeSet] at ht
  have hv := h.mem_Icc
  show P.env.interimWelfare i v ≤ P.env.interimWelfare i t
  rw [P.interimWelfare_env i hv, P.interimWelfare_env i ht]
  have hint : ∀ a b, IntervalIntegrable P.rivalCdf volume a b := fun a b =>
    P.monotone_rivalCdf.intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hint v t) (hint t P.law.hi)
  have hdiff : ∫ u in v..t, (P.rivalCdf u - P.share i) =
      (∫ u in v..t, P.rivalCdf u) - (t - v) * P.share i := by
    rw [intervalIntegral.integral_sub (hint v t) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  suffices hnn : 0 ≤ ∫ u in v..t, (P.rivalCdf u - P.share i) by nlinarith
  rcases le_or_gt v t with hvt | htv
  · rw [intervalIntegral.integral_of_le hvt]
    refine setIntegral_nonneg measurableSet_Ioc fun u hu => ?_
    exact sub_nonneg.2 (h.2.2 u ⟨hv.1.trans hu.1.le, hu.2.trans ht.2⟩ hu.1)
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le htv.le,
      integral_Ioc_eq_integral_Ioo, ← integral_neg]
    refine setIntegral_nonneg measurableSet_Ioo fun u hu => ?_
    have := h.2.1 u ⟨ht.1.trans hu.1.le, hu.2.le.trans hv.2⟩ hu.2
    linarith

/-- The least interim welfare of partner `i`, attained at any worst-off valuation. -/
theorem IsWorstOff.minInterimWelfare_env {i : ι} {v : ℝ} (h : P.IsWorstOff i v) :
    P.env.minInterimWelfare i =
      P.law.hi - (∫ u in v..P.law.hi, P.rivalCdf u) - P.share i * v
        - (1 - P.share i) * P.law.mean := by
  rw [← P.interimWelfare_env i h.mem_Icc]
  exact (Environment.interimWelfare_eq_minInterimWelfare h.mem_Icc
    (h.isMinOn_interimWelfare P)).symm

/-- **Expected maximal welfare.**

Proof sketch. As `Partnership.expectedMaxWelfare_env`: `env_maxWelfare`, `integral_sub`,
`ValueLaw.integral_iSup`, and `∑ i, share i * mean = mean` (`ValueLaw.integral_eval`,
`P.sum_share`). -/
theorem expectedMaxWelfare_env [Nonempty ι] :
    P.env.expectedMaxWelfare =
      P.law.hi - (∫ u in P.law.lo..P.law.hi, P.law.cdf u ^ Fintype.card ι) - P.law.mean := by
  have hsq := P.integrable_sum_share_mul
  have hmw := P.env.integrable_maxWelfare
  have hsup : Integrable (fun θ : ι → ℝ => ⨆ j, θ j) P.env.prior :=
    (hmw.add hsq).congr (Filter.Eventually.of_forall fun θ => by simp [P.env_maxWelfare])
  rw [Environment.expectedMaxWelfare]
  simp only [P.env_maxWelfare]
  rw [integral_sub hsup hsq, integral_finsetSum _ fun j _ => (P.integrable_eval j).const_mul _]
  simp only [integral_const_mul, prior_env, P.law.integral_eval, P.law.integral_iSup]
  rw [← Finset.sum_mul, P.sum_share, one_mul]

/-- The Cramton–Gibbons–Klemperer sum in terms of the distribution function, at the valuations
`v i`: `∑ i, (hi - vᵢ * rᵢ - ∫ u in vᵢ..hi, G u) - (n - 1) * (hi - ∫ u in lo..hi, F u ^ n)`. -/
noncomputable def cdfSurplusAt (v : ι → ℝ) : ℝ :=
  ∑ i, (P.law.hi - v i * P.share i - ∫ u in v i..P.law.hi, P.rivalCdf u)
    - ((Fintype.card ι : ℝ) - 1)
      * (P.law.hi - ∫ u in P.law.lo..P.law.hi, P.law.cdf u ^ Fintype.card ι)

/-- The Cramton–Gibbons–Klemperer sum at the quantiles `worstOffValue`. -/
noncomputable def cdfSurplus : ℝ :=
  P.cdfSurplusAt P.worstOffValue

/-- **The VCG surplus of a partnership is the Cramton–Gibbons–Klemperer sum**, at any
worst-off valuations.

Proof sketch. As `Partnership.vcgSurplus_env`: unfold `Environment.vcgSurplus` and
`cdfSurplusAt`, rewrite with `IsWorstOff.minInterimWelfare_env` and `expectedMaxWelfare_env`;
the mean cancels because `∑ i, (1 - share i) = n - 1` (`Finset.sum_sub_distrib`,
`Finset.sum_const`, `Finset.card_univ`, `P.sum_share`). -/
theorem vcgSurplus_env_of_isWorstOff [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, P.IsWorstOff i (v i)) :
    P.env.vcgSurplus = P.cdfSurplusAt v := by
  have hsum : ∑ i, (1 - P.share i) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, P.sum_share,
      mul_one]
  have hterms : ∑ i, P.env.minInterimWelfare i =
      ∑ i, (P.law.hi - v i * P.share i - ∫ u in v i..P.law.hi, P.rivalCdf u)
        - (∑ i, (1 - P.share i)) * P.law.mean := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hv i).minInterimWelfare_env P]
    ring
  rw [Environment.vcgSurplus, hterms, hsum, P.expectedMaxWelfare_env, cdfSurplusAt]
  ring

theorem vcgSurplus_env [Nonempty ι] : P.env.vcgSurplus = P.cdfSurplus :=
  P.vcgSurplus_env_of_isWorstOff P.isWorstOff_worstOffValue

/-- The sum does not depend on the choice of worst-off valuations. -/
theorem cdfSurplusAt_eq_cdfSurplus [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, P.IsWorstOff i (v i)) :
    P.cdfSurplusAt v = P.cdfSurplus :=
  (P.vcgSurplus_env_of_isWorstOff hv).symm.trans P.vcgSurplus_env

/-- **Headline** (Cramton–Gibbons–Klemperer, Theorem 1, for an arbitrary law of the
valuations).  A partnership with at least one partner has an efficient, Bayesian incentive
compatible, interim individually rational and ex post budget balanced mechanism if and only if
`0 ≤ ∑ i, (hi - vᵢ * rᵢ - ∫ u in vᵢ..hi, G u) - (n - 1) * (hi - ∫ u in lo..hi, F u ^ n)`, where
`vᵢ` is the least valuation with `rᵢ ≤ G vᵢ`. -/
theorem exists_mechanism_iff [Nonempty ι] :
    (∃ M : Mechanism P.env, M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced) ↔
      0 ≤ P.cdfSurplus := by
  rw [P.env.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus_nonneg,
    P.vcgSurplus_env]
  exact and_iff_right P.exists_measurable_isEfficient

/-- **Headline**, with any worst-off valuations `vᵢ` in place of the quantiles, for instance
solutions of `G vᵢ = rᵢ` (`isWorstOff_of_rivalCdf_eq`). -/
theorem exists_mechanism_iff_of_isWorstOff [Nonempty ι] {v : ι → ℝ}
    (hv : ∀ i, P.IsWorstOff i (v i)) :
    (∃ M : Mechanism P.env, M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced) ↔
      0 ≤ P.cdfSurplusAt v := by
  rw [P.exists_mechanism_iff, P.cdfSurplusAt_eq_cdfSurplus hv]

end LawPartnership

end Auctions
