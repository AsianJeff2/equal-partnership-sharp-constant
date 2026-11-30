/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Value
import Auctions.Partnership.Law.Median
import Auctions.Partnership.Law.Prior

/-!
# The median-split rule for two partners with equal shares

Let `a` be a median of `L₀`, `b` a median of `L₁` and `m` a cut.  The median-split rule gives
the whole asset to partner `0` when `θ 1 ≤ θ 0`.  When `θ 0 < θ 1` it gives partner `0` the
share `1 - ℓ (θ 0)` if `θ 1 ≤ m`, the share `k (θ 1)` if `m < θ 0`, and nothing if
`θ 0 ≤ m < θ 1`, where `ℓ` and `k` are the lower-half selectors of `(L₀, a)` and `(L₁, b)`.  So
the rule is efficient outside the two regions `{θ 0 < θ 1 ≤ m}` and `{m < θ 0 < θ 1}`.  Inside
them partner `1` gets the asset, as efficiency requires, only when `θ 0` is in the lower half of
`L₀` selected by `ℓ` (first region) or `θ 1` is outside the lower half of `L₁` selected by `k`
(second region); otherwise partner `0` gets it (at `θ 0 = a` and at `θ 1 = b` the asset is
divided according to the atom weights).  In particular partner `0` gets the whole asset when
`a < θ 0 < θ 1 ≤ m` and when `m < θ 0 < θ 1 < b`.  The rule is defined at every real
profile.

This file computes the interim slopes of the rule at the share `1/2` at every real report and
shows that for `a < m < b` they are nondecreasing, nonpositive below `m` and nonnegative above
`m`.

## Main definitions

* `LawTwoPartner.splitShare`, `LawTwoPartner.splitRule`.

## Main statements

* `LawTwoPartner.interimSlope_splitRule_zero`, `LawTwoPartner.interimSlope_splitRule_one`: the
  interim slopes as expected shares.
* `LawTwoPartner.interimSlope_splitRule_zero_of_le`, `..._zero_of_lt`, `..._one_of_le`,
  `..._one_of_lt`: the interim slopes in closed form.
* `LawTwoPartner.monotone_interimSlope_splitRule_zero`, `..._one`,
  `LawTwoPartner.interimSlope_splitRule_nonpos`, `LawTwoPartner.interimSlope_splitRule_nonneg`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (L₀ L₁ : ValueLaw) (a b m : ℝ)

/-- Partner `0`'s final share under the median-split rule, as a real number. -/
noncomputable def splitShare (θ : Fin 2 → ℝ) : ℝ :=
  if θ 1 ≤ θ 0 then 1
  else if θ 1 ≤ m then 1 - L₀.lowerSel a (θ 0)
  else if m < θ 0 then L₁.lowerSel b (θ 1)
  else 0

variable {L₀ L₁ a b}

theorem splitShare_mem (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (θ : Fin 2 → ℝ) :
    splitShare L₀ L₁ a b m θ ∈ Icc (0 : ℝ) 1 := by
  unfold splitShare
  have hl := h₀.lowerSel_mem (θ 0)
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨by linarith [hl.2], by linarith [hl.1]⟩
  · exact h₁.lowerSel_mem (θ 1)
  · exact ⟨le_rfl, zero_le_one⟩

variable (L₀ L₁ a b)

theorem measurable_splitShare : Measurable (splitShare L₀ L₁ a b m) :=
  Measurable.ite (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0))
    measurable_const
    (Measurable.ite (measurableSet_le (measurable_pi_apply 1) measurable_const)
      (measurable_const.sub ((L₀.measurable_lowerSel a).comp (measurable_pi_apply 0)))
      (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0))
        ((L₁.measurable_lowerSel b).comp (measurable_pi_apply 1)) measurable_const))

/-- The median-split rule: `splitShare` as an element of the unit interval (projected to the
unit interval, which changes nothing when `a` and `b` are medians, `coe_splitRule`). -/
noncomputable def splitRule (θ : Fin 2 → ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (splitShare L₀ L₁ a b m θ)

theorem measurable_splitRule : Measurable (splitRule L₀ L₁ a b m) :=
  continuous_projIcc.measurable.comp (measurable_splitShare L₀ L₁ a b m)

variable {L₀ L₁ a b}

theorem coe_splitRule (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (θ : Fin 2 → ℝ) :
    (splitRule L₀ L₁ a b m θ : ℝ) = splitShare L₀ L₁ a b m θ := by
  rw [splitRule, Set.projIcc_of_mem zero_le_one (splitShare_mem m h₀ h₁ θ)]

/-! ### Interim slopes -/

/-- A measurable function with values in `[0, 1]` is integrable for a value law. -/
private theorem integrable_of_mem_unit {L : ValueLaw} {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) : Integrable f L.law :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun v => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hb v).1], (hb v).2⟩)

private theorem measurable_ite_le (z : ℝ) :
    Measurable fun v : ℝ => if v ≤ z then (1 : ℝ) else 0 :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    measurable_const

private theorem measurable_ite_lt (z : ℝ) :
    Measurable fun v : ℝ => if v < z then (1 : ℝ) else 0 :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    measurable_const

private theorem ite_mem_unit (p : Prop) [Decidable p] :
    (if p then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
  split_ifs <;> simp

/-- Partner `0`'s interim slope at any report is the expected share minus one half. -/
theorem interimSlope_splitRule_zero (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (s : ℝ) :
    (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 0 s =
      (∫ v, splitShare L₀ L₁ a b m ![s, v] ∂L₁.law) - 1 / 2 := by
  have hq : Measurable fun θ => (env (1 / 2) L₀ L₁).q 0 (splitRule L₀ L₁ a b m θ) :=
    ((env (1 / 2) L₀ L₁).measurable_q 0).comp (measurable_splitRule L₀ L₁ a b m)
  have hm : Measurable fun v : ℝ => splitShare L₀ L₁ a b m ![s, v] :=
    (measurable_splitShare L₀ L₁ a b m).comp
      (measurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨measurable_const, measurable_id⟩))
  have hi : Integrable (fun v : ℝ => splitShare L₀ L₁ a b m ![s, v]) L₁.law :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_le]
      have h := splitShare_mem m h₀ h₁ ![s, v]
      exact ⟨by linarith [h.1], h.2⟩)
  rw [Environment.interimSlope, interim_zero L₀ L₁ (1 / 2) hq s]
  simp only [env_q_zero, coe_splitRule m h₀ h₁]
  rw [integral_sub hi (integrable_const _), integral_const]
  simp

/-- Partner `1`'s interim slope at any report is one half minus partner `0`'s expected share. -/
theorem interimSlope_splitRule_one (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (t : ℝ) :
    (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 1 t =
      1 / 2 - ∫ v, splitShare L₀ L₁ a b m ![v, t] ∂L₀.law := by
  have hq : Measurable fun θ => (env (1 / 2) L₀ L₁).q 1 (splitRule L₀ L₁ a b m θ) :=
    ((env (1 / 2) L₀ L₁).measurable_q 1).comp (measurable_splitRule L₀ L₁ a b m)
  have hm : Measurable fun v : ℝ => splitShare L₀ L₁ a b m ![v, t] :=
    (measurable_splitShare L₀ L₁ a b m).comp
      (measurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨measurable_id, measurable_const⟩))
  have hi : Integrable (fun v : ℝ => splitShare L₀ L₁ a b m ![v, t]) L₀.law :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_le]
      have h := splitShare_mem m h₀ h₁ ![v, t]
      exact ⟨by linarith [h.1], h.2⟩)
  rw [Environment.interimSlope, interim_one L₀ L₁ (1 / 2) hq t]
  simp only [env_q_one, coe_splitRule m h₀ h₁]
  rw [integral_sub (integrable_const _) hi, integral_const]
  simp

/-- Partner `0`'s interim slope at a report `s ≤ m`:
`H m - ℓ s * (H m - H s) - 1/2`, with `H` the distribution function of `L₁`.

Proof sketch.  `interimSlope_splitRule_zero`.  For `s ≤ m`, `splitShare ![s, v] =
(if v ≤ s then 1 else 0) + (1 - ℓ s) * ((if v ≤ m then 1 else 0) - (if v ≤ s then 1 else 0))`
(cases `v ≤ s`, `s < v ≤ m`, `m < v`).  Integrate with `integral_add`, `integral_sub`,
`integral_const_mul`, `ValueLaw.integrable_ite_le`, `ValueLaw.integral_ite_le`,
`integral_const`; `ring`. -/
theorem interimSlope_splitRule_zero_of_le (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) {s : ℝ}
    (hs : s ≤ m) :
    (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 0 s =
      L₁.cdf m - L₀.lowerSel a s * (L₁.cdf m - L₁.cdf s) - 1 / 2 := by
  rw [interimSlope_splitRule_zero m h₀ h₁]
  have key : (fun v => splitShare L₀ L₁ a b m ![s, v]) = fun v =>
      (if v ≤ s then (1 : ℝ) else 0) +
        (1 - L₀.lowerSel a s) * ((if v ≤ m then (1 : ℝ) else 0) - (if v ≤ s then 1 else 0)) := by
    funext v
    simp only [splitShare, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases hvs : v ≤ s
    · simp [hvs, hvs.trans hs]
    · by_cases hvm : v ≤ m
      · simp [hvs, hvm]
      · simp [hvs, hvm, not_lt.2 hs]
  have hd : Integrable (fun v => (1 - L₀.lowerSel a s) *
      ((if v ≤ m then (1 : ℝ) else 0) - (if v ≤ s then 1 else 0))) L₁.law :=
    ((L₁.integrable_ite_le m).sub (L₁.integrable_ite_le s)).const_mul _
  rw [key, integral_add (L₁.integrable_ite_le s) hd, integral_const_mul,
    integral_sub (L₁.integrable_ite_le m) (L₁.integrable_ite_le s),
    L₁.integral_ite_le, L₁.integral_ite_le]
  ring

/-- Partner `0`'s interim slope at a report `s > m`: `0` for `s < b` and `H s - 1/2` for
`b ≤ s`.

Proof sketch.  `interimSlope_splitRule_zero`.  For `m < s`,
`splitShare ![s, v] = (if v ≤ s then 1 else 0) + k v - k v * (if v ≤ s then 1 else 0)` with
`k = L₁.lowerSel b` (cases `v ≤ s`, `s < v`).  The three integrals are `L₁.cdf s`, `1/2`
(`IsMedian.integral_lowerSel`) and `if s < b then L₁.cdf s else 1/2`
(`IsMedian.integral_lowerSel_mul_ite_le`); integrability of `k` and its products from
`measurable_lowerSel` and the bound `IsMedian.lowerSel_mem`.  `split_ifs` and `ring`. -/
theorem interimSlope_splitRule_zero_of_lt (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) {s : ℝ}
    (hs : m < s) :
    (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 0 s =
      (if s < b then 1 / 2 else L₁.cdf s) - 1 / 2 := by
  rw [interimSlope_splitRule_zero m h₀ h₁]
  have key : (fun v => splitShare L₀ L₁ a b m ![s, v]) = fun v =>
      (if v ≤ s then (1 : ℝ) else 0) + L₁.lowerSel b v -
        L₁.lowerSel b v * (if v ≤ s then 1 else 0) := by
    funext v
    simp only [splitShare, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases hvs : v ≤ s
    · simp [hvs]
    · have hmv : ¬ v ≤ m := fun h => hvs (h.trans hs.le)
      simp [hvs, hmv, hs]
  have hk : Integrable (L₁.lowerSel b) L₁.law :=
    integrable_of_mem_unit (L₁.measurable_lowerSel b) h₁.lowerSel_mem
  have hks : Integrable (fun v => L₁.lowerSel b v * (if v ≤ s then (1 : ℝ) else 0)) L₁.law :=
    integrable_of_mem_unit ((L₁.measurable_lowerSel b).mul (measurable_ite_le s)) fun v => by
      have h1 := h₁.lowerSel_mem v
      have h2 := ite_mem_unit (v ≤ s)
      exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  have hsk : Integrable (fun v => (if v ≤ s then (1 : ℝ) else 0) + L₁.lowerSel b v) L₁.law :=
    (L₁.integrable_ite_le s).add hk
  rw [key, integral_sub hsk hks,
    integral_add (L₁.integrable_ite_le s) hk, L₁.integral_ite_le, h₁.integral_lowerSel,
    h₁.integral_lowerSel_mul_ite_le]
  split_ifs <;> ring

/-- Partner `1`'s interim slope at a report `t ≤ m`: `P(v₀ < t) - 1/2` for `t ≤ a` and `0` for
`a < t`.

Proof sketch.  `interimSlope_splitRule_one`.  For `t ≤ m`,
`splitShare ![v, t] = 1 - ℓ v * (if v < t then 1 else 0)` (cases
`t ≤ v`, `v < t`).  The integral of the product is `if t ≤ a then L₀.cdfLeft t else 1/2`
(`IsMedian.integral_lowerSel_mul_ite_lt`); `split_ifs` and `ring`. -/
theorem interimSlope_splitRule_one_of_le (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) {t : ℝ}
    (ht : t ≤ m) :
    (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 1 t =
      (if t ≤ a then L₀.cdfLeft t else 1 / 2) - 1 / 2 := by
  rw [interimSlope_splitRule_one m h₀ h₁]
  have key : (fun v => splitShare L₀ L₁ a b m ![v, t]) = fun v =>
      1 - L₀.lowerSel a v * (if v < t then (1 : ℝ) else 0) := by
    funext v
    simp only [splitShare, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases htv : t ≤ v
    · simp [htv, not_lt.2 htv]
    · simp [htv, not_le.1 htv, ht]
  have hks : Integrable (fun v => L₀.lowerSel a v * (if v < t then (1 : ℝ) else 0)) L₀.law :=
    integrable_of_mem_unit ((L₀.measurable_lowerSel a).mul (measurable_ite_lt t)) fun v => by
      have h1 := h₀.lowerSel_mem v
      have h2 := ite_mem_unit (v < t)
      exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  rw [key, integral_sub (integrable_const _) hks, integral_const,
    h₀.integral_lowerSel_mul_ite_lt]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  split_ifs <;> ring

/-- Partner `1`'s interim slope at a report `t > m`:
`P(v₀ < t) - 1/2 - k t * (P(v₀ < t) - F m)`, with `F` the distribution function of `L₀`.

Proof sketch.  `interimSlope_splitRule_one`.  For `m < t`,
`splitShare ![v, t] = 1 - (if v < t then 1 else 0)
  + k t * ((if v < t then 1 else 0) - (if v ≤ m then 1 else 0))`
(cases `t ≤ v`, `m < v < t`, `v ≤ m`).  Integrate with `ValueLaw.integral_ite_lt` and
`ValueLaw.integral_ite_le`; `ring`. -/
theorem interimSlope_splitRule_one_of_lt (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) {t : ℝ}
    (ht : m < t) :
    (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 1 t =
      L₀.cdfLeft t - 1 / 2 - L₁.lowerSel b t * (L₀.cdfLeft t - L₀.cdf m) := by
  rw [interimSlope_splitRule_one m h₀ h₁]
  have key : (fun v => splitShare L₀ L₁ a b m ![v, t]) = fun v =>
      1 - (if v < t then (1 : ℝ) else 0) +
        L₁.lowerSel b t * ((if v < t then (1 : ℝ) else 0) - (if v ≤ m then 1 else 0)) := by
    funext v
    simp only [splitShare, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases htv : t ≤ v
    · have hvm : ¬ v ≤ m := fun h => (not_le.2 ht) (htv.trans h)
      simp [htv, not_lt.2 htv, hvm]
    · by_cases hvm : v ≤ m
      · simp [htv, not_le.1 htv, hvm, not_le.2 ht, not_lt.2 hvm]
      · simp [htv, not_le.1 htv, hvm, not_le.2 ht, not_le.1 hvm]
  have h1 : Integrable (fun v => 1 - (if v < t then (1 : ℝ) else 0)) L₀.law :=
    (integrable_const _).sub (L₀.integrable_ite_lt t)
  have h2 : Integrable (fun v => L₁.lowerSel b t *
      ((if v < t then (1 : ℝ) else 0) - (if v ≤ m then 1 else 0))) L₀.law :=
    ((L₀.integrable_ite_lt t).sub (L₀.integrable_ite_le m)).const_mul _
  rw [key, integral_add h1 h2,
    integral_sub (integrable_const _) (L₀.integrable_ite_lt t), integral_const_mul,
    integral_sub (L₀.integrable_ite_lt t) (L₀.integrable_ite_le m), integral_const,
    L₀.integral_ite_lt, L₀.integral_ite_le]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

/-! ### Monotonicity and signs -/

/-- Partner `0`'s interim slope is nondecreasing on `(-∞, m]`.

Proof sketch.  Let `s ≤ s' ≤ m` and use `interimSlope_splitRule_zero_of_le` twice:
`ℓ s * (H m - H s) ≥ ℓ s' * (H m - H s')` because `ℓ` is antitone and nonnegative
(`IsMedian.antitone_lowerSel`, `IsMedian.lowerSel_mem`) and `H m - H ·` is antitone and
nonnegative on `(-∞, m]` (`L₁.monotone_cdf`, `mul_le_mul`). -/
theorem monotoneOn_interimSlope_splitRule_zero_Iic (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) :
    MonotoneOn ((env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 0) (Iic m) := by
  intro s hs s' hs' hss'
  rw [interimSlope_splitRule_zero_of_le m h₀ h₁ (mem_Iic.1 hs),
    interimSlope_splitRule_zero_of_le m h₀ h₁ (mem_Iic.1 hs')]
  have hl : L₀.lowerSel a s' ≤ L₀.lowerSel a s := h₀.antitone_lowerSel hss'
  have hl0 := (h₀.lowerSel_mem s').1
  have hH : L₁.cdf s ≤ L₁.cdf s' := L₁.monotone_cdf hss'
  have hH0 : L₁.cdf s' ≤ L₁.cdf m := L₁.monotone_cdf (mem_Iic.1 hs')
  have := mul_le_mul hl (sub_le_sub_left hH (L₁.cdf m)) (sub_nonneg.2 hH0)
    ((h₀.lowerSel_mem s).1)
  linarith

/-- For `m < b`, partner `0`'s interim slope is nondecreasing on `[m, ∞)`.

Proof sketch.  Let `m ≤ s ≤ s'`.  If `s = m < s'`: the left value is `H m - 1/2 ≤ 0`
(`interimSlope_splitRule_zero_of_le le_rfl`, `sub_self`, `mul_zero`, `h₁.cdf_le_half hmb`) and
the right value is `0` or `H s' - 1/2 ≥ 0` (`interimSlope_splitRule_zero_of_lt`,
`h₁.half_le_cdf`).  If `m < s`: both values are given by `interimSlope_splitRule_zero_of_lt`;
cases on `s < b`, `s' < b`, with `h₁.half_le_cdf` and `L₁.monotone_cdf`. -/
theorem monotoneOn_interimSlope_splitRule_zero_Ici (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b)
    (hmb : m < b) :
    MonotoneOn ((env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 0) (Ici m) := by
  intro s hs s' hs' hss'
  rcases (mem_Ici.1 hs).eq_or_lt with rfl | hms
  · rcases (mem_Ici.1 hs').eq_or_lt with rfl | hms'
    · exact le_rfl
    rw [interimSlope_splitRule_zero_of_le m h₀ h₁ le_rfl,
      interimSlope_splitRule_zero_of_lt m h₀ h₁ hms']
    have := h₁.cdf_le_half hmb
    split_ifs with hb
    · linarith
    · linarith [h₁.half_le_cdf (not_lt.1 hb)]
  · rw [interimSlope_splitRule_zero_of_lt m h₀ h₁ hms,
      interimSlope_splitRule_zero_of_lt m h₀ h₁ (hms.trans_le hss')]
    split_ifs with hb hb' hb'
    · exact le_rfl
    · linarith [h₁.half_le_cdf (not_lt.1 hb')]
    · exact absurd (hss'.trans_lt hb') hb
    · linarith [L₁.monotone_cdf hss']

/-- Partner `0`'s interim slope is nondecreasing on the real line (the hypothesis `a < m` is not
used). -/
theorem monotone_interimSlope_splitRule_zero (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b)
    (_ham : a < m) (hmb : m < b) :
    Monotone ((env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 0) :=
  (monotoneOn_interimSlope_splitRule_zero_Iic m h₀ h₁).Iic_union_Ici
    (monotoneOn_interimSlope_splitRule_zero_Ici m h₀ h₁ hmb)

/-- Partner `1`'s interim slope is nondecreasing on `(-∞, m]`.

Proof sketch.  Let `t ≤ t' ≤ m` and use `interimSlope_splitRule_one_of_le` twice.  If `t' ≤ a`:
`L₀.monotone_cdfLeft`.  If `t ≤ a < t'`: `h₀.cdfLeft_le_half`.  If `a < t`: both values are
`0`. -/
theorem monotoneOn_interimSlope_splitRule_one_Iic (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) :
    MonotoneOn ((env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 1) (Iic m) := by
  intro t ht t' ht' htt'
  rw [interimSlope_splitRule_one_of_le m h₀ h₁ (mem_Iic.1 ht),
    interimSlope_splitRule_one_of_le m h₀ h₁ (mem_Iic.1 ht')]
  split_ifs with ha ha' ha'
  · linarith [L₀.monotone_cdfLeft htt']
  · linarith [h₀.cdfLeft_le_half ha]
  · exact absurd (htt'.trans ha') ha
  · exact le_rfl

/-- For `a < m`, partner `1`'s interim slope is nondecreasing on `[m, ∞)`.

Proof sketch.  For `m < t` the value is `(1 - k t) * (F⁻ t - F m) + (F m - 1/2)`
(`interimSlope_splitRule_one_of_lt`, `ring`), with `0 ≤ 1 - k t` (`h₁.lowerSel_mem`),
`0 ≤ F⁻ t - F m` (`L₀.cdf_le_cdfLeft`) and `1/2 ≤ F m` (`h₀.half_le_cdf ham.le`).  Let
`m ≤ t ≤ t'`.  If `t = m < t'`: the left value is `0` (`interimSlope_splitRule_one_of_le le_rfl`
and `a < m`) and the right value is nonnegative.  If `m < t`: `1 - k` and `F⁻ - F m` are
nonnegative and nondecreasing (`h₁.antitone_lowerSel`, `L₀.monotone_cdfLeft`), `mul_le_mul`. -/
theorem monotoneOn_interimSlope_splitRule_one_Ici (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b)
    (ham : a < m) :
    MonotoneOn ((env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 1) (Ici m) := by
  have hFm : 1 / 2 ≤ L₀.cdf m := h₀.half_le_cdf ham.le
  have hpos : ∀ t, m < t →
      0 ≤ (1 - L₁.lowerSel b t) * (L₀.cdfLeft t - L₀.cdf m) := fun t ht =>
    mul_nonneg (sub_nonneg.2 (h₁.lowerSel_mem t).2) (sub_nonneg.2 (L₀.cdf_le_cdfLeft ht))
  intro t ht t' ht' htt'
  rcases (mem_Ici.1 ht).eq_or_lt with rfl | hmt
  · rcases (mem_Ici.1 ht').eq_or_lt with rfl | hmt'
    · exact le_rfl
    rw [interimSlope_splitRule_one_of_le m h₀ h₁ le_rfl,
      interimSlope_splitRule_one_of_lt m h₀ h₁ hmt']
    simp only [not_le.2 ham, ↓reduceIte]
    linarith [hpos t' hmt']
  · rw [interimSlope_splitRule_one_of_lt m h₀ h₁ hmt,
      interimSlope_splitRule_one_of_lt m h₀ h₁ (hmt.trans_le htt')]
    have := mul_le_mul (sub_le_sub_left (h₁.antitone_lowerSel htt') 1)
      (sub_le_sub_right (L₀.monotone_cdfLeft htt') (L₀.cdf m))
      (sub_nonneg.2 (L₀.cdf_le_cdfLeft hmt)) (sub_nonneg.2 (h₁.lowerSel_mem t').2)
    linarith

/-- Partner `1`'s interim slope is nondecreasing on the real line (the hypothesis `m < b` is not
used). -/
theorem monotone_interimSlope_splitRule_one (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b)
    (ham : a < m) (_hmb : m < b) :
    Monotone ((env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) 1) :=
  (monotoneOn_interimSlope_splitRule_one_Iic m h₀ h₁).Iic_union_Ici
    (monotoneOn_interimSlope_splitRule_one_Ici m h₀ h₁ ham)

/-- Below the cut both interim slopes are nonpositive (the hypothesis `a < m` is not used).

Proof sketch.  `fin_cases i` and the closed forms at `u ≤ m`.  Partner `0`:
`H m - ℓ u * (H m - H u) ≤ H m ≤ 1/2` (`h₁.cdf_le_half hmb`, `L₁.monotone_cdf`,
`mul_nonneg`).  Partner `1`: `L₀.cdfLeft u ≤ 1/2` for `u ≤ a` (`h₀.cdfLeft_le_half`), and the
value is `0` for `a < u`. -/
theorem interimSlope_splitRule_nonpos (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (_ham : a < m)
    (hmb : m < b) (i : Fin 2) {u : ℝ} (hu : u < m) :
    (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) i u ≤ 0 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [interimSlope_splitRule_zero_of_le m h₀ h₁ hu.le]
    have := mul_nonneg (h₀.lowerSel_mem u).1 (sub_nonneg.2 (L₁.monotone_cdf hu.le))
    linarith [h₁.cdf_le_half hmb]
  · rw [interimSlope_splitRule_one_of_le m h₀ h₁ hu.le]
    split_ifs with ha
    · linarith [h₀.cdfLeft_le_half ha]
    · simp

/-- Above the cut both interim slopes are nonnegative (the hypothesis `m < b` is not used).

Proof sketch.  `fin_cases i` and the closed forms at `m < u`.  Partner `0`: `0`, or
`H u - 1/2 ≥ 0` for `b ≤ u` (`h₁.half_le_cdf`).  Partner `1`:
`F⁻ u - 1/2 - k u * (F⁻ u - F m) ≥ F m - 1/2 ≥ 0` because `0 ≤ F⁻ u - F m`
(`L₀.cdf_le_cdfLeft hu`), `k u ≤ 1` and `h₀.half_le_cdf ham.le`. -/
theorem interimSlope_splitRule_nonneg (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (ham : a < m)
    (_hmb : m < b) (i : Fin 2) {u : ℝ} (hu : m < u) :
    0 ≤ (env (1 / 2) L₀ L₁).interimSlope (splitRule L₀ L₁ a b m) i u := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [interimSlope_splitRule_zero_of_lt m h₀ h₁ hu]
    split_ifs with hb
    · simp
    · linarith [h₁.half_le_cdf (not_lt.1 hb)]
  · rw [interimSlope_splitRule_one_of_lt m h₀ h₁ hu]
    have := mul_nonneg (sub_nonneg.2 (h₁.lowerSel_mem u).2)
      (sub_nonneg.2 (L₀.cdf_le_cdfLeft hu))
    linarith [h₀.half_le_cdf ham.le]

/-- Sanity check: when partner `0`'s value is at least partner `1`'s, partner `0` gets the whole
asset; when `θ 0 ≤ m < θ 1`, partner `1` gets it. -/
example (θ : Fin 2 → ℝ) :
    (θ 1 ≤ θ 0 → splitShare L₀ L₁ a b m θ = 1) ∧
      (θ 0 ≤ m → m < θ 1 → splitShare L₀ L₁ a b m θ = 0) := by
  refine ⟨fun h => by simp [splitShare, h], fun h0 h1 => ?_⟩
  simp [splitShare, not_le.2 (h0.trans_lt h1), not_le.2 h1, not_lt.2 h0]

end LawTwoPartner

end Auctions
