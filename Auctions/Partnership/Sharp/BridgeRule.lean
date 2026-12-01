/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Sharp.BridgeSlope
import Auctions.Partnership.Finite.SecondBest
import Auctions.Partnership.Law.Surplus
import Auctions.Probability.FiniteSupport

/-!
# The rule of a finite instance extended to all profiles of values

Let `I` be a finite instance (`Auctions.FinPartnership.Instance`), `y` a rule of `I` and `u₀`,
`u₁` interim utilities.  `Instance.bridgeRule` extends `y` to every profile of real values: the
profile `(t, s)` gets the mixture of the entries of `y` with the row weights of `t` on partner
`0`'s types and the row weights of `s` on partner `1`'s types
(`Auctions.FinPartnership.rowWeight`), the missing weight going to the share `1 / 2`:

`bridgeShare (t, s) = 1 / 2 + ∑ i, ∑ j, rowWeight t i * rowWeight s j * (y i j - 1 / 2)`.

Let `L₀`, `L₁` be value laws that are the laws of the two sides of `I` (finite sums of point
masses at the types).  For a feasible triple `(y, u₀, u₁)`:

* the extended rule equals `y` at the profiles of types, so its gains under `(L₀, L₁)` are the
  gains of `y` in `I`;
* its interim slopes are the step functions `FinPartnership.bridgeSlope` of the two sides, at
  every real value.

The first best of `(L₀, L₁)` at equal shares is the first best of `I`.

## Main definitions

* `Instance.bridgeShare`, `Instance.bridgeRule`.

## Main statements

* `Instance.integral_prior_eq_sum`: integrals against the prior of `(L₀, L₁)` are double sums.
* `Instance.firstBest_eq_fb`, `Instance.gains_bridgeRule`.
* `Instance.interimSlope_bridgeRule_zero`, `Instance.interimSlope_bridgeRule_one`.
-/

open MeasureTheory

namespace Auctions

namespace FinPartnership

namespace Instance

variable {n m : ℕ} (I : Instance n m) (y : Fin n → Fin m → ℝ) (u₀ : Fin n → ℝ) (u₁ : Fin m → ℝ)

/-- The share of partner `0` at the profile `θ` under the extended rule, as a real number: the
mixture of the entries of `y` with the row weights of the two values, the missing weight going
to the share `1 / 2`. -/
noncomputable def bridgeShare (θ : Fin 2 → ℝ) : ℝ :=
  1 / 2 + ∑ i, ∑ j, rowWeight I.a (I.slope₀ y) u₀ (θ 0) i *
    rowWeight I.b (I.slope₁ y) u₁ (θ 1) j * (y i j - 1 / 2)

/-- The extended rule: `bridgeShare` as an element of the unit interval (projected to the unit
interval, which changes nothing for a feasible triple, `coe_bridgeRule`). -/
noncomputable def bridgeRule (θ : Fin 2 → ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (I.bridgeShare y u₀ u₁ θ)

theorem measurable_bridgeShare : Measurable (I.bridgeShare y u₀ u₁) := by
  unfold bridgeShare
  refine (measurable_const (a := (1 / 2 : ℝ))).add ?_
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (((measurable_rowWeight _ _ _ i).comp (measurable_pi_apply 0)).mul
    ((measurable_rowWeight _ _ _ j).comp (measurable_pi_apply 1))).mul measurable_const

theorem measurable_bridgeRule : Measurable (I.bridgeRule y u₀ u₁) :=
  continuous_projIcc.measurable.comp (I.measurable_bridgeShare y u₀ u₁)

/-! ### Values on the rows and columns of the types -/

/-- At a profile whose second value is a type of partner `1`, the extended rule mixes the
column of that type with the row weights of the first value.

Proof sketch.  Unfold `bridgeShare`; `![t, I.b j] 0 = t` and `![t, I.b j] 1 = I.b j`
(`Matrix.cons_val_zero`, `Matrix.cons_val_one`).  For each `i`,
`∑ j', α i * β j' * (y i j' - 1 / 2) = α i * ∑ j', β j' * (y i j' - 1 / 2)` (`mul_assoc`,
`Finset.mul_sum`), and the inner sum is `y i j - 1 / 2` by
`sum_rowWeight_mul_atom I.strictMono_b _ _ (fun j' => y i j' - 1 / 2) j`. -/
theorem bridgeShare_row (t : ℝ) (j : Fin m) :
    I.bridgeShare y u₀ u₁ ![t, I.b j] =
      1 / 2 + ∑ i, rowWeight I.a (I.slope₀ y) u₀ t i * (y i j - 1 / 2) := by
  unfold bridgeShare
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [sum_rowWeight_mul_atom I.strictMono_b _ _ (fun j' => y i j' - 1 / 2) j]

/-- At a profile whose first value is a type of partner `0`, the extended rule mixes the row of
that type with the row weights of the second value.

Proof sketch.  As `bridgeShare_row`, after `Finset.sum_comm`: for each `j`,
`∑ i, α i * β j * (y i j - 1 / 2) = β j * ∑ i, α i * (y i j - 1 / 2)` (`mul_comm`, `mul_assoc`,
`Finset.mul_sum`), and the inner sum is `y i j - 1 / 2` by
`sum_rowWeight_mul_atom I.strictMono_a _ _ (fun i' => y i' j - 1 / 2) i`. -/
theorem bridgeShare_col (i : Fin n) (s : ℝ) :
    I.bridgeShare y u₀ u₁ ![I.a i, s] =
      1 / 2 + ∑ j, rowWeight I.b (I.slope₁ y) u₁ s j * (y i j - 1 / 2) := by
  unfold bridgeShare
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : ∀ i', rowWeight I.a (I.slope₀ y) u₀ (I.a i) i' *
      rowWeight I.b (I.slope₁ y) u₁ s j * (y i' j - 1 / 2) =
      rowWeight I.b (I.slope₁ y) u₁ s j *
        (rowWeight I.a (I.slope₀ y) u₀ (I.a i) i' * (y i' j - 1 / 2)) := fun i' => by ring
  simp_rw [hc, ← Finset.mul_sum]
  rw [sum_rowWeight_mul_atom I.strictMono_a _ _ (fun i' => y i' j - 1 / 2) i]

/-- At a profile of types the extended rule is the rule of the instance. -/
theorem bridgeShare_atom (i : Fin n) (j : Fin m) :
    I.bridgeShare y u₀ u₁ ![I.a i, I.b j] = y i j := by
  rw [bridgeShare_row,
    sum_rowWeight_mul_atom I.strictMono_a _ _ (fun i' => y i' j - 1 / 2) i]
  ring

variable {I y u₀ u₁}

/-- For a feasible triple the extended share lies in `[0, 1]`.

Proof sketch.  From `h`: `0 ≤ y i j ≤ 1`, so `|y i j - 1 / 2| ≤ 1 / 2` (`abs_le`), and the
incentive constraints of the two sides, so the row weights are nonnegative
(`rowWeight_nonneg I.strictMono_a h.2.2.2.1`, `rowWeight_nonneg I.strictMono_b h.2.2.2.2.1`)
with sums at most one (`sum_rowWeight_le_one`).  Hence
`|∑ i, ∑ j, α i * β j * (y i j - 1 / 2)| ≤ ∑ i, ∑ j, α i * β j * (1 / 2)`
(`Finset.abs_sum_le_sum_abs` twice, `abs_mul`, `abs_of_nonneg`, `Finset.sum_le_sum`,
`mul_le_mul_of_nonneg_left`) `= (∑ i, α i) * (∑ j, β j) * (1 / 2) ≤ 1 / 2`
(`Finset.sum_mul_sum`, `Finset.sum_mul`, `mul_le_one₀`).  Conclude with `abs_le` and
`linarith`. -/
theorem bridgeShare_mem (h : I.IsFeasible y u₀ u₁) (θ : Fin 2 → ℝ) :
    I.bridgeShare y u₀ u₁ θ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hy, -, -, h0, h1, -⟩ := h
  unfold bridgeShare
  set α := fun i => rowWeight I.a (I.slope₀ y) u₀ (θ 0) i with hαdef
  set β := fun j => rowWeight I.b (I.slope₁ y) u₁ (θ 1) j with hβdef
  have hα : ∀ i, 0 ≤ α i := rowWeight_nonneg I.strictMono_a h0 _
  have hβ : ∀ j, 0 ≤ β j := rowWeight_nonneg I.strictMono_b h1 _
  have hα1 : ∑ i, α i ≤ 1 := sum_rowWeight_le_one I.strictMono_a _ _ _
  have hβ1 : ∑ j, β j ≤ 1 := sum_rowWeight_le_one I.strictMono_b _ _ _
  have key : |∑ i, ∑ j, α i * β j * (y i j - 1 / 2)| ≤ 1 / 2 := by
    calc |∑ i, ∑ j, α i * β j * (y i j - 1 / 2)| ≤ ∑ i, ∑ j, α i * β j * (1 / 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hα i) (hβ j))]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hα i) (hβ j))
          rw [abs_le]
          constructor <;> linarith [(hy i j).1, (hy i j).2]
      _ = (∑ i, α i) * (∑ j, β j) * (1 / 2) := by
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          simp_rw [Finset.sum_mul]
      _ ≤ 1 / 2 := by
          have := mul_le_mul hα1 hβ1 (Finset.sum_nonneg fun j _ => hβ j) zero_le_one
          linarith
  rw [abs_le] at key
  constructor <;> linarith [key.1, key.2]

/-- For a feasible triple the extended rule is `bridgeShare`. -/
theorem coe_bridgeRule (h : I.IsFeasible y u₀ u₁) (θ : Fin 2 → ℝ) :
    (I.bridgeRule y u₀ u₁ θ : ℝ) = I.bridgeShare y u₀ u₁ θ := by
  rw [bridgeRule, Set.projIcc_of_mem zero_le_one (bridgeShare_mem h θ)]

/-! ### Integrals against the prior of two finitely supported laws -/

variable {L₀ L₁ : ValueLaw}

variable (I) in
/-- When the two laws are the laws of the two sides of the instance, the integral of an
integrable measurable function against the prior is the double sum over the profiles of types.

Proof sketch.  `(integral_interim (μ := (LawTwoPartner.env 0 L₀ L₁).μ) hint 0).symm` writes the
integral as `∫ s, interim _ f 0 s ∂L₀.law` (the measures agree by `rfl`:
`LawTwoPartner.prior`, `LawTwoPartner.env`).  By
`ValueLaw.integral_eq_sum_of_law_eq (fun i => (I.p_pos i).le) h₀` this is
`∑ i, I.p i * interim _ f 0 (I.a i)`; by `LawTwoPartner.interim_zero L₀ L₁ 0 hf (I.a i)` and
`ValueLaw.integral_eq_sum_of_law_eq (fun j => (I.q_pos j).le) h₁` each interim expectation is
`∑ j, I.q j * f ![I.a i, I.b j]`; `Finset.mul_sum`, `mul_assoc`. -/
theorem integral_prior_eq_sum
    (h₀ : L₀.law = ∑ i, ENNReal.ofReal (I.p i) • Measure.dirac (I.a i))
    (h₁ : L₁.law = ∑ j, ENNReal.ofReal (I.q j) • Measure.dirac (I.b j))
    {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f)
    (hint : Integrable f (LawTwoPartner.prior L₀ L₁)) :
    ∫ θ, f θ ∂LawTwoPartner.prior L₀ L₁ = ∑ i, ∑ j, I.p i * I.q j * f ![I.a i, I.b j] := by
  have h := integral_interim (LawTwoPartner.env 0 L₀ L₁).μ (f := f) hint 0
  change ∫ θ, f θ ∂Measure.pi (LawTwoPartner.env 0 L₀ L₁).μ = _
  rw [← h]
  change ∫ s, interim (LawTwoPartner.env 0 L₀ L₁).μ f 0 s ∂L₀.law = _
  rw [ValueLaw.integral_eq_sum_of_law_eq (fun i => (I.p_pos i).le) h₀]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LawTwoPartner.interim_zero L₀ L₁ 0 hf (I.a i),
    ValueLaw.integral_eq_sum_of_law_eq (fun j => (I.q_pos j).le) h₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

variable (I) in
/-- When the two laws are the laws of the two sides of the instance, the first best at equal
shares is the first best of the instance.

Proof sketch.  Unfold `LawTwoPartner.firstBest` (its measure is `LawTwoPartner.prior L₀ L₁` by
`LawTwoPartner.prior_eq`) and apply `integral_prior_eq_sum I h₀ h₁` with
`LawTwoPartner.integrable_firstBest (1 / 2) L₀ L₁` and the measurability of the integrand
(`measurable_pi_apply`, `Measurable.max`, `Measurable.sub`, `Measurable.add`,
`Measurable.const_mul`).  Unfold `fb`; termwise (`Finset.sum_congr`),
`max a b - (1 / 2 * a + (1 - 1 / 2) * b) = |a - b| / 2` (cases `le_total a b` with
`max_eq_right`, `max_eq_left`, `abs_of_nonpos`, `abs_of_nonneg`; `Matrix.cons_val_zero`,
`Matrix.cons_val_one`), then `ring`. -/
theorem firstBest_eq_fb
    (h₀ : L₀.law = ∑ i, ENNReal.ofReal (I.p i) • Measure.dirac (I.a i))
    (h₁ : L₁.law = ∑ j, ENNReal.ofReal (I.q j) • Measure.dirac (I.b j)) :
    LawTwoPartner.firstBest (1 / 2) L₀ L₁ = I.fb := by
  unfold LawTwoPartner.firstBest
  rw [LawTwoPartner.prior_eq]
  have hm : Measurable fun θ : Fin 2 → ℝ =>
      max (θ 0) (θ 1) - (1 / 2 * θ 0 + (1 - 1 / 2) * θ 1) :=
    ((measurable_pi_apply 0).max (measurable_pi_apply 1)).sub
      (((measurable_pi_apply 0).const_mul _).add ((measurable_pi_apply 1).const_mul _))
  rw [integral_prior_eq_sum I h₀ h₁ hm (LawTwoPartner.integrable_firstBest (1 / 2) L₀ L₁)]
  unfold fb
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases le_total (I.a i) (I.b j) with hab | hab
  · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.2 hab)]
    ring
  · rw [max_eq_left hab, abs_of_nonneg (sub_nonneg.2 hab)]
    ring

/-- For a feasible triple, the gains of the extended rule under the two laws are the gains of
the rule in the instance.

Proof sketch.  Unfold `LawTwoPartner.gains` and apply `integral_prior_eq_sum I h₀ h₁` with
`LawTwoPartner.integrable_gains_integrand (1 / 2) L₀ L₁ (I.measurable_bridgeRule y u₀ u₁)` and
the measurability of the integrand (as in the proof of that lemma:
`measurable_subtype_coe.comp`, `measurable_pi_apply`).  At a profile of types,
`coe_bridgeRule h` and `bridgeShare_atom` give the share `y i j`
(`Matrix.cons_val_zero`, `Matrix.cons_val_one` for the two values).  Unfold `gains`;
`Finset.sum_congr` twice and `ring`. -/
theorem gains_bridgeRule (h : I.IsFeasible y u₀ u₁)
    (h₀ : L₀.law = ∑ i, ENNReal.ofReal (I.p i) • Measure.dirac (I.a i))
    (h₁ : L₁.law = ∑ j, ENNReal.ofReal (I.q j) • Measure.dirac (I.b j)) :
    LawTwoPartner.gains (1 / 2) L₀ L₁ (I.bridgeRule y u₀ u₁) = I.gains y := by
  unfold LawTwoPartner.gains
  rw [LawTwoPartner.prior_eq]
  have hc : Measurable fun θ => ((I.bridgeRule y u₀ u₁ θ : unitInterval) : ℝ) :=
    measurable_subtype_coe.comp (I.measurable_bridgeRule y u₀ u₁)
  have hm : Measurable fun θ : Fin 2 → ℝ =>
      ((I.bridgeRule y u₀ u₁ θ : ℝ) - 1 / 2) * θ 0 +
        ((1 - (I.bridgeRule y u₀ u₁ θ : ℝ)) - (1 - 1 / 2)) * θ 1 :=
    ((hc.sub_const _).mul (measurable_pi_apply 0)).add
      (((measurable_const.sub hc).sub_const _).mul (measurable_pi_apply 1))
  rw [integral_prior_eq_sum I h₀ h₁ hm
    (LawTwoPartner.integrable_gains_integrand (1 / 2) L₀ L₁ (I.measurable_bridgeRule y u₀ u₁))]
  unfold gains
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coe_bridgeRule h, bridgeShare_atom]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### Interim slopes -/

/-- For a feasible triple, partner `0`'s interim slope under the extended rule is the net share
of the mixture of rows, at every real value.

Proof sketch.  Unfold `Environment.interimSlope`; with `f θ := (I.bridgeRule y u₀ u₁ θ : ℝ) -
1 / 2` (`LawTwoPartner.env_q_zero`; measurable by `measurable_subtype_coe.comp
(I.measurable_bridgeRule y u₀ u₁)`), `LawTwoPartner.interim_zero L₀ L₁ (1 / 2) hf t` and
`ValueLaw.integral_eq_sum_of_law_eq (fun j => (I.q_pos j).le) h₁` give
`∑ j, I.q j * (bridgeRule ![t, I.b j] - 1 / 2)`.  By `coe_bridgeRule h` and `bridgeShare_row`
this is `∑ j, I.q j * ∑ i, α i * (y i j - 1 / 2)`; exchange the sums (`Finset.mul_sum`,
`Finset.sum_comm`) to get `∑ i, α i * (∑ j, I.q j * y i j - (∑ j, I.q j) * (1 / 2))`, which is
`∑ i, α i * I.slope₀ y i` by `I.sum_q` (`Finset.sum_sub_distrib`, `Finset.sum_mul`); this is
`bridgeSlope` by definition. -/
theorem interimSlope_bridgeRule_zero (h : I.IsFeasible y u₀ u₁)
    (h₁ : L₁.law = ∑ j, ENNReal.ofReal (I.q j) • Measure.dirac (I.b j)) (t : ℝ) :
    (LawTwoPartner.env (1 / 2) L₀ L₁).interimSlope (I.bridgeRule y u₀ u₁) 0 t =
      bridgeSlope I.a (I.slope₀ y) u₀ t := by
  have hf : Measurable fun θ => ((I.bridgeRule y u₀ u₁ θ : ℝ) - 1 / 2) :=
    (measurable_subtype_coe.comp (I.measurable_bridgeRule y u₀ u₁)).sub_const _
  unfold Environment.interimSlope
  simp only [LawTwoPartner.env_q_zero]
  rw [LawTwoPartner.interim_zero L₀ L₁ (1 / 2) hf t,
    ValueLaw.integral_eq_sum_of_law_eq (fun j => (I.q_pos j).le) h₁]
  simp only [coe_bridgeRule h, bridgeShare_row]
  unfold bridgeSlope slope₀
  calc ∑ j, I.q j * (1 / 2 + ∑ i, rowWeight I.a (I.slope₀ y) u₀ t i * (y i j - 1 / 2) - 1 / 2)
      = ∑ j, ∑ i, rowWeight I.a (I.slope₀ y) u₀ t i * (I.q j * y i j - I.q j * (1 / 2)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show ∀ x : ℝ, 1 / 2 + x - 1 / 2 = x from fun x => by ring, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ i, rowWeight I.a (I.slope₀ y) u₀ t i * (∑ j, I.q j * y i j - 1 / 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, I.sum_q, one_mul]

/-- For a feasible triple, partner `1`'s interim slope under the extended rule is the net share
of the mixture of columns, at every real value.

Proof sketch.  As `interimSlope_bridgeRule_zero`, with `f θ := 1 / 2 - (I.bridgeRule y u₀ u₁ θ
: ℝ)` (`LawTwoPartner.env_q_one`), `LawTwoPartner.interim_one L₀ L₁ (1 / 2) hf s`,
`ValueLaw.integral_eq_sum_of_law_eq (fun i => (I.p_pos i).le) h₀` and `bridgeShare_col`:
`∑ i, I.p i * (-(∑ j, β j * (y i j - 1 / 2))) = ∑ j, β j * (1 / 2 - ∑ i, I.p i * y i j)` by
`I.sum_p`, which is `∑ j, β j * I.slope₁ y j`. -/
theorem interimSlope_bridgeRule_one (h : I.IsFeasible y u₀ u₁)
    (h₀ : L₀.law = ∑ i, ENNReal.ofReal (I.p i) • Measure.dirac (I.a i)) (s : ℝ) :
    (LawTwoPartner.env (1 / 2) L₀ L₁).interimSlope (I.bridgeRule y u₀ u₁) 1 s =
      bridgeSlope I.b (I.slope₁ y) u₁ s := by
  have hf : Measurable fun θ => (1 / 2 - (I.bridgeRule y u₀ u₁ θ : ℝ)) :=
    (measurable_subtype_coe.comp (I.measurable_bridgeRule y u₀ u₁)).const_sub _
  unfold Environment.interimSlope
  simp only [LawTwoPartner.env_q_one]
  rw [LawTwoPartner.interim_one L₀ L₁ (1 / 2) hf s,
    ValueLaw.integral_eq_sum_of_law_eq (fun i => (I.p_pos i).le) h₀]
  simp only [coe_bridgeRule h, bridgeShare_col]
  unfold bridgeSlope slope₁
  calc ∑ i, I.p i * (1 / 2 - (1 / 2 + ∑ j, rowWeight I.b (I.slope₁ y) u₁ s j * (y i j - 1 / 2)))
      = ∑ i, ∑ j, rowWeight I.b (I.slope₁ y) u₁ s j * (I.p i * (1 / 2) - I.p i * y i j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show ∀ x : ℝ, 1 / 2 - (1 / 2 + x) = -x from fun x => by ring, mul_neg,
          Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ j, rowWeight I.b (I.slope₁ y) u₁ s j * (1 / 2 - ∑ i, I.p i * y i j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, I.sum_p, one_mul]

/-! ### Sanity checks -/

/-- Sanity check: the rule that leaves the shares unchanged extends to the constant `1 / 2`. -/
example (θ : Fin 2 → ℝ) : I.bridgeShare (fun _ _ => 1 / 2) u₀ u₁ θ = 1 / 2 := by
  simp [bridgeShare]

/-- Sanity check: the extended rule of a feasible triple is the rule at the profiles of
types. -/
example (h : I.IsFeasible y u₀ u₁) (i : Fin n) (j : Fin m) :
    (I.bridgeRule y u₀ u₁ ![I.a i, I.b j] : ℝ) = y i j := by
  rw [coe_bridgeRule h, bridgeShare_atom]

end Instance

end FinPartnership

end Auctions
