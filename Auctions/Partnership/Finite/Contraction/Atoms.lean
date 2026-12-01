/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-!
# The atoms of the mixing measure of a stretch

A stretch is a block `[a, b)` of natural indices with probabilities `p l > 0` and gaps
`Δ l > 0`.  For `h ≤ b`:

* `stretchValue k p Δ b h` is the product over `l ∈ [h, b)` of `k * Δ l / (p l + k * Δ l)`
  (the threshold vector of formula (24) without the extra weight);
* `stretchMass p Δ b h` is the product over `l ∈ [h, b)` of `Δ l / (p l + Δ l)`;
* `stretchAtom k p Δ b h = (stretchValue / stretchMass) ^ (1 / (1 - k))` is the parameter `x_h`
  of a power law, and `stretchWeight k p Δ b h = stretchValue / stretchAtom` is a probability
  `π_h`.

The two-point law `π_h δ_{x_h} + (1 - π_h) δ_0` has mean `stretchValue` and its `k`-th moment is
`stretchMass` (`stretchWeight_mul_atom`, `stretchWeight_mul_atom_rpow`).  The atoms increase
with `h` and end at `x_b = 1`.
-/

open Set

namespace Auctions

namespace FinPartnership

variable {k : ℝ} {p Δ : ℕ → ℝ} {b h : ℕ}

/-- The product over `l ∈ [h, b)` of `k * Δ l / (p l + k * Δ l)`. -/
noncomputable def stretchValue (k : ℝ) (p Δ : ℕ → ℝ) (b h : ℕ) : ℝ :=
  ∏ l ∈ Finset.Ico h b, k * Δ l / (p l + k * Δ l)

/-- The product over `l ∈ [h, b)` of `Δ l / (p l + Δ l)`. -/
noncomputable def stretchMass (p Δ : ℕ → ℝ) (b h : ℕ) : ℝ :=
  ∏ l ∈ Finset.Ico h b, Δ l / (p l + Δ l)

/-- The atom `x_h = (stretchValue / stretchMass) ^ (1 / (1 - k))`. -/
noncomputable def stretchAtom (k : ℝ) (p Δ : ℕ → ℝ) (b h : ℕ) : ℝ :=
  (stretchValue k p Δ b h / stretchMass p Δ b h) ^ (1 / (1 - k))

/-- The probability `π_h = stretchValue / stretchAtom` of the atom `x_h` in the two-point law
`π_h δ_{x_h} + (1 - π_h) δ_0`. -/
noncomputable def stretchWeight (k : ℝ) (p Δ : ℕ → ℝ) (b h : ℕ) : ℝ :=
  stretchValue k p Δ b h / stretchAtom k p Δ b h

@[simp] theorem stretchValue_self (k : ℝ) (p Δ : ℕ → ℝ) (b : ℕ) : stretchValue k p Δ b b = 1 := by
  simp [stretchValue]

@[simp] theorem stretchMass_self (p Δ : ℕ → ℝ) (b : ℕ) : stretchMass p Δ b b = 1 := by
  simp [stretchMass]

@[simp] theorem stretchAtom_self (k : ℝ) (p Δ : ℕ → ℝ) (b : ℕ) : stretchAtom k p Δ b b = 1 := by
  simp [stretchAtom]

@[simp] theorem stretchWeight_self (k : ℝ) (p Δ : ℕ → ℝ) (b : ℕ) :
    stretchWeight k p Δ b b = 1 := by
  simp [stretchWeight]

/-- The recursion of the values: `v_h = k Δ_h / (p_h + k Δ_h) * v_{h+1}`. -/
theorem stretchValue_eq_mul (k : ℝ) (p Δ : ℕ → ℝ) (hh : h < b) :
    stretchValue k p Δ b h = k * Δ h / (p h + k * Δ h) * stretchValue k p Δ b (h + 1) :=
  Finset.prod_eq_prod_Ico_succ_bot hh _

/-- The recursion of the masses: `ϑ_h = Δ_h / (p_h + Δ_h) * ϑ_{h+1}`. -/
theorem stretchMass_eq_mul (p Δ : ℕ → ℝ) (hh : h < b) :
    stretchMass p Δ b h = Δ h / (p h + Δ h) * stretchMass p Δ b (h + 1) :=
  Finset.prod_eq_prod_Ico_succ_bot hh _

theorem stretchValue_pos (hk : 0 < k) (hp : ∀ l, h ≤ l → l < b → 0 < p l)
    (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) : 0 < stretchValue k p Δ b h :=
  Finset.prod_pos fun l hl => by
    have h1 := Finset.mem_Ico.1 hl
    have hΔl := hΔ l h1.1 h1.2
    have hpl := hp l h1.1 h1.2
    exact div_pos (mul_pos hk hΔl) (add_pos hpl (mul_pos hk hΔl))

theorem stretchMass_pos (hp : ∀ l, h ≤ l → l < b → 0 < p l)
    (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) : 0 < stretchMass p Δ b h :=
  Finset.prod_pos fun l hl => by
    have h1 := Finset.mem_Ico.1 hl
    exact div_pos (hΔ l h1.1 h1.2) (add_pos (hp l h1.1 h1.2) (hΔ l h1.1 h1.2))

theorem stretchAtom_pos (hk : 0 < k) (hp : ∀ l, h ≤ l → l < b → 0 < p l)
    (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) : 0 < stretchAtom k p Δ b h :=
  Real.rpow_pos_of_pos (div_pos (stretchValue_pos hk hp hΔ) (stretchMass_pos hp hΔ)) _

theorem stretchWeight_pos (hk : 0 < k) (hp : ∀ l, h ≤ l → l < b → 0 < p l)
    (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) : 0 < stretchWeight k p Δ b h :=
  div_pos (stretchValue_pos hk hp hΔ) (stretchAtom_pos hk hp hΔ)

/-- The mean of the two-point law: `π_h * x_h = v_h`. -/
theorem stretchWeight_mul_atom (hk : 0 < k) (hp : ∀ l, h ≤ l → l < b → 0 < p l)
    (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) :
    stretchWeight k p Δ b h * stretchAtom k p Δ b h = stretchValue k p Δ b h :=
  div_mul_cancel₀ _ (stretchAtom_pos hk hp hΔ).ne'

/-- One factor of the value is at most the factor of the mass:
`k Δ / (p + k Δ) ≤ Δ / (p + Δ)`.

Proof sketch.  `div_le_div_iff₀` with the positive denominators; the claim becomes
`k * Δ * (p + Δ) ≤ Δ * (p + k * Δ)`, i.e. `k * Δ * p ≤ Δ * p` (`nlinarith`). -/
theorem ratio_le_massRatio {q D : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hq : 0 < q) (hD : 0 < D) :
    k * D / (q + k * D) ≤ D / (q + D) := by
  sorry

/-- The value is at most the mass: `v_h ≤ ϑ_h`.

Proof sketch.  `Finset.prod_le_prod` with nonnegative factors (`div_nonneg`) and
`ratio_le_massRatio` on each factor. -/
theorem stretchValue_le_stretchMass (hk : k ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ l, h ≤ l → l < b → 0 < p l) (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) :
    stretchValue k p Δ b h ≤ stretchMass p Δ b h := by
  sorry

/-- The atoms lie in `(0, 1]`: `x_h ≤ 1`.

Proof sketch.  `stretchValue / stretchMass ≤ 1` by `stretchValue_le_stretchMass` and
`div_le_one` (`stretchMass_pos`); then `Real.rpow_le_one` with the exponent
`1 / (1 - k) ≥ 0`. -/
theorem stretchAtom_le_one (hk : k ∈ Ioo (0 : ℝ) 1) (hp : ∀ l, h ≤ l → l < b → 0 < p l)
    (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) : stretchAtom k p Δ b h ≤ 1 := by
  sorry

/-- The atoms increase along the stretch: `x_h ≤ x_{h+1}` for `h < b`.

Proof sketch.  By `stretchValue_eq_mul` and `stretchMass_eq_mul` the base of `x_h` is the base
of `x_{h+1}` times `(k Δ_h / (p_h + k Δ_h)) / (Δ_h / (p_h + Δ_h)) ≤ 1` (`ratio_le_massRatio`,
`div_le_one`), so it is at most the base of `x_{h+1}`; conclude with `Real.rpow_le_rpow`
(nonnegative base, exponent `1 / (1 - k) ≥ 0`). -/
theorem stretchAtom_le_succ (hk : k ∈ Ioo (0 : ℝ) 1) (hh : h < b)
    (hp : ∀ l, h ≤ l → l < b → 0 < p l) (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) :
    stretchAtom k p Δ b h ≤ stretchAtom k p Δ b (h + 1) := by
  sorry

/-- The `k`-th moment of the two-point law: `π_h * x_h ^ k = ϑ_h`.

Proof sketch.  Put `q = stretchValue / stretchMass > 0`, so `x = q ^ (1 / (1 - k))` and
`π * x ^ k = v * x ^ k / x`.  By `Real.rpow_mul` (twice) and `Real.rpow_sub`/`Real.rpow_one`,
`x ^ k / x = q ^ (k / (1 - k) - 1 / (1 - k)) = q ^ (-1 : ℝ) = stretchMass / stretchValue`
(`Real.rpow_neg_one`, `inv_div`); then `mul_div_cancel`. -/
theorem stretchWeight_mul_atom_rpow (hk : k ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ l, h ≤ l → l < b → 0 < p l) (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) :
    stretchWeight k p Δ b h * stretchAtom k p Δ b h ^ k = stretchMass p Δ b h := by
  sorry

/-- One factor of the mass is at most the `k`-th power of the factor of the value:
`Δ / (p + Δ) ≤ (k Δ / (p + k Δ)) ^ k`.

Proof sketch.  Put `u = k Δ / (p + k Δ) ∈ (0, 1)`; then `Δ / (p + Δ) = u / (k + (1 - k) * u)`
(`field_simp`, `ring`).  The weighted mean inequality
`Real.geom_mean_le_arith_mean2_weighted` with weights `k`, `1 - k` at the points `1`, `u` gives
`u ^ (1 - k) ≤ k + (1 - k) * u` (`Real.one_rpow`), and `u = u ^ k * u ^ (1 - k)`
(`Real.rpow_add`), so `u ≤ u ^ k * (k + (1 - k) * u)`; divide (`div_le_iff₀`). -/
theorem massRatio_le_ratio_rpow {q D : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hq : 0 < q) (hD : 0 < D) :
    D / (q + D) ≤ (k * D / (q + k * D)) ^ k := by
  sorry

/-- The mass is at most the `k`-th power of the value: `ϑ_h ≤ v_h ^ k`.

Proof sketch.  `stretchValue ^ k` is the product of the `k`-th powers of its factors
(`Real.finset_prod_rpow`, nonnegative factors); compare the products factor by factor with
`Finset.prod_le_prod` and `massRatio_le_ratio_rpow`. -/
theorem stretchMass_le_stretchValue_rpow (hk : k ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ l, h ≤ l → l < b → 0 < p l) (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) :
    stretchMass p Δ b h ≤ stretchValue k p Δ b h ^ k := by
  sorry

/-- The weight of an atom is a probability: `π_h ≤ 1`.

Proof sketch.  By `stretchWeight_mul_atom_rpow` and `stretchMass_le_stretchValue_rpow`,
`π * x ^ k ≤ v ^ k = (π * x) ^ k = π ^ k * x ^ k` (`stretchWeight_mul_atom`, `Real.mul_rpow`),
so `π ≤ π ^ k` after cancelling `x ^ k > 0`.  If `1 < π` then `π ^ k < π ^ 1`
(`Real.rpow_lt_rpow_of_exponent_lt`), a contradiction. -/
theorem stretchWeight_le_one (hk : k ∈ Ioo (0 : ℝ) 1) (hp : ∀ l, h ≤ l → l < b → 0 < p l)
    (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) : stretchWeight k p Δ b h ≤ 1 := by
  sorry

/-! ### Sanity checks -/

/-- A stretch of one type: the value is the single factor of formula (24). -/
example (k : ℝ) (p Δ : ℕ → ℝ) : stretchValue k p Δ 1 0 = k * Δ 0 / (p 0 + k * Δ 0) := by
  simp [stretchValue]

/-- A stretch of one type: the mass is `Δ / (p + Δ)`. -/
example (p Δ : ℕ → ℝ) : stretchMass p Δ 1 0 = Δ 0 / (p 0 + Δ 0) := by
  simp [stretchMass]

/-- Beyond the end of the stretch all four quantities are `1`. -/
example (k : ℝ) (p Δ : ℕ → ℝ) : stretchAtom k p Δ 3 5 = 1 ∧ stretchWeight k p Δ 3 5 = 1 := by
  simp [stretchAtom, stretchWeight, stretchValue, stretchMass]

end FinPartnership

end Auctions
