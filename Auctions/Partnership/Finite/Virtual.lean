/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Cum

/-!
# Virtual values of the finite dual and the Lagrangian identity

For one side with values `v`, probabilities `w`, anchor weights `M` and multiplier `k`, the
virtual value `virtualValue k v w M` of the shared model is formula (17):
`w i * α i = (w i + c i + d i) * v i - c i * v (i + 1) - d i * v (i - 1)` with
`c i = k * (gap w M i)⁺` (absent at the last type) and `d i = k * (gap w M (i - 1))⁻` (absent at
the first type).

* `mul_virtualValue` is this formula.
* `sum_mul_virtualValue`: `∑ i, w i * α i * X i = ∑ i, w i * v i * X i - k * sideRent v w M X`
  for every vector `X` (the virtual value is the coefficient of the interim net share in the
  expected value minus `k` times the rent).
* `sum_mul_virtualValue_eq_sum`: `∑ i, w i * α i = ∑ i, ((1 - k) * w i + k * M i) * v i` when
  `M` and `w` have the same total (identity (19)).
* `Instance.lagrangian_eq`: for every rule `y`, every multiplier `κ ≥ 0` and all anchor
  weights, the Lagrangian is `(1 + κ)` times the expectation of `(y - 1 / 2)` times the
  difference of the two virtual values at the multiplier `κ / (1 + κ)`.
-/

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- Formula (17): the virtual value multiplied by the probability of the type.

Proof sketch.  Unfold `virtualValue`; `w i * (v i - k / w i * B) = w i * v i - k * B` by
`field_simp` (or `mul_sub` and `mul_div_cancel₀`) since `w i ≠ 0`. -/
theorem mul_virtualValue {k : ℝ} {v w M : Fin N → ℝ} {i : Fin N} (hw : w i ≠ 0) :
    w i * virtualValue k v w M i = w i * v i - k *
      ((if (i : ℕ) + 1 < N then max (gap w M i) 0 * (ext v (i + 1) - v i) else 0) -
        (if 0 < (i : ℕ) then max (-ext (gap w M) (i - 1)) 0 * (v i - ext v (i - 1)) else 0)) := by
  sorry

/-- The virtual value is the coefficient of the interim net share: for every `X`,
`∑ i, w i * α i * X i = ∑ i, w i * v i * X i - k * sideRent v w M X`.

Proof sketch.  By `mul_virtualValue` the term `i` of the left side is
`w i * v i * X i - k * (if i + 1 < N then A i else 0) + k * (if 0 < i then B i else 0)` with
`A h = max (ext D h) 0 * (ext v (h + 1) - ext v h) * ext X h` and
`B h = max (-ext D (h - 1)) 0 * (ext v h - ext v (h - 1)) * ext X h`, `D = gap w M` (rewrite the
values at `i` with `ext_val`).  Sum with `Finset.sum_add_distrib`, `Finset.mul_sum`, then
`sum_ite_succ_lt A` and `sum_ite_pos B`; `B (h + 1)` is the second term of `sideRent`
(`Nat.add_sub_cancel`), and `Finset.sum_sub_distrib` with `ring` closes the goal. -/
theorem sum_mul_virtualValue {k : ℝ} {v w M X : Fin N → ℝ} (hw : ∀ i, w i ≠ 0) :
    ∑ i, w i * virtualValue k v w M i * X i =
      ∑ i, w i * v i * X i - k * sideRent v w M X := by
  sorry

/-- The rent of the constant net share `1` is the sum of the gaps against the steps of `v`.

Proof sketch.  Unfold `sideRent`; for `h ∈ range (N - 1)` both `h` and `h + 1` are below `N`, so
`ext (fun _ => 1) h = 1` and `ext (fun _ => 1) (h + 1) = 1` (`ext_of_lt`); then
`max D 0 * 1 - max (-D) 0 * 1 = D` (`max_zero_sub_eq_self`), and `mul_comm`. -/
theorem sideRent_one (v w M : Fin N → ℝ) :
    sideRent v w M (fun _ => 1) =
      ∑ h ∈ Finset.range (N - 1), ext (gap w M) h * (ext v (h + 1) - ext v h) := by
  sorry

/-- Identity (19): if `M` and `w` have the same total, the mean of the virtual values is the
mean of the values under the weights `(1 - k) * w + k * M`.

Proof sketch.  `sum_mul_virtualValue` with `X = fun _ => 1` (after `mul_one`), then
`sideRent_one` and `sum_gap_mul_sub hsum v`; finish with `Finset.mul_sum`,
`Finset.sum_sub_distrib` and `ring` under `Finset.sum_congr`. -/
theorem sum_mul_virtualValue_eq_sum {k : ℝ} {v w M : Fin N → ℝ} (hw : ∀ i, w i ≠ 0)
    (hsum : ∑ i, M i = ∑ i, w i) :
    ∑ i, w i * virtualValue k v w M i = ∑ i, ((1 - k) * w i + k * M i) * v i := by
  sorry

namespace Instance

variable {n m : ℕ} (I : Instance n m)

/-- The expectation of `(y - 1 / 2) * (f i - g j)` in terms of the interim net shares.

Proof sketch.  Expand `(f i - g j)`; `∑ i, ∑ j, p i * q j * (y i j - 1 / 2) * f i
= ∑ i, p i * f i * (∑ j, q j * y i j - 1 / 2)` by `Finset.mul_sum`, `Finset.sum_sub_distrib`
and `I.sum_q`; the other part likewise after `Finset.sum_comm`, with `I.sum_p`. -/
theorem sum_mul_sub_eq (y : Fin n → Fin m → ℝ) (f : Fin n → ℝ) (g : Fin m → ℝ) :
    ∑ i, ∑ j, I.p i * I.q j * (y i j - 1 / 2) * (f i - g j) =
      ∑ i, I.p i * f i * I.slope₀ y i + ∑ j, I.q j * g j * I.slope₁ y j := by
  sorry

/-- The gains in terms of the interim net shares. -/
theorem gains_eq_sum_slope (y : Fin n → Fin m → ℝ) :
    I.gains y = ∑ i, I.p i * I.a i * I.slope₀ y i + ∑ j, I.q j * I.b j * I.slope₁ y j :=
  I.sum_mul_sub_eq y I.a I.b

/-- **Headline** (Lagrangian identity).  For every rule `y`, every multiplier `κ ≥ 0` and all
anchor weights `M₀`, `M₁`, the Lagrangian equals `(1 + κ)` times the expectation of
`(y - 1 / 2)` times the difference of the virtual values of the two partners at the multiplier
`κ / (1 + κ)`.

Proof sketch.  Put `k = κ / (1 + κ)`; `1 + κ ≠ 0`.  By `sum_mul_sub_eq` the right side is
`(1 + κ) * (∑ i, p i * α i * slope₀ y i + ∑ j, q j * β j * slope₁ y j)`, and by
`sum_mul_virtualValue` (with `I.p_pos`, `I.q_pos`) this is
`(1 + κ) * (∑ i, p i * a i * slope₀ y i - k * rent₀ + ∑ j, q j * b j * slope₁ y j - k * rent₁)`.
Unfold `lagrangian`, `rent₀`, `rent₁`, rewrite `gains` with `gains_eq_sum_slope`, and close with
`field_simp` and `ring` (`(1 + κ) * k = κ`). -/
theorem lagrangian_eq {κ : ℝ} (hκ : 0 ≤ κ) (M₀ : Fin n → ℝ) (M₁ : Fin m → ℝ)
    (y : Fin n → Fin m → ℝ) :
    I.lagrangian κ M₀ M₁ y = (1 + κ) * ∑ i, ∑ j, I.p i * I.q j * (y i j - 1 / 2) *
      (virtualValue (κ / (1 + κ)) I.a I.p M₀ i - virtualValue (κ / (1 + κ)) I.b I.q M₁ j) := by
  sorry

end Instance

/-! ### Sanity checks of the definitions -/

/-- With one type the virtual value is the value. -/
example (k : ℝ) (v w M : Fin 1 → ℝ) : virtualValue k v w M 0 = v 0 := by
  simp [virtualValue]

/-- With two types and the anchor at the top type, the gap at the bottom type is `-w 0` and the
virtual value of the top type is `v 1 + k * w 0 / w 1 * (v 1 - v 0)`. -/
example (k : ℝ) (v w : Fin 2 → ℝ) :
    virtualValue k v w ![0, 1] 1 = v 1 + k / w 1 * (max (w 0) 0 * (v 1 - v 0)) := by
  have h0 : ext (gap w ![0, 1]) 0 = -w 0 := by
    have h := ext_val (gap w ![0, 1]) (0 : Fin 2)
    rw [gap_zero w _ rfl] at h
    simpa using h
  have h1 : ext v 0 = v 0 := ext_val v 0
  simp [virtualValue, h0, h1]

/-- With no types the rent is zero. -/
example (v w M X : Fin 0 → ℝ) : sideRent v w M X = 0 := by
  simp [sideRent]

end FinPartnership

end Auctions
