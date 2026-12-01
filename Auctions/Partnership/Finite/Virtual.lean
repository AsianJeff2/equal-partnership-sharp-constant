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

* `upWeight`, `downWeight` are the weights `c i`, `d i`; they are nonnegative for `k ≥ 0`.
* `mul_virtualValue` is the definition multiplied by `w i`, and `mul_virtualValue_eq` is the
  formula above; `virtualValue_eq_of_three_term` is its converse, used to check that a given
  vector has given virtual values.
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

/-! ### Formula (17) -/

/-- The definition of the virtual value multiplied by the probability of the type. -/
theorem mul_virtualValue {k : ℝ} {v w M : Fin N → ℝ} {i : Fin N} (hw : w i ≠ 0) :
    w i * virtualValue k v w M i = w i * v i - k *
      ((if (i : ℕ) + 1 < N then max (gap w M i) 0 * (ext v (i + 1) - v i) else 0) -
        (if 0 < (i : ℕ) then max (-ext (gap w M) (i - 1)) 0 * (v i - ext v (i - 1)) else 0)) := by
  have h : w i * (k / w i) = k := by field_simp
  unfold virtualValue
  rw [mul_sub, ← mul_assoc (w i), h]

/-- The weight `c i` of the upper neighbour in formula (17): `k` times the positive part of the
gap at `i`, and zero at the last type. -/
noncomputable def upWeight (k : ℝ) (w M : Fin N → ℝ) (i : Fin N) : ℝ :=
  if (i : ℕ) + 1 < N then k * max (gap w M i) 0 else 0

/-- The weight `d i` of the lower neighbour in formula (17): `k` times the negative part of the
gap just below `i`, and zero at the first type. -/
noncomputable def downWeight (k : ℝ) (w M : Fin N → ℝ) (i : Fin N) : ℝ :=
  if 0 < (i : ℕ) then k * max (-ext (gap w M) ((i : ℕ) - 1)) 0 else 0

theorem upWeight_nonneg {k : ℝ} (hk : 0 ≤ k) (w M : Fin N → ℝ) (i : Fin N) :
    0 ≤ upWeight k w M i := by
  unfold upWeight
  split_ifs
  · exact mul_nonneg hk (le_max_right _ _)
  · exact le_rfl

theorem downWeight_nonneg {k : ℝ} (hk : 0 ≤ k) (w M : Fin N → ℝ) (i : Fin N) :
    0 ≤ downWeight k w M i := by
  unfold downWeight
  split_ifs
  · exact mul_nonneg hk (le_max_right _ _)
  · exact le_rfl

/-- The upper weight vanishes at a type whose gap is nonpositive. -/
theorem upWeight_of_gap_nonpos (k : ℝ) {w M : Fin N → ℝ} {i : Fin N} (h : gap w M i ≤ 0) :
    upWeight k w M i = 0 := by
  unfold upWeight
  rw [max_eq_right h, mul_zero, ite_self]

/-- The upper weight vanishes at the last type. -/
theorem upWeight_of_last (k : ℝ) (w M : Fin N → ℝ) {i : Fin N} (h : (i : ℕ) + 1 = N) :
    upWeight k w M i = 0 := by
  unfold upWeight
  rw [ite_eq_right (by omega)]

/-- The upper weight at a type that is not the last one and whose gap is nonnegative. -/
theorem upWeight_of_gap_nonneg (k : ℝ) {w M : Fin N → ℝ} {i : Fin N} (hi : (i : ℕ) + 1 < N)
    (h : 0 ≤ gap w M i) : upWeight k w M i = k * gap w M i := by
  unfold upWeight
  rw [ite_eq_left hi, max_eq_left h]

/-- The lower weight vanishes at the first type. -/
theorem downWeight_of_first (k : ℝ) (w M : Fin N → ℝ) {i : Fin N} (h : (i : ℕ) = 0) :
    downWeight k w M i = 0 := by
  unfold downWeight
  rw [ite_eq_right (by omega)]

/-- The lower weight vanishes at a type just above a nonnegative gap. -/
theorem downWeight_of_gap_nonneg (k : ℝ) {w M : Fin N → ℝ} {l i : Fin N}
    (hli : (l : ℕ) + 1 = i) (h : 0 ≤ gap w M l) : downWeight k w M i = 0 := by
  unfold downWeight
  rw [ext_pred_of_eq _ hli, max_eq_right (neg_nonpos.mpr h), mul_zero, ite_self]

/-- The lower weight at a type just above a nonpositive gap. -/
theorem downWeight_of_gap_nonpos (k : ℝ) {w M : Fin N → ℝ} {l i : Fin N}
    (hli : (l : ℕ) + 1 = i) (h : gap w M l ≤ 0) : downWeight k w M i = k * (-gap w M l) := by
  unfold downWeight
  rw [ite_eq_left (by omega), ext_pred_of_eq _ hli, max_eq_left (neg_nonneg.mpr h)]

/-- The lower weight vanishes at a type just above a nonnegative gap (natural index). -/
theorem downWeight_of_ext_nonneg (k : ℝ) {w M : Fin N → ℝ} {i : Fin N}
    (h : 0 ≤ ext (gap w M) ((i : ℕ) - 1)) : downWeight k w M i = 0 := by
  unfold downWeight
  rw [max_eq_right (neg_nonpos.mpr h), mul_zero, ite_self]

/-- The lower weight at a type that is not the first one, just above a nonpositive gap (natural
index). -/
theorem downWeight_of_ext_nonpos (k : ℝ) {w M : Fin N → ℝ} {i : Fin N} (hi : 0 < (i : ℕ))
    (h : ext (gap w M) ((i : ℕ) - 1) ≤ 0) :
    downWeight k w M i = k * (-ext (gap w M) ((i : ℕ) - 1)) := by
  unfold downWeight
  rw [ite_eq_left hi, max_eq_left (neg_nonneg.mpr h)]

/-- Against the upper weight, the extension by zero of a sequence on `ℕ` is the sequence. -/
theorem upWeight_mul_ext (k : ℝ) (w M : Fin N → ℝ) (g : ℕ → ℝ) (i : Fin N) :
    upWeight k w M i * ext (fun l : Fin N => g l) ((i : ℕ) + 1) =
      upWeight k w M i * g ((i : ℕ) + 1) := by
  rcases Nat.lt_or_ge ((i : ℕ) + 1) N with hN | hN
  · rw [ext_restrict g hN]
  · rw [upWeight_of_last k w M (by have := i.2; omega), zero_mul, zero_mul]

/-- Against the lower weight, the extension by zero of a sequence on `ℕ` is the sequence. -/
theorem downWeight_mul_ext (k : ℝ) (w M : Fin N → ℝ) (g : ℕ → ℝ) (i : Fin N) :
    downWeight k w M i * ext (fun l : Fin N => g l) ((i : ℕ) - 1) =
      downWeight k w M i * g ((i : ℕ) - 1) := by
  rw [ext_restrict g (by have := i.2; omega)]

/-- Formula (17):
`w i * α i = (w i + c i + d i) * v i - c i * v (i + 1) - d i * v (i - 1)`, with the weights
`c = upWeight k w M` and `d = downWeight k w M`. -/
theorem mul_virtualValue_eq {k : ℝ} {v w M : Fin N → ℝ} {i : Fin N} (hw : w i ≠ 0) :
    w i * virtualValue k v w M i =
      (w i + upWeight k w M i + downWeight k w M i) * v i -
        upWeight k w M i * ext v (i + 1) - downWeight k w M i * ext v (i - 1) := by
  rw [mul_virtualValue hw]
  unfold upWeight downWeight
  split_ifs <;> ring

/-- Formula (17) solved for the difference between the value and the virtual value. -/
theorem mul_self_sub_virtualValue {k : ℝ} {v w M : Fin N → ℝ} {i : Fin N} (hw : w i ≠ 0) :
    w i * (v i - virtualValue k v w M i) =
      upWeight k w M i * (ext v (i + 1) - v i) -
        downWeight k w M i * (v i - ext v (i - 1)) := by
  rw [mul_sub, mul_virtualValue_eq hw]
  ring

/-- Formula (17) solved for the value: `(w i + c i + d i) * v i` is the sum of `w i * α i`,
`c i * v (i + 1)` and `d i * v (i - 1)`. -/
theorem weights_mul_self {k : ℝ} {v w M : Fin N → ℝ} {i : Fin N} (hw : w i ≠ 0) :
    (w i + upWeight k w M i + downWeight k w M i) * v i =
      w i * virtualValue k v w M i + upWeight k w M i * ext v (i + 1) +
        downWeight k w M i * ext v (i - 1) := by
  rw [mul_virtualValue_eq hw]
  ring

/-- A vector that satisfies formula (17) at the type `i` with `t` in place of the virtual value
has virtual value `t` at `i`. -/
theorem virtualValue_eq_of_three_term {k t : ℝ} {v w M : Fin N → ℝ} {i : Fin N}
    (hw : w i ≠ 0)
    (h : (w i + upWeight k w M i + downWeight k w M i) * v i =
      w i * t + upWeight k w M i * ext v (i + 1) + downWeight k w M i * ext v (i - 1)) :
    virtualValue k v w M i = t := by
  apply mul_left_cancel₀ hw
  rw [mul_virtualValue_eq hw, h]
  ring

/-! ### Criteria for the virtual values of a sequence on natural indices -/

/-- If the two neighbours of the type `i` contribute nothing (each has weight zero or the same
value as `i`), the virtual value at `i` is the value.  No condition on `w i` is needed. -/
theorem virtualValue_eq_self_of_eq_zero {k : ℝ} {v w M : Fin N → ℝ} {i : Fin N}
    (hc : upWeight k w M i * (ext v ((i : ℕ) + 1) - v i) = 0)
    (hd : downWeight k w M i * (v i - ext v ((i : ℕ) - 1)) = 0) :
    virtualValue k v w M i = v i := by
  have h : k / w i *
      ((if (i : ℕ) + 1 < N then max (gap w M i) 0 * (ext v (i + 1) - v i) else 0) -
        (if 0 < (i : ℕ) then max (-ext (gap w M) (i - 1)) 0 * (v i - ext v (i - 1)) else 0)) =
      (upWeight k w M i * (ext v ((i : ℕ) + 1) - v i) -
        downWeight k w M i * (v i - ext v ((i : ℕ) - 1))) / w i := by
    unfold upWeight downWeight
    split_ifs <;> ring
  unfold virtualValue
  rw [h, hc, hd, sub_zero, zero_div, sub_zero]

/-- `virtualValue_eq_self_of_eq_zero` for the restriction of a sequence on `ℕ`. -/
theorem virtualValue_restrict_eq_self {k : ℝ} {w M : Fin N → ℝ} (g : ℕ → ℝ) (i : Fin N)
    (hc : upWeight k w M i * (g ((i : ℕ) + 1) - g i) = 0)
    (hd : downWeight k w M i * (g i - g ((i : ℕ) - 1)) = 0) :
    virtualValue k (fun l : Fin N => g l) w M i = g i := by
  apply virtualValue_eq_self_of_eq_zero
  · rw [mul_sub, upWeight_mul_ext, ← mul_sub]
    exact hc
  · rw [mul_sub, downWeight_mul_ext, ← mul_sub]
    exact hd

/-- `virtualValue_eq_of_three_term` for the restriction of a sequence on `ℕ`. -/
theorem virtualValue_restrict_eq {k t : ℝ} {w M : Fin N → ℝ} (g : ℕ → ℝ) {i : Fin N}
    (hw : w i ≠ 0)
    (h : (w i + upWeight k w M i + downWeight k w M i) * g i =
      w i * t + upWeight k w M i * g ((i : ℕ) + 1) + downWeight k w M i * g ((i : ℕ) - 1)) :
    virtualValue k (fun l : Fin N => g l) w M i = t := by
  apply virtualValue_eq_of_three_term hw
  rw [upWeight_mul_ext, downWeight_mul_ext]
  exact h

/-- Cancelling the denominator of a share. -/
theorem mul_div_mul_cancel {a c u : ℝ} (ha : a ≠ 0) : a * (c / a * u) = c * u := by
  field_simp

/-- The sum of the three weights of formula (17) is positive. -/
theorem weights_pos {k : ℝ} (hk : 0 ≤ k) {w M : Fin N → ℝ} {i : Fin N} (hw : 0 < w i) :
    0 < w i + upWeight k w M i + downWeight k w M i :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hw (upWeight_nonneg hk w M i))
    (downWeight_nonneg hk w M i)

/-- A sequence on `ℕ` whose value at `i` is the share `c i / (w i + c i + d i)` of its value at
`i + 1`, the lower neighbour contributing nothing, has virtual value zero at `i`. -/
theorem virtualValue_restrict_eq_zero_of_up {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k) (g : ℕ → ℝ)
    {i : Fin N} (hw : 0 < w i) (hd : downWeight k w M i * g ((i : ℕ) - 1) = 0)
    (hg : g i = upWeight k w M i / (w i + upWeight k w M i + downWeight k w M i) *
      g ((i : ℕ) + 1)) :
    virtualValue k (fun l : Fin N => g l) w M i = 0 := by
  refine virtualValue_restrict_eq g hw.ne' ?_
  rw [hd, hg, mul_div_mul_cancel (weights_pos hk hw).ne']
  ring

/-- A sequence on `ℕ` whose value at `i` is the share `d i / (w i + c i + d i)` of its value at
`i - 1`, the upper neighbour contributing nothing, has virtual value zero at `i`. -/
theorem virtualValue_restrict_eq_zero_of_down {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k)
    (g : ℕ → ℝ) {i : Fin N} (hw : 0 < w i) (hc : upWeight k w M i * g ((i : ℕ) + 1) = 0)
    (hg : g i = downWeight k w M i / (w i + upWeight k w M i + downWeight k w M i) *
      g ((i : ℕ) - 1)) :
    virtualValue k (fun l : Fin N => g l) w M i = 0 := by
  refine virtualValue_restrict_eq g hw.ne' ?_
  rw [hc, hg, mul_div_mul_cancel (weights_pos hk hw).ne']
  ring

/-! ### The rent identity and identity (19) -/

/-- The virtual value is the coefficient of the interim net share: for every `X`,
`∑ i, w i * α i * X i = ∑ i, w i * v i * X i - k * sideRent v w M X`. -/
theorem sum_mul_virtualValue {k : ℝ} {v w M X : Fin N → ℝ} (hw : ∀ i, w i ≠ 0) :
    ∑ i, w i * virtualValue k v w M i * X i =
      ∑ i, w i * v i * X i - k * sideRent v w M X := by
  let A : ℕ → ℝ := fun h =>
    max (ext (gap w M) h) 0 * (ext v (h + 1) - ext v h) * ext X h
  let B : ℕ → ℝ := fun h =>
    max (-ext (gap w M) (h - 1)) 0 * (ext v h - ext v (h - 1)) * ext X h
  have hterm : ∀ i : Fin N, w i * virtualValue k v w M i * X i =
      w i * v i * X i - k * (if (i : ℕ) + 1 < N then A i else 0) +
        k * (if 0 < (i : ℕ) then B i else 0) := by
    intro i
    rw [mul_virtualValue (hw i)]
    simp only [A, B, ext_val]
    split_ifs <;> ring
  calc ∑ i, w i * virtualValue k v w M i * X i
      = ∑ i : Fin N, (w i * v i * X i - k * (if (i : ℕ) + 1 < N then A i else 0) +
          k * (if 0 < (i : ℕ) then B i else 0)) := Finset.sum_congr rfl fun i _ => hterm i
    _ = ∑ i, w i * v i * X i - k * ∑ i : Fin N, (if (i : ℕ) + 1 < N then A i else 0) +
          k * ∑ i : Fin N, (if 0 < (i : ℕ) then B i else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = ∑ i, w i * v i * X i - k * ∑ h ∈ Finset.range (N - 1), A h +
          k * ∑ h ∈ Finset.range (N - 1), B (h + 1) := by
        rw [sum_ite_succ_lt, sum_ite_pos]
    _ = ∑ i, w i * v i * X i - k * sideRent v w M X := by
        unfold sideRent
        rw [sub_add, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 2
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [A, B, Nat.add_sub_cancel]
        ring

/-- The rent of the constant net share `1` is the sum of the gaps against the steps of `v`. -/
theorem sideRent_one (v w M : Fin N → ℝ) :
    sideRent v w M (fun _ => 1) =
      ∑ h ∈ Finset.range (N - 1), ext (gap w M) h * (ext v (h + 1) - ext v h) := by
  unfold sideRent
  refine Finset.sum_congr rfl fun h hh => ?_
  have h2 : h + 1 < N := by have := Finset.mem_range.mp hh; omega
  have e1 : ext (fun _ : Fin N => (1 : ℝ)) h = 1 := by simp [ext, Nat.lt_of_succ_lt h2]
  have e2 : ext (fun _ : Fin N => (1 : ℝ)) (h + 1) = 1 := by simp [ext, h2]
  rw [e1, e2, mul_one, mul_one, max_zero_sub_eq_self, mul_comm]

/-- Identity (19): if `M` and `w` have the same total, the mean of the virtual values is the
mean of the values under the weights `(1 - k) * w + k * M`. -/
theorem sum_mul_virtualValue_eq_sum {k : ℝ} {v w M : Fin N → ℝ} (hw : ∀ i, w i ≠ 0)
    (hsum : ∑ i, M i = ∑ i, w i) :
    ∑ i, w i * virtualValue k v w M i = ∑ i, ((1 - k) * w i + k * M i) * v i := by
  have h := sum_mul_virtualValue (k := k) (v := v) (w := w) (M := M) (X := fun _ => 1) hw
  simp only [mul_one] at h
  rw [h, sideRent_one, sum_gap_mul_sub hsum v, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace Instance

variable {n m : ℕ} (I : Instance n m)

/-- The expectation of `(y - 1 / 2) * (f i - g j)` in terms of the interim net shares. -/
theorem sum_mul_sub_eq (y : Fin n → Fin m → ℝ) (f : Fin n → ℝ) (g : Fin m → ℝ) :
    ∑ i, ∑ j, I.p i * I.q j * (y i j - 1 / 2) * (f i - g j) =
      ∑ i, I.p i * f i * I.slope₀ y i + ∑ j, I.q j * g j * I.slope₁ y j := by
  have h0 : ∀ i, I.p i * f i * I.slope₀ y i =
      ∑ j, I.p i * I.q j * (y i j - 1 / 2) * f i := by
    intro i
    have e : ∑ j, I.q j * y i j - 1 / 2 = ∑ j, I.q j * (y i j - 1 / 2) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, I.sum_q, one_mul]
    unfold slope₀
    rw [e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∀ j, I.q j * g j * I.slope₁ y j =
      ∑ i, -(I.p i * I.q j * (y i j - 1 / 2) * g j) := by
    intro j
    have e : 1 / 2 - ∑ i, I.p i * y i j = ∑ i, -(I.p i * (y i j - 1 / 2)) := by
      simp only [mul_sub, neg_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, I.sum_p, one_mul]
    unfold slope₁
    rw [e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc : ∑ j, ∑ i, -(I.p i * I.q j * (y i j - 1 / 2) * g j) =
      ∑ i, ∑ j, -(I.p i * I.q j * (y i j - 1 / 2) * g j) := Finset.sum_comm
  rw [Finset.sum_congr rfl fun i _ => h0 i, Finset.sum_congr rfl fun j _ => h1 j, hc,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The gains in terms of the interim net shares. -/
theorem gains_eq_sum_slope (y : Fin n → Fin m → ℝ) :
    I.gains y = ∑ i, I.p i * I.a i * I.slope₀ y i + ∑ j, I.q j * I.b j * I.slope₁ y j :=
  I.sum_mul_sub_eq y I.a I.b

/-- **Headline** (Lagrangian identity).  For every rule `y`, every multiplier `κ ≥ 0` and all
anchor weights `M₀`, `M₁`, the Lagrangian equals `(1 + κ)` times the expectation of
`(y - 1 / 2)` times the difference of the virtual values of the two partners at the multiplier
`κ / (1 + κ)`. -/
theorem lagrangian_eq {κ : ℝ} (hκ : 0 ≤ κ) (M₀ : Fin n → ℝ) (M₁ : Fin m → ℝ)
    (y : Fin n → Fin m → ℝ) :
    I.lagrangian κ M₀ M₁ y = (1 + κ) * ∑ i, ∑ j, I.p i * I.q j * (y i j - 1 / 2) *
      (virtualValue (κ / (1 + κ)) I.a I.p M₀ i - virtualValue (κ / (1 + κ)) I.b I.q M₁ j) := by
  have hκ1 : (1 + κ) ≠ 0 := by linarith
  rw [I.sum_mul_sub_eq y (virtualValue (κ / (1 + κ)) I.a I.p M₀)
      (virtualValue (κ / (1 + κ)) I.b I.q M₁),
    sum_mul_virtualValue fun i => (I.p_pos i).ne',
    sum_mul_virtualValue fun j => (I.q_pos j).ne']
  unfold lagrangian rent₀ rent₁
  rw [I.gains_eq_sum_slope y]
  field_simp
  ring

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
