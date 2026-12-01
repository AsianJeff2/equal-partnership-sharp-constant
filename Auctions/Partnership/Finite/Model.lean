/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite instances of the dissolution problem at equal shares

Partner `0` has `n` types with values `a` (strictly increasing) and probabilities `p > 0`;
partner `1` has `m` types with values `b` and probabilities `q > 0`; the types are independent.
A rule `y i j ∈ [0, 1]` is partner `0`'s final share.  Incentive compatibility and individual
rationality are imposed at the types of the instance only (the model of the paper), in the
utility form: `u₀ i`, `u₁ j` are the interim utilities, and the budget is ex ante.

The rent of a rule is taken at anchor weights `M` on the types through their cumulative sums:
`sideRent` is the expected rent `rent(x; M)` of the paper (Lemma 4.13), which is concave (not
linear) in `M` for a rule with nondecreasing interim net shares, and `virtualValue` is the
matching virtual value.
-/

namespace Auctions

namespace FinPartnership

/-- Extension of a finite sequence by zero. -/
def ext {N : ℕ} (f : Fin N → ℝ) (h : ℕ) : ℝ :=
  if hh : h < N then f ⟨h, hh⟩ else 0

/-- The cumulative sums of a finite sequence. -/
noncomputable def cum {N : ℕ} (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ i), w j

/-- The gap between the cumulative anchor weights `M` and the cumulative probabilities `w`. -/
noncomputable def gap {N : ℕ} (w M : Fin N → ℝ) (i : Fin N) : ℝ :=
  cum M i - cum w i

/-- The anchor weights on `N` types: nonnegative weights with sum one. -/
def anchors (N : ℕ) : Set (Fin N → ℝ) :=
  {M | (∀ i, 0 ≤ M i) ∧ ∑ i, M i = 1}

/-- One side's expected rent at the anchor weights `M`: values `v`, probabilities `w`, interim
net shares `X`.  Between the types `h` and `h + 1` the lowest slope `X h` is paid on the positive
part of the gap and the highest slope `X (h + 1)` on its negative part. -/
noncomputable def sideRent {N : ℕ} (v w M X : Fin N → ℝ) : ℝ :=
  ∑ h ∈ Finset.range (N - 1), (ext v (h + 1) - ext v h) *
    (max (ext (gap w M) h) 0 * ext X h - max (-ext (gap w M) h) 0 * ext X (h + 1))

/-- One side's virtual value at the multiplier `k` and the anchor weights `M`:
`w i * α i = w i * v i - k * (D_i⁺ * (v (i + 1) - v i) - D_{i - 1}⁻ * (v i - v (i - 1)))`, where
`D = gap w M` and the terms of the missing neighbours are zero. -/
noncomputable def virtualValue {N : ℕ} (k : ℝ) (v w M : Fin N → ℝ) (i : Fin N) : ℝ :=
  v i - k / w i *
    ((if (i : ℕ) + 1 < N then max (gap w M i) 0 * (ext v (i + 1) - v i) else 0) -
      (if 0 < (i : ℕ) then max (-ext (gap w M) (i - 1)) 0 * (v i - ext v (i - 1)) else 0))

/-- A finite instance at equal shares. -/
structure Instance (n m : ℕ) where
  /-- The values of partner `0`. -/
  a : Fin n → ℝ
  /-- The values of partner `1`. -/
  b : Fin m → ℝ
  /-- The probabilities of partner `0`'s types. -/
  p : Fin n → ℝ
  /-- The probabilities of partner `1`'s types. -/
  q : Fin m → ℝ
  strictMono_a : StrictMono a
  strictMono_b : StrictMono b
  p_pos : ∀ i, 0 < p i
  q_pos : ∀ j, 0 < q j
  sum_p : ∑ i, p i = 1
  sum_q : ∑ j, q j = 1

namespace Instance

variable {n m : ℕ} (I : Instance n m)

/-- The first best `E|a - b| / 2`. -/
noncomputable def fb : ℝ :=
  ∑ i, ∑ j, I.p i * I.q j * |I.a i - I.b j| / 2

/-- Partner `0`'s interim net share `E_q[y i ·] - 1 / 2`. -/
noncomputable def slope₀ (y : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j, I.q j * y i j - 1 / 2

/-- Partner `1`'s interim net share `1 / 2 - E_p[y · j]`. -/
noncomputable def slope₁ (y : Fin n → Fin m → ℝ) (j : Fin m) : ℝ :=
  1 / 2 - ∑ i, I.p i * y i j

/-- The expected gains `E[(y - 1 / 2) * (a - b)]` of the rule `y`. -/
noncomputable def gains (y : Fin n → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, I.p i * I.q j * (y i j - 1 / 2) * (I.a i - I.b j)

/-- Feasibility in the support model: a rule with values in `[0, 1]`, nonnegative interim
utilities, incentive compatibility between every pair of types, and the ex ante budget. -/
def IsFeasible (y : Fin n → Fin m → ℝ) (u₀ : Fin n → ℝ) (u₁ : Fin m → ℝ) : Prop :=
  (∀ i j, 0 ≤ y i j ∧ y i j ≤ 1) ∧ (∀ i, 0 ≤ u₀ i) ∧ (∀ j, 0 ≤ u₁ j) ∧
    (∀ i i', u₀ i' + I.slope₀ y i' * (I.a i - I.a i') ≤ u₀ i) ∧
    (∀ j j', u₁ j' + I.slope₁ y j' * (I.b j - I.b j') ≤ u₁ j) ∧
    ∑ i, I.p i * u₀ i + ∑ j, I.q j * u₁ j ≤ I.gains y

/-- Partner `0`'s expected rent for the rule `y` at the anchor weights `M₀`. -/
noncomputable def rent₀ (y : Fin n → Fin m → ℝ) (M₀ : Fin n → ℝ) : ℝ :=
  sideRent I.a I.p M₀ (I.slope₀ y)

/-- Partner `1`'s expected rent for the rule `y` at the anchor weights `M₁`. -/
noncomputable def rent₁ (y : Fin n → Fin m → ℝ) (M₁ : Fin m → ℝ) : ℝ :=
  sideRent I.b I.q M₁ (I.slope₁ y)

/-- The rules with values in `[0, 1]` and nondecreasing interim net shares. -/
def monotoneRules : Set (Fin n → Fin m → ℝ) :=
  {y | (∀ i j, 0 ≤ y i j ∧ y i j ≤ 1) ∧ Monotone (I.slope₀ y) ∧ Monotone (I.slope₁ y)}

/-- The Lagrangian at the budget multiplier `κ` and the anchor weights `M₀`, `M₁`: linear in
the rule, and convex in the anchor weights on `monotoneRules`. -/
noncomputable def lagrangian (κ : ℝ) (M₀ : Fin n → ℝ) (M₁ : Fin m → ℝ)
    (y : Fin n → Fin m → ℝ) : ℝ :=
  I.gains y + κ * (I.gains y - I.rent₀ y M₀ - I.rent₁ y M₁)

/-- The gains of the feasible rules. -/
def feasibleGains : Set ℝ :=
  {g | ∃ y u₀ u₁, I.IsFeasible y u₀ u₁ ∧ I.gains y = g}

/-- The second best of the instance. -/
noncomputable def secondBest : ℝ :=
  sSup I.feasibleGains

end Instance

end FinPartnership

end Auctions
