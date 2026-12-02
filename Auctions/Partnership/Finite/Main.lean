/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Duality
import Auctions.Partnership.Finite.Vertex

/-!
# Finite instances at equal shares: from the scalar inequality to the second best

Let `c ∈ [0, 1]` satisfy the scalar inequality `c * Dxy x y k ≤ psi (x ^ k) (y ^ k)` for all
`0 < k < 1` and all `x`, `y` in `[0, 1]`.  Then every finite instance `I` of the dissolution
problem at equal shares (`Auctions.FinPartnership.Instance`: finitely many types on each side,
incentive compatibility and individual rationality at the types of the instance only, ex ante
budget) satisfies `c * I.fb ≤ I.secondBest` (`FinPartnership.Instance.mul_fb_le_secondBest`).

The proof goes through the duality step `Instance.le_secondBest_of_forall_lagrangian`: it is
enough to find, for every budget multiplier `κ ≥ 0` and all anchor weights `M₀`, `M₁`, a rule
with nondecreasing interim net shares whose Lagrangian is at least `c * I.fb`.  With
`k = κ / (1 + κ)` and `ᾱ`, `β̄` the ironings of the virtual values of the two partners at the
multiplier `k`, the rule is `Instance.ironedRule`: partner `0` gets the asset if `ᾱ i > β̄ j`,
partner `1` if `ᾱ i < β̄ j`, and each keeps the share `1 / 2` if `ᾱ i = β̄ j`.

* `Instance.ironedRule_mem_monotoneRules`: the rule has values in `[0, 1]` and nondecreasing
  interim net shares, because `ᾱ` and `β̄` are nondecreasing.
* `Instance.lagrangian_ironedRule`: its Lagrangian is `(1 + κ) / 2` times the expected distance
  `∑ i, ∑ j, p i * q j * |ᾱ i - β̄ j|`.  By `Instance.lagrangian_eq` the Lagrangian is `1 + κ`
  times the expectation of `(y - 1 / 2) * (α - β)`; the rule is constant on the level sets of
  `ᾱ` and of `β̄`, so `α`, `β` may be replaced by `ᾱ`, `β̄` (`sum_mul_iron`, in the form
  `sum_mul_sub_iron`); and `(y - 1 / 2) * (ᾱ - β̄) = |ᾱ - β̄| / 2`.
* For `κ > 0`, `Instance.ironed_bound` bounds the expected distance from below by
  `c * (1 - k)` times the expected distance of the values, which is `2 * I.fb`, and
  `(1 + κ) * (1 - k) = 1`.  For `κ = 0` the virtual values are the values, the rule is the
  efficient rule, its Lagrangian is `I.fb`, and `c ≤ 1`.

No statement here depends on a numerical value of `c`: the scalar inequality is a hypothesis.
-/

open Set

namespace Auctions

namespace FinPartnership

variable {N n m : ℕ}

/-! ### The share as a function of a difference -/

/-- Partner `0`'s share as a function of a difference `z`: `1` if `z > 0`, `1 / 2` if `z = 0`
and `0` if `z < 0`. -/
noncomputable def tieShare (z : ℝ) : ℝ :=
  if 0 < z then 1 else if z = 0 then 1 / 2 else 0

theorem tieShare_of_pos {z : ℝ} (hz : 0 < z) : tieShare z = 1 := by
  simp [tieShare, hz]

@[simp]
theorem tieShare_zero : tieShare 0 = 1 / 2 := by
  simp [tieShare]

theorem tieShare_of_neg {z : ℝ} (hz : z < 0) : tieShare z = 0 := by
  simp [tieShare, hz.not_gt, hz.ne]

theorem tieShare_nonneg (z : ℝ) : 0 ≤ tieShare z := by
  unfold tieShare
  split_ifs <;> norm_num

theorem tieShare_le_one (z : ℝ) : tieShare z ≤ 1 := by
  unfold tieShare
  split_ifs <;> norm_num

/-- The share is nondecreasing in the difference. -/
theorem monotone_tieShare : Monotone tieShare := by
  intro z z' h
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [tieShare_of_neg hz]
    exact tieShare_nonneg z'
  · rcases h.eq_or_lt with rfl | hz'
    · exact le_rfl
    · rw [tieShare_zero, tieShare_of_pos hz']
      norm_num
  · rw [tieShare_of_pos hz, tieShare_of_pos (hz.trans_le h)]

/-- The net share `tieShare z - 1 / 2` times the difference `z` is `|z| / 2`. -/
theorem tieShare_sub_half_mul (z : ℝ) : (tieShare z - 1 / 2) * z = |z| / 2 := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [tieShare_of_neg hz, abs_of_neg hz]
    ring
  · simp
  · rw [tieShare_of_pos hz, abs_of_pos hz]
    ring

/-! ### The rule that compares two sequences -/

/-- The rule that compares a number `f i` attached to each type of partner `0` with a number
`g j` attached to each type of partner `1`: partner `0`'s final share is `1` if `f i > g j`,
`1 / 2` if `f i = g j` and `0` if `f i < g j`. -/
noncomputable def compareRule (f : Fin n → ℝ) (g : Fin m → ℝ) (i : Fin n) (j : Fin m) : ℝ :=
  tieShare (f i - g j)

/-- The net share of the comparing rule times the difference is half the distance. -/
theorem compareRule_sub_half_mul (f : Fin n → ℝ) (g : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    (compareRule f g i j - 1 / 2) * (f i - g j) = |f i - g j| / 2 :=
  tieShare_sub_half_mul _

/-- For nondecreasing sequences the comparing rule has values in `[0, 1]` and nondecreasing
interim net shares, in every instance. -/
theorem Instance.compareRule_mem_monotoneRules (I : Instance n m) {f : Fin n → ℝ}
    {g : Fin m → ℝ} (hf : Monotone f) (hg : Monotone g) :
    compareRule f g ∈ I.monotoneRules := by
  refine ⟨fun i j => ⟨tieShare_nonneg _, tieShare_le_one _⟩, fun i i' h => ?_, fun j j' h => ?_⟩
  · simp only [Instance.slope₀]
    exact sub_le_sub_right (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (monotone_tieShare (sub_le_sub_right (hf h) _)) (I.q_pos j).le) _
  · simp only [Instance.slope₁]
    exact sub_le_sub_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (monotone_tieShare (sub_le_sub_left (hg h) _)) (I.p_pos i).le) _

/-! ### Replacing two sequences by their ironings -/

/-- Let `w`, `u` be positive weights and let `z i j` depend on `i` only through the ironing of
`f` (weights `w`) and on `j` only through the ironing of `g` (weights `u`).  Then the weighted
sum of `z i j * (f i - g j)` does not change if `f`, `g` are replaced by their ironings.  This is
`sum_mul_iron` applied to the two marginal sums of `z`. -/
theorem sum_mul_sub_iron {w : Fin n → ℝ} {u : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hu : ∀ j, 0 < u j) (f : Fin n → ℝ) (g : Fin m → ℝ) (z : Fin n → Fin m → ℝ)
    (hz₀ : ∀ i i', iron w f i = iron w f i' → ∀ j, z i j = z i' j)
    (hz₁ : ∀ j j', iron u g j = iron u g j' → ∀ i, z i j = z i j') :
    ∑ i, ∑ j, w i * u j * z i j * (iron w f i - iron u g j) =
      ∑ i, ∑ j, w i * u j * z i j * (f i - g j) := by
  have h₀ := sum_mul_iron w hw f (fun i => ∑ j, u j * z i j) fun i i' h =>
    Finset.sum_congr rfl fun j _ => by rw [hz₀ i i' h j]
  have h₁ := sum_mul_iron u hu g (fun j => ∑ i, w i * z i j) fun j j' h =>
    Finset.sum_congr rfl fun i _ => by rw [hz₁ j j' h i]
  have e₀ : ∀ F : Fin n → ℝ, ∑ i, ∑ j, w i * u j * z i j * F i =
      ∑ i, w i * (∑ j, u j * z i j) * F i := fun F =>
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
  have e₁ : ∀ G : Fin m → ℝ, ∑ i, ∑ j, w i * u j * z i j * G j =
      ∑ j, u j * (∑ i, w i * z i j) * G j := fun G => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [e₀ (iron w f), e₀ f, e₁ (iron u g), e₁ g, h₀, h₁]

/-- At the multiplier `0` the virtual value is the value. -/
theorem virtualValue_zero (v w M : Fin N → ℝ) : virtualValue 0 v w M = v := by
  funext i
  simp [virtualValue]

namespace Instance

variable (I : Instance n m)

/-! ### The rule of a dual point -/

/-- The rule of the dual point `(k, M₀, M₁)`: it compares the ironed virtual values of the two
partners at the multiplier `k` and the anchor weights `M₀`, `M₁`.  Partner `0`'s final share is
`1` if his ironed virtual value is the larger one, `0` if it is the smaller one, and `1 / 2` if
the two are equal. -/
noncomputable def ironedRule (k : ℝ) (M₀ : Fin n → ℝ) (M₁ : Fin m → ℝ) : Fin n → Fin m → ℝ :=
  compareRule (iron I.p (virtualValue k I.a I.p M₀)) (iron I.q (virtualValue k I.b I.q M₁))

/-- The rule of a dual point has values in `[0, 1]` and nondecreasing interim net shares. -/
theorem ironedRule_mem_monotoneRules (k : ℝ) (M₀ : Fin n → ℝ) (M₁ : Fin m → ℝ) :
    I.ironedRule k M₀ M₁ ∈ I.monotoneRules :=
  I.compareRule_mem_monotoneRules (iron_monotone I.p I.p_pos _) (iron_monotone I.q I.q_pos _)

/-- The Lagrangian of the rule of a dual point.  For a budget multiplier `κ ≥ 0` and anchor
weights `M₀`, `M₁`, with `k = κ / (1 + κ)`, the Lagrangian of `I.ironedRule k M₀ M₁` is
`(1 + κ) / 2` times the expected distance of the ironed virtual values of the two partners at
the multiplier `k`.

Proof.  `lagrangian_eq` writes the Lagrangian as `1 + κ` times the expectation of
`(y - 1 / 2) * (α - β)`; the rule depends on the types only through the ironed virtual values,
so `sum_mul_sub_iron` replaces `α`, `β` by their ironings; and
`compareRule_sub_half_mul` evaluates each term. -/
theorem lagrangian_ironedRule {κ : ℝ} (hκ : 0 ≤ κ) (M₀ : Fin n → ℝ) (M₁ : Fin m → ℝ) :
    I.lagrangian κ M₀ M₁ (I.ironedRule (κ / (1 + κ)) M₀ M₁) =
      (1 + κ) / 2 * ∑ i, ∑ j, I.p i * I.q j *
        |iron I.p (virtualValue (κ / (1 + κ)) I.a I.p M₀) i -
          iron I.q (virtualValue (κ / (1 + κ)) I.b I.q M₁) j| := by
  rw [I.lagrangian_eq hκ M₀ M₁]
  have key : ∑ i, ∑ j, I.p i * I.q j * (I.ironedRule (κ / (1 + κ)) M₀ M₁ i j - 1 / 2) *
        (virtualValue (κ / (1 + κ)) I.a I.p M₀ i - virtualValue (κ / (1 + κ)) I.b I.q M₁ j) =
      ∑ i, ∑ j, I.p i * I.q j *
        |iron I.p (virtualValue (κ / (1 + κ)) I.a I.p M₀) i -
          iron I.q (virtualValue (κ / (1 + κ)) I.b I.q M₁) j| / 2 := by
    rw [← sum_mul_sub_iron I.p_pos I.q_pos _ _
      (fun i j => I.ironedRule (κ / (1 + κ)) M₀ M₁ i j - 1 / 2)
      (fun i i' h j => by simp only [ironedRule, compareRule, h])
      (fun j j' h i => by simp only [ironedRule, compareRule, h])]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ironedRule, compareRule_sub_half_mul, mul_div_assoc]
  rw [key]
  simp only [← Finset.sum_div]
  ring

/-! ### The second best -/

/-- **Headline** (finite instances, from the scalar inequality).  Let `c ∈ [0, 1]` satisfy
`c * Dxy x y k ≤ psi (x ^ k) (y ^ k)` for all `0 < k < 1` and all `x`, `y` in `[0, 1]`.  Then
every finite instance `I` at equal shares satisfies `c * I.fb ≤ I.secondBest`: the gains of the
best feasible rule are at least `c` times the first best `I.fb = E|a - b| / 2`.

In a finite instance, incentive compatibility and individual rationality are imposed at the
types of the instance only, and the budget is ex ante.  The statement is in product form: for an
instance with `I.fb = 0` it reads `0 ≤ I.secondBest`.

Proof.  By `le_secondBest_of_forall_lagrangian` it is enough to find, for every multiplier
`κ ≥ 0` and all anchor weights, a rule in `I.monotoneRules` with Lagrangian at least `c * I.fb`.
The rule is `I.ironedRule (κ / (1 + κ)) M₀ M₁`, whose Lagrangian is `(1 + κ) / 2` times the
expected distance of the ironed virtual values (`lagrangian_ironedRule`).  For `κ > 0`,
`ironed_bound` at `k = κ / (1 + κ) ∈ (0, 1)` bounds this distance from below by
`c * (1 - k)` times the expected distance of the values, and `(1 + κ) * (1 - k) = 1`.  For
`κ = 0` the virtual values are the values (`virtualValue_zero`), which are nondecreasing, so the
Lagrangian is `I.fb`, and `c * I.fb ≤ I.fb` because `c ≤ 1` and `0 ≤ I.fb`. -/
theorem mul_fb_le_secondBest {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (h : ∀ k ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      c * Extremal.Dxy x y k ≤ Extremal.psi (x ^ k) (y ^ k)) :
    c * I.fb ≤ I.secondBest := by
  have hfb : I.fb = (∑ i, ∑ j, I.p i * I.q j * |I.a i - I.b j|) / 2 := by
    simp only [fb, Finset.sum_div]
  refine I.le_secondBest_of_forall_lagrangian fun κ hκ M₀ hM₀ M₁ hM₁ =>
    ⟨_, I.ironedRule_mem_monotoneRules (κ / (1 + κ)) M₀ M₁, ?_⟩
  rw [I.lagrangian_ironedRule hκ M₀ M₁]
  rcases hκ.eq_or_lt with rfl | hκ'
  · have h0 : 0 ≤ I.fb := I.secondBest_nonneg.trans I.secondBest_le_fb
    rw [zero_div, virtualValue_zero, virtualValue_zero,
      iron_of_monotone I.p _ I.p_pos I.strictMono_a.monotone,
      iron_of_monotone I.q _ I.q_pos I.strictMono_b.monotone, add_zero, one_div_mul_eq_div,
      ← hfb]
    exact mul_le_of_le_one_left h0 hc.2
  · have h1 : 0 < 1 + κ := by linarith
    have hk : κ / (1 + κ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hκ' h1, (div_lt_one h1).2 (by linarith)⟩
    have hb := I.ironed_bound hk hc (h _ hk) hM₀ hM₁
    have e : 1 - κ / (1 + κ) = 1 / (1 + κ) := by
      field_simp
      ring
    rw [e] at hb
    have hb' := mul_le_mul_of_nonneg_left hb (div_pos h1 two_pos).le
    refine le_trans (le_of_eq ?_) hb'
    rw [hfb]
    field_simp

/-! ### Sanity checks -/

/-- The share is `1`, `1 / 2`, `0` at a positive, zero, negative difference. -/
example : tieShare 3 = 1 ∧ tieShare 0 = 1 / 2 ∧ tieShare (-3) = 0 :=
  ⟨tieShare_of_pos (by norm_num), tieShare_zero, tieShare_of_neg (by norm_num)⟩

/-- At the multiplier `0` the rule of a dual point is the efficient rule: it compares the values
of the two partners, whatever the anchor weights. -/
example (M₀ : Fin n → ℝ) (M₁ : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    I.ironedRule 0 M₀ M₁ i j = tieShare (I.a i - I.b j) := by
  rw [ironedRule, virtualValue_zero, virtualValue_zero,
    iron_of_monotone I.p _ I.p_pos I.strictMono_a.monotone,
    iron_of_monotone I.q _ I.q_pos I.strictMono_b.monotone]
  rfl

/-- At the multiplier `κ = 0` the Lagrangian of the rule of a dual point is the first best. -/
example (M₀ : Fin n → ℝ) (M₁ : Fin m → ℝ) :
    I.lagrangian 0 M₀ M₁ (I.ironedRule 0 M₀ M₁) = I.fb := by
  have h := I.lagrangian_ironedRule le_rfl M₀ M₁
  rw [zero_div] at h
  rw [h, virtualValue_zero, virtualValue_zero,
    iron_of_monotone I.p _ I.p_pos I.strictMono_a.monotone,
    iron_of_monotone I.q _ I.q_pos I.strictMono_b.monotone]
  simp only [fb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The relation between the two multipliers: with `k = κ / (1 + κ)`, `(1 + κ) * (1 - k) = 1`. -/
example {κ : ℝ} (hκ : 0 ≤ κ) : (1 + κ) * (1 - κ / (1 + κ)) = 1 := by
  have h1 : (1 + κ) ≠ 0 := by linarith
  field_simp
  ring

/-- If the scalar inequality held with `c = 1`, every finite instance would reach its first
best.  (By `LawTwoPartner.rho_half_enclosure` it does not hold with `c = 1`, as checked at the
end of `Auctions/Partnership/Sharp/Main.lean`; this only checks the direction of the
statement.) -/
example (h : ∀ k ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      1 * Extremal.Dxy x y k ≤ Extremal.psi (x ^ k) (y ^ k)) :
    I.secondBest = I.fb :=
  le_antisymm I.secondBest_le_fb (by
    simpa using I.mul_fb_le_secondBest ⟨zero_le_one, le_rfl⟩ h)

end Instance

end FinPartnership

end Auctions
