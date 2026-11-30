/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# The discrete model of bilateral trade on a uniform grid

Seller and buyer types are indexed by `ℕ`, the type with index `k` being `k` grid steps above
the origin.  The seller has mass `f s` at index `s`, the buyer has mass `g b` at index `b`, and
a discrete trade rule is a function `x : ℕ → ℕ → ℝ`, with `x s b` the probability of trade
between seller `s` and buyer `b`.  All sums run over `Finset.range N` for an explicit `N`; no
normalization of the masses is assumed anywhere.

## Main definitions

* `Discrete.cum f s`: the seller's mass strictly below `s`.
* `Discrete.tail N g b`: the buyer's mass strictly above `b` (and below `N`).
* `Discrete.dGains`, `Discrete.dSurplus`, `Discrete.dFirstBest`: the gains from trade of `x`, its
  virtual surplus, and the first-best gains, all in units of the grid step.  `dSurplus` is the
  discrete virtual surplus of Liu, Qin, Ren and Wang written without division: the seller's
  information rent is charged at every grid point, also where `f s = 0`.
* `Discrete.H f α β b x`: the contribution of buyer `b` to `dGains + α * dSurplus - β *
  dFirstBest`, per unit of buyer mass (the identity is in `Discrete.Identity`).
* `Discrete.IsWeaklyRegular α f`: the seller's `α`-virtual cost
  `(1 + α) s + α * cum f s / f s` is nondecreasing, cross-multiplied so that no division
  occurs (a quotient by a zero mass is read as `+∞`, not as `0`).
* `Discrete.HasCertificate`: the *statement* that every weakly regular seller admits a discrete
  trade rule, monotone in both arguments, with `0 ≤ H f α (1 / 2) b x` for every `b`.  It is
  what the greedy algorithm of the paper is meant to deliver.  This file only states it; it is
  proved, by a different route, in `Auctions.HalfEfficiency.Certificate.Certificate`
  (`Discrete.hasCertificate`).  The same conclusion without weak regularity is
  `Discrete.hasCertificate_of_nonneg`.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

/-- The seller's mass strictly below the index `s`. -/
def cum (f : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ t ∈ range s, f t

/-- The buyer's mass strictly above the index `b` and strictly below `N`. -/
def tail (N : ℕ) (g : ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ b' ∈ Ioo b N, g b'

/-- The gains from trade of the discrete trade rule `x`, in units of the grid step. -/
def dGains (N : ℕ) (f g : ℕ → ℝ) (x : ℕ → ℕ → ℝ) : ℝ :=
  ∑ s ∈ range N, ∑ b ∈ range N, x s b * (f s * g b * ((b : ℝ) - s))

/-- The virtual surplus of the discrete trade rule `x`, in units of the grid step: the gains
minus the buyer's information rent `f s * tail N g b` and the seller's information rent
`g b * cum f s`. -/
def dSurplus (N : ℕ) (f g : ℕ → ℝ) (x : ℕ → ℕ → ℝ) : ℝ :=
  ∑ s ∈ range N, ∑ b ∈ range N,
    x s b * (f s * g b * ((b : ℝ) - s) - f s * tail N g b - g b * cum f s)

/-- The first-best gains from trade, in units of the grid step. -/
def dFirstBest (N : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ s ∈ range N, ∑ b ∈ range N, f s * g b * max ((b : ℝ) - s) 0

/-- The contribution of the buyer with index `b` to `dGains + α * dSurplus - β * dFirstBest`,
per unit of buyer mass.  It depends on the seller's masses only. -/
def H (f : ℕ → ℝ) (α β : ℝ) (b : ℕ) (x : ℕ → ℕ → ℝ) : ℝ :=
  ∑ s ∈ range b, f s * (((b : ℝ) - s) * ((1 + α) * x s b - β)
    - α * ∑ s' ∈ Ioo s b, x s' b - α * ∑ b' ∈ Ioo s b, x s b')

/-- Weak regularity of the seller's masses at the multiplier `α`: the discrete virtual cost
`(1 + α) s + α * cum f s / f s` is nondecreasing in `s`, cross-multiplied so that no division
occurs.

Where `f s = 0` and `0 < cum f s` the quotient is read as `+∞`; this is **not** the statement
with Lean's convention `x / 0 = 0`.  For `0 < α` and `0 ≤ f` the condition therefore excludes a
zero mass followed by a positive one above the lowest positive mass (for `f = (1, 0, 1, 0, …)`
and `α = 1` it fails at `s = 1`), while trailing zeros are allowed.  At `α = 0` it holds for
every nonnegative `f`. -/
def IsWeaklyRegular (α : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ s : ℕ, ((1 + α) * s * f s + α * cum f s) * f (s + 1)
    ≤ ((1 + α) * (s + 1 : ℕ) * f (s + 1) + α * cum f (s + 1)) * f s

/-- The certificate property: for every multiplier `α ≥ 0` and all nonnegative, finitely
supported seller masses `f` with `0 < f 0` that are weakly regular at `α`, there is a discrete
trade rule with values in `[0, 1]`, nondecreasing in the buyer's index, nonincreasing in the
seller's index, with no trade when `b ≤ s`, for which every buyer's contribution to the
Lagrangian at `β = 1 / 2` is nonnegative.  The last condition is asked at every buyer index
`b`, also above the support of `f`.

Liu, Qin, Ren and Wang obtain such a rule from their greedy algorithm, run on a weakly regular
seller; that analysis is not formalized here.  The property is proved instead as
`Discrete.hasCertificate` (`Auctions.HalfEfficiency.Certificate.Certificate`): at `α = 0` the
rule that trades whenever `s < b` works, and for `α > 0` a rule made of threshold rows is built
by induction on the size of the seller's support. -/
def HasCertificate : Prop :=
  ∀ (α : ℝ) (f : ℕ → ℝ), 0 ≤ α → (∀ s, 0 ≤ f s) → 0 < f 0 → (Function.support f).Finite →
    IsWeaklyRegular α f →
    ∃ x : ℕ → ℕ → ℝ, (∀ s b, x s b ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ s, Monotone (x s)) ∧
      (∀ b, Antitone fun s => x s b) ∧ (∀ s b, b ≤ s → x s b = 0) ∧ ∀ b, 0 ≤ H f α (1 / 2) b x

@[simp] theorem cum_zero (f : ℕ → ℝ) : cum f 0 = 0 := by
  simp [cum]

theorem cum_succ (f : ℕ → ℝ) (s : ℕ) : cum f (s + 1) = cum f s + f s := by
  simp [cum, sum_range_succ]

theorem cum_nonneg {f : ℕ → ℝ} (hf : ∀ s, 0 ≤ f s) (s : ℕ) : 0 ≤ cum f s :=
  sum_nonneg fun t _ => hf t

theorem tail_nonneg {g : ℕ → ℝ} (hg : ∀ b, 0 ≤ g b) (N b : ℕ) : 0 ≤ tail N g b :=
  sum_nonneg fun t _ => hg t

theorem tail_of_le {N b : ℕ} (h : N ≤ b + 1) (g : ℕ → ℝ) : tail N g b = 0 := by
  have h0 : Ioo b N = ∅ := by
    ext t
    simp only [mem_Ioo, notMem_empty, iff_false]
    omega
  rw [tail, h0, sum_empty]

@[simp] theorem H_zero (f : ℕ → ℝ) (α β : ℝ) (x : ℕ → ℕ → ℝ) : H f α β 0 x = 0 := by
  simp [H]

/-- With a single seller type, of index `0`, the row function of buyer `1` is
`f 0 * ((1 + α) * x 0 1 - β)`. -/
example (f : ℕ → ℝ) (α β : ℝ) (x : ℕ → ℕ → ℝ) :
    H f α β 1 x = f 0 * ((1 + α) * x 0 1 - β) := by
  have h0 : Ioo 0 1 = (∅ : Finset ℕ) := rfl
  simp [H, h0]

/-- At `α = 0` weak regularity is no restriction on nonnegative masses. -/
theorem isWeaklyRegular_zero {f : ℕ → ℝ} (hf : ∀ s, 0 ≤ f s) : IsWeaklyRegular 0 f := by
  intro s
  have h := mul_nonneg (hf (s + 1)) (hf s)
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) h]

/-- Constant masses are weakly regular at every `α ≥ 0`. -/
example {α : ℝ} (hα : 0 ≤ α) : IsWeaklyRegular α fun _ => (1 : ℝ) := by
  intro s
  simp only [cum, sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  nlinarith

end Discrete

end BilateralTrade

end Auctions
