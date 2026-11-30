/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.Hull
import Auctions.HalfEfficiency.Certificate.ChainCost
import Auctions.HalfEfficiency.Certificate.CumCost

/-!
# The lower hull polygon of a seller's cumulative virtual cost

For seller masses `f` vanishing from the index `N` on and a multiplier `α ≥ 0`, consider the
points `(cum f u, cumCost α f u)`, `1 ≤ u ≤ N`: the mass of the sellers below `u` and the
virtual cost of serving all of them.  `Discrete.envVertex α f N` is the chain of vertices of
their lower hull selected by gift wrapping (`Auctions.HalfEfficiency.Certificate.Hull`),
started at `u = 1`, and `Discrete.envCost α f N` is the convex polygon through these vertices
(`Auctions.HalfEfficiency.Certificate.ChainCost`), extended by `0` on `[0, f 0]`.

No regularity of `f` is assumed.

What is proved about the polygon is listed below: it is convex, continuous, nonnegative, zero
on `[0, f 0]`, and at most the cumulative virtual cost at the cumulative mass of every seller
of positive mass.  That it is the greatest convex function below the points is not shown here.

## Main definitions

* `Discrete.envVertex α f N i`, `Discrete.envLen α f N`: the vertices and their number.
* `Discrete.envCum α f N i`, `Discrete.envCumCost α f N i`: abscissa and ordinate of the
  vertex `i`.
* `Discrete.envCost α f N`: the polygon.

## Main results

* `Discrete.convexOn_envCost`, `Discrete.continuous_envCost`, `Discrete.envCost_nonneg`,
  `Discrete.envCost_eq_zero`: the polygon is convex, continuous, nonnegative, and zero on
  `[0, f 0]`.
* `Discrete.envCost_le`: at the cumulative mass `cum f (i + 1)` of a seller `i` of positive
  mass, the polygon is at most the cumulative virtual cost `cumCost α f (i + 1)`.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {f : ℕ → ℝ} {α : ℝ} {N i : ℕ} {m : ℝ}

/-- Masses with `0 < f 0` that vanish from `N` on have `1 ≤ N`. -/
theorem one_le_of_vanish (hf0 : 0 < f 0) (hN : ∀ s, N ≤ s → f s = 0) : 1 ≤ N := by
  by_contra h
  exact hf0.ne' (hN 0 (by omega))

/-- The `i`-th vertex of the lower hull of the points `(cum f u, cumCost α f u)`,
`1 ≤ u ≤ N`, as an index `u`; the vertex `0` is `u = 1`. -/
noncomputable def envVertex (α : ℝ) (f : ℕ → ℝ) (N i : ℕ) : ℕ :=
  hullVertex (cum f) (cumCost α f) N i

/-- The number of pieces of the hull. -/
noncomputable def envLen (α : ℝ) (f : ℕ → ℝ) (N : ℕ) : ℕ :=
  hullLen (cum f) (cumCost α f) N

/-- The abscissa of the vertex `i`: the mass of the sellers below it. -/
noncomputable def envCum (α : ℝ) (f : ℕ → ℝ) (N i : ℕ) : ℝ :=
  cum f (envVertex α f N i)

/-- The ordinate of the vertex `i`: the virtual cost of serving all sellers below it. -/
noncomputable def envCumCost (α : ℝ) (f : ℕ → ℝ) (N i : ℕ) : ℝ :=
  cumCost α f (envVertex α f N i)

/-- The lower hull polygon, by gift wrapping, of the points `(cum f u, cumCost α f u)` of the
seller's cumulative virtual cost, as a function of the served mass: the polygon through the
hull vertices, `0` on `[0, f 0]`.  It is convex (`convexOn_envCost`) and lies on or below the
points of the sellers of positive mass (`envCost_le`); that it is the greatest convex function
below the points is not shown. -/
noncomputable def envCost (α : ℝ) (f : ℕ → ℝ) (N : ℕ) (m : ℝ) : ℝ :=
  chainCost (envCum α f N) (envCumCost α f N) (envLen α f N) m

@[simp] theorem envVertex_zero (α : ℝ) (f : ℕ → ℝ) (N : ℕ) : envVertex α f N 0 = 1 :=
  rfl

@[simp] theorem envCum_zero (α : ℝ) (f : ℕ → ℝ) (N : ℕ) : envCum α f N 0 = f 0 := by
  simp [envCum]

@[simp] theorem envCumCost_zero (α : ℝ) (f : ℕ → ℝ) (N : ℕ) : envCumCost α f N 0 = 0 := by
  simp [envCumCost]

theorem envVertex_mono (α : ℝ) (f : ℕ → ℝ) (N : ℕ) : Monotone (envVertex α f N) :=
  hullVertex_mono _ _ _

theorem one_le_envVertex (α : ℝ) (f : ℕ → ℝ) (N i : ℕ) : 1 ≤ envVertex α f N i :=
  one_le_hullVertex _ _ _ _

theorem envVertex_le (h1 : 1 ≤ N) (i : ℕ) : envVertex α f N i ≤ N :=
  hullVertex_le h1 i

theorem envVertex_lt_succ (h1 : 1 ≤ N) (hi : i < envLen α f N) :
    envVertex α f N i < envVertex α f N (i + 1) :=
  hullVertex_lt_succ h1 hi

theorem envCum_lt_succ (h1 : 1 ≤ N) (hi : i < envLen α f N) :
    envCum α f N i < envCum α f N (i + 1) :=
  apply_hullVertex_lt_succ h1 hi

theorem envCum_mono (hf : ∀ s, 0 ≤ f s) : Monotone (envCum α f N) := fun _ _ h =>
  cum_mono hf (envVertex_mono α f N h)

theorem envCum_le (hf : ∀ s, 0 ≤ f s) (h1 : 1 ≤ N) (i : ℕ) : envCum α f N i ≤ cum f N :=
  cum_mono hf (envVertex_le h1 i)

/-- The last vertex has the total mass as its abscissa. -/
theorem envCum_envLen (hf : ∀ s, 0 ≤ f s) (h1 : 1 ≤ N) :
    envCum α f N (envLen α f N) = cum f N :=
  apply_hullVertex_hullLen (cum_mono hf) h1

theorem envCum_of_le (hf : ∀ s, 0 ≤ f s) (h1 : 1 ≤ N) (hi : envLen α f N ≤ i) :
    envCum α f N i = cum f N :=
  apply_hullVertex_of_le (cum_mono hf) h1 hi

/-- The slopes of the hull are nonnegative and nondecreasing.

Proof sketch: for `i = 0` the left side is `chainSlope_zero = 0` and the right side is a
quotient of `envCumCost α f N 1 - envCumCost α f N 0 ≥ 0` (`cumCost_mono`, `envVertex_mono`) by
a positive number (`envCum_lt_succ`); `div_nonneg`.  For `i = j + 1` unfold both sides with
`chainSlope_succ`, cross-multiply with `div_le_div_iff₀` (positivity from `envCum_lt_succ` at
`j` and `j + 1`) and use `hullVertex_slope_lt` (with `x = cum f`, `y = cumCost α f`). -/
theorem envSlope_mono (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (h1 : 1 ≤ N) :
    ∀ i < envLen α f N, chainSlope (envCum α f N) (envCumCost α f N) i
      ≤ chainSlope (envCum α f N) (envCumCost α f N) (i + 1) := by
  intro i hi
  rcases i with _ | j
  · rw [chainSlope_zero, chainSlope_succ, envCumCost_zero, sub_zero]
    exact div_nonneg (cumCost_nonneg hα hf _)
      (sub_nonneg.2 (envCum_lt_succ (α := α) (f := f) h1 hi).le)
  · rw [chainSlope_succ, chainSlope_succ,
      div_le_div_iff₀ (sub_pos.2 (envCum_lt_succ h1 (Nat.lt_of_succ_lt hi)))
        (sub_pos.2 (envCum_lt_succ h1 hi))]
    exact (hullVertex_slope_lt (x := cum f) (y := cumCost α f) h1 hi).le

theorem convexOn_envCost (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (h1 : 1 ≤ N) :
    ConvexOn ℝ Set.univ (envCost α f N) :=
  convexOn_chainCost (envSlope_mono hα hf h1)

theorem continuous_envCost (α : ℝ) (f : ℕ → ℝ) (N : ℕ) : Continuous (envCost α f N) :=
  continuous_chainCost _ _ _

theorem envCost_nonneg (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (h1 : 1 ≤ N) (m : ℝ) :
    0 ≤ envCost α f N m :=
  chainCost_nonneg (envSlope_mono hα hf h1) m

/-- The polygon vanishes on the masses that the lowest seller can serve alone. -/
theorem envCost_eq_zero (hf : ∀ s, 0 ≤ f s) (hm : m ≤ f 0) : envCost α f N m = 0 :=
  chainCost_eq_zero (fun i _ => envCum_mono hf (Nat.zero_le i)) (by rw [envCum_zero]; exact hm)

/-- A seller `i ≥ 1` of positive mass lies in the block between two consecutive hull
vertices.

Proof sketch: `i < N` since `f i ≠ 0`, so `1 ≤ N`.  First `i + 1 ≤ envVertex α f N (envLen α f N)`:
otherwise `cum f (i + 1) ≤ cum f N = envCum α f N (envLen α f N) ≤ cum f i` (`envCum_envLen`,
`cum_mono`), contradicting `cum f (i + 1) = cum f i + f i` (`cum_succ`).  Let `j'` be the
least index with `i + 1 ≤ envVertex α f N j'` (`Nat.find`); `j' ≠ 0` because
`envVertex α f N 0 = 1 < i + 1`, and `j' ≤ envLen α f N`.  Take `j = j' - 1`; minimality gives
`envVertex α f N j < i + 1`. -/
theorem exists_envVertex_lt_le (hf : ∀ s, 0 ≤ f s) (hN : ∀ s, N ≤ s → f s = 0) (hi : 0 < f i)
    (hi0 : 0 < i) :
    ∃ j < envLen α f N, envVertex α f N j < i + 1 ∧ i + 1 ≤ envVertex α f N (j + 1) := by
  have hiN : i < N := by
    by_contra h
    exact hi.ne' (hN i (by omega))
  have h1 : 1 ≤ N := by omega
  have hstep : cum f i < cum f (i + 1) := by rw [cum_succ]; linarith
  have hlen : i + 1 ≤ envVertex α f N (envLen α f N) := by
    by_contra h
    have h2 : envCum α f N (envLen α f N) ≤ cum f i :=
      cum_mono hf (by omega : envVertex α f N (envLen α f N) ≤ i)
    rw [envCum_envLen hf h1] at h2
    have h3 : cum f (i + 1) ≤ cum f N := cum_mono hf (by omega)
    linarith
  have hex : ∃ k, i + 1 ≤ envVertex α f N k := ⟨_, hlen⟩
  classical
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, envVertex_zero] at this
    omega
  have hle : Nat.find hex ≤ envLen α f N := Nat.find_min' hex hlen
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
  · have := Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex)
    omega
  · rw [Nat.sub_add_cancel (by omega)]
    exact Nat.find_spec hex

/-- **The polygon lies below the cumulative virtual cost at every seller of positive mass.**

Proof sketch: for `i = 0`, `cum f 1 = f 0` and both sides are `0` (`envCost_eq_zero`,
`cumCost_one`).  For `i ≥ 1` take `j` from `exists_envVertex_lt_le`.  Then
`envCum α f N j ≤ cum f i < cum f (i + 1) ≤ envCum α f N (j + 1)` (`cum_mono`, `cum_succ`), so
`chainCost_eq_of_mem` (with `envCum_lt_succ`, `envCumCost_zero`) gives
`envCost α f N (cum f (i + 1)) = envCumCost α f N j + slope * (cum f (i + 1) - envCum α f N j)`.
`hullVertex_above` at `u = i + 1` (which is `≤ N` because `f i ≠ 0`) bounds the last term by
`cumCost α f (i + 1) - envCumCost α f N j` after dividing by
`envCum α f N (j + 1) - envCum α f N j > 0` (`chainSlope_succ`, `div_mul_eq_mul_div`,
`div_le_iff₀`). -/
theorem envCost_le (hf : ∀ s, 0 ≤ f s) (hN : ∀ s, N ≤ s → f s = 0) (hi : 0 < f i) :
    envCost α f N (cum f (i + 1)) ≤ cumCost α f (i + 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [cum_one, envCost_eq_zero hf le_rfl, cumCost_one]
  have hiN : i < N := by
    by_contra h
    exact hi.ne' (hN i (by omega))
  have h1 : 1 ≤ N := by omega
  obtain ⟨j, hj, hlt, hge⟩ := exists_envVertex_lt_le (α := α) hf hN hi hi0
  have hstep : cum f i < cum f (i + 1) := by rw [cum_succ]; linarith
  have hVj : envCum α f N j ≤ cum f i := by
    unfold envCum; exact cum_mono hf (by omega)
  have hVj1 : cum f (i + 1) ≤ envCum α f N (j + 1) := by
    unfold envCum; exact cum_mono hf hge
  have hD : 0 < envCum α f N (j + 1) - envCum α f N j := sub_pos.2 (envCum_lt_succ h1 hj)
  have habove : (envCumCost α f N (j + 1) - envCumCost α f N j)
        * (cum f (i + 1) - envCum α f N j)
      ≤ (cumCost α f (i + 1) - envCumCost α f N j)
        * (envCum α f N (j + 1) - envCum α f N j) := by
    unfold envCumCost envCum
    exact hullVertex_above (x := cum f) (y := cumCost α f) h1 hj hlt (by omega)
      (lt_of_le_of_lt hVj hstep)
  have key : (envCumCost α f N (j + 1) - envCumCost α f N j)
        * (cum f (i + 1) - envCum α f N j) / (envCum α f N (j + 1) - envCum α f N j)
      ≤ cumCost α f (i + 1) - envCumCost α f N j := by
    rw [div_le_iff₀ hD]; exact habove
  have heq : envCost α f N (cum f (i + 1)) = envCumCost α f N j
      + chainSlope (envCum α f N) (envCumCost α f N) (j + 1) * (cum f (i + 1) - envCum α f N j) :=
    chainCost_eq_of_mem (V := envCum α f N) (C := envCumCost α f N) (r := envLen α f N)
      (fun k hk => envCum_lt_succ h1 hk) (envCumCost_zero α f N) hj (hVj.trans hstep.le) hVj1
  rw [heq, chainSlope_succ, div_mul_eq_mul_div]
  linarith

/-- The polygon is `0` at the mass of the lowest seller. -/
example (α : ℝ) {f : ℕ → ℝ} (N : ℕ) (hf : ∀ s, 0 ≤ f s) : envCost α f N (f 0) = 0 :=
  envCost_eq_zero hf le_rfl

end Discrete

end BilateralTrade

end Auctions
