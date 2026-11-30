/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# The lower hull of finitely many points, by gift wrapping

Let `x y : ℕ → ℝ` with `x` nondecreasing, and `M ≥ 1`.  The points are `(x u, y u)` for
`1 ≤ u ≤ M`.  This file selects, starting from the point `1`, a chain of indices
`hullVertex x y M 0 = 1 < hullVertex x y M 1 < …` by repeatedly passing from a vertex `a` to
`hullNext x y M a`: the largest index `u` with `a < u ≤ M` and `x a < x u` that minimizes the
slope `(y u - y a) / (x u - x a)`.  The chain stops moving to the right in `x` after
`hullLen x y M` steps, at a vertex with abscissa `x M`.

All slope comparisons are stated in cross-multiplied form, so no division occurs.

## Main definitions

* `Discrete.hullCand x M a`: the indices `u ∈ (a, M]` with `x a < x u`.
* `Discrete.hullMin x y M a`: the candidates of least slope from the point `a`.
* `Discrete.hullNext x y M a`: the largest candidate of least slope (`a` itself if there is no
  candidate).
* `Discrete.hullVertex x y M i`: the `i`-th vertex of the chain started at `1`.
* `Discrete.hullLen x y M`: the first `i` at which the chain reaches the abscissa `x M`.

## Main results

* `Discrete.hullVertex_lt_succ`, `Discrete.apply_hullVertex_lt_succ`: before `hullLen`, the
  chain increases strictly, in the index and in the abscissa.
* `Discrete.apply_hullVertex_hullLen`: the chain reaches the abscissa `x M`.
* `Discrete.hullVertex_above`: every point to the right of the vertex `i` lies on or above the
  line through the vertices `i` and `i + 1`.
* `Discrete.hullVertex_slope_lt`: the slopes of consecutive pieces of the chain increase
  strictly.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {x y : ℕ → ℝ} {M a i : ℕ}

/-! ### One step -/

/-- The candidates for the vertex after `a`: the indices `u` with `a < u ≤ M` whose abscissa
is strictly to the right of that of `a`. -/
noncomputable def hullCand (x : ℕ → ℝ) (M a : ℕ) : Finset ℕ :=
  {u ∈ Ioc a M | x a < x u}

theorem mem_hullCand {u : ℕ} : u ∈ hullCand x M a ↔ a < u ∧ u ≤ M ∧ x a < x u := by
  simp [hullCand, and_assoc]

open scoped Classical in
/-- The candidates of least slope from the point `a`, the comparison of the slopes
`(y u - y a) / (x u - x a)` being cross-multiplied. -/
noncomputable def hullMin (x y : ℕ → ℝ) (M a : ℕ) : Finset ℕ :=
  {u ∈ hullCand x M a |
    ∀ v ∈ hullCand x M a, (y u - y a) * (x v - x a) ≤ (y v - y a) * (x u - x a)}

theorem mem_hullMin {u : ℕ} : u ∈ hullMin x y M a ↔ u ∈ hullCand x M a ∧
    ∀ v ∈ hullCand x M a, (y u - y a) * (x v - x a) ≤ (y v - y a) * (x u - x a) := by
  unfold hullMin
  exact mem_filter

/-- The vertex after `a`: the largest candidate of least slope.  If there is no candidate the
value is `a`. -/
noncomputable def hullNext (x y : ℕ → ℝ) (M a : ℕ) : ℕ :=
  max a ((hullMin x y M a).sup id)

theorem le_hullNext (x y : ℕ → ℝ) (M a : ℕ) : a ≤ hullNext x y M a :=
  le_max_left _ _

theorem hullNext_le (ha : a ≤ M) : hullNext x y M a ≤ M :=
  max_le ha (Finset.sup_le fun _ hu => (mem_hullCand.1 (mem_hullMin.1 hu).1).2.1)

/-- If `x a < x M` and `a ≤ M`, then `M` is a candidate. -/
theorem hullCand_nonempty (ha : a ≤ M) (h : x a < x M) : (hullCand x M a).Nonempty :=
  ⟨M, mem_hullCand.2 ⟨lt_of_le_of_ne ha fun e => by rw [e] at h; exact lt_irrefl _ h, le_rfl, h⟩⟩

/-- A slope minimizer exists among the candidates.

Proof sketch: `Finset.exists_min_image` applied to `u ↦ (y u - y a) / (x u - x a)` on
`hullCand x M a` gives `u₀`; for every candidate `v` both `x u₀ - x a` and `x v - x a` are
positive (`mem_hullCand`), so `div_le_div_iff₀` turns the minimality into the cross-multiplied
inequality of `mem_hullMin`. -/
theorem hullMin_nonempty (h : (hullCand x M a).Nonempty) : (hullMin x y M a).Nonempty := by
  obtain ⟨u₀, hu₀, hmin⟩ :=
    Finset.exists_min_image (hullCand x M a) (fun u => (y u - y a) / (x u - x a)) h
  refine ⟨u₀, mem_hullMin.2 ⟨hu₀, fun v hv => ?_⟩⟩
  exact (div_le_div_iff₀ (sub_pos.2 (mem_hullCand.1 hu₀).2.2)
    (sub_pos.2 (mem_hullCand.1 hv).2.2)).1 (hmin v hv)

/-- If there is a candidate, `hullNext x y M a` is a candidate of least slope.

Proof sketch: by `hullMin_nonempty` and `Finset.exists_mem_eq_sup` the supremum
`(hullMin x y M a).sup id` is an element `u` of `hullMin x y M a`; it satisfies `a < u`
(`mem_hullCand`), so `max a u = u`. -/
theorem hullNext_mem (h : (hullCand x M a).Nonempty) : hullNext x y M a ∈ hullMin x y M a := by
  obtain ⟨u, hu, hsup⟩ := Finset.exists_mem_eq_sup _ (hullMin_nonempty (y := y) h) id
  have hau : a < u := (mem_hullCand.1 (mem_hullMin.1 hu).1).1
  simp only [hullNext, hsup, id, max_eq_right hau.le]
  exact hu

theorem hullNext_mem_hullCand (h : (hullCand x M a).Nonempty) :
    hullNext x y M a ∈ hullCand x M a :=
  (mem_hullMin.1 (hullNext_mem h)).1

theorem lt_hullNext (h : (hullCand x M a).Nonempty) : a < hullNext x y M a :=
  (mem_hullCand.1 (hullNext_mem_hullCand h)).1

theorem apply_lt_apply_hullNext (h : (hullCand x M a).Nonempty) :
    x a < x (hullNext x y M a) :=
  (mem_hullCand.1 (hullNext_mem_hullCand h)).2.2

/-- Every candidate lies on or above the line from the point `a` through the next vertex. -/
theorem hullNext_slope_le (h : (hullCand x M a).Nonempty) {v : ℕ} (hv : v ∈ hullCand x M a) :
    (y (hullNext x y M a) - y a) * (x v - x a)
      ≤ (y v - y a) * (x (hullNext x y M a) - x a) :=
  (mem_hullMin.1 (hullNext_mem h)).2 v hv

/-- Transitivity of the comparison of slopes in cross-multiplied form: if `p / q ≤ r / s` and
`r / s ≤ t / u` with positive denominators, then `p / q ≤ t / u`. -/
theorem slope_le_trans {p q r s t u : ℝ} (hq : 0 < q) (hs : 0 < s) (hu : 0 < u)
    (h1 : p * s ≤ r * q) (h2 : r * u ≤ t * s) : p * u ≤ t * q := by
  refine le_of_mul_le_mul_right ?_ hs
  calc p * u * s = p * s * u := by ring
    _ ≤ r * q * u := mul_le_mul_of_nonneg_right h1 hu.le
    _ = r * u * q := by ring
    _ ≤ t * s * q := mul_le_mul_of_nonneg_right h2 hq.le
    _ = t * q * s := by ring

/-- A candidate beyond the next vertex lies strictly above the line from the point `a` through
the next vertex.

If the strict inequality failed, the slope to `v` would be at most the least slope, so by
`slope_le_trans` the candidate `v` would have the least slope too, and the largest candidate
of least slope would be at least `v`. -/
theorem hullNext_slope_lt (h : (hullCand x M a).Nonempty) {v : ℕ} (hv : v ∈ hullCand x M a)
    (hbv : hullNext x y M a < v) :
    (y (hullNext x y M a) - y a) * (x v - x a)
      < (y v - y a) * (x (hullNext x y M a) - x a) := by
  by_contra hcon
  rw [not_lt] at hcon
  have hb : x a < x (hullNext x y M a) := apply_lt_apply_hullNext h
  have hmem : v ∈ hullMin x y M a := mem_hullMin.2 ⟨hv, fun w hw =>
    slope_le_trans (sub_pos.2 (mem_hullCand.1 hv).2.2) (sub_pos.2 hb)
      (sub_pos.2 (mem_hullCand.1 hw).2.2) hcon (hullNext_slope_le h hw)⟩
  have hle : v ≤ hullNext x y M a :=
    (Finset.le_sup (f := id) hmem).trans (le_max_right _ _)
  exact absurd hbv (not_lt.2 hle)

/-- With no index above `a`, the next vertex is `a` itself. -/
example (x y : ℕ → ℝ) : hullNext x y 3 3 = 3 := by
  simp [hullNext, hullMin, hullCand]

/-- For the collinear points `(u, u)`, `u ≤ 3`, every candidate has the least slope and the
largest one is chosen: the vertex after `1` is `3`. -/
example : hullNext (fun u => (u : ℝ)) (fun u => (u : ℝ)) 3 1 = 3 := by
  have h : hullCand (fun u => (u : ℝ)) 3 1 = {2, 3} := by
    ext u
    simp only [mem_hullCand, mem_insert, mem_singleton, Nat.cast_lt]
    omega
  have h' : hullMin (fun u => (u : ℝ)) (fun u => (u : ℝ)) 3 1 = {2, 3} := by
    ext u
    rw [mem_hullMin, h]
    simp only [mem_insert, mem_singleton]
    constructor
    · exact fun hu => hu.1
    · rintro (rfl | rfl) <;> refine ⟨by simp, ?_⟩ <;> rintro v (rfl | rfl) <;> norm_num
  rw [hullNext, h']
  rfl

/-! ### The chain -/

/-- The `i`-th vertex of the chain: start at the index `1` and apply `hullNext` `i` times. -/
noncomputable def hullVertex (x y : ℕ → ℝ) (M i : ℕ) : ℕ :=
  (hullNext x y M)^[i] 1

@[simp] theorem hullVertex_zero (x y : ℕ → ℝ) (M : ℕ) : hullVertex x y M 0 = 1 :=
  rfl

theorem hullVertex_succ (x y : ℕ → ℝ) (M i : ℕ) :
    hullVertex x y M (i + 1) = hullNext x y M (hullVertex x y M i) :=
  Function.iterate_succ_apply' _ _ _

theorem hullVertex_mono (x y : ℕ → ℝ) (M : ℕ) : Monotone (hullVertex x y M) :=
  monotone_nat_of_le_succ fun i => by
    rw [hullVertex_succ]
    exact le_hullNext _ _ _ _

theorem one_le_hullVertex (x y : ℕ → ℝ) (M i : ℕ) : 1 ≤ hullVertex x y M i :=
  hullVertex_mono x y M (Nat.zero_le i)

theorem hullVertex_le (hM : 1 ≤ M) (i : ℕ) : hullVertex x y M i ≤ M := by
  induction i with
  | zero => exact hM
  | succ i ih =>
    rw [hullVertex_succ]
    exact hullNext_le ih

/-- The chain reaches the abscissa `x M`.

Proof sketch: otherwise `x (hullVertex x y M i) < x M` for all `i`; then `hullCand_nonempty`
(with `hullVertex_le`) and `lt_hullNext` give `hullVertex x y M i < hullVertex x y M (i + 1)`
for all `i` (`hullVertex_succ`), so `i + 1 ≤ hullVertex x y M i` by induction, which at
`i = M` contradicts `hullVertex_le`. -/
theorem exists_le_apply_hullVertex (x y : ℕ → ℝ) (hM : 1 ≤ M) :
    ∃ i, x M ≤ x (hullVertex x y M i) := by
  by_contra hcon
  push Not at hcon
  have hstep : ∀ i, hullVertex x y M i < hullVertex x y M (i + 1) := fun i => by
    rw [hullVertex_succ]
    exact lt_hullNext (hullCand_nonempty (hullVertex_le hM i) (hcon i))
  have hge : ∀ i, i + 1 ≤ hullVertex x y M i := fun i => by
    induction i with
    | zero => simp
    | succ i ih => have := hstep i; omega
  have h1 := hge M
  have h2 := hullVertex_le (x := x) (y := y) hM M
  omega

/-- The number of steps after which the chain has reached the abscissa `x M`. -/
noncomputable def hullLen (x y : ℕ → ℝ) (M : ℕ) : ℕ :=
  sInf {i | x M ≤ x (hullVertex x y M i)}

theorem apply_hullVertex_lt (hi : i < hullLen x y M) : x (hullVertex x y M i) < x M :=
  not_le.1 (Nat.notMem_of_lt_sInf hi)

theorem apply_hullVertex_hullLen (hx : Monotone x) (hM : 1 ≤ M) :
    x (hullVertex x y M (hullLen x y M)) = x M := by
  have h := Nat.sInf_mem (s := {i | x M ≤ x (hullVertex x y M i)})
    (exists_le_apply_hullVertex x y hM)
  exact le_antisymm (hx (hullVertex_le hM _)) h

theorem apply_hullVertex_of_le (hx : Monotone x) (hM : 1 ≤ M) (hi : hullLen x y M ≤ i) :
    x (hullVertex x y M i) = x M :=
  le_antisymm (hx (hullVertex_le hM _))
    ((apply_hullVertex_hullLen hx hM).ge.trans (hx (hullVertex_mono x y M hi)))

/-- Before `hullLen`, the chain moves strictly up in the index. -/
theorem hullVertex_lt_succ (hM : 1 ≤ M) (hi : i < hullLen x y M) :
    hullVertex x y M i < hullVertex x y M (i + 1) := by
  rw [hullVertex_succ]
  exact lt_hullNext (hullCand_nonempty (hullVertex_le hM i) (apply_hullVertex_lt hi))

/-- Before `hullLen`, the chain moves strictly to the right. -/
theorem apply_hullVertex_lt_succ (hM : 1 ≤ M) (hi : i < hullLen x y M) :
    x (hullVertex x y M i) < x (hullVertex x y M (i + 1)) := by
  rw [hullVertex_succ]
  exact apply_lt_apply_hullNext (hullCand_nonempty (hullVertex_le hM i) (apply_hullVertex_lt hi))

/-- Every point to the right of the vertex `i` lies on or above the line through the vertices
`i` and `i + 1` (cross-multiplied). -/
theorem hullVertex_above (hM : 1 ≤ M) (hi : i < hullLen x y M) {u : ℕ}
    (hu1 : hullVertex x y M i < u) (hu2 : u ≤ M) (hxu : x (hullVertex x y M i) < x u) :
    (y (hullVertex x y M (i + 1)) - y (hullVertex x y M i)) * (x u - x (hullVertex x y M i))
      ≤ (y u - y (hullVertex x y M i))
        * (x (hullVertex x y M (i + 1)) - x (hullVertex x y M i)) := by
  rw [hullVertex_succ]
  exact hullNext_slope_le (hullCand_nonempty (hullVertex_le hM i) (apply_hullVertex_lt hi))
    (mem_hullCand.2 ⟨hu1, hu2, hxu⟩)

/-- The slopes of consecutive pieces of the chain increase strictly (cross-multiplied).

Proof sketch: write `a, b, c` for the vertices `i, i + 1, i + 2`.  By `hullVertex_lt_succ` and
`apply_hullVertex_lt_succ` (at `i` and `i + 1`), `a < b < c ≤ M` and `x a < x b < x c`, so `c`
is a candidate at `a` (`mem_hullCand`) beyond `b = hullNext x y M a` (`hullVertex_succ`), and
`hullNext_slope_lt` gives `(y b - y a) * (x c - x a) < (y c - y a) * (x b - x a)`.  Writing
`x c - x a = (x c - x b) + (x b - x a)` and `y c - y a = (y c - y b) + (y b - y a)`, this is
the claim (`nlinarith` or `linarith` after `ring_nf`). -/
theorem hullVertex_slope_lt (hM : 1 ≤ M) (hi : i + 1 < hullLen x y M) :
    (y (hullVertex x y M (i + 1)) - y (hullVertex x y M i))
        * (x (hullVertex x y M (i + 2)) - x (hullVertex x y M (i + 1)))
      < (y (hullVertex x y M (i + 2)) - y (hullVertex x y M (i + 1)))
        * (x (hullVertex x y M (i + 1)) - x (hullVertex x y M i)) := by
  have hi' : i < hullLen x y M := by omega
  have hab : hullVertex x y M i < hullVertex x y M (i + 1) := hullVertex_lt_succ hM hi'
  have hbc : hullVertex x y M (i + 1) < hullVertex x y M (i + 2) := hullVertex_lt_succ hM hi
  have xab : x (hullVertex x y M i) < x (hullVertex x y M (i + 1)) :=
    apply_hullVertex_lt_succ hM hi'
  have xbc : x (hullVertex x y M (i + 1)) < x (hullVertex x y M (i + 2)) :=
    apply_hullVertex_lt_succ hM hi
  have hcM : hullVertex x y M (i + 2) ≤ M := hullVertex_le hM (i + 2)
  have hb : hullVertex x y M (i + 1) = hullNext x y M (hullVertex x y M i) :=
    hullVertex_succ x y M i
  have hne := hullCand_nonempty (x := x) (hullVertex_le (y := y) hM i) (apply_hullVertex_lt hi')
  have key := hullNext_slope_lt (y := y) hne (v := hullVertex x y M (i + 2))
    (mem_hullCand.2 ⟨by omega, hcM, by linarith⟩) (by rw [← hb]; exact hbc)
  rw [← hb] at key
  linarith

end Discrete

end BilateralTrade

end Auctions
