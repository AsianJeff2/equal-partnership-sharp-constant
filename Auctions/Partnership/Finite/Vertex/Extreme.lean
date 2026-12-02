/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Vertex.MergeVirtual
import Auctions.Partnership.Finite.Vertex.Runs
import Auctions.Partnership.Finite.Vertex.Polytope
import Auctions.Partnership.Finite.Vertex.RunEnds

/-!
# The extreme points of the polytope are tight at their run ends

Let `θ` be nondecreasing and `x` an extreme point of `cumPolytope k w M θ`.  Then the cumulative
inequality of the polytope is an equality at every run end of `x`
(`cum_eq_of_mem_extremePoints`).

The proof.  Let `x = ζ ∘ s` be the run decomposition and suppose the inequality is strict at the
end of the run `l`, which is not the last run; let `l'` be the next run.  On the merged side
(`mergeW s w`, `mergeW s M`) choose `u` with virtual values `1 / π l` at `l`, `-1 / π l'` at
`l'` and `0` elsewhere (`π = mergeW s w`).  The cumulative sums of the weighted virtual values
of `u ∘ s` at the run ends are `1` at the end of the run `l` and `0` at the others
(`exists_dipole`).  For small `|t|` the vector `ζ + t • u` is still strictly increasing, so
`(ζ + t • u) ∘ s` has the same runs; its cumulative sums at the run ends are those of `x`,
except at the end of the run `l`, where `t` is added.  Since run ends suffice
(`cum_le_of_forall_runEnd`), `x + t • (u ∘ s)` and `x - t • (u ∘ s)` are in the polytope for
small `t > 0`, and `x` is not extreme.

## Main statements

* `FinPartnership.exists_dipole`: the direction of the perturbation.
* `FinPartnership.exists_perturbation`: a point with a slack run end is the midpoint of two
  other points of the polytope.
* `FinPartnership.cum_eq_of_mem_extremePoints`: extreme points are tight at their run ends.
-/

namespace Auctions

namespace FinPartnership

variable {N d : ℕ}

/-- A strictly increasing vector on `Fin d` stays strictly increasing under a small
perturbation.

Proof sketch. For each pair `l < l'` the set of `t` with
`ζ l + t * u l < ζ l' + t * u l'` contains a neighbourhood of `0`
(`ContinuousAt.eventually_lt` for two continuous functions of `t`, at `t = 0`).  By
`Filter.eventually_all` (twice, the index types are finite) all pairs hold eventually;
`Metric.eventually_nhds_iff` gives `δ > 0`, and `ε = δ / 2` works (`Real.dist_eq`, `sub_zero`).
Alternative: `ε = min over l < l' of (ζ l' - ζ l) / (2 * (|u l| + |u l'| + 1))`. -/
theorem exists_forall_abs_le_strictMono {ζ : Fin d → ℝ} (hζ : StrictMono ζ) (u : Fin d → ℝ) :
    ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε → StrictMono (ζ + t • u) := by
  sorry

/-- The direction of the perturbation.  For two consecutive blocks `l`, `l'` of a nondecreasing
surjection `s` there is a nonzero `u : Fin d → ℝ` such that the cumulative sums of the weighted
virtual values of `u ∘ s` at the fibre ends are `1` at the end of the block `l` and `0` at the
others.

Proof sketch. With `π = mergeW s w` (positive by `mergeW_pos`), take `u` from
`exists_virtualValue_eq π (mergeW s M) hk _ δ` for
`δ = Pi.single l (1 / π l) - Pi.single l' (1 / π l')`.  `u ≠ 0`: otherwise `δ = 0` by
`virtualValue_const` (or linearity), but `δ l = 1 / π l ≠ 0` (`l ≠ l'`).  At a fibre end `i`,
`cum_mul_virtualValue_comp` turns the left side into `∑ r ≤ s i, π r * δ r`; the only nonzero
terms are `1` at `r = l` and `-1` at `r = l'`, present when `l ≤ s i`, respectively
`l' ≤ s i`, and `l ≤ s i ∧ ¬ l' ≤ s i ↔ s i = l` because `l' = l + 1`. -/
theorem exists_dipole {k : ℝ} (hk : 0 ≤ k) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (M : Fin N → ℝ)
    {s : Fin N → Fin d} (hs : Monotone s) (hsurj : Function.Surjective s) {l l' : Fin d}
    (hll' : (l : ℕ) + 1 = l') :
    ∃ u : Fin d → ℝ, u ≠ 0 ∧ ∀ i : Fin N, (∀ j, i < j → s i < s j) →
      cum (fun j => w j * virtualValue k (u ∘ s) w M j) i = if s i = l then 1 else 0 := by
  sorry

/-- A vector `ζ ∘ s` with `ζ` strictly increasing belongs to the polytope as soon as the
cumulative inequalities hold at the fibre ends of `s` and the totals agree.

Proof sketch. Monotone: `hζ.monotone.comp hs`.  The cumulative inequalities at all indices:
`cum_le_of_forall_runEnd` with `hend` transported by `runEnd_comp_iff hζ s`. -/
theorem comp_mem_cumPolytope {k : ℝ} {w M θ : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    (hθ : Monotone θ) {s : Fin N → Fin d} (hs : Monotone s) {ζ : Fin d → ℝ}
    (hζ : StrictMono ζ)
    (hend : ∀ i : Fin N, (∀ j, i < j → s i < s j) →
      cum (fun j => w j * θ j) i ≤ cum (fun j => w j * virtualValue k (ζ ∘ s) w M j) i)
    (htot : ∑ i, w i * virtualValue k (ζ ∘ s) w M i = ∑ i, w i * θ i) :
    ζ ∘ s ∈ cumPolytope k w M θ :=
  ⟨hζ.monotone.comp hs,
    cum_le_of_forall_runEnd hk hw (hζ.monotone.comp hs) hθ
      fun i hi => hend i ((runEnd_comp_iff hζ s i).1 hi),
    htot⟩

/-- One perturbed point.  Let `ζ ∘ s` be in the polytope, let `u` be as in `exists_dipole` for
the consecutive blocks `l`, `l'`, and let `t` be such that `ζ + t • u` is strictly increasing
and the cumulative inequality at the end of the block `l` has slack at least `-t`.  Then
`(ζ + t • u) ∘ s` is in the polytope.

Proof sketch. Apply `comp_mem_cumPolytope` to `ζ + t • u`.  Since
`(ζ + t • u) ∘ s = ζ ∘ s + t • (u ∘ s)`, `cum_mul_virtualValue_add_smul` and `hu` give at a
fibre end `i` the cumulative sum of `ζ ∘ s` plus `t * (if s i = l then 1 else 0)`: use `ht` if
`s i = l` and the membership `hx` otherwise.  Total: if `N = 0` both sums are empty; otherwise
let `e` be the last index, a fibre end, so the total is the cumulative sum at `e` (`cum_last`);
`s e ≠ l` because some `j ≤ e` has `s j = l'` (surjectivity), whence `l < l' ≤ s e`; so the
total is that of `ζ ∘ s`, which is `∑ i, w i * θ i` by `hx`. -/
theorem dipole_mem_cumPolytope {k : ℝ} {w M θ : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    (hθ : Monotone θ) {s : Fin N → Fin d} (hs : Monotone s) (hsurj : Function.Surjective s)
    {ζ u : Fin d → ℝ} {t : ℝ} (hζt : StrictMono (ζ + t • u))
    (hx : ζ ∘ s ∈ cumPolytope k w M θ) {l l' : Fin d} (hll' : (l : ℕ) + 1 = l')
    (hu : ∀ i : Fin N, (∀ j, i < j → s i < s j) →
      cum (fun j => w j * virtualValue k (u ∘ s) w M j) i = if s i = l then 1 else 0)
    (ht : ∀ i : Fin N, s i = l → (∀ j, i < j → s i < s j) →
      cum (fun j => w j * θ j) i ≤ cum (fun j => w j * virtualValue k (ζ ∘ s) w M j) i + t) :
    (ζ + t • u) ∘ s ∈ cumPolytope k w M θ := by
  sorry

/-- A point of the polytope with a strict cumulative inequality at one of its run ends is the
midpoint of two other points of the polytope.

Proof sketch. The run end `i` is not the last index: there the cumulative sums are the totals
(`cum_last`), which agree.  Take the run decomposition `x = ζ ∘ s` (`exists_runs`), `l = s i`,
`j` the upper neighbour of `i` and `l' = s j`, so `l + 1 = l'` (`succ_of_ne`; `s i ≠ s j`
because `x i < x j`).  Take `u` from `exists_dipole`, `ε₁` from
`exists_forall_abs_le_strictMono hζ u`, and `ε = min ε₁ (slack at i) > 0`.  Put
`y = (ε • u) ∘ s`; it is nonzero because `u ≠ 0`, `s` is onto and `ε ≠ 0`.  Then
`x + y = (ζ + ε • u) ∘ s` and `x - y = (ζ + (-ε) • u) ∘ s` are in the polytope by
`dipole_mem_cumPolytope` with `t = ε` and `t = -ε`: in `ht`, a fibre end `i'` with `s i' = l`
is `i` itself (two fibre ends of the same block are equal, by `lt_trichotomy`), and
`ε ≤ slack`. -/
theorem exists_perturbation {k : ℝ} {w M θ x : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    (hθ : Monotone θ) (hx : x ∈ cumPolytope k w M θ) {i : Fin N}
    (hi : ∀ j, i < j → x i < x j)
    (hlt : cum (fun j => w j * θ j) i < cum (fun j => w j * virtualValue k x w M j) i) :
    ∃ y : Fin N → ℝ, y ≠ 0 ∧ x + y ∈ cumPolytope k w M θ ∧ x - y ∈ cumPolytope k w M θ := by
  sorry

/-- An extreme point of the polytope of a nondecreasing `θ` satisfies the cumulative
inequalities with equality at each of its run ends.

Proof sketch. By membership the inequality `≥` holds; if it were strict,
`exists_perturbation` gives `y ≠ 0` with `x + y`, `x - y` in the polytope.  Then
`x ∈ openSegment ℝ (x + y) (x - y)` (weights `1 / 2`, `1 / 2`; `openSegment_eq_image` or
`midpoint_mem_openSegment`), so `mem_extremePoints` gives `x + y = x`, i.e. `y = 0`. -/
theorem cum_eq_of_mem_extremePoints {k : ℝ} {w M θ x : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (hθ : Monotone θ) (hx : x ∈ (cumPolytope k w M θ).extremePoints ℝ)
    {i : Fin N} (hi : ∀ j, i < j → x i < x j) :
    cum (fun j => w j * virtualValue k x w M j) i = cum (fun j => w j * θ j) i := by
  sorry

/-! ### Sanity checks -/

/-- With one type the polytope is the single point `θ`: it is its own extreme point, and the
cumulative equality at the only index is the equality of the totals. -/
example (k : ℝ) (w M θ x : Fin 1 → ℝ) (hx : x ∈ cumPolytope k w M θ) :
    cum (fun j => w j * virtualValue k x w M j) 0 = cum (fun j => w j * θ j) 0 := by
  rw [cum_last _ (by simp), cum_last _ (by simp)]
  exact hx.2.2

end FinPartnership

end Auctions
