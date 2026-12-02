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

* `FinPartnership.exists_dipole`, `FinPartnership.sum_mul_virtualValue_dipole_eq_zero`: the
  direction of the perturbation; its weighted virtual values have total zero.
* `FinPartnership.dipole_mem_cumPolytope`, `FinPartnership.dipole_mem_cumPolytope_of_abs_le`:
  the perturbed points are in the polytope.
* `FinPartnership.exists_succ_of_cum_lt`: a strict cumulative inequality does not occur at the
  last index.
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
  have hpair : ∀ l l' : Fin d, ∀ᶠ t in nhds (0 : ℝ), l < l' →
      ζ l + t * u l < ζ l' + t * u l' := by
    intro l l'
    by_cases hll' : l < l'
    · have h0 : ζ l + 0 * u l < ζ l' + 0 * u l' := by simpa using hζ hll'
      have hc : ∀ r : Fin d, Continuous fun t : ℝ => ζ r + t * u r := fun r => by fun_prop
      filter_upwards [(hc l).continuousAt.eventually_lt (hc l').continuousAt h0] with t ht
      exact fun _ => ht
    · exact Filter.Eventually.of_forall fun t h => absurd h hll'
  have hall : ∀ᶠ t in nhds (0 : ℝ), ∀ l l' : Fin d, l < l' →
      ζ l + t * u l < ζ l' + t * u l' :=
    Filter.eventually_all.2 fun l => Filter.eventually_all.2 fun l' => hpair l l'
  obtain ⟨δ, hδ, hδall⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨δ / 2, half_pos hδ, fun t ht l l' hll' => ?_⟩
  have hd : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero]
    linarith
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hδall hd l l' hll'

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
  have hπ : ∀ r, 0 < mergeW s w r := mergeW_pos hsurj hw
  set δ : Fin d → ℝ := Pi.single l (1 / mergeW s w l) - Pi.single l' (1 / mergeW s w l')
    with hδ
  obtain ⟨u, hu⟩ := exists_virtualValue_eq (mergeW s w) (mergeW s M) hk hπ δ
  have hlne : l ≠ l' := by
    intro h
    rw [← h] at hll'
    omega
  refine ⟨u, fun h0 => ?_, fun i hi => ?_⟩
  · have hz : virtualValue k u (mergeW s w) (mergeW s M) = 0 := by
      rw [h0]
      exact virtualValue_const k 0 (mergeW s w) (mergeW s M)
    have hl := congrFun (hu.symm.trans hz) l
    simp only [hδ, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hlne, sub_zero,
      Pi.zero_apply, one_div] at hl
    exact (inv_ne_zero (hπ l).ne') hl
  · rw [cum_mul_virtualValue_comp hs hsurj hw k u M hi, hu]
    have hterm : (fun r => mergeW s w r * δ r) =
        fun r => (if r = l then (1 : ℝ) else 0) - (if r = l' then 1 else 0) := by
      funext r
      simp only [hδ, Pi.sub_apply, Pi.single_apply]
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) hlne
      · subst h1; field_simp [(hπ r).ne']; ring
      · subst h2; field_simp [(hπ r).ne']; ring
      · ring
    rw [hterm, cum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : s i = l
    · have : ¬ l' ≤ s i := by
        rw [h1, Fin.le_def]
        omega
      rw [ite_eq_left h1.symm.le, ite_eq_right this, ite_eq_left h1, sub_zero]
    · rw [ite_eq_right h1]
      by_cases h2 : l ≤ s i
      · have h3 : l' ≤ s i := by
          rw [Fin.le_def]
          have : (l : ℕ) ≠ s i := fun h => h1 (Fin.ext h).symm
          have := Fin.le_def.1 h2
          omega
        rw [ite_eq_left h2, ite_eq_left h3, sub_self]
      · have h3 : ¬ l' ≤ s i := by
          rw [Fin.le_def] at h2 ⊢
          omega
        rw [ite_eq_right h2, ite_eq_right h3, sub_zero]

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

/-- The weighted virtual values of the direction of the perturbation have total zero.

If `N = 0` the sum is empty.  Otherwise let `e` be the last index; it is a fibre end (no index
is above it), and the total is the cumulative sum at `e` (`cum_last`), which is
`if s e = l then 1 else 0` by `hu`.  Some `j` has `s j = l'` (surjectivity), and `j ≤ e`, so
`l < l' = s j ≤ s e` and `s e ≠ l`. -/
theorem sum_mul_virtualValue_dipole_eq_zero {k : ℝ} {w M : Fin N → ℝ} {s : Fin N → Fin d}
    (hs : Monotone s) (hsurj : Function.Surjective s) {u : Fin d → ℝ} {l l' : Fin d}
    (hll' : (l : ℕ) + 1 = l')
    (hu : ∀ i : Fin N, (∀ j, i < j → s i < s j) →
      cum (fun j => w j * virtualValue k (u ∘ s) w M j) i = if s i = l then 1 else 0) :
    ∑ i, w i * virtualValue k (u ∘ s) w M i = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have he : (N - 1) + 1 = N := by omega
    have hend : ∀ j : Fin N, (⟨N - 1, by omega⟩ : Fin N) < j →
        s ⟨N - 1, by omega⟩ < s j := fun j hj => by
      have h1 := Fin.lt_def.1 hj
      have h2 := j.2
      simp only at h1
      omega
    have hne : s ⟨N - 1, by omega⟩ ≠ l := by
      obtain ⟨j, hj⟩ := hsurj l'
      have hje : j ≤ (⟨N - 1, by omega⟩ : Fin N) := Fin.le_def.2 (by have := j.2; simp only; omega)
      have h1 : (l' : ℕ) ≤ s ⟨N - 1, by omega⟩ := Fin.le_def.1 (hj ▸ hs hje)
      intro h
      rw [h] at h1
      omega
    rw [← cum_last _ (i := ⟨N - 1, by omega⟩) he, hu _ hend]
    simp [hne]

/-- One perturbed point.  Let `ζ ∘ s` be in the polytope, let `u` be as in `exists_dipole` for
the consecutive blocks `l`, `l'`, and let `t` be such that `ζ + t • u` is strictly increasing
and the cumulative inequality at the end of the block `l` has slack at least `-t`.  Then
`(ζ + t • u) ∘ s` is in the polytope.

The proof applies `comp_mem_cumPolytope` to `ζ + t • u`.  Since
`(ζ + t • u) ∘ s = ζ ∘ s + t • (u ∘ s)`, `cum_mul_virtualValue_add_smul` and `hu` give at a
fibre end `i` the cumulative sum of `ζ ∘ s` plus `t * (if s i = l then 1 else 0)`: `ht` is used
if `s i = l` and the membership `hx` otherwise.  The total is that of `ζ ∘ s` by
`sum_mul_virtualValue_dipole_eq_zero`. -/
theorem dipole_mem_cumPolytope {k : ℝ} {w M θ : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    (hθ : Monotone θ) {s : Fin N → Fin d} (hs : Monotone s) (hsurj : Function.Surjective s)
    {ζ u : Fin d → ℝ} {t : ℝ} (hζt : StrictMono (ζ + t • u))
    (hx : ζ ∘ s ∈ cumPolytope k w M θ) {l l' : Fin d} (hll' : (l : ℕ) + 1 = l')
    (hu : ∀ i : Fin N, (∀ j, i < j → s i < s j) →
      cum (fun j => w j * virtualValue k (u ∘ s) w M j) i = if s i = l then 1 else 0)
    (ht : ∀ i : Fin N, s i = l → (∀ j, i < j → s i < s j) →
      cum (fun j => w j * θ j) i ≤ cum (fun j => w j * virtualValue k (ζ ∘ s) w M j) i + t) :
    (ζ + t • u) ∘ s ∈ cumPolytope k w M θ := by
  have hcomp : (ζ + t • u) ∘ s = ζ ∘ s + t • (u ∘ s) := rfl
  refine comp_mem_cumPolytope hk hw hθ hs hζt (fun i hi => ?_) ?_
  · rw [hcomp, cum_mul_virtualValue_add_smul, hu i hi]
    split_ifs with h
    · rw [mul_one]
      exact ht i h hi
    · rw [mul_zero, add_zero]
      exact hx.2.1 i
  · rw [hcomp, virtualValue_add, virtualValue_smul, ← hx.2.2]
    have h0 := sum_mul_virtualValue_dipole_eq_zero hs hsurj hll' hu
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [add_eq_left]
    calc ∑ i, w i * (t * virtualValue k (u ∘ s) w M i)
        = t * ∑ i, w i * virtualValue k (u ∘ s) w M i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h0, mul_zero]

/-- One perturbed point, with the slack at the end of the block `l`.  Let `ζ ∘ s` be in the
polytope, `u` as in `exists_dipole` for the consecutive blocks `l`, `l'`, and `i` the end of the
block `l`.  If `ζ + t • u` is strictly increasing and `|t|` is at most the slack of the
cumulative inequality at `i`, then `(ζ + t • u) ∘ s` is in the polytope. -/
theorem dipole_mem_cumPolytope_of_abs_le {k : ℝ} {w M θ : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (hθ : Monotone θ) {s : Fin N → Fin d} (hs : Monotone s)
    (hsurj : Function.Surjective s) {ζ u : Fin d → ℝ} {t : ℝ} (hζt : StrictMono (ζ + t • u))
    (hx : ζ ∘ s ∈ cumPolytope k w M θ) {l l' : Fin d} (hll' : (l : ℕ) + 1 = l')
    (hu : ∀ i : Fin N, (∀ j, i < j → s i < s j) →
      cum (fun j => w j * virtualValue k (u ∘ s) w M j) i = if s i = l then 1 else 0)
    {i : Fin N} (hi : ∀ j, i < j → s i < s j) (hil : s i = l)
    (ht : |t| ≤ cum (fun j => w j * virtualValue k (ζ ∘ s) w M j) i -
      cum (fun j => w j * θ j) i) :
    (ζ + t • u) ∘ s ∈ cumPolytope k w M θ := by
  refine dipole_mem_cumPolytope hk hw hθ hs hsurj hζt hx hll' hu fun i' hi'l hi' => ?_
  obtain rfl : i' = i := fibre_end_unique hi' hi (hi'l.trans hil.symm)
  linarith [neg_abs_le t]

/-- An index at which the cumulative inequality of a point of the polytope is strict is not
the last index: at the last index both cumulative sums are the totals, which agree. -/
theorem exists_succ_of_cum_lt {k : ℝ} {w M θ x : Fin N → ℝ} (hx : x ∈ cumPolytope k w M θ)
    {i : Fin N}
    (hlt : cum (fun j => w j * θ j) i < cum (fun j => w j * virtualValue k x w M j) i) :
    ∃ j : Fin N, (i : ℕ) + 1 = j := by
  by_contra hne
  have hN : (i : ℕ) + 1 = N := by
    by_contra h
    exact hne ⟨⟨i + 1, by have := i.2; omega⟩, rfl⟩
  rw [cum_last _ hN, cum_last _ hN, hx.2.2] at hlt
  exact lt_irrefl _ hlt

/-- A point of the polytope with a strict cumulative inequality at one of its run ends is the
midpoint of two other points of the polytope.

The run end `i` has an upper neighbour `j` (`exists_succ_of_cum_lt`).  Take the run
decomposition `x = ζ ∘ s` (`exists_runs`), `l = s i` and `l' = s j`, so `l + 1 = l'`
(`succ_of_ne`).  Take `u` from `exists_dipole`, `ε₁` from `exists_forall_abs_le_strictMono`, and
`ε` the minimum of `ε₁` and the slack at `i`.  Then `y = (ε • u) ∘ s` is nonzero, and
`x + y = (ζ + ε • u) ∘ s` and `x - y = (ζ + (-ε) • u) ∘ s` are in the polytope by
`dipole_mem_cumPolytope_of_abs_le`. -/
theorem exists_perturbation {k : ℝ} {w M θ x : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    (hθ : Monotone θ) (hx : x ∈ cumPolytope k w M θ) {i : Fin N}
    (hi : ∀ j, i < j → x i < x j)
    (hlt : cum (fun j => w j * θ j) i < cum (fun j => w j * virtualValue k x w M j) i) :
    ∃ y : Fin N → ℝ, y ≠ 0 ∧ x + y ∈ cumPolytope k w M θ ∧ x - y ∈ cumPolytope k w M θ := by
  obtain ⟨j, hj⟩ := exists_succ_of_cum_lt hx hlt
  obtain ⟨d, s, ζ, hs, hsurj, hζ, rfl⟩ := exists_runs hx.1
  have hi' : ∀ j, i < j → s i < s j := (runEnd_comp_iff hζ s i).1 hi
  have hij : i < j := Fin.lt_def.2 (by omega)
  have hll' : (s i : ℕ) + 1 = s j := succ_of_ne hs hsurj hj (hi' j hij).ne
  obtain ⟨u, hu0, hu⟩ := exists_dipole hk hw M hs hsurj hll'
  obtain ⟨ε₁, hε₁, hmono⟩ := exists_forall_abs_le_strictMono hζ u
  set S : ℝ := cum (fun j => w j * virtualValue k (ζ ∘ s) w M j) i -
    cum (fun j => w j * θ j) i with hS
  have hSpos : 0 < S := sub_pos.2 hlt
  have hε : 0 < min ε₁ S := lt_min hε₁ hSpos
  have hmem : ∀ t : ℝ, |t| = min ε₁ S → (ζ + t • u) ∘ s ∈ cumPolytope k w M θ := fun t ht =>
    dipole_mem_cumPolytope_of_abs_le hk hw hθ hs hsurj (hmono t (ht ▸ min_le_left _ _)) hx hll'
      hu hi' rfl (ht ▸ min_le_right _ _)
  refine ⟨(min ε₁ S • u) ∘ s, fun h0 => hu0 ?_, ?_, ?_⟩
  · funext l
    obtain ⟨r, rfl⟩ := hsurj l
    have hr := congrFun h0 r
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
    simpa using (mul_eq_zero.1 hr).resolve_left hε.ne'
  · have h := hmem (min ε₁ S) (abs_of_pos hε)
    have he : ζ ∘ s + (min ε₁ S • u) ∘ s = (ζ + min ε₁ S • u) ∘ s := rfl
    rw [he]
    exact h
  · have h := hmem (-min ε₁ S) (by rw [abs_neg, abs_of_pos hε])
    have he : ζ ∘ s - (min ε₁ S • u) ∘ s = (ζ + (-min ε₁ S) • u) ∘ s := by
      funext r
      simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact h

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
  have hmem := hx.1
  refine le_antisymm ?_ (hmem.2.1 i)
  by_contra hlt
  obtain ⟨y, hy0, hxy, hxy'⟩ := exists_perturbation hk hw hθ hmem hi (not_le.1 hlt)
  have hseg : x ∈ openSegment ℝ (x + y) (x - y) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext r
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h := (mem_extremePoints.1 hx).2 _ hxy _ hxy' hseg
  exact hy0 (by simpa using h.1)

/-! ### Sanity checks -/

/-- With one type, the cumulative equality at the only index is the equality of the totals. -/
example (k : ℝ) (w M θ x : Fin 1 → ℝ) (hx : x ∈ cumPolytope k w M θ) :
    cum (fun j => w j * virtualValue k x w M j) 0 = cum (fun j => w j * θ j) 0 := by
  rw [cum_last _ (by simp), cum_last _ (by simp)]
  exact hx.2.2

end FinPartnership

end Auctions
