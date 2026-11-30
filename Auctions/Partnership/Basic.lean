/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Welfare
import Auctions.MeasureTheory.Argmax
import Auctions.Probability.ValueDistribution

/-!
# Partnerships

A partnership (Cramton, Gibbons and Klemperer, *Dissolving a partnership efficiently*, 1987) is
an asset owned jointly by the partners `i : ι`: partner `i` owns the share `share i`, the shares
are nonnegative and sum to one, and the partners' valuations of the whole asset are independent
draws from a common value distribution `dist`.

Dissolving the partnership means reallocating the shares.  This is an instance of the general
environment of `Auctions.Mechanism.Environment`: the alternatives are the share vectors
`x ∈ shareSimplex ι` (nonnegative shares summing to one), and partner `i` of valuation `t`
values `x`, net of keeping the initial share, at `(x i - share i) * t`.

## Main definitions

* `Auctions.shareSimplex`: the set of share vectors, nonnegative and summing to one.
* `Auctions.Partnership`: shares and the value distribution.
* `Partnership.env`: the associated environment.
* `Partnership.vertex`: the share vector giving the whole asset to one partner.

## Main statements

* `Partnership.env_maxWelfare`: the maximal welfare at the profile `θ` is the highest valuation
  minus the value of the status quo, `(⨆ i, θ i) - ∑ i, share i * θ i`.
* `Partnership.isEfficient_env_iff`: an allocation rule is efficient if and only if only
  partners with the highest valuation receive shares.
* `Partnership.exists_measurable_isEfficient`: giving all shares to a highest-valuation partner
  can be done measurably, and is efficient.
-/

open MeasureTheory Function Set

namespace Auctions

/-- The set of share vectors over the partners `ι`: nonnegative shares that sum to one.  (This
is the standard simplex; it is stated directly so that the share vectors form a subtype of
`ι → ℝ`, with its measurable structure.) -/
def shareSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem mem_shareSimplex {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    x ∈ shareSimplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 :=
  Iff.rfl

/-- The share vector that gives everything to `i` is a share vector. -/
theorem single_mem_shareSimplex {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Pi.single i (1 : ℝ) ∈ shareSimplex ι := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases h : j = i <;> simp [h]

/-- A partnership: the partners' ownership shares, which are nonnegative and sum to one, and
the common distribution of their valuations. -/
structure Partnership (ι : Type*) [Fintype ι] where
  /-- The share of the asset initially owned by each partner. -/
  share : ι → ℝ
  /-- Shares are nonnegative. -/
  share_nonneg : ∀ i, 0 ≤ share i
  /-- Shares sum to one. -/
  sum_share : ∑ i, share i = 1
  /-- The common distribution of the partners' valuations. -/
  dist : ValueDistribution

namespace Partnership

variable {ι : Type*} [Fintype ι] (P : Partnership ι)

theorem share_mem_shareSimplex : P.share ∈ shareSimplex ι :=
  ⟨P.share_nonneg, P.sum_share⟩

theorem share_le_one (i : ι) : P.share i ≤ 1 := by
  rw [← P.sum_share]
  exact Finset.single_le_sum (fun j _ => P.share_nonneg j) (Finset.mem_univ i)

theorem share_mem_Icc (i : ι) : P.share i ∈ Icc (0 : ℝ) 1 :=
  ⟨P.share_nonneg i, P.share_le_one i⟩

/-- The other partners own what partner `i` does not. -/
theorem sum_erase_share [DecidableEq ι] (i : ι) :
    ∑ j ∈ Finset.univ.erase i, P.share j = 1 - P.share i := by
  rw [← P.sum_share, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

/-- If one partner owns everything, the others own nothing.

Proof sketch. By `sum_erase_share` the other shares sum to `0`; they are nonnegative, so each
vanishes (`Finset.sum_eq_zero_iff_of_nonneg`, `Finset.mem_erase`). -/
theorem share_eq_zero_of_share_eq_one [DecidableEq ι] {i j : ι} (hi : P.share i = 1)
    (hj : j ≠ i) : P.share j = 0 := by
  have h := P.sum_erase_share i
  rw [hi, sub_self] at h
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => P.share_nonneg k).1 h j
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- The environment of a partnership: the alternatives are the share vectors, partner `i` of
valuation `t` values the share vector `x`, net of the initial share, at `(x i - share i) * t`,
and valuations are independent with the common law `dist.law`. -/
noncomputable def env : Environment ι (shareSimplex ι) where
  lo _ := P.dist.lo
  hi _ := P.dist.hi
  μ _ := P.dist.law
  isProbabilityMeasure_μ _ := inferInstance
  μ_Icc _ := P.dist.law_Icc
  q i x := x.1 i - P.share i
  c _ _ := 0
  measurable_q i := ((measurable_pi_apply i).comp measurable_subtype_coe).sub_const _
  measurable_c _ := measurable_const
  bounded_q i := ⟨1 + |P.share i|, fun x => by
    have h0 : 0 ≤ x.1 i := x.2.1 i
    have h1 : x.1 i ≤ 1 := by
      rw [← x.2.2]
      exact Finset.single_le_sum (fun j _ => x.2.1 j) (Finset.mem_univ i)
    calc |x.1 i - P.share i| ≤ |x.1 i| + |P.share i| := abs_sub _ _
      _ ≤ 1 + |P.share i| := by rw [abs_of_nonneg h0]; linarith⟩
  bounded_c _ := ⟨0, fun _ => by simp⟩

@[simp] theorem env_lo (i : ι) : P.env.lo i = P.dist.lo := rfl

@[simp] theorem env_hi (i : ι) : P.env.hi i = P.dist.hi := rfl

@[simp] theorem env_μ (i : ι) : P.env.μ i = P.dist.law := rfl

@[simp] theorem env_q (i : ι) (x : shareSimplex ι) : P.env.q i x = x.1 i - P.share i := rfl

@[simp] theorem env_c (i : ι) (x : shareSimplex ι) : P.env.c i x = 0 := rfl

theorem env_typeSet (i : ι) : P.env.typeSet i = Icc P.dist.lo P.dist.hi := rfl

theorem mem_typeBox_env {θ : ι → ℝ} :
    θ ∈ P.env.typeBox ↔ ∀ j, θ j ∈ Icc P.dist.lo P.dist.hi :=
  Environment.mem_typeBox

/-- The prior of the partnership environment: independent valuations with the common law. -/
theorem prior_env : P.env.prior = Measure.pi fun _ : ι => P.dist.law := rfl

/-- A partner's value from a share vector, net of the initial share. -/
@[simp]
theorem env_value (i : ι) (x : shareSimplex ι) (t : ℝ) :
    P.env.value i x t = (x.1 i - P.share i) * t := by
  simp [Environment.value]

/-- Welfare from a share vector: the value of the new shares minus the value of the status
quo. -/
theorem env_welfare (x : shareSimplex ι) (θ : ι → ℝ) :
    P.env.welfare x θ = ∑ i, x.1 i * θ i - ∑ i, P.share i * θ i := by
  simp [Environment.welfare, sub_mul, Finset.sum_sub_distrib]

/-- The share vector that gives the whole asset to partner `i`. -/
def vertex [DecidableEq ι] (i : ι) : shareSimplex ι :=
  ⟨Pi.single i 1, single_mem_shareSimplex i⟩

@[simp]
theorem vertex_apply_self [DecidableEq ι] (i : ι) : (vertex i).1 i = 1 := by
  simp [vertex]

@[simp]
theorem vertex_apply_of_ne [DecidableEq ι] {i j : ι} (h : j ≠ i) : (vertex i).1 j = 0 := by
  simp [vertex, h]

/-- Giving the whole asset to partner `i` realizes partner `i`'s valuation. -/
theorem sum_vertex_mul [DecidableEq ι] (i : ι) (θ : ι → ℝ) :
    ∑ j, (vertex i).1 j * θ j = θ i := by
  simp [vertex, Pi.single_apply]

/-- A share vector realizes at most the highest valuation.

Proof sketch. `x j * θ j ≤ x j * ⨆ i, θ i` by `le_ciSup (Finite.bddAbove_range θ) j` and
`hx.1 j` (`mul_le_mul_of_nonneg_left`); sum with `Finset.sum_le_sum` and use
`Finset.sum_mul`, `hx.2`, `one_mul`. -/
theorem sum_mul_le_iSup {x : ι → ℝ} (hx : x ∈ shareSimplex ι) (θ : ι → ℝ) :
    ∑ j, x j * θ j ≤ ⨆ i, θ i := by
  calc ∑ j, x j * θ j ≤ ∑ j, x j * ⨆ i, θ i :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range θ) j) (hx.1 j)
    _ = ⨆ i, θ i := by rw [← Finset.sum_mul, hx.2, one_mul]

/-- A share vector realizes the highest valuation if and only if only partners with the highest
valuation hold shares.

Proof sketch. Write `M = ⨆ i, θ i`.  Since `∑ j, x j = 1`,
`M - ∑ j, x j * θ j = ∑ j, x j * (M - θ j)`, a sum of nonnegative terms (`hx.1`, `le_ciSup`).
It vanishes if and only if every term does (`Finset.sum_eq_zero_iff_of_nonneg`), that is
`x j = 0` or `θ j = M` (`mul_eq_zero`, `sub_eq_zero`), and `θ j = M` is equivalent to
`∀ i, θ i ≤ θ j` (`ciSup_le`, `le_ciSup`, `le_antisymm`). -/
theorem sum_mul_eq_iSup_iff {x : ι → ℝ} (hx : x ∈ shareSimplex ι) (θ : ι → ℝ) :
    ∑ j, x j * θ j = ⨆ i, θ i ↔ ∀ j, x j ≠ 0 → ∀ i, θ i ≤ θ j := by
  set M := ⨆ i, θ i with hM_def
  have key : M - ∑ j, x j * θ j = ∑ j, x j * (M - θ j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hx.2, one_mul]
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ x j * (M - θ j) := fun j _ =>
    mul_nonneg (hx.1 j) (sub_nonneg.2 (le_ciSup (Finite.bddAbove_range θ) j))
  have hM : ∀ j, M = θ j ↔ ∀ i, θ i ≤ θ j := fun j =>
    ⟨fun h i => h ▸ le_ciSup (Finite.bddAbove_range θ) i, fun h =>
      have : Nonempty ι := ⟨j⟩
      le_antisymm (ciSup_le h) (le_ciSup (Finite.bddAbove_range θ) j)⟩
  rw [eq_comm, ← sub_eq_zero, key, Finset.sum_eq_zero_iff_of_nonneg hnn]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, sub_eq_zero]
  exact forall_congr' fun j => by rw [or_iff_not_imp_left, hM j]

/-- **Welfare formula.**  The maximal welfare of a partnership is the highest valuation minus
the value of the status quo.

Proof sketch. By `env_welfare`, `P.env.maxWelfare θ` is the supremum over share vectors `x` of
`∑ i, x i * θ i - ∑ i, P.share i * θ i`.  It is at most the right side by
`Environment.maxWelfare_le` and `sum_mul_le_iSup` (the simplex is nonempty: it contains
`vertex i`).  Conversely choose `i` with `θ i = ⨆ j, θ j` (`exists_eq_ciSup_of_finite`) and use
`Environment.welfare_le_maxWelfare` at `vertex i` with `sum_vertex_mul`. -/
theorem env_maxWelfare [Nonempty ι] (θ : ι → ℝ) :
    P.env.maxWelfare θ = (⨆ i, θ i) - ∑ i, P.share i * θ i := by
  classical
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := θ)
  have : Nonempty (shareSimplex ι) := ⟨vertex i⟩
  refine le_antisymm (P.env.maxWelfare_le fun x => ?_) ?_
  · rw [env_welfare]
    linarith [sum_mul_le_iSup x.2 θ]
  · have h := P.env.welfare_le_maxWelfare (vertex i) θ
    rwa [env_welfare, sum_vertex_mul, hi] at h

/-- An allocation rule for a partnership is efficient if and only if, at every profile of
valuations in the interval, only partners with the highest valuation receive shares.

Proof sketch. Unfold `Environment.IsEfficient` with `mem_typeBox_env` and `env_welfare`; the
status quo terms cancel.  If only top partners receive shares then
`∑ i, (k θ).1 i * θ i = ⨆ i, θ i` by `sum_mul_eq_iSup_iff`, which dominates every share vector
by `sum_mul_le_iSup`.  Conversely, comparing `k θ` with `vertex i` for every `i`
(`sum_vertex_mul`) gives `⨆ i, θ i ≤ ∑ i, (k θ).1 i * θ i` (`ciSup_le`; the index type is
nonempty because the simplex is), so equality holds by `sum_mul_le_iSup`, and
`sum_mul_eq_iSup_iff` applies. -/
theorem isEfficient_env_iff {k : (ι → ℝ) → shareSimplex ι} :
    P.env.IsEfficient k ↔
      ∀ θ : ι → ℝ, (∀ j, θ j ∈ Icc P.dist.lo P.dist.hi) →
        ∀ j, (k θ).1 j ≠ 0 → ∀ i, θ i ≤ θ j := by
  classical
  unfold Environment.IsEfficient
  simp only [mem_typeBox_env, env_welfare, sub_le_sub_iff_right]
  constructor
  · intro h θ hθ
    have : Nonempty ι := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · have h1 := (k θ).2.2
        simp at h1
      · exact hι
    rw [← sum_mul_eq_iSup_iff (k θ).2]
    refine le_antisymm (sum_mul_le_iSup (k θ).2 θ) (ciSup_le fun i => ?_)
    have h1 := h θ hθ (vertex i)
    rwa [sum_vertex_mul] at h1
  · intro h θ hθ x
    rw [(sum_mul_eq_iSup_iff (k θ).2 θ).2 (h θ hθ)]
    exact sum_mul_le_iSup x.2 θ

/-- **The efficient rule.**  There is a measurable allocation rule that gives the whole asset
to a partner with the highest valuation; it is efficient.

Proof sketch. Give `ι` the discrete measurable space `⊤` and apply `exists_measurable_argmax`
to `f i θ = θ i` (`measurable_pi_apply`): this yields a measurable `m : (ι → ℝ) → ι` with
`θ j ≤ θ (m θ)` for all `j`.  Take `k θ = vertex (m θ)`; it is measurable as the composition of
`m` with a map out of a discrete space (`measurable_from_top`).  Efficiency follows from
`isEfficient_env_iff`: `(vertex i).1 j ≠ 0` forces `j = i` (`vertex_apply_of_ne`). -/
theorem exists_measurable_isEfficient [DecidableEq ι] [Nonempty ι] :
    ∃ k : (ι → ℝ) → shareSimplex ι, Measurable k ∧ P.env.IsEfficient k ∧
      ∀ θ, ∃ i, k θ = vertex i ∧ ∀ j, θ j ≤ θ i := by
  let : MeasurableSpace ι := ⊤
  obtain ⟨m, hm, hmax⟩ := exists_measurable_argmax (α := ι → ℝ) (β := ι)
    (f := fun i θ => θ i) fun i => measurable_pi_apply i
  refine ⟨fun θ => vertex (m θ), (measurable_from_top (f := vertex)).comp hm, ?_,
    fun θ => ⟨m θ, rfl, fun j => hmax θ j⟩⟩
  rw [isEfficient_env_iff]
  intro θ _ j hj i
  have hjm : j = m θ := by
    by_contra hne
    exact hj (vertex_apply_of_ne hne)
  rw [hjm]
  exact hmax θ i

end Partnership

end Auctions
