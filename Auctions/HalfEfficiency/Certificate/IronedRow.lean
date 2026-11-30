/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.Envelope
import Auctions.HalfEfficiency.Certificate.Blocks

/-!
# Ironed rows

The hull vertices `envVertex α f N 0 < envVertex α f N 1 < ⋯` of
`Auctions.HalfEfficiency.Certificate.Envelope` cut the seller indices into blocks: the lowest
seller alone, then the indices between two consecutive vertices.  The *ironed row* of mass `m`
serves all sellers of a block with the same probability, filling the blocks from the bottom:
it is the threshold row of the block masses `pooledMass α f N`, read at the block of each
seller.  Indices of zero mass inside a block are served like the rest of the block.

For `0 ≤ m ≤ cum f N` the ironed row serves the mass `m` (`Discrete.sum_mul_ironedRow`) at the
virtual cost `envCost α f N m` (`Discrete.sum_ironedRow_mul_costMass`); it takes values in
`[0, 1]`, is nonincreasing in the seller's index and nondecreasing in `m`.  No regularity of
`f` is assumed.

## Main definitions

* `Discrete.pooledMass α f N`: the masses of the blocks.
* `Discrete.ironedRow α f N m`: the ironed row of mass `m`.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {f : ℕ → ℝ} {α : ℝ} {N : ℕ} {m : ℝ}

/-- The masses of the blocks: `f 0` for the lowest seller, then the mass between consecutive
hull vertices (`0` beyond the last vertex). -/
noncomputable def pooledMass (α : ℝ) (f : ℕ → ℝ) (N : ℕ) : ℕ → ℝ :=
  chainMass (envCum α f N)

/-- The ironed row of mass `m`: the probability with which seller `s` trades is the value of
the threshold row of the block masses at the block of `s`. -/
noncomputable def ironedRow (α : ℝ) (f : ℕ → ℝ) (N : ℕ) (m : ℝ) (s : ℕ) : ℝ :=
  thresholdRow (pooledMass α f N) m (blockIndex (envVertex α f N) (envLen α f N) s)

@[simp] theorem pooledMass_zero (α : ℝ) (f : ℕ → ℝ) (N : ℕ) : pooledMass α f N 0 = f 0 := by
  simp [pooledMass]

theorem pooledMass_succ (α : ℝ) (f : ℕ → ℝ) (N j : ℕ) :
    pooledMass α f N (j + 1) = envCum α f N (j + 1) - envCum α f N j :=
  rfl

theorem cum_pooledMass (α : ℝ) (f : ℕ → ℝ) (N j : ℕ) :
    cum (pooledMass α f N) (j + 1) = envCum α f N j :=
  cum_chainMass _ _

theorem pooledMass_nonneg (hf : ∀ s, 0 ≤ f s) : ∀ j, 0 ≤ pooledMass α f N j
  | 0 => by rw [pooledMass_zero]; exact hf 0
  | j + 1 => sub_nonneg.2 (envCum_mono hf (Nat.le_succ j))

/-- The block masses have no hole: a block of positive mass sits on a block of positive
mass.

Proof sketch: by `pooledMass_succ`, `0 < pooledMass α f N (j + 1)` means
`envCum α f N j < envCum α f N (j + 1)`, which forces `j < envLen α f N` (otherwise both are
`cum f N` by `envCum_of_le`).  If `j = 0`, `pooledMass α f N 0 = f 0 > 0`.  If `j = j' + 1`,
then `j' < envLen α f N` and `envCum_lt_succ` gives `0 < pooledMass α f N (j' + 1)`. -/
theorem pooledMass_pos_of_pos_succ (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0) (h1 : 1 ≤ N) (j : ℕ)
    (h : 0 < pooledMass α f N (j + 1)) : 0 < pooledMass α f N j := by
  have hj : j < envLen α f N := by
    by_contra hj
    rw [not_lt] at hj
    rw [pooledMass_succ, envCum_of_le hf h1 hj, envCum_of_le hf h1 (hj.trans (Nat.le_succ j)),
      sub_self] at h
    exact lt_irrefl _ h
  rcases j with _ | j
  · rw [pooledMass_zero]; exact hf0
  · rw [pooledMass_succ]
    exact sub_pos.2 (envCum_lt_succ h1 (Nat.lt_of_succ_lt hj))

theorem ironedRow_mem_Icc (α : ℝ) (f : ℕ → ℝ) (N : ℕ) (m : ℝ) (s : ℕ) :
    ironedRow α f N m s ∈ Set.Icc (0 : ℝ) 1 :=
  thresholdRow_mem_Icc _ _ _

/-- An ironed row is nondecreasing in the served mass. -/
theorem ironedRow_mono (hf : ∀ s, 0 ≤ f s) (s : ℕ) : Monotone fun m => ironedRow α f N m s :=
  thresholdRow_mono (pooledMass_nonneg hf) _

/-- An ironed row is nonincreasing in the seller's index. -/
theorem ironedRow_antitone (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0) (h1 : 1 ≤ N) (m : ℝ) :
    Antitone (ironedRow α f N m) := fun _ _ h =>
  thresholdRow_antitone (pooledMass_nonneg hf) (pooledMass_pos_of_pos_succ hf hf0 h1) m
    (blockIndex_mono _ _ h)

/-- The ironed row of mass `0` serves nobody. -/
theorem ironedRow_zero (hf : ∀ s, 0 ≤ f s) (s : ℕ) : ironedRow α f N 0 s = 0 :=
  thresholdRow_eq_zero (pooledMass_nonneg hf) (cum_nonneg (pooledMass_nonneg hf) _)

/-- **The mass of an ironed row.**  For `0 ≤ m ≤ cum f N` the ironed row of mass `m` serves
the seller mass `m`.

Proof sketch: commute the factors and apply `sum_blockIndex` with
`τ j = thresholdRow (pooledMass α f N) m j`, `h = f`, `k = envVertex α f N`, `r = envLen α f N`
(hypotheses `envVertex_lt_succ`, `envVertex_le`).  The range sums of `f` are `cum f`; the first
block sum is `cum f 1 = f 0 = pooledMass α f N 0`, the middle ones are `pooledMass_succ`, and
the last factor `cum f N - envCum α f N (envLen α f N)` is `0` (`envCum_envLen`).  Collect with
`Finset.sum_range_succ'` into `∑ j < r + 1, pooledMass j * thresholdRow pooledMass m j`, which
is `min m (cum pooledMass (r + 1))` by `sum_mul_thresholdRow`, and
`cum pooledMass (r + 1) = cum f N` by `cum_pooledMass` and `envCum_envLen`. -/
theorem sum_mul_ironedRow (hf : ∀ s, 0 ≤ f s) (h1 : 1 ≤ N) (hm0 : 0 ≤ m) (hm : m ≤ cum f N) :
    ∑ s ∈ range N, f s * ironedRow α f N m s = m := by
  have hk : ∀ i < envLen α f N, envVertex α f N i < envVertex α f N (i + 1) :=
    fun i hi => envVertex_lt_succ h1 hi
  have hP := pooledMass_nonneg (α := α) (N := N) hf
  have e := sum_blockIndex hk (envVertex_le h1 _) (thresholdRow (pooledMass α f N) m) f
  simp only [mul_comm (f _)]
  rw [show (∑ s ∈ range N, thresholdRow (pooledMass α f N) m
      (blockIndex (envVertex α f N) (envLen α f N) s) * f s)
      = ∑ s ∈ range N, ironedRow α f N m s * f s from rfl] at e
  rw [e]
  have h0 : ∑ s ∈ range (envVertex α f N 0), f s = pooledMass α f N 0 := by
    rw [envVertex_zero, pooledMass_zero, ← cum_one f]
    rfl
  have hlast : ∑ s ∈ range N, f s - ∑ s ∈ range (envVertex α f N (envLen α f N)), f s = 0 := by
    have := envCum_envLen (α := α) hf h1
    simp only [envCum, cum] at this
    rw [this, sub_self]
  rw [h0, hlast, mul_zero, add_zero]
  have hmid : ∀ i ∈ range (envLen α f N),
      thresholdRow (pooledMass α f N) m (i + 1) * (∑ s ∈ range (envVertex α f N (i + 1)), f s
        - ∑ s ∈ range (envVertex α f N i), f s)
      = pooledMass α f N (i + 1) * thresholdRow (pooledMass α f N) m (i + 1) := by
    intro i _
    rw [pooledMass_succ, mul_comm]
    rfl
  rw [sum_congr rfl hmid, mul_comm, add_comm, ← sum_range_succ' (fun i =>
    pooledMass α f N i * thresholdRow (pooledMass α f N) m i), sum_mul_thresholdRow hP hm0,
    cum_pooledMass, envCum_envLen hf h1, min_eq_left hm]

/-- **The cost of an ironed row.**  For `m ≤ cum f N` the virtual cost of the ironed row of
mass `m` is the value `envCost α f N m` of the lower hull polygon.

Proof sketch: apply `sum_blockIndex` with `τ j = thresholdRow (pooledMass α f N) m j`,
`h = costMass α f`; the range sums of `costMass α f` are `cumCost α f`.  The first term has
the factor `cumCost α f 1 = 0`.  The last term has the factor
`thresholdRow (pooledMass α f N) m (r + 1) = 0`, because
`pooledMass α f N (r + 1) = envCum α f N (r + 1) - envCum α f N r = 0` (`envCum_of_le`,
`thresholdRow_of_eq_zero`); note that `cumCost α f N - cumCost α f (envVertex α f N r)` need
not vanish.  The middle sum is `sum_thresholdRow_chainMass` with `V = envCum α f N`,
`C = envCumCost α f N` (hypotheses `envCum_lt_succ` and `m ≤ envCum α f N r = cum f N`). -/
theorem sum_ironedRow_mul_costMass (hf : ∀ s, 0 ≤ f s) (h1 : 1 ≤ N) (hm : m ≤ cum f N) :
    ∑ s ∈ range N, ironedRow α f N m s * costMass α f s = envCost α f N m := by
  have hk : ∀ i < envLen α f N, envVertex α f N i < envVertex α f N (i + 1) :=
    fun i hi => envVertex_lt_succ h1 hi
  have e := sum_blockIndex hk (envVertex_le h1 _) (thresholdRow (pooledMass α f N) m)
    (costMass α f)
  rw [show (∑ s ∈ range N, thresholdRow (pooledMass α f N) m
      (blockIndex (envVertex α f N) (envLen α f N) s) * costMass α f s)
      = ∑ s ∈ range N, ironedRow α f N m s * costMass α f s from rfl] at e
  rw [e]
  have h0 : ∑ s ∈ range (envVertex α f N 0), costMass α f s = 0 := by
    rw [envVertex_zero, ← cumCost, cumCost_one]
  have hlast : thresholdRow (pooledMass α f N) m (envLen α f N + 1) = 0 := by
    apply thresholdRow_of_eq_zero
    rw [pooledMass_succ, envCum_of_le hf h1 le_rfl, envCum_of_le hf h1 (Nat.le_succ _), sub_self]
  rw [h0, hlast, mul_zero, zero_mul, zero_add, add_zero]
  have hm' : m ≤ envCum α f N (envLen α f N) := by rw [envCum_envLen hf h1]; exact hm
  exact sum_thresholdRow_chainMass (r := envLen α f N) (C := envCumCost α f N)
    (fun i hi => envCum_lt_succ h1 hi) hm'

/-- The lowest seller is served as in the threshold row of `f`: with probability `m / f 0`,
clamped to `[0, 1]`. -/
example (α : ℝ) (f : ℕ → ℝ) (N : ℕ) (m : ℝ) : ironedRow α f N m 0 = thresholdRow f m 0 := by
  have h : blockIndex (envVertex α f N) (envLen α f N) 0 = 0 := by
    rw [blockIndex, card_eq_zero, filter_eq_empty_iff]
    intro i _ hi
    have := one_le_envVertex α f N i
    omega
  simp [ironedRow, h, thresholdRow]

end Discrete

end BilateralTrade

end Auctions
