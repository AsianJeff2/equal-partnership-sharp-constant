/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Vertex.Merge

/-!
# The runs of a nondecreasing vector

A *run* of a nondecreasing vector `x : Fin N → ℝ` is a maximal block of consecutive indices on
which `x` is constant.  The runs are described by a nondecreasing surjection `s : Fin N → Fin d`
(the number of the run) and a strictly increasing `ζ : Fin d → ℝ` (the value on the run) with
`x = ζ ∘ s` (`exists_runs`).  The *run ends* of `x`, the indices `i` with `x i < x j` for all
`j > i`, are then the fibre ends of `s` (`runEnd_comp_iff`).

## Main statements

* `FinPartnership.exists_runs`: the run decomposition.
* `FinPartnership.runEnd_comp_iff`: run ends and fibre ends.
-/

namespace Auctions

namespace FinPartnership

variable {N d : ℕ}

/-- The run decomposition of a nondecreasing vector: `x = ζ ∘ s` with `s` a nondecreasing
surjection onto `Fin d` and `ζ` strictly increasing.

Proof sketch. Let `S = Finset.univ.image x`, `d = S.card`, `e = S.orderIsoOfFin rfl`
(`Fin d ≃o S`), `ζ l = (e l : ℝ)` (which is `S.orderEmbOfFin rfl l`, strictly increasing) and
`s i = e.symm ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩`.  Then `ζ (s i) = x i` by
`OrderIso.apply_symm_apply`; `s` is nondecreasing because `x` and `e.symm` are; `s` is onto
because every element of `S` is some `x i` (`Finset.mem_image`). -/
theorem exists_runs {x : Fin N → ℝ} (hx : Monotone x) :
    ∃ (d : ℕ) (s : Fin N → Fin d) (ζ : Fin d → ℝ),
      Monotone s ∧ Function.Surjective s ∧ StrictMono ζ ∧ x = ζ ∘ s := by
  classical
  let S : Finset ℝ := Finset.univ.image x
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  have hmem : ∀ i, x i ∈ S := fun i => Finset.mem_image_of_mem x (Finset.mem_univ i)
  refine ⟨S.card, fun i => e.symm ⟨x i, hmem i⟩, fun l => ((e l : S) : ℝ), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.symm.monotone (Subtype.mk_le_mk.mpr (hx hij))
  · intro l
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (e l).2
    refine ⟨i, ?_⟩
    rw [OrderIso.symm_apply_eq]
    exact Subtype.ext hi
  · intro a b hab
    exact e.strictMono hab
  · funext i
    simp only [Function.comp_apply, OrderIso.apply_symm_apply]

/-- For strictly increasing `ζ`, the run ends of `ζ ∘ s` are the fibre ends of `s`. -/
theorem runEnd_comp_iff {ζ : Fin d → ℝ} (hζ : StrictMono ζ) (s : Fin N → Fin d) (i : Fin N) :
    (∀ j, i < j → (ζ ∘ s) i < (ζ ∘ s) j) ↔ ∀ j, i < j → s i < s j :=
  forall₂_congr fun _ _ => hζ.lt_iff_lt

/-! ### Sanity checks -/

/-- A strictly increasing vector is its own run decomposition, along the identity. -/
example {x : Fin N → ℝ} (hx : StrictMono x) :
    Monotone (id : Fin N → Fin N) ∧ Function.Surjective (id : Fin N → Fin N) ∧ StrictMono x ∧
      x = x ∘ id :=
  ⟨monotone_id, Function.surjective_id, hx, rfl⟩

/-- The last index is a run end of every vector. -/
example (x : Fin N → ℝ) (i : Fin N) (hi : (i : ℕ) + 1 = N) : ∀ j, i < j → x i < x j := by
  intro j hj
  omega

end FinPartnership

end Auctions
