module

public import HigherAlgebra.Limits.ColimitConeAt
public import HigherAlgebra.Pointed.SuspensionGroup
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Pointed.SuspensionFunctor
import HigherAlgebra.Stable.ShiftFunctors
import HigherToposTheory.Chapter5.AdjointColimitPreservation

/-!
# Suspension squares and colimits

In a stable quasicategory the suspension is an equivalence, so it preserves and detects colimit
cones. We prove this for families. If `σ` is a family of suspension squares over `X`, then its
values at the corners 00 and 11 are colimit cones under the same condition
(`isColimitConeAt_iff_of_isSuspensionSquare`).

The evaluations of suspension squares at the two corners are trivial Kan fibrations. So both
conditions say that `σ` is a colimit cone in the quasicategory of suspension squares.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.SimplicialSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- Let `σ` be a family of suspension squares in a stable quasicategory. The values of `σ` at the
corner 00 form a colimit cone exactly when the values at the corner 11 do. -/
theorem isColimitConeAt_iff_of_isSuspensionSquare {C : SSet.{u}} [C.Quasicategory] (hC : IsStable C)
    {X : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ X} (hv : IsRightConePoint v)
    (σ : X ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (hσ : ∀ x : X _⦋0⦌, ∃ A S, IsSuspensionSquare A S (σ.app _ x)) :
    IsColimitConeAt v (σ ≫ evalAtVertex (squareShapeVertex 0 0) C) ↔
      IsColimitConeAt v (σ ≫ evalAtVertex (squareShapeVertex 1 1) C) := by
  obtain ⟨K, e, he⟩ := hv
  have := quasicategory_ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C
  have : (suspensionSquares C : SSet.{u}).Quasicategory := by
    unfold suspensionSquares
    infer_instance
  let l := Subcomplex.lift σ (range_le_suspensionSquares σ hσ)
  have hl : l ≫ (suspensionSquares C).ι = σ := Subcomplex.lift_ι _ _
  have key {k} (hk : trivialKanFibrations ((suspensionSquares C).ι ≫ evalAtVertex k C)) :
      IsColimitConeAt v (σ ≫ evalAtVertex k C) ↔ IsColimitDiagram (e.hom ≫ l) := by
    have hk' : categoricalEquivalences ((suspensionSquares C).ι ≫ evalAtVertex k C) :=
      categoricalEquivalence_of_rlp_monomorphisms (by rwa [rlp_monomorphisms])
    rw [isColimitConeAt_iff he, ← isColimitDiagram_comp_iff_of_categoricalEquivalences hk',
      Category.assoc, reassoc_of% hl]
  exact (key (trivialKanFibrations_suspensionSquares hC.1 hC.hasCofiber)).trans
    (key hC.trivialKanFibrations_suspensionSquares_one_one).symm

end HigherAlgebra.Stable
