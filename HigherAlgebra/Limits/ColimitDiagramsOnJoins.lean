module

public import HigherToposTheory.Chapter2.InfinityColimits

/-!
# Colimit diagrams on a join with a point

A cone under a diagram `K ⟶ X` of simplicial sets is a vertex of the undercategory of the diagram,
or an extension of the diagram to the join of `K` with a point. The two forms of the statement that
the cone is a colimit agree (`isInfinityColimit_simplicialJoin_iff`).
-/

public section

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

/-- Let `g` be a map from the join of `K` with a point to a simplicial set `X`. The vertex of the
undercategory that corresponds to `g` is a colimit cone if and only if `g` is a colimit
diagram. -/
theorem isInfinityColimit_simplicialJoin_iff {K X : SSet.{u}}
    (g : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) :
    IsInfinityColimit (simplicialJoinInl _ _ ≫ g) (SSet.yonedaEquiv
      ((simplicialUndercategoryHomEquiv (simplicialJoinInl _ _ ≫ g) Δ[0]).symm ⟨g, rfl⟩)) ↔
      IsColimitDiagram g := by
  rw [isInfinityColimit_iff_isColimitDiagram]
  refine Eq.to_iff (congrArg IsColimitDiagram ?_)
  rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

end HigherAlgebra.Limits
