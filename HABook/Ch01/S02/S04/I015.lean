module

public import HASpec.Ch01.S02.S04.I015
import HigherAlgebra.Stable.ColimitsOfCofiberSequences
import HigherAlgebra.Stable.FunctorCategory

public section

open CategoryTheory MonoidalCategory MonoidalClosed HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.SimplicialSet HigherAlgebra.Stable
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Lemma 1.2.4.15. A transformation between two cones in a stable quasicategory has
a cofiber. The transformation is a colimit diagram exactly when its cofiber is a colimit diagram.
The existence of colimits of shape `K` is not needed. -/
theorem colimitTransformationCofiber : HASpec.colimitTransformationCofiber.{u} := by
  intro K
  have hK := isRightConePoint_simplicialJoinInr K
  refine ⟨(hK.prod isRightConePoint_const_one).existsUnique_iso, fun C _ hC _ α ↦ ⟨?_, ?_⟩⟩
  · exact (IsStable.functorCategory (simplicialJoin K Δ[0]) hC).hasCofiber (curry α)
  · intro e S he hS hα
    exact (isColimitConeAt_iff he.2 α).symm.trans
      ((isColimitConeAt_iff_of_squareTopEdge_eq hC hK hS hα).trans
        (isColimitConeAt_simplicialJoinInr_iff _))

end HABook
