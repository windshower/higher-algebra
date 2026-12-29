module

public import HASpec.Ch02.S01.S03.I010
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.UnitalAlgebrasUnder

public section

open CategoryTheory HigherAlgebra.Operad Limits SSet

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.3.10. -/
theorem unitalAlgebrasUnder : HASpec.unitalAlgebrasUnder.{u} := by
  refine ⟨inferInstanceAs HigherAlgebra.FinitePointed.atMostOnePreimage.{u}.IsMultiplicative,
    fun α X _ q hq ↦ ⟨?_, exists_categoricalEquivalences_algebraSubcomplex_undercategory hq.1
      ((Category.comp_id q) ▸ hq.2) α⟩⟩
  -- the base change of `X` to the ∞-operad of pointed objects
  let r := nerveMap.{u, u} (wideSubcategoryInclusion HigherAlgebra.FinitePointed.atMostOnePreimage)
  have sq := IsPullback.of_hasPullback q r
  have hr : IsInfinityOperad r := isInfinityOperad_atMostOnePreimage
  have := quasicategory_of_isPullback_isCocartesianFibration sq hq.1
  have hT := hr.of_isPullback sq isInfinityOperad_id (isOperadMap_structureMap r) hq.1 hq.2
  have hF := hr.1.isOperadFibration_of_isCocartesianFibration
    (HigherToposTheory.isCocartesianFibration_of_isPullback sq hq.1)
  have hA := exists_algebraSubcomplex_iso_relativeAlgebraSubcomplex sq hr.1 hq.1
  exact ⟨⟨this, hT⟩, hF, hA⟩

end HABook
