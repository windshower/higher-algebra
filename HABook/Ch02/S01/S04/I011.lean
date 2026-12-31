module

public import HASpec.Ch02.S01.S04.I011
import HigherAlgebra.Operad.UnderlyingCategoryAdjoint

public section

open HigherAlgebra HigherAlgebra.Operad.SmallInfinityOperad

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.1.4.11. The functor sending an ∞-operad to its underlying
∞-category admits a left adjoint, every left adjoint is fully faithful, and its essential image
consists of the ∞-operads whose structure map factors through the trivial ∞-operad. -/
theorem trivialOperadEmbedding : HASpec.trivialOperadEmbedding.{u} :=
  ⟨inferInstanceAs FinitePointed.inert.{u}.IsMultiplicative,
    fun P ↦ (underlying P).2, underlyingMap, eId_comp_underlyingMap, eComp_comp_underlyingMap,
    underlyingMap_comp_homInclusion, exists_isQuasicategoryLeftAdjoint_underlyingFunctor,
    fun _ h ↦ isFullyFaithful_and_essImage_iff_exists_comp_trivialOperad h⟩

end HABook
