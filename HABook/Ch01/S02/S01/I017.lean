module

public import HASpec.Ch01.S02.S01.I017
import HigherAlgebra.Stable.LeftCompletion
import HigherAlgebra.Stable.LeftCompletionComparison
import HigherAlgebra.Stable.LeftCompletionTStructure
import HigherAlgebra.Stable.TowerFibration

public section

open HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.2.1.17. The left completion is the quasicategory of towers of a
stable quasicategory with a t-structure. The towers are the coCartesian sections of the fibration
of the subcategories `C≤-n`. The left completion is stable, it has a t-structure, and the canonical
functor to it is exact and restricts to an equivalence on `C≤0`. -/
theorem leftCompletion : HASpec.leftCompletion.{u} := by
  intro C _ P Q hC h
  have hC' : IsStable C := hC
  have h' : IsTStructure P Q := h
  refine ⟨⟨h'.isCocartesianFibration_towerProjection hC',
      fun e _ _ hmn he ↦ h'.isCocartesianEdge_towerProjection_iff hC' e hmn he,
      h'.isTower_iff_exists_section hC'⟩,
    h'.isStable_leftCompletion hC', h'.isTStructure_leftCompletion hC',
    h'.exists_isLeftCompletionFunctor hC',
    fun _ _ hθ hθ' ↦ IsLeftCompletionFunctor.areHomotopic hC' h' hθ hθ', fun θ hθ ↦ ?_⟩
  have hθ' : IsLeftCompletionFunctor Q θ := hθ
  exact ⟨hθ'.isExact hC' h', hθ'.exists_categoricalEquivalences_right hC' h'⟩

end HABook
