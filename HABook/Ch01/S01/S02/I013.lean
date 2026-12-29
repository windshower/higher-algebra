module

public import HASpec.Ch01.S01.S02.I013
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Pointed.TriangleHomotopies
import HigherAlgebra.Pointed.VerticalTriangles
import HigherAlgebra.Stable.SuspensionEquivalence
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCriterion

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Stable
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Lemma 1.1.2.13. The transpose of the vertical rectangle defines a distinguished
triangle. The sign comes from the transpose of the outer square. -/
theorem verticalTriangleDistinguished : HASpec.verticalTriangleDistinguished.{u} := by
  intro C _ hC Square vertex SuspensionSquare Represents
    Classifies Rectangle Distinguished
  replace hC : IsStable C := hC
  obtain ⟨s, hs⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  have : (SSet.mapHomotopyCategory (suspension s)).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (hC.categoricalEquivalences_suspension hs)
  obtain ⟨_, ⟨p⟩⟩ := hs.hasFiniteProducts_and_nonempty_preadditive hC.1 hC.hasCofiber
  have : HasBinaryBiproducts C.HomotopyCategory := .of_hasBinaryProducts
  refine ⟨p, fun X S σ hσ => ?_⟩
  replace hσ := isSuspensionSquare_functionSpaceVertexEquiv_iff.2 hσ
  constructor
  · have := hσ.hasSquareMap_swap_neg hσ.toIsZeroSquare (.id hσ.zero_zero hσ.one_one)
    rw [SSet.functionSpaceVertexEquiv_pre] at this
    exact hasSquareMap_iff_exists_homotopy_represents.1 this
  · intro Q Y Z W f g h upper lower outer h₁₀ h₀₁ hu hl hf hg hh
    obtain ⟨θ, hθ, t⟩ :=
      exists_isDistinguishedTriangle_of_vertical hC.hasCofiber hσ Q h₁₀ h₀₁ hu hl hf hg hh
    exact ⟨θ, hasSquareMap_iff_exists_homotopy_represents.1 hθ,
      (isDistinguishedTriangle_iff_exists_homotopy hC.hasCofiber hσ).1 t⟩

end HABook
