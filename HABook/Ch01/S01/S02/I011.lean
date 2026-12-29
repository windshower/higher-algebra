module

public import HASpec.Ch01.S01.S02.I011
import HigherAlgebra.Pointed.TriangleHomotopies
import HigherAlgebra.Pointed.TriangleRectangles
import HigherAlgebra.Pointed.TriangleRotation

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Definition 1.1.2.11. The rectangles of the source define the distinguished
triangles of the library. Two suspension squares of one object are isomorphic in a unique way. -/
theorem distinguishedTriangle : HASpec.distinguishedTriangle.{u} := by
  intro C _ hC h Square vertex SuspensionSquare Represents Classifies Rectangle Distinguished X S σ
    hσ
  have hc (f : (Δ[1] : SSet.{u}) ⟶ C) : HasCofiber f := by
    obtain ⟨ρ, h₁, h₂, h₃⟩ := h f
    exact ⟨ρ, ⟨h₁, h₂⟩, h₃⟩
  replace hσ := isSuspensionSquare_functionSpaceVertexEquiv_iff.2 hσ
  refine ⟨fun P hP hX => ?_, fun S' σ' hσ' => ?_, fun Y f => ?_⟩
  · obtain ⟨h₁₀, h₀₁, hl, hr⟩ := hP
    have hO := isSuspensionSquare_outer (W := vertex (outerSquareInclusion ≫ P) 1 1)
      h₁₀ h₀₁ hl hr hX rfl
    obtain ⟨θ, hθ, hu⟩ := hσ.existsUnique hO.toIsZeroSquare (𝟙 _)
    have : IsIso θ := isIso_of_hasSquareMap hσ hO hθ
    refine ⟨asIso θ, fun θ' => ?_⟩
    refine hasSquareMap_iff_exists_homotopy_represents.symm.trans ⟨hu θ', ?_⟩
    rintro rfl
    exact hθ
  · replace hσ' := isSuspensionSquare_functionSpaceVertexEquiv_iff.2 hσ'
    obtain ⟨θ, hθ, -⟩ := hσ.existsUnique hσ'.toIsZeroSquare (𝟙 _)
    obtain ⟨κ, hκ, -⟩ := hσ'.existsUnique hσ.toIsZeroSquare (𝟙 _)
    have : IsIso θ := isIso_of_hasSquareMap hσ hσ' hθ
    have e : θ ≫ κ = 𝟙 _ := (hσ.existsUnique hσ.toIsZeroSquare (𝟙 _)).unique
      (by simpa using hθ.comp hκ) (.id hσ.zero_zero hσ.one_one)
    refine ⟨asIso θ, hasSquareMap_iff_exists_homotopy_represents.1 hθ, fun Y Z f g h => ?_⟩
    refine (isDistinguishedTriangle_iff_exists_homotopy hc hσ).symm.trans
      (.trans ⟨fun t => ?_, fun t => ?_⟩ (isDistinguishedTriangle_iff_exists_homotopy hc hσ'))
    · exact t.of_isIso hσ'.toIsZeroSquare (𝟙 _) (𝟙 _) (𝟙 _) hθ (by simp) (by simp) (by simp)
    · exact t.of_isIso hσ.toIsZeroSquare (𝟙 _) (𝟙 _) (𝟙 _) hκ (by simp) (by simp) (by simp [e])
  · obtain ⟨Z, g, h, t⟩ := exists_isDistinguishedTriangle hc hσ.toIsZeroSquare f
    exact ⟨Z, g, h, (isDistinguishedTriangle_iff_exists_homotopy hc hσ).1 t⟩

end HABook
