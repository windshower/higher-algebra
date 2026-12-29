module

public import HigherAlgebra.Pointed.DistinguishedTriangles
public import HigherAlgebra.Pointed.SuspensionGroup
import HigherAlgebra.Pointed.SquareHomotopies
import HigherAlgebra.Pointed.TriangleRectangles
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

/-!
# Distinguished triangles in terms of homotopies of squares

Suspension squares, maps of squares and distinguished triangles are defined with vertices of the
simplicial set of squares in `C`. Here we describe them by maps `Δ[1] ⊗ Δ[1] ⟶ C`, homotopies of
such maps, and rectangles `Δ[2] ⊗ Δ[1] ⟶ C`.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareBottomEdge squareRightEdge)
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {X Y Z S : C _⦋0⦌}

/-- A suspension square is a pushout square with zero objects at 10 and 01. -/
theorem isSuspensionSquare_functionSpaceVertexEquiv_iff :
    IsSuspensionSquare X S (SSet.functionSpaceVertexEquiv _ C σ) ↔
      σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = X ∧ σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = S ∧
        IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
        IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare σ := by
  constructor
  · rintro ⟨⟨h₀₀, h₁₁, h₁₀, h₀₁⟩, h⟩
    rw [evalAtVertex_app_functionSpaceVertexEquiv] at h₀₀ h₁₁ h₁₀ h₀₁
    exact ⟨h₀₀, h₁₁, h₁₀, h₀₁, by rwa [Equiv.symm_apply_apply] at h⟩
  · rintro ⟨h₀₀, h₁₁, h₁₀, h₀₁, h⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by rwa [Equiv.symm_apply_apply]⟩ <;>
      rwa [evalAtVertex_app_functionSpaceVertexEquiv]

variable [C.Quasicategory]

/-- A map of squares over the identity of `X` is a homotopy which is constant at the vertex 00. -/
theorem hasSquareMap_iff_exists_homotopy_represents {θ : mk S ⟶ mk Y} :
    HasSquareMap (SSet.functionSpaceVertexEquiv _ C σ) (SSet.functionSpaceVertexEquiv _ C τ)
      (𝟙 (mk X)) θ ↔
    ∃ N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ N = σ ∧ SSet.ι₁ ≫ N = τ ∧
      lift (SSet.const (squareShapeVertex 0 0)) (𝟙 _) ≫ N = SSet.const X ∧
        Represents (lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ N) θ := by
  rw [hasSquareMap_iff_exists_homotopy]
  constructor
  · rintro ⟨N, g, h₀, h₁, h, hg, hθ⟩
    exact ⟨N, h₀, h₁, h, g, hg.symm, hθ⟩
  · rintro ⟨N, h₀, h₁, h, g, hg, hθ⟩
    exact ⟨N, g, h₀, h₁, h, hg.symm, hθ⟩

/-- Let `σ` be a suspension square from `X` to `S`. The diagram `X ⟶ Y ⟶ Z ⟶ S` given by `f`, `g`
and `h` is a distinguished triangle exactly when there is a rectangle of two pushout squares

`X ⟶ Y ⟶ 0`
`0 ⟶ Z ⟶ W`

whose edges represent `f`, `g` and `k : Z ⟶ W`, such that `k` is `h` followed by the comparison `θ`
from `σ` to the outer square. -/
theorem isDistinguishedTriangle_iff_exists_homotopy
    (hc : ∀ a : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber a)
    (hσ : IsSuspensionSquare X S (SSet.functionSpaceVertexEquiv _ C σ))
    {f : mk X ⟶ mk Y} {g : mk Y ⟶ mk Z} {h : mk Z ⟶ mk S} :
    IsDistinguishedTriangle (SSet.functionSpaceVertexEquiv _ C σ) f g h ↔
      ∃ (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (W : C _⦋0⦌) (k : mk Z ⟶ mk W) (θ : mk S ⟶ mk W),
        (IsZero C ((rightSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
          IsZero C ((leftSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
          IsPushoutSquare (leftSquareInclusion ≫ P) ∧
          IsPushoutSquare (rightSquareInclusion ≫ P)) ∧
        Represents (squareTopEdge (leftSquareInclusion ≫ P)) f ∧
        Represents (squareRightEdge (leftSquareInclusion ≫ P)) g ∧
        Represents (squareBottomEdge (rightSquareInclusion ≫ P)) k ∧
        (∃ N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ N = σ ∧
          SSet.ι₁ ≫ N = outerSquareInclusion ≫ P ∧
          lift (SSet.const (squareShapeVertex 0 0)) (𝟙 _) ≫ N = SSet.const X ∧
          Represents (lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ N) θ) ∧
        h ≫ θ = k := by
  simp only [isDistinguishedTriangle_iff_exists_rectangle hc hσ,
    ← hasSquareMap_iff_exists_homotopy_represents]
  constructor
  · rintro ⟨P, W, k, θ, h₁₀, hr, hl, hk, hθ, e⟩
    exact ⟨P, W, k, θ, ⟨h₁₀, hl.1.1, hl.1.2, hr⟩, hl.top, hl.right, hk, hθ, e⟩
  · rintro ⟨P, W, k, θ, ⟨h₁₀, h₀₁, hl, hr⟩, hf, hg, hk, hθ, e⟩
    exact ⟨P, W, k, θ, h₁₀, hr, .intro ⟨h₀₁, hl⟩ hf hg, hk, hθ, e⟩

end HigherAlgebra.Pointed
