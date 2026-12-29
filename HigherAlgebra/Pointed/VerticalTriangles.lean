module

public import HigherAlgebra.Pointed.DistinguishedTriangles
public import HigherAlgebra.Pointed.SuspensionGroup
public import Mathlib.CategoryTheory.Preadditive.Biproducts
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Pointed.TriangleRectangles

/-!
# Triangles from vertical rectangles

A distinguished triangle is given by a rectangle with two rows and three columns. Here we start with
a rectangle with three rows and two columns

`X ⟶ 0`
`Y ⟶ Z`
`0 ⟶ W`

in which both squares are pushout squares. Its transpose is a rectangle of the first kind, but the
transposed outer square identifies `W` with the suspension of `X` up to the sign `-1`. So the
diagram given by the three maps is a distinguished triangle after a change of sign of the third map.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses
  (squareBottomEdge squareLeftEdge squareRightEdge isPushoutSquare_braiding_iff)
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}}

section Transpose

variable (Q : (Δ[1] : SSet.{u}) ⊗ Δ[2] ⟶ C)

private theorem left_transpose : leftSquareInclusion ≫ (β_ _ _).hom ≫ Q =
    (β_ _ _).hom ≫ Δ[1] ◁ SSet.stdSimplex.δ 2 ≫ Q :=
  rfl

private theorem right_transpose : rightSquareInclusion ≫ (β_ _ _).hom ≫ Q =
    (β_ _ _).hom ≫ Δ[1] ◁ SSet.stdSimplex.δ 0 ≫ Q :=
  rfl

private theorem outer_transpose : outerSquareInclusion ≫ (β_ _ _).hom ≫ Q =
    (β_ _ _).hom ≫ Δ[1] ◁ SSet.stdSimplex.δ 1 ≫ Q :=
  rfl

end Transpose

variable [C.Quasicategory] {X Y Z W S : C _⦋0⦌}
  {s : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}

/-- Let `Q` be a rectangle with three rows and two columns that consists of two pushout squares with
zero objects at the upper right and lower left corners. Let `θ` be the isomorphism from the
suspension `S` of `X` to `W` which the outer square defines. Then the maps `f : X ⟶ Y`, `g : Y ⟶ Z`
and `-(h ≫ θ⁻¹)`, where `h : Z ⟶ W`, form a distinguished triangle. -/
theorem exists_isDistinguishedTriangle_of_vertical [Preadditive C.HomotopyCategory]
    [HasBinaryBiproducts C.HomotopyCategory] (hc : ∀ a : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber a)
    (hs : IsSuspensionSquare X S s) (Q : (Δ[1] : SSet.{u}) ⊗ Δ[2] ⟶ C) {f : mk X ⟶ mk Y}
    {g : mk Y ⟶ mk Z} {h : mk Z ⟶ mk W}
    (h₁₀ : IsZero C ((Δ[1] ◁ SSet.stdSimplex.δ 2 ≫ Q).app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h₀₁ : IsZero C ((Δ[1] ◁ SSet.stdSimplex.δ 0 ≫ Q).app (op ⦋0⦌) (squareShapeVertex 0 1)))
    (hu : IsPushoutSquare (Δ[1] ◁ SSet.stdSimplex.δ 2 ≫ Q))
    (hl : IsPushoutSquare (Δ[1] ◁ SSet.stdSimplex.δ 0 ≫ Q))
    (hf : Represents (squareLeftEdge (Δ[1] ◁ SSet.stdSimplex.δ 2 ≫ Q)) f)
    (hg : Represents (squareBottomEdge (Δ[1] ◁ SSet.stdSimplex.δ 2 ≫ Q)) g)
    (hh : Represents (squareRightEdge (Δ[1] ◁ SSet.stdSimplex.δ 0 ≫ Q)) h) :
    ∃ θ : mk S ≅ mk W,
      HasSquareMap s (SSet.functionSpaceVertexEquiv _ C (Δ[1] ◁ SSet.stdSimplex.δ 1 ≫ Q))
        (𝟙 (mk X)) θ.hom ∧
      IsDistinguishedTriangle s f g ((h ≫ θ.inv) ≫ (-𝟙 (mk S))) := by
  let P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C := (β_ _ _).hom ≫ Q
  have hA : RepresentsCofiberSequence (leftSquareInclusion ≫ P) f g :=
    .intro ⟨h₁₀, by rwa [left_transpose, isPushoutSquare_braiding_iff]⟩ hf hg
  have hB : IsPushoutSquare (rightSquareInclusion ≫ P) := by
    rwa [right_transpose, isPushoutSquare_braiding_iff]
  have hO := isSuspensionSquare_outer h₀₁ hA.1.1 hA.1.2 hB hA.app_zero_zero hh.app_one
  obtain ⟨σ, rfl⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective s
  have hn := hs.hasSquareMap_swap_neg hs.toIsZeroSquare (.id hs.zero_zero hs.one_one)
  rw [SSet.functionSpaceVertexEquiv_pre] at hn
  obtain ⟨κ, hκ, -⟩ := hs.existsUnique hO.toIsZeroSquare (𝟙 _)
  have := isIso_of_hasSquareMap hs hO hκ
  have hθ := hκ.transpose
  rw [outer_transpose, SymmetricCategory.symmetry_assoc] at hθ
  have hθ := hn.comp hθ
  rw [Category.comp_id, Preadditive.neg_comp, Category.id_comp] at hθ
  refine ⟨⟨-κ, -inv κ, by simp, by simp⟩, hθ, ?_⟩
  refine (isDistinguishedTriangle_iff_exists_rectangle hc hs).2
    ⟨P, W, h, κ, h₀₁, hB, hA, hh, hκ, by simp⟩

end HigherAlgebra.Pointed
