module

public import HigherAlgebra.Pointed.DistinguishedTriangles
public import HigherAlgebra.Pointed.SuspensionGroup
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

/-!
# Boundary maps and rectangles

Let `A` be a cofiber sequence `X ⟶ Y ⟶ Z`. Glue `A` to a pushout square with the left side `Y ⟶ Z`
and a zero object at 10. The result is a rectangle

`X ⟶ Y ⟶ 0`
`0 ⟶ Z ⟶ W`

whose outer square is a suspension square. We show that the boundary map of `A` with respect to a
suspension square `s` from `X` to `S` is the map `Z ⟶ W` of the rectangle followed by the inverse of
the comparison of suspensions `S ⟶ W`. So distinguished triangles can be described by rectangles.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge isPushoutSquare_braiding_iff)
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory] {X Y Z S X' S' : C _⦋0⦌}
  {s s' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}

/-- If a map of suspension squares is an isomorphism at 00, then it is an isomorphism at 11. -/
theorem isIso_of_hasSquareMap (hs : IsSuspensionSquare X S s) (hs' : IsSuspensionSquare X' S' s')
    {φ : mk X ⟶ mk X'} [IsIso φ] {ψ : mk S ⟶ mk S'} (h : HasSquareMap s s' φ ψ) : IsIso ψ := by
  obtain ⟨χ, hχ, -⟩ := hs'.existsUnique hs.toIsZeroSquare (inv φ)
  refine ⟨χ, (hs.existsUnique hs.toIsZeroSquare (𝟙 _)).unique ?_ (.id hs.zero_zero hs.one_one),
    (hs'.existsUnique hs'.toIsZeroSquare (𝟙 _)).unique ?_ (.id hs'.zero_zero hs'.one_one)⟩
  · simpa using h.comp hχ
  · simpa using hχ.comp h

/-- The outer square of a rectangle of two pushout squares with zero objects at 01 and 10 is a
suspension square. -/
theorem isSuspensionSquare_outer {P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C} {W : C _⦋0⦌}
    (h₁₀ : IsZero C ((rightSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h₀₁ : IsZero C ((leftSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 0 1)))
    (hl : IsPushoutSquare (leftSquareInclusion ≫ P))
    (hr : IsPushoutSquare (rightSquareInclusion ≫ P))
    (hX : (leftSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 0 0) = X)
    (hW : (rightSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 1 1) = W) :
    IsSuspensionSquare X W (SSet.functionSpaceVertexEquiv _ C (outerSquareInclusion ≫ P)) := by
  have h (i j : Fin 2) (v : ((Δ[2] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌)
      (hv : outerSquareInclusion.app (op ⦋0⦌) (squareShapeVertex i j) = v) :
      (evalAtVertex (squareShapeVertex i j) C).app (op ⦋0⦌)
        (SSet.functionSpaceVertexEquiv _ C (outerSquareInclusion ≫ P)) = P.app (op ⦋0⦌) v :=
    (evalAtVertex_app_functionSpaceVertexEquiv _ _).trans (congrArg (P.app (op ⦋0⦌)) hv)
  refine ⟨⟨(h 0 0 _ (Prod.ext rfl rfl)).trans hX,
    (h 1 1 _ (Prod.ext rfl rfl)).trans hW, ?_, ?_⟩, ?_⟩
  · exact (congrArg (IsZero C) (h 1 0 _ (Prod.ext rfl rfl))).mpr h₁₀
  · exact (congrArg (IsZero C) (h 0 1 _ (Prod.ext rfl rfl))).mpr h₀₁
  · rw [Equiv.symm_apply_apply]
    exact (isPushoutSquare_right_iff_outer_of_left P hl).1 hr

/-- The boundary map of a cofiber sequence `A` in terms of rectangles. Let `s` be a suspension
square from `X` to `S`. The morphism `h` is the boundary map of `A` exactly when `A` is the left
square of a rectangle whose right square is a pushout square with a zero object at 10, such that
`h` followed by the comparison `θ` of the two suspensions of `X` is the lower right arrow `k`. -/
theorem IsCofiberSequence.isBoundaryMap_iff_exists_rectangle {A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hA : IsCofiberSequence A) (hc : HasCofiber (squareRightEdge A))
    (hX : A.app (op ⦋0⦌) (squareShapeVertex 0 0) = X)
    (hZ : A.app (op ⦋0⦌) (squareShapeVertex 1 1) = Z)
    (hs : IsSuspensionSquare X S s) {h : mk Z ⟶ mk S} :
    IsBoundaryMap X A s h ↔ ∃ (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (W : C _⦋0⦌) (k : mk Z ⟶ mk W)
      (θ : mk S ⟶ mk W), leftSquareInclusion ≫ P = A ∧
        IsZero C ((rightSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
        IsPushoutSquare (rightSquareInclusion ≫ P) ∧
        Represents (squareBottomEdge (rightSquareInclusion ≫ P)) k ∧
        HasSquareMap s (SSet.functionSpaceVertexEquiv _ C (outerSquareInclusion ≫ P)) (𝟙 (mk X)) θ ∧
        h ≫ θ = k := by
  constructor
  · intro hh
    obtain ⟨B, hB, hBA⟩ := hc
    obtain ⟨P, rfl, hP⟩ := exists_rectangle A ((β_ _ _).hom ≫ B) hBA.symm
    have hz : IsZero C ((rightSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 1 0)) :=
      hP ▸ hB.1
    have hr : IsPushoutSquare (rightSquareInclusion ≫ P) :=
      hP ▸ (isPushoutSquare_braiding_iff B).2 hB.2
    obtain ⟨k, hk⟩ := exists_represents (squareBottomEdge (rightSquareInclusion ≫ P)) hZ rfl
    have ho := isSuspensionSquare_outer hz hA.1 hA.2 hr hX rfl
    obtain ⟨θ, hθ, -⟩ := hs.existsUnique ho.toIsZeroSquare (𝟙 _)
    refine ⟨P, _, k, θ, rfl, hz, hr, hk, hθ, ?_⟩
    refine (hA.existsUnique_hasSquareMap ho.toIsZeroSquare hX hZ (𝟙 _)).unique ?_
      (hasSquareMap_left_outer P hX hk)
    have h' := HasSquareMap.comp hh hθ
    rwa [Category.comp_id] at h'
  · rintro ⟨P, W, k, θ, rfl, hz, hr, hk, hθ, rfl⟩
    have ho := isSuspensionSquare_outer hz hA.1 hA.2 hr hX hk.app_one
    obtain ⟨δ, hδ, -⟩ := hA.existsUnique_hasSquareMap hs.toIsZeroSquare hX hZ (𝟙 _)
    have := isIso_of_hasSquareMap hs ho hθ
    have hd : δ ≫ θ = h ≫ θ := by
      refine (hA.existsUnique_hasSquareMap ho.toIsZeroSquare hX hZ (𝟙 _)).unique ?_
        (hasSquareMap_left_outer P hX hk)
      have h' := hδ.comp hθ
      rwa [Category.comp_id] at h'
    exact (cancel_mono θ).1 hd ▸ hδ

/-- Distinguished triangles in terms of rectangles. Suppose that all arrows have cofibers, and let
`s` be a suspension square from `X` to `S`. Then `f`, `g`, `h` form a distinguished triangle exactly
when there is a rectangle of two pushout squares with zero objects at 01 and 20 such that the arrows
`X ⟶ Y ⟶ Z` represent `f` and `g`, and `h` followed by the comparison `θ` of the two suspensions of
`X` is the lower right arrow `k`. -/
theorem isDistinguishedTriangle_iff_exists_rectangle
    (hc : ∀ a : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber a) (hs : IsSuspensionSquare X S s)
    {f : mk X ⟶ mk Y} {g : mk Y ⟶ mk Z} {h : mk Z ⟶ mk S} :
    IsDistinguishedTriangle s f g h ↔ ∃ (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (W : C _⦋0⦌)
      (k : mk Z ⟶ mk W) (θ : mk S ⟶ mk W),
        IsZero C ((rightSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
        IsPushoutSquare (rightSquareInclusion ≫ P) ∧
        RepresentsCofiberSequence (leftSquareInclusion ≫ P) f g ∧
        Represents (squareBottomEdge (rightSquareInclusion ≫ P)) k ∧
        HasSquareMap s (SSet.functionSpaceVertexEquiv _ C (outerSquareInclusion ≫ P)) (𝟙 (mk X)) θ ∧
        h ≫ θ = k := by
  constructor
  · rintro ⟨A, hA, hh⟩
    obtain ⟨P, W, k, θ, rfl, hz, hr, hk, hθ, e⟩ :=
      (hA.isCofiberSequence.isBoundaryMap_iff_exists_rectangle (hc _) hA.app_zero_zero
        hA.app_one_one hs).1 hh
    exact ⟨P, W, k, θ, hz, hr, hA, hk, hθ, e⟩
  · rintro ⟨P, W, k, θ, hz, hr, hA, hk, hθ, e⟩
    exact ⟨_, hA, (hA.isCofiberSequence.isBoundaryMap_iff_exists_rectangle (hc _) hA.app_zero_zero
      hA.app_one_one hs).2 ⟨P, W, k, θ, rfl, hz, hr, hk, hθ, e⟩⟩

end HigherAlgebra.Pointed
