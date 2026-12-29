module

public import HigherAlgebra.Limits.ProductDiagrams
public import HigherAlgebra.Pointed.SuspensionGroup
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.SuspensionFunctor
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.PointwiseSquares
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism

/-!
# Rotation of cofiber sequences

Let `a ⟶ b ⟶ c` be a cofiber sequence in a stable quasicategory. We show that there is a
cofiber sequence `d ⟶ a ⟶ b` that ends in the first arrow, and that `c` is a suspension of `d`
(`IsStable.exists_rotation`). The same holds for families of cofiber sequences
(`IsStable.exists_family_rotation`), because a family is one cofiber sequence of functors.

The proof uses that the given square is also a pullback square. We choose a fiber of the arrow from
the zero object to `c` and paste.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open HigherAlgebra.Limits HigherAlgebra.Pointed
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight sliceLeft_uncurry)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- For a cofiber sequence `S` in a stable quasicategory there are a cofiber sequence `W` that ends
in the first arrow of `S`, and a suspension square from the first corner of `W` to the last corner
of `S`. -/
theorem IsStable.exists_rotation (hC : IsStable C) (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hS : IsCofiberSequence S) :
    ∃ W O : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberSequence W ∧
      squareRightEdge W = squareTopEdge S ∧
      IsSuspensionSquare (W.app (op ⦋0⦌) (squareShapeVertex 0 0))
        (S.app (op ⦋0⦌) (squareShapeVertex 1 1)) (functionSpaceVertexEquiv _ C O) := by
  have hσ : IsPullbackSquare ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ S) :=
    (isPullbackSquare_swap S).2 ((hC.isPushoutSquare_iff_isPullbackSquare S).1 hS.2)
  obtain ⟨P, hP, hW, hO⟩ := exists_prism_isFiberSequence hσ (hC.hasFiber _)
  have hP' (y) : P.app (op ⦋0⦌) (rightSquareInclusion.app _ y) = S.app (op ⦋0⦌) (y.2, y.1) :=
    congrArg (fun q ↦ q.app (op ⦋0⦌) y) hP
  refine ⟨leftSquareInclusion ≫ P, outerSquareInclusion ≫ P,
    (hC.isFiberSequence_iff_isCofiberSequence _).1 hW, ?_, isSuspensionSquare_iff.2 ?_⟩
  rotate_left
  · simp only [evalAtVertex_app_functionSpaceVertexEquiv, Equiv.symm_apply_apply]
    refine ⟨(hC.isFiberSequence_iff_isCofiberSequence _).1 hO, ?_, ?_, ?_⟩
    rotate_left
    · exact congrArg (P.app (op ⦋0⦌)) (Prod.ext (stdSimplex.ext _ _ fun _ ↦ rfl) rfl)
    · refine Eq.trans ?_ (hP' (squareShapeVertex 1 1))
      exact congrArg (P.app (op ⦋0⦌)) (Prod.ext (stdSimplex.ext _ _ fun _ ↦ rfl) rfl)
    have h : (outerSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 1 0) =
        S.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
      refine Eq.trans ?_ (hP' (squareShapeVertex 1 0))
      exact congrArg (P.app (op ⦋0⦌)) (Prod.ext (stdSimplex.ext _ _ fun _ ↦ rfl) rfl)
    rw [h]
    exact hS.1
  · have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
        leftSquareInclusion = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
          rightSquareInclusion := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro t
        exact stdSimplex.ext _ _ fun j ↦ rfl
      · simp [leftSquareInclusion, rightSquareInclusion]
    rw [squareRightEdge, ← Category.assoc, h, Category.assoc, hP, ← Category.assoc]
    congr 1

/-- A family of cofiber sequences `a ⟶ b ⟶ c` in a stable quasicategory has a rotated family `W` of
cofiber sequences `d ⟶ a ⟶ b`, and there is a family `O` of suspension squares from `d` to `c`. -/
theorem IsStable.exists_family_rotation (hC : IsStable C) {X : SSet.{u}}
    (R : X ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) (hR : ∀ x, IsCofiberSequence (sliceRight R x)) :
    ∃ (W : X ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) (O : X ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C),
      (∀ x, IsCofiberSequence (sliceRight W x)) ∧
      (∀ x : X _⦋0⦌, ∃ A S, IsSuspensionSquare A S (O.app _ x)) ∧
      X ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ W = X ◁ ι₀ ≫ R ∧
      O ≫ evalAtVertex (squareShapeVertex 0 0) C = sliceLeft W (squareShapeVertex 0 0) ∧
      O ≫ evalAtVertex (squareShapeVertex 1 1) C = sliceLeft R (squareShapeVertex 1 1) := by
  have : ((ihom X).obj C).Quasicategory := functorSimplicialSet_quasicategory X C
  obtain ⟨S, rfl⟩ : ∃ S, uncurry S = R := ⟨curry R, uncurry_curry _⟩
  obtain ⟨W, O, hW, h₁, h⟩ := (hC.functorCategory X).exists_rotation S
    ((isCofiberSequence_iff_sliceRight_uncurry hC S).2 hR)
  obtain ⟨hO, hz, h₂, h₃⟩ := isSuspensionSquare_iff.1 h
  rw [Equiv.symm_apply_apply] at hO
  rw [evalAtVertex_app_functionSpaceVertexEquiv] at hz h₂ h₃
  refine ⟨uncurry W, transpose (uncurry O), (isCofiberSequence_iff_sliceRight_uncurry hC W).1 hW,
    fun x ↦ ⟨_, _, isSuspensionSquare_iff.2 ⟨?_, ?_, rfl, rfl⟩⟩, ?_, ?_, ?_⟩
  · rw [functionSpaceVertexEquiv_symm_transpose_app]
    exact (isCofiberSequence_iff_sliceRight_uncurry hC O).1 hO x
  · rw [← NatTrans.comp_app_apply, transpose_evalAtVertex, sliceLeft_uncurry,
      ← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
    exact (isZero_functor_iff hC.1 _).1 hz x
  · rw [← uncurry_natural_left, ← uncurry_natural_left]
    exact congrArg uncurry h₁
  · rw [transpose_evalAtVertex, sliceLeft_uncurry, sliceLeft_uncurry, h₂]
  · rw [transpose_evalAtVertex, sliceLeft_uncurry, sliceLeft_uncurry, h₃]

end HigherAlgebra.Stable
