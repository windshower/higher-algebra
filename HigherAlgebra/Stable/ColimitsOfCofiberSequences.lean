module

public import HigherAlgebra.Limits.ProductDiagrams
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Limits.ConstantTransformations
import HigherAlgebra.Limits.InitialPart
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.PointwiseSquares
import HigherAlgebra.Stable.Rotation
import HigherAlgebra.Stable.SuspensionSquares
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent

/-!
# Colimits and cofiber sequences

Let `C` be a stable quasicategory, let `v` be a right cone point of `X`, and let
`R : X ⊗ Δ[1] ⊗ Δ[1] ⟶ C` be a family of cofiber sequences indexed by `X`. We prove two statements.

* Suppose that the values of `R` at the corner 00 form a colimit cone. Then the values at the
  corner 10 form a colimit cone exactly when the values at the corner 11 do
  (`isColimitConeAt_middle_iff`).
* The top edges of `R` form a map `X ⊗ Δ[1] ⟶ C`. It is a colimit cone exactly when the cofibers,
  which are the values of `R` at the corner 11, form a colimit cone
  (`isColimitConeAt_topEdges_iff`).

The second statement for a cofiber sequence of functors is
`isColimitConeAt_iff_of_squareTopEdge_eq`. If `X` is the interval, it says that a map between two
arrows is a pullback square exactly when the induced map of cofibers is an equivalence
(`isPullbackSquare_topEdges_iff`).

In the first statement one direction holds because a pushout of colimit cones is a colimit cone.
For the other direction we rotate the cofiber sequences: the corner 10 is the cofiber of a map from
the desuspension of the corner 11 to the corner 00.

For the second statement we use the maps from the identity of the source of a top edge to the top
edge. They give a family of cofiber sequences indexed by `X ⊗ Δ[1]`. Its corner 00 is a
constant transformation, its corner 10 is the family of top edges, and its corner 11 is zero over
the vertex 0 and the family of cofibers over the vertex 1. So the first statement applies, and the
part of the corner 11 over the vertex 0 has no influence.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.SimplicialSet
open LeanFormalizations.Quasicategories (IsZero)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open GiraudDisjointness (lift_const_one_intervalMin lift_const_zero_intervalMin
  lift_intervalMin_const_one lift_intervalMin_const_zero)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight sliceLeft_uncurry)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ X}

/-! ### Cofiber sequences of colimit cones -/

/-- A family with zero values at a corner is a colimit cone there. -/
private theorem isColimitConeAt_sliceLeft_of_isZero (hv : IsRightConePoint v)
    {Y : SSet.{u}} (R : X ⊗ Y ⟶ C) (y : Y _⦋0⦌)
    (h : ∀ x, IsZero C ((sliceRight R x).app (op ⦋0⦌) y)) : IsColimitConeAt v (sliceLeft R y) :=
  isColimitConeAt_of_forall_isInitial hv _ fun x ↦ by
    rw [sliceLeft_app_zero, ← sliceRight_app_zero]
    exact (h x).1

/-- A pushout of colimit cones is a colimit cone. -/
private theorem isColimitConeAt_corner (hv : IsRightConePoint v)
    (R : X ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) (hR : ∀ x, IsCofiberSequence (sliceRight R x))
    (h₀₀ : IsColimitConeAt v (sliceLeft R (squareShapeVertex 0 0)))
    (h₁₀ : IsColimitConeAt v (sliceLeft R (squareShapeVertex 1 0))) :
    IsColimitConeAt v (sliceLeft R (squareShapeVertex 1 1)) := by
  have h := isColimitConeAt_sliceLeft hv isRightConePoint_square R
    (fun x ↦ (isPushoutSquare_iff_isColimitConeAt _).1 (hR x).2) (fun y hy ↦ ?_)
  · exact h
  · obtain ⟨i, j, rfl⟩ : ∃ i j, y = squareShapeVertex i j :=
      ⟨stdSimplex.obj₀Equiv y.1, stdSimplex.obj₀Equiv y.2,
        Prod.ext (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm⟩
    fin_cases i <;> fin_cases j
    · exact h₀₀
    · exact isColimitConeAt_sliceLeft_of_isZero hv R _ fun x ↦ (hR x).1
    · exact h₁₀
    · exact absurd rfl hy

/-- Let `R` be a family of cofiber sequences `a ⟶ b ⟶ c` in a stable quasicategory. If the objects
`a` form a colimit cone, then the objects `b` form a colimit cone exactly when the objects `c`
do. -/
theorem isColimitConeAt_middle_iff (hC : IsStable C) (hv : IsRightConePoint v)
    (R : X ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) (hR : ∀ x, IsCofiberSequence (sliceRight R x))
    (h : IsColimitConeAt v (sliceLeft R (squareShapeVertex 0 0))) :
    IsColimitConeAt v (sliceLeft R (squareShapeVertex 1 0)) ↔
      IsColimitConeAt v (sliceLeft R (squareShapeVertex 1 1)) := by
  refine ⟨isColimitConeAt_corner hv R hR h, fun h' ↦ ?_⟩
  obtain ⟨W, O, hW, hO, h₁, h₂, h₃⟩ := hC.exists_family_rotation R hR
  have h₁₀ : sliceLeft W (squareShapeVertex 1 0) = sliceLeft R (squareShapeVertex 0 0) :=
    congrArg (ι₀ ≫ ·) h₁
  have h₁₁ : sliceLeft W (squareShapeVertex 1 1) = sliceLeft R (squareShapeVertex 1 0) :=
    congrArg (ι₁ ≫ ·) h₁
  rw [← h₁₁]
  refine isColimitConeAt_corner hv W hW ?_ (by rwa [h₁₀])
  rw [← h₂, isColimitConeAt_iff_of_isSuspensionSquare hC hv O hO, h₃]
  exact h'

/-! ### Cofibers of transformations -/

/-- The map `((x, t), (i, j)) ↦ (x, (min i t, j))`. -/
private def slideMap (X : SSet.{u}) :
    (X ⊗ (Δ[1] : SSet.{u})) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ X ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
  lift (fst _ _ ≫ fst _ _) (lift (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ intervalMin)
    (snd _ _ ≫ snd _ _))

omit [C.Quasicategory] in
private theorem sliceLeft_slideMap (R : X ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) (i j : Fin 2) :
    sliceLeft (slideMap X ≫ R) (squareShapeVertex i j) =
      lift (fst _ _) (lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (snd _ _) ≫ intervalMin)
        (SSet.const (stdSimplex.obj₀Equiv.symm j))) ≫ R := by
  rw [sliceLeft, ← Category.assoc]
  congr 1

omit [C.Quasicategory] in
private theorem sliceRight_slideMap (R : X ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) (x : X _⦋0⦌)
    (i : Fin 2) : sliceRight (slideMap X ≫ R) (x, stdSimplex.obj₀Equiv.symm i) =
      lift (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ intervalMin) (snd _ _) ≫
        sliceRight R x := by
  change lift _ _ ≫ _ ≫ R = _ ≫ lift _ _ ≫ R
  rw [← Category.assoc, ← Category.assoc]
  congr 1

private theorem isCofiberSequence_slideMap (R : X ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C)
    (hR : ∀ x, IsCofiberSequence (sliceRight R x)) (y) :
    IsCofiberSequence (sliceRight (slideMap X ≫ R) y) := by
  obtain ⟨x, t⟩ := y
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  rw [sliceRight_slideMap]
  fin_cases i
  · change IsCofiberSequence (lift (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      intervalMin) (snd _ _) ≫ sliceRight R x)
    rw [lift_intervalMin_const_zero]
    have h (j : Fin 2) : IsEquivalenceEdge ((SSet.const (squareShapeVertex 0 j) :
        (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) ≫ sliceRight R x) := by
      rw [SSet.const_comp]
      exact isEquivalenceEdge_const _
    exact ⟨(hR x).1, isPushoutSquare_of_isEquivalenceEdge_ι _ (h 0) (h 1)⟩
  · change IsCofiberSequence (lift (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      intervalMin) (snd _ _) ≫ sliceRight R x)
    rw [lift_intervalMin_const_one, CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]
    exact hR x

/-- Let `R` be a family of cofiber sequences `a ⟶ b ⟶ c` in a stable quasicategory. The arrows
`a ⟶ b` form a map from `X ⊗ Δ[1]`. This map is a colimit cone exactly when the cofibers `c` form a
colimit cone. -/
theorem isColimitConeAt_topEdges_iff (hC : IsStable C) (hv : IsRightConePoint v)
    (R : X ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) (hR : ∀ x, IsCofiberSequence (sliceRight R x)) :
    IsColimitConeAt (lift v (SSet.const (stdSimplex.obj₀Equiv.symm 1))) (X ◁ ι₀ ≫ R) ↔
      IsColimitConeAt v (sliceLeft R (squareShapeVertex 1 1)) := by
  have hv' := hv.prod isRightConePoint_const_one
  have h₀₀ : sliceLeft (slideMap X ≫ R) (squareShapeVertex 0 0) =
      fst _ _ ≫ sliceLeft R (squareShapeVertex 0 0) := by
    rw [sliceLeft_slideMap, lift_const_zero_intervalMin]
    rfl
  have h₁₀ : sliceLeft (slideMap X ≫ R) (squareShapeVertex 1 0) = X ◁ ι₀ ≫ R := by
    rw [sliceLeft_slideMap, lift_const_one_intervalMin]
    rfl
  have h₁₁ : ι₁ ≫ sliceLeft (slideMap X ≫ R) (squareShapeVertex 1 1) =
      sliceLeft R (squareShapeVertex 1 1) := by
    rw [sliceLeft_slideMap, lift_const_one_intervalMin]
    rfl
  have h := isColimitConeAt_middle_iff hC hv' (slideMap X ≫ R) (isCofiberSequence_slideMap R hR)
    (by rw [h₀₀]; exact isColimitConeAt_fst_comp hv _)
  rw [h₁₀] at h
  rw [h, ← h₁₁]
  have : Mono (ι₁ : X ⟶ X ⊗ (Δ[1] : SSet.{u})) := mono_of_mono_fac (ι₁_fst X)
  refine (isColimitConeAt_comp_iff_of_isInitial hv' hv ι₁ rfl
    (fun y ↦ y.2 = stdSimplex.obj₀Equiv.symm 0) ?_ _ ?_).symm
  · rintro n ⟨x, t⟩ hx
    apply stdSimplex.objEquiv.injective
    ext j : 3
    change (stdSimplex.objEquiv t 0 : Fin 2) = 0
    by_contra hne
    refine hx x (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
    ext j : 3
    have h₂ : stdSimplex.objEquiv t 0 ≤ stdSimplex.objEquiv t j :=
      (stdSimplex.objEquiv t).toOrderHom.monotone (Fin.zero_le j)
    change (1 : Fin 2) = stdSimplex.objEquiv t j
    generalize stdSimplex.objEquiv t j = a at h₂ ⊢
    generalize stdSimplex.objEquiv t 0 = b at h₂ hne
    change (b : Fin 2) ≤ a at h₂
    change ¬ (b : Fin 2) = 0 at hne
    revert a b
    decide
  · rintro ⟨x, t⟩ (rfl : t = _)
    rw [sliceLeft_slideMap, lift_const_one_intervalMin]
    have := (hR x).1
    rw [sliceRight_app_zero] at this
    exact this.1

/-- **Colimits of transformations.** Let `α` be a transformation of functors from `X` to a stable
quasicategory, and let `S` be a cofiber sequence of functors with top edge `α`. Then `α`, as a map
from `X ⊗ Δ[1]`, is a colimit cone exactly when the cofiber of `α` is a colimit cone. -/
theorem isColimitConeAt_iff_of_squareTopEdge_eq (hC : IsStable C) (hv : IsRightConePoint v)
    {α : X ⊗ (Δ[1] : SSet.{u}) ⟶ C} {S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom X).obj C}
    (hS : IsCofiberSequence S) (hα : squareTopEdge S = curry α) :
    IsColimitConeAt (lift v (SSet.const (stdSimplex.obj₀Equiv.symm 1))) α ↔
      IsColimitConeAt v
        ((functionSpaceVertexEquiv X C).symm (S.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
  have h := isColimitConeAt_topEdges_iff hC hv (uncurry S)
    ((isCofiberSequence_iff_sliceRight_uncurry hC S).1 hS)
  have h' : X ◁ ι₀ ≫ uncurry S = α := by
    rw [← uncurry_natural_left]
    exact (congrArg uncurry hα).trans (uncurry_curry α)
  rwa [h', sliceLeft_uncurry] at h

/-- **Pullback squares and cofibers.** Let `R` be a map between two cofiber sequences in a stable
quasicategory. The square of the first two arrows is a pullback square exactly when the induced map
between the cofibers is an equivalence. -/
theorem isPullbackSquare_topEdges_iff (hC : IsStable C)
    (R : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C)
    (hR : ∀ x, IsCofiberSequence (sliceRight R x)) :
    IsPullbackSquare ((Δ[1] : SSet.{u}) ◁ ι₀ ≫ R) ↔
      IsEquivalenceEdge (sliceLeft R (squareShapeVertex 1 1)) := by
  rw [← hC.isPushoutSquare_iff_isPullbackSquare, isPushoutSquare_iff_isColimitConeAt,
    ← isColimitConeAt_const_one_iff, ← isColimitConeAt_topEdges_iff hC isRightConePoint_const_one
      R hR]
  exact Iff.rfl

end

end HigherAlgebra.Stable
