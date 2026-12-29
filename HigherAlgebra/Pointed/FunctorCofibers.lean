module

public import HigherAlgebra.Limits.SquareFamilies
public import HigherAlgebra.Pointed.SuspensionFunctor
public import HigherAlgebra.Quasicategories.RepresentedMorphisms
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.FunctorFamilies
import HigherAlgebra.Limits.Rectangles
import HigherAlgebra.Pointed.CofiberChoices
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.FunctorCategory
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Cofiber sequences of functors

Let `C` be a pointed quasicategory and `K` a simplicial set. A square of functors from `K` to `C` is
a cofiber sequence if it is one at each vertex of `K`. A map from `K` to the cofiber sequences of
`C` is the same as such a square of functors. If all arrows of `C` have cofibers, then all arrows of
`Fun(K, C)` have cofibers.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge)
open CartesianMonoidalCategory (lift)
open HigherToposTheory.SliceClassification (swapFamily swapCylinder)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C K : SSet.{u}} [C.Quasicategory]

/-- A functor to a pointed quasicategory is a zero object if its values are zero objects. -/
private theorem isZero_of_evalAtVertex (hC : IsPointed C) {x : ((ihom K).obj C) _⦋0⦌}
    (h : ∀ k : K _⦋0⦌, IsZero C ((evalAtVertex k C).app (op ⦋0⦌) x)) :
    IsZero ((ihom K).obj C) x := by
  have := functorSimplicialSet_quasicategory K C
  obtain ⟨z, hz⟩ := hC
  exact isZero_of_isFinal (Stable.isZero_functionSpaceVertexEquiv_const K hz)
    (SliceClassification.isFinal_functor_of_pointwise fun k => (h k).2)

/-- A square of functors to a pointed quasicategory is a cofiber sequence if its values are cofiber
sequences. -/
private theorem isCofiberSequence_of_evalAtVertex (hC : IsPointed C)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C}
    (h : ∀ k : K _⦋0⦌, IsCofiberSequence (σ ≫ evalAtVertex k C)) : IsCofiberSequence σ :=
  ⟨isZero_of_evalAtVertex hC fun k => (h k).1,
    (isColimitDiagram_functorSimplicialSet_iff (horn20RightConeIsoSquare.hom ≫ σ)
      fun k => ⟨_, (Category.assoc _ _ _).symm, (h k).2⟩).2 fun k => (h k).2⟩

/-- A family of cofiber sequences is a cofiber sequence of functors. -/
theorem isCofiberSequence_swapFamily (hC : IsPointed C) (r : K ⟶ (cofiberSequences C : SSet.{u})) :
    IsCofiberSequence (swapFamily (r ≫ (cofiberSequences C).ι)) :=
  isCofiberSequence_of_evalAtVertex hC fun k => by
    rw [SliceClassification.swapFamily_evaluation]
    exact (mem_fullSubcategory_obj_zero _ _).1 (r.app _ k).2

omit [C.Quasicategory] in
/-- The top edge of a family of cofiber sequences. -/
theorem squareTopEdge_swapFamily (r : K ⟶ (cofiberSequences C : SSet.{u})) :
    squareTopEdge (swapFamily (r ≫ (cofiberSequences C).ι)) = swapFamily (r ≫ topEdge C) :=
  SliceClassification.comp_swapFamily _ _

omit [C.Quasicategory] in
/-- The right edge of a family of cofiber sequences. -/
theorem squareRightEdge_swapFamily (r : K ⟶ (cofiberSequences C : SSet.{u})) :
    squareRightEdge (swapFamily (r ≫ (cofiberSequences C).ι)) =
      swapFamily (r ≫ (cofiberSequences C).ι ≫ rightEdge C) :=
  SliceClassification.comp_swapFamily _ _

/-- If all arrows of a pointed quasicategory `C` have cofibers, then all arrows of `Fun(K, C)` have
cofibers. -/
theorem hasCofiber_functorCategory (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f) (a : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj C) :
    HasCofiber a := by
  obtain ⟨r, hr⟩ := exists_section_of_trivialKanFibrations (trivialKanFibrations_topEdge hC h)
  refine ⟨_, isCofiberSequence_swapFamily hC (swapFamily a ≫ r), ?_⟩
  change squareTopEdge _ = a
  rw [squareTopEdge_swapFamily, Category.assoc, hr, Category.comp_id,
    SliceClassification.swapFamily_swapFamily]

/-- Let `σ` be a functorial choice of suspension squares in `C`, and let `f : X ⟶ Y` be a morphism
of `Fun(K, C)`. Then there are suspension squares of `X` and `Y` in `Fun(K, C)` and a map between
them such that the induced map of suspensions is `f` followed by the suspension functor of `C`. -/
theorem exists_hasSquareMap_functorCategory (hC : IsPointed C)
    {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ)
    {a : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj C} {X Y : ((ihom K).obj C) _⦋0⦌} {f : mk X ⟶ mk Y}
    (ha : Represents a f) :
    ∃ (S S' : ((ihom K).obj C) _⦋0⦌)
      (s s' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj ((ihom K).obj C)) _⦋0⦌) (τ : mk S ⟶ mk S'),
        IsSuspensionSquare X S s ∧ IsSuspensionSquare Y S' s' ∧ HasSquareMap s s' f τ ∧
          Represents (a ≫ (ihom K).map (suspension σ)) τ := by
  let N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (ihom K).obj C := swapCylinder (uncurry a ≫ σ)
  have hN (t : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
      lift (SSet.const t) (𝟙 _) ≫ N = a ≫ (ihom K).map (σ ≫ evalAtVertex t C) := by
    apply uncurry_injective
    rw [uncurry_natural_left, show uncurry N = _ from uncurry_curry _, uncurry_natural_right,
      ← Category.assoc _ σ, comp_evalAtVertex, ← Category.assoc]
    congr 1
  have hX : Represents (lift (SSet.const (squareShapeVertex 0 0)) (𝟙 _) ≫ N) f := by
    rwa [hN, hσ.1, CategoryTheory.Functor.map_id, Category.comp_id]
  obtain ⟨τ, hτ⟩ := exists_represents (lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ N) rfl rfl
  have key (g : K ⟶ C) (X : ((ihom K).obj C) _⦋0⦌)
      (h : (swapFamily (g ≫ σ)).app (op ⦋0⦌) (squareShapeVertex 0 0) = X) :
      IsSuspensionSquare X ((swapFamily (g ≫ σ)).app (op ⦋0⦌) (squareShapeVertex 1 1))
        (SSet.functionSpaceVertexEquiv _ _ (swapFamily (g ≫ σ))) := by
    have hq (k : K _⦋0⦌) := hσ.isSuspensionSquare (g.app _ k)
    have hk (k : K _⦋0⦌) : swapFamily (g ≫ σ) ≫ evalAtVertex k C =
        (SSet.functionSpaceVertexEquiv _ C).symm (σ.app _ (g.app _ k)) :=
      SliceClassification.swapFamily_evaluation _ k
    have hv (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌)
        (hz : ∀ k : K _⦋0⦌, IsZero C ((evalAtVertex v C).app _ (σ.app _ (g.app _ k)))) :
        IsZero _ ((swapFamily (g ≫ σ)).app (op ⦋0⦌) v) := by
      refine isZero_of_evalAtVertex hC fun k => ?_
      have := hz k
      rw [← Equiv.apply_symm_apply (SSet.functionSpaceVertexEquiv _ C) (σ.app _ (g.app _ k)),
        evalAtVertex_app_functionSpaceVertexEquiv, ← hk] at this
      exact this
    have h₀₁ := hv (squareShapeVertex 0 1) fun k => (hq k).zero_one
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rwa [evalAtVertex_app_functionSpaceVertexEquiv]
    · rw [evalAtVertex_app_functionSpaceVertexEquiv]
    · rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact hv _ fun k => (hq k).one_zero
    · rwa [evalAtVertex_app_functionSpaceVertexEquiv]
    · rw [Equiv.symm_apply_apply]
      refine (isCofiberSequence_of_evalAtVertex hC fun k => ?_).2
      rw [hk]
      exact (isSuspensionSquare_iff.1 (hq k)).1
  have e (i : Fin 2) : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ N =
      swapFamily ((lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ uncurry a) ≫ σ) :=
    (SliceClassification.const_swapCylinder _ _).trans
      (congrArg swapFamily (Category.assoc _ _ _).symm)
  have h₀ := key _ X ((congrArg (·.app (op ⦋0⦌) (squareShapeVertex 0 0)) (e 0)).symm.trans
    hX.app_zero)
  have h₁ := key _ Y ((congrArg (·.app (op ⦋0⦌) (squareShapeVertex 0 0)) (e 1)).symm.trans
    hX.app_one)
  rw [← e] at h₀ h₁
  exact ⟨_, _, _, _, τ, h₀, h₁, hasSquareMap_iff_exists_represents.2 ⟨N, rfl, rfl, hX, hτ⟩,
    (congrArg (Represents · τ) (hN _)).mp hτ⟩

end HigherAlgebra.Pointed
