module

public import HigherAlgebra.Quasicategory.ColocalizingEdge
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
-- The components of a localization unit are defined by a term that is not exposed.
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.PointwiseUnitCriterion
import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms

/-!
# Colocalizing transformations

Let `X` be a quasicategory and `ε` a natural transformation from a functor to the identity of `X`.
We give two criteria.

* Let `l : X ⟶ X` be a functor and `ε : l ⟶ 𝟙`. If `l` inverts the components of `ε` and the
  components of `ε` at the values of `l` are invertible, then the components of `ε` are colocalizing
  for the essential image of `l` (`isColocalizing_homEdge_of_isIso`).
* Let `i : A ⟶ X` be a fully faithful functor, `f : X ⟶ A` a functor and `ε : f ≫ i ⟶ 𝟙`. If
  composition with each component of `ε` is an equivalence on the maps out of the values of `i`,
  then `f` is a right adjoint of `i` (`isQuasicategoryLeftAdjoint_of_hasSimplicialHomotopyInverse`).

The pinned libraries prove the dual statements for transformations from the identity. We apply them
to the opposite quasicategories. For this we reverse a natural transformation (`opHomotopy`).
-/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory Opposite SSet
open HigherToposTheory (AdjunctionUnitTransformation IsQuasicategoryLeftAdjoint LocalizationUnit
  essentialImageProperty mem_fullSubcategory_obj_zero opEdge)
open HigherToposTheory.SimplicialMap (IsFullyFaithful
  isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open HigherToposTheory.ToposShape (opHomEquiv opHomEquiv_comp opHomEquiv_homMk opHomEquiv_id)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  isIso_toKanHomotopyCategory_map_iff_of_kan rightMappingSpace rightMappingSpaceMap
  rightMappingSpacePostcompose toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A X : SSet.{u}}

/-! ### The opposite of a natural transformation -/

/-- A natural transformation given by its cylinder. -/
@[expose] def homotopyOfCylinder {f g : A ⟶ X} (h : A ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ h = f)
    (h₁ : ι₁ ≫ h = g) : SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := ((SSet.Subcomplex.isInitialBot (X := A)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

/-- Opposites commute with products. -/
private def opTensor (A B : SSet.{u}) : A.op ⊗ B.op ⟶ (A ⊗ B).op where
  app _ := ↾fun z ↦ (z.1, z.2)

private theorem ι_comp_opTensor {i j : Fin 2} (hij : i.rev = j) (h : A ⊗ Δ[1] ⟶ X) :
    CartesianMonoidalCategory.lift (𝟙 A.op) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      (A.op ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫ opTensor A Δ[1] ≫ opFunctor.map h =
        opFunctor.map (CartesianMonoidalCategory.lift (𝟙 A)
          (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ h) := by
  subst hij
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  refine congrArg (fun t ↦ opObjEquiv.symm (h.app (op ⦋n⦌) (opObjEquiv x, t))) ?_
  apply stdSimplex.ext
  intro j
  exact congrArg (fun t ↦ (opObjEquiv t : (Δ[1] : SSet.{u}).obj (op ⦋n⦌)) j)
    (stdSimplex.opIso_inv_app_hom_apply _ _ _)

/-- The opposite of a natural transformation `f ⟶ g`. -/
noncomputable def opHomotopy {f g : A ⟶ X} (ε : SSet.Homotopy f g) :
    SSet.Homotopy (opFunctor.map g) (opFunctor.map f) :=
  homotopyOfCylinder
    ((A.op ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫ opTensor A Δ[1] ≫ opFunctor.map ε.h)
    ((ι_comp_opTensor (i := 0) (j := 1) rfl ε.h).trans (congrArg opFunctor.map ε.h₁))
    ((ι_comp_opTensor (i := 1) (j := 0) rfl ε.h).trans (congrArg opFunctor.map ε.h₀))

/-- The components of the opposite transformation are the reversed components. -/
theorem homEdge_opHomotopy {f g : A ⟶ X} (ε : SSet.Homotopy f g) (x : A _⦋0⦌) :
    homEdge (opHomotopy ε) (opObjEquiv.symm x) = opEdge (homEdge ε x) := by
  apply Edge.ext
  have h₁ := congrArg SSet.yonedaEquiv (homEdge_yoneda (opHomotopy ε) (opObjEquiv.symm x))
  have h₂ := congrArg SSet.yonedaEquiv (homEdge_yoneda ε x)
  rw [Equiv.apply_symm_apply] at h₁ h₂
  refine h₁.trans (Eq.trans ?_ (congrArg opObjEquiv.symm h₂.symm))
  let s : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let c := (SSet.const x : (Δ[1] : SSet.{u}) ⟶ A).app (op ⦋1⦌) s
  change opObjEquiv.symm (ε.h.app (op ⦋1⦌)
      (c, opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) s))) =
    opObjEquiv.symm (ε.h.app (op ⦋1⦌) (c, s))
  apply congrArg (fun t : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ opObjEquiv.symm (ε.h.app (op ⦋1⦌) (c, t)))
  apply stdSimplex.ext
  intro j
  rw [stdSimplex.opIso_inv_app_hom_apply]
  exact Fin.rev_rev j

variable [X.Quasicategory]

private noncomputable def opMkIso {a b : X _⦋0⦌}
    (i : HomotopyCategory.mk a ≅ HomotopyCategory.mk b) :
    HomotopyCategory.mk (X := X.op) (opObjEquiv.symm a) ≅
      HomotopyCategory.mk (X := X.op) (opObjEquiv.symm b) where
  hom := opHomEquiv _ _ i.inv
  inv := opHomEquiv _ _ i.hom
  hom_inv_id := by rw [← opHomEquiv_comp, i.hom_inv_id, opHomEquiv_id]
  inv_hom_id := by rw [← opHomEquiv_comp, i.inv_hom_id, opHomEquiv_id]

private theorem isIso_homMk_opEdge {a b : X _⦋0⦌} (e : Edge a b) [IsIso (homMk e)] :
    IsIso (homMk (opEdge e)) :=
  (opHomEquiv_homMk e).symm ▸ (opMkIso (asIso (homMk e)).symm).isIso_hom

local instance (x y : X _⦋0⦌) : (rightMappingSpace x y).KanComplex :=
  LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y

variable [A.Quasicategory]

/-- For a fully faithful functor `g`, an edge is a unit at `z` if and only if postcomposition with
the reversed edge is an equivalence on the maps out of the value of `g` at `z`. -/
private theorem isIso_pointwiseUnitComparison_iff {g : A ⟶ X} (hg : IsFullyFaithful g)
    [X.op.Quasicategory] {x : X _⦋0⦌} {d : A _⦋0⦌} (e : Edge x (g.app (op ⦋0⦌) d)) (z : A _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (HigherToposTheory.pointwiseUnitComparison g e z)) ↔
      IsIso (toKanHomotopyCategory.map
        (rightMappingSpacePostcompose (opObjEquiv.symm (g.app (op ⦋0⦌) z)) (opEdge e))) := by
  have : A.op.Quasicategory := HigherToposTheory.quasicategory_op
  let j := opFunctor.map g
  have hj : IsFullyFaithful j := HigherToposTheory.SimplicialMap.isFullyFaithful_op hg
  have : IsIso (toKanHomotopyCategory.map
      (rightMappingSpaceMap j (opObjEquiv.symm z) (opObjEquiv.symm d))) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      ((isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap j).1 hj _ _)
  exact (iff_of_eq (congrArg IsIso (toKanHomotopyCategory.map_comp
    (rightMappingSpaceMap j (opObjEquiv.symm z) (opObjEquiv.symm d))
    (rightMappingSpacePostcompose (opObjEquiv.symm (g.app (op ⦋0⦌) z)) (opEdge e))))).trans
      (isIso_comp_left_iff _ _)

/-! ### Right adjoints of fully faithful functors -/

/-- Let `i : A ⟶ X` be a fully faithful functor, let `f : X ⟶ A` be a functor, and let `ε` be a
natural transformation from `f ≫ i` to the identity. Suppose that composition with the components of
`ε` is an equivalence on the maps out of the values of `i`. Then `f` is a right adjoint of `i`. -/
theorem isQuasicategoryLeftAdjoint_of_hasSimplicialHomotopyInverse {i : A ⟶ X}
    (hi : IsFullyFaithful i) {f : X ⟶ A} (ε : SSet.Homotopy (f ≫ i) (𝟙 X))
    (h : ∀ a x, HasSimplicialHomotopyInverse
      (rightMappingSpacePostcompose (i.app (op ⦋0⦌) a) (homEdge ε x))) :
    IsQuasicategoryLeftAdjoint i f := by
  have : X.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : A.op.Quasicategory := HigherToposTheory.quasicategory_op
  refine HigherToposTheory.isQuasicategoryLeftAdjoint_of_op ?_
  let θ : AdjunctionUnitTransformation (opFunctor.map f) (opFunctor.map i) :=
    homotopyOfCylinder (opHomotopy ε).h ((opHomotopy ε).h₀.trans (opFunctor.map_id X))
      ((opHomotopy ε).h₁.trans (opFunctor.map_comp f i))
  refine (HigherToposTheory.isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨θ, fun x a ↦ ?_⟩
  obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
  obtain ⟨a, rfl⟩ := opObjEquiv.symm.surjective a
  have hθ : θ.component (opObjEquiv.symm x) = opEdge (homEdge ε x) := by
    apply Edge.ext
    rw [← homEdge_opHomotopy]
    exact SSet.yonedaEquiv.symm.injective
      ((θ.component_yoneda _).trans (homEdge_yoneda (opHomotopy ε) _).symm)
  change IsIso (toKanHomotopyCategory.map (HigherToposTheory.pointwiseUnitComparison
    (opFunctor.map i) (θ.component (opObjEquiv.symm x)) (opObjEquiv.symm a)))
  rw [hθ]
  have : X.op.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : (opFunctor.obj X).op.Quasicategory := this
  refine (isIso_pointwiseUnitComparison_iff (X := X.op)
    (HigherToposTheory.SimplicialMap.isFullyFaithful_op hi) _ _).2 ?_
  exact (isIso_map_postcompose_opEdge_iff (i.app (op ⦋0⦌) a) (homEdge ε x)).2
    ((isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (h a x))

/-! ### Transformations with invertible whiskerings -/

omit [A.Quasicategory] in
/-- Let `ε` be a natural transformation from a functor `l : X ⟶ X` to the identity. If `l` inverts
the components of `ε`, and the components of `ε` at the values of `l` are invertible, then all
components of `ε` are colocalizing for the essential image of `l`. -/
theorem isColocalizing_homEdge_of_isIso {l : X ⟶ X} (ε : SSet.Homotopy l (𝟙 X))
    (h₁ : ∀ x, IsIso (homMk ((homEdge ε x).map l)))
    (h₂ : ∀ x, IsIso (homMk (homEdge ε (l.app (op ⦋0⦌) x)))) (x : X _⦋0⦌) :
    IsColocalizing (essentialImageProperty l) (homEdge ε x) := by
  have : X.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : X.op.op.Quasicategory := HigherToposTheory.quasicategory_op
  let η : LocalizationUnit (opFunctor.map l) := homotopyOfCylinder (opHomotopy ε).h
    ((opHomotopy ε).h₀.trans (opFunctor.map_id X)) (opHomotopy ε).h₁
  have key (y : X _⦋0⦌) : η.app (opObjEquiv.symm y) = opEdge (homEdge ε y) := by
    rw [← homEdge_opHomotopy]
    exact Edge.ext (SSet.yonedaEquiv.symm.injective
      ((homEdge_yoneda η _).trans (homEdge_yoneda (opHomotopy ε) _).symm))
  have hη : η.HasInvertibleWhiskerings := fun y ↦ by
    obtain ⟨y, rfl⟩ := opObjEquiv.symm.surjective y
    have := h₁ y
    have := h₂ y
    refine ⟨?_, ?_⟩
    · rw [key]
      exact isIso_homMk_opEdge ((homEdge ε y).map l)
    · exact (congrArg (fun e ↦ IsIso (homMk e)) (key (l.app (op ⦋0⦌) y))).mpr (isIso_homMk_opEdge _)
  obtain ⟨η', hη', hh⟩ := η.exists_adjunctionUnit_of_hasInvertibleWhiskerings hη
  have key' : η'.component (opObjEquiv.symm x) = opEdge (homEdge ε x) := by
    refine Edge.ext (Eq.trans ?_ (congrArg Edge.edge (key x)))
    exact SSet.yonedaEquiv.symm.injective ((η'.component_yoneda _).trans
      ((congrArg (_ ≫ ·) hh).trans (homEdge_yoneda η _).symm))
  rw [isColocalizing_iff]
  rintro z ⟨a, ⟨i⟩⟩
  have hz : essentialImageProperty (opFunctor.map l) (HomotopyCategory.mk (opObjEquiv.symm z)) :=
    ⟨HomotopyCategory.mk (opObjEquiv.symm (HomotopyCategory.objEquiv a)),
      ⟨opMkIso (a := l.app (op ⦋0⦌) (HomotopyCategory.objEquiv a)) i⟩⟩
  have h := (isIso_pointwiseUnitComparison_iff
    (HigherToposTheory.isFullyFaithful_fullSubcategory_ι _) _ _).1
      (η'.isPointwiseUnit_component hη' (opObjEquiv.symm x)
        ⟨opObjEquiv.symm z, (mem_fullSubcategory_obj_zero _ _).2 hz⟩)
  exact (isIso_map_postcompose_opEdge_iff z (homEdge ε x)).1
    ((congrArg (fun e ↦ IsIso (toKanHomotopyCategory.map
      (rightMappingSpacePostcompose (opObjEquiv.symm (opObjEquiv.symm z)) (opEdge e)))) key').mp h)

end HigherAlgebra.Quasicategory
