module

public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
-- The definition of `sliceSimplicialSectionIso` is not exposed.
import all HigherToposTheory.Chapter2.CovariantSimplicialModel

/-!
# The mapping spaces of a slice as simplicial sets of maps

An `n`-simplex of the mapping space of `A` and `B` in the slice over `S` is a map `A × Δⁿ ⟶ B` over
`S`. The map `sliceHomInclusion A B` from the mapping space to the simplicial set of all maps from
`A` to `B` forgets that the map lies over `S`. We show that it is compatible with identities and
with composition, and that it is compatible with the description of the mapping space as a
simplicial set of sections.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherToposTheory Limits MonoidalCategory
open MonoidalClosed
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial SimplicialUnstraightening

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

variable {S : SSet.{u}}

/-- The map from the mapping space of `A` and `B` in the slice over `S` to the simplicial set of all
maps from `A` to `B`. -/
def sliceHomInclusion (A B : Over S) : sliceEnrichedMapping A B ⟶ (ihom A.left).obj B.left :=
  (sliceSimplicialSectionIso A B).inv ≫
    pullback.fst ((ihom A.left).map B.hom) (functionSpaceDiagramPoint A.hom)

/-- A simplex of the mapping space is a map `A × Δⁿ ⟶ B`. -/
theorem uncurry_yonedaEquiv_symm_comp_sliceHomInclusion {A B : Over S} {n : ℕ}
    (x : (sliceEnrichedMapping A B) _⦋n⦌) :
    uncurry (SSet.yonedaEquiv.symm x ≫ sliceHomInclusion A B) = x.val := by
  have h : (sliceSimplicialSectionIso A B).hom.app _ ((sliceSimplicialSectionIso A B).inv.app _ x) =
      x := ((sliceSimplicialSectionIso A B).app _).toEquiv.apply_symm_apply x
  have h' : SSet.yonedaEquiv.symm x ≫ sliceHomInclusion A B =
      SSet.yonedaEquiv.symm ((sliceSimplicialSectionIso A B).inv.app _ x) ≫
        pullback.fst ((ihom A.left).map B.hom) (functionSpaceDiagramPoint A.hom) := by
    rw [sliceHomInclusion, ← Category.assoc, SSet.yonedaEquiv_symm_comp]
  rw [h']
  exact congrArg Subtype.val h

/-- The comparison of the mapping space with the simplicial set of sections is compatible with the
inclusions into the simplicial set of all maps. -/
theorem sliceSimplicialSectionIso_hom_comp_sliceHomInclusion (A B : Over S) :
    (sliceSimplicialSectionIso A B).hom ≫ sliceHomInclusion A B =
      pullback.fst ((ihom A.left).map B.hom) (functionSpaceDiagramPoint A.hom) :=
  Iso.hom_inv_id_assoc _ _

private theorem ext_uncurry {X Y K : SSet.{u}} {f g : K ⟶ (ihom X).obj Y}
    (h : ∀ n (x : K _⦋n⦌), uncurry (SSet.yonedaEquiv.symm x ≫ f) =
      uncurry (SSet.yonedaEquiv.symm x ≫ g)) : f = g := by
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with | _ n
  have := uncurry_injective (h n x)
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at this
  exact SSet.yonedaEquiv.symm.injective this

private theorem uncurry_lift_comp {X Y Z K : SSet.{u}} (f : K ⟶ (ihom X).obj Y)
    (g : K ⟶ (ihom Y).obj Z) : uncurry (lift f g ≫ MonoidalClosed.comp X Y Z) =
      lift (uncurry f) (snd _ _) ≫ uncurry g := by
  rw [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq, uncurry_eq, uncurry_eq]
  rfl

/-- The identity of the slice is the identity map. -/
theorem eId_comp_sliceHomInclusion (A : Over S) :
    eId SSet.{u} A ≫ sliceHomInclusion A A = MonoidalClosed.id A.left := by
  refine ext_uncurry fun n x ↦ ?_
  have h := uncurry_yonedaEquiv_symm_comp_sliceHomInclusion ((eId SSet.{u} A).app _ x)
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc] at h
  refine h.trans ?_
  rw [MonoidalClosed.id_eq, uncurry_natural_left, uncurry_curry, rightUnitor_hom, whiskerLeft_fst]
  rfl

/-- Composition in the mapping spaces of the slice is composition of maps. -/
theorem eComp_comp_sliceHomInclusion (A B C : Over S) :
    eComp SSet.{u} A B C ≫ sliceHomInclusion A C =
      (sliceHomInclusion A B ⊗ₘ sliceHomInclusion B C) ≫ MonoidalClosed.comp _ _ _ := by
  refine ext_uncurry fun n x ↦ ?_
  have h := uncurry_yonedaEquiv_symm_comp_sliceHomInclusion ((eComp SSet.{u} A B C).app _ x)
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc] at h
  refine h.trans ?_
  have hx : SSet.yonedaEquiv.symm x =
      lift (SSet.yonedaEquiv.symm x.1) (SSet.yonedaEquiv.symm x.2) :=
    CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  rw [hx, lift_map_assoc]
  exact ((uncurry_lift_comp _ _).trans (congrArg₂ (fun f g ↦ lift f (snd _ _) ≫ g)
    (uncurry_yonedaEquiv_symm_comp_sliceHomInclusion x.1)
    (uncurry_yonedaEquiv_symm_comp_sliceHomInclusion x.2))).symm

/-- Let `t` be a point of the mapping space over `S` whose image in the simplicial set of all maps
is given by `f`. Then `f` is the map of simplicial sets that underlies the morphism `t`. -/
theorem overMappingSpaceVertexEquiv_left_of_comp_fst {A B : Over S}
    (t : 𝟙_ SSet.{u} ⟶ overMappingSpace A B) {f : A.left ⟶ B.left}
    (h : t ≫ pullback.fst ((ihom A.left).map B.hom) (functionSpaceDiagramPoint A.hom) =
      curry' f) :
    (overMappingSpaceVertexEquiv A B (t.app (Opposite.op ⦋0⦌) PUnit.unit)).left = f := by
  exact (overMappingSpaceVertexEquiv_left _).trans
    ((Equiv.symm_apply_eq _).2 (ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌))
      PUnit.unit))

end

end HigherAlgebra.Quasicategory
