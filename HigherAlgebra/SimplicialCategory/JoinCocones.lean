module

public import HigherAlgebra.SimplicialCategory.NerveCoconeColimits
-- The definition of `coconeChart` is not exposed.
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
-- The lemma `discreteNerveChain_comp_enriched` is private.
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase

/-!
# Functors on a join with a point as cocones in a simplicial nerve

Let `D` be a simplicial category. A functor `F : J ⋆ PUnit ⥤ D` is a cocone `joinCocone F` in the
underlying category of `D`. The nerve of `F`, as a map from the simplicial join of the nerve of `J`
and a point to the simplicial nerve of `D`, is the diagram of this cocone
(`simplicialJoin_nerve_comp_ordinaryFunctorEnriched`).
-/

public section

open CategoryTheory HigherToposTheory Limits SSet
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Join

universe u

namespace HigherAlgebra.SimplicialCategory

variable {J : Type u} [SmallCategory J]

/-- The cocone of a functor on the join of `J` with a point. -/
@[expose, simps]
def joinCocone {D : Type*} [Category* D] (F : J ⋆ PUnit.{u + 1} ⥤ D) :
    Cocone (Join.inclLeft J PUnit.{u + 1} ⋙ F) where
  pt := F.obj (Join.right PUnit.unit)
  ι :=
    { app j := F.map (Join.edge j PUnit.unit)
      naturality i j f := by
        change F.map ((Join.inclLeft J PUnit.{u + 1}).map f) ≫ F.map (Join.edge j PUnit.unit) =
          F.map (Join.edge i PUnit.unit) ≫ 𝟙 _
        rw [Category.comp_id]
        exact (F.map_comp _ _).symm }

/-- The nerve of a functor on the join of `J` with a point is the diagram of its cocone. -/
theorem simplicialJoin_nerve_comp_ordinaryFunctorEnriched {A : SmallSimplicialCategory.{u}}
    (F : J ⋆ PUnit.{u + 1} ⥤ ForgetEnrichment SSet.{u} A)
    (t : (Δ[0] : SSet.{u}) ⟶ nerve PUnit.{u + 1}) :
    simplicialJoinBifunctor.map (𝟙 (nerve J) ×ₘ t) ≫ (nerveJoinIso J PUnit.{u + 1}).inv ≫
        nerveToDiscreteSimplicialNerve _ ≫
          simplicialNerveFunctor.map (Y := A) (ordinaryFunctorEnriched F) =
      nerveCoconeDiagram (joinCocone F) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} A) := by
  let G : ULift.{u} (Fin 1) ⥤ PUnit.{u + 1} := (Functor.const _).obj PUnit.unit
  have h₁ : nerveToDiscreteSimplicialNerve _ ≫
      simplicialNerveFunctor.map (Y := A) (ordinaryFunctorEnriched F) =
        nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} A) := by
    ext d c
    exact discreteNerveChain_comp_enriched F c
  have h₂ : Join.mapPair (𝟭 J) G ⋙ F = coconeJoinExtension
      ((Functor.const (ULift.{u} (Fin 1))).obj (joinCocone F)) := by
    refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) (fun x y f ↦ ?_)
    cases f with
    | left x y f => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | right x y f =>
      exact (F.map_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
    | edge x y => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h₃ : (stdSimplex.isoNerve.{u} 0).hom ≫ nerveMap G = t := by
    ext
  have h₄ : simplicialJoinBifunctor.map (𝟙 (nerve J) ×ₘ t) ≫ (nerveJoinIso J PUnit.{u + 1}).inv =
      WeakExponentialLimit.coconeChart J ≫ nerveMap (Join.mapPair (𝟭 J) G) := by
    refine (Iso.comp_inv_eq _).2 (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (WeakExponentialLimit.coconeChart J ≫ ·)
      (LeanFormalizations.Quasicategories.nerveJoinIso_naturality (𝟭 J) G)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Iso.inv_hom_id_assoc (nerveJoinIso J (ULift.{u} (Fin 1))) _)).trans ?_)
    refine (simplicialJoinBifunctor.map_comp _ _).symm.trans (congrArg _ ?_)
    rw [← h₃]
    rfl
  rw [WeakExponentialLimit.nerveCoconeDiagram_eq_coconeChart, ← h₂]
  refine (congrArg (_ ≫ _ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₄).trans ?_))
  rfl

end HigherAlgebra.SimplicialCategory
