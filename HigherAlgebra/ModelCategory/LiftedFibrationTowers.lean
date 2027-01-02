module

public import HigherToposTheory.Chapter7.OpenCoverSheafTower
import HigherAlgebra.ModelCategory.SimplicialResolutions
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport

/-!
# Towers of Kan fibrations in a larger universe

A strict limit of a tower of Kan fibrations is a homotopy limit
(`HigherToposTheory.OpenCoverSheafTower.isHomotopyLimit_of_weakEquivalence_to_fibrationTower`). We
give a version for a tower of simplicial sets in one universe that is lifted to the next universe
and is indexed by the category `AsSmall (ULift ℕ)`
(`isHomotopyLimit_of_lifted_fibrationTower`). This is the form of the diagrams of mapping spaces in
a simplicial category whose mapping spaces live in a smaller universe than its objects.

For the change of the index category we show that an injectively fibrant diagram stays injectively
fibrant under an equivalence of index categories (`isInjectivelyFibrant_of_equivalence`).
-/

public section

open CategoryTheory HomotopicalAlgebra HigherToposTheory Limits
open HigherToposTheory.OpenCoverSheafTower
open LeanFormalizations.Quasicategories

attribute [local instance] kanQuillenModelCategory

universe u

namespace HigherAlgebra

/-- Let `E` be an equivalence of index categories. If `E.functor ⋙ F` is injectively fibrant, then
so is `F`. -/
theorem isInjectivelyFibrant_of_equivalence {J J' A : Type*} [Category* J] [Category* J']
    [Category* A] [ModelCategory A] (E : J' ≌ J) {F : J ⥤ A}
    (h : IsInjectivelyFibrant (E.functor ⋙ F)) : IsInjectivelyFibrant F := by
  rw [isInjectivelyFibrant_iff_exists_comp_eq] at h ⊢
  intro X X' i hi f
  obtain ⟨g, hg⟩ := h (Functor.whiskerLeft E.functor i) (fun j ↦ hi _)
    (Functor.whiskerLeft E.functor f)
  let c (Y : J ⥤ A) : E.inverse ⋙ E.functor ⋙ Y ≅ Y :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso Y ≪≫ Y.leftUnitor
  have hc {Y Y' : J ⥤ A} (a : Y ⟶ Y') : (c Y).hom ≫ a =
      Functor.whiskerLeft E.inverse (Functor.whiskerLeft E.functor a) ≫ (c Y').hom := by
    ext j
    simp [c]
  refine ⟨(c X').inv ≫ Functor.whiskerLeft E.inverse g ≫ (c F).hom, ?_⟩
  rw [← cancel_epi (c X).hom, ← Category.assoc, hc, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← Functor.whiskerLeft_comp, hg, hc]

/-- Let `T` be a tower of Kan fibrations of Kan complexes, and let `c` be a cone over `T` whose
comparison with the strict limit is a weak equivalence. Then the lift of `c` to the next universe,
indexed by the category `AsSmall (ULift ℕ)`, is a homotopy limit. -/
theorem isHomotopyLimit_of_lifted_fibrationTower {T : NatTower.{u + 1} ⥤ SSet.{u}}
    (h₀ : (T.obj (towerStage 0)).KanComplex) (h : ∀ n, Fibration (T.map (natTowerStep n)))
    {c c' : Cone T} (hc' : IsLimit c') (α : c.pt ⟶ c'.pt) (hα : ∀ n, α ≫ c'.π.app n = c.π.app n)
    (hα' : simplicialGeometricWeakEquivalences α)
    {H : (AsSmall.{u + 1} (ULift.{u + 1} ℕ))ᵒᵖ ⥤ SSet.{u + 1}} {d : Cone H}
    (e : H ≅ AsSmall.down.op ⋙ T ⋙ SSet.uliftFunctor.{u + 1, u})
    (e' : d.pt ≅ SSet.uliftFunctor.{u + 1, u}.obj c.pt)
    (he : ∀ j, d.π.app j ≫ e.hom.app j =
      e'.hom ≫ SSet.uliftFunctor.{u + 1, u}.map (c.π.app (AsSmall.down.op.obj j))) :
    IsHomotopyLimit d := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have : PreservesLimitsOfShape NatTower.{u + 1} L := by
    unfold L SSet.uliftFunctor
    infer_instance
  let T' : NatTower.{u + 1} ⥤ SSet.{u + 1} := T ⋙ L
  have h₀' : (T'.obj (towerStage 0)).KanComplex := (kanComplex_ulift_iff _).2 h₀
  have h' (n : ℕ) : Fibration (T'.map (natTowerStep n)) :=
    have := h n
    SplitUniverseQuillen.fibration_ulift.{u, u + 1} _
  let E : NatTower.{u + 1} ≌ (AsSmall.{u + 1} (ULift.{u + 1} ℕ))ᵒᵖ := AsSmall.equiv.op
  have hT : IsInjectivelyFibrant (E.functor ⋙ AsSmall.down.op ⋙ T') :=
    isInjectivelyFibrant_of_fibrationTower T' h₀' h'
  let R : InjectiveFibrantReplacement H :=
    { diagram := AsSmall.down.op ⋙ T'
      hom := e.hom
      weakEquivalence := fun _ ↦ (weakEquivalences SSet.{u + 1}).of_isIso _
      fibrant := isInjectivelyFibrant_of_equivalence E hT }
  have hl : IsLimit ((L.mapCone c').whisker (AsSmall.down.{u + 1} (C := ULift.{u + 1} ℕ)).op) :=
    have : (AsSmall.down.{u + 1} (C := ULift.{u + 1} ℕ)).IsEquivalence :=
      (AsSmall.equiv.{u + 1} (C := ULift.{u + 1} ℕ)).isEquivalence_inverse
    (Functor.Initial.isLimitWhiskerEquiv _ _).symm (isLimitOfPreserves L hc')
  refine (isHomotopyLimit_kanQuillen_iff d R hl).2 ?_
  have h₁ : hl.lift ((Cone.postcompose R.hom).obj d) = e'.hom ≫ L.map α := by
    refine hl.hom_ext fun j ↦ (hl.fac _ _).trans ((he j).trans ?_)
    rw [Category.assoc]
    refine congrArg (e'.hom ≫ ·) ?_
    rw [← hα]
    exact L.map_comp _ _
  rw [h₁]
  exact (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso _ _).2
    ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, u + 1} _).2 hα')

end HigherAlgebra
