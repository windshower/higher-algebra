module

public import HigherAlgebra.SimplicialSet.ConePoint
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions

/-!
# Left cone points

A vertex `v` of a simplicial set `X` is a left cone point if `X` is isomorphic to a left cone
`Δ[0] ⋆ K` by an isomorphism that sends the cone point to `v`. This is the opposite of a right cone
point (`IsLeftConePoint.oppositeVertex` and `isLeftConePoint_of_oppositeVertex`). So there is
exactly one isomorphism from the left cone on `puncture v` to `X` that is the inclusion on the base
and sends the cone point to `v` (`IsLeftConePoint.existsUnique_iso`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

noncomputable section

/-- The opposite of a vertex, as a vertex of the opposite simplicial set. -/
@[expose] def oppositeVertex {X : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ X) :
    (Δ[0] : SSet.{u}) ⟶ X.op :=
  (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map v

/-- The opposite vertex corresponds to the opposite of the given zero-simplex. -/
theorem yonedaEquiv_oppositeVertex {X : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ X) :
    yonedaEquiv (oppositeVertex v) = opObjEquiv.symm (yonedaEquiv v) :=
  LeanFormalizations.Quasicategories.yonedaEquiv_map_op v

/-- Taking opposite vertices commutes with maps. -/
theorem oppositeVertex_comp {X Y : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ X) (f : X ⟶ Y) :
    oppositeVertex (v ≫ f) = oppositeVertex v ≫ opFunctor.map f := by
  rw [oppositeVertex, oppositeVertex, Functor.map_comp, Category.assoc]

/-- The opposite of a left cone is the right cone on the opposite base. This is
`simplicialLeftConeOpIso`, with a type that mentions the joins. -/
@[expose] def oppositeJoinPointIso (K : SSet.{u}) :
    (simplicialJoin (Δ[0] : SSet.{u}) K).op ≅ simplicialJoin K.op Δ[0] :=
  simplicialLeftConeOpIso K

/-- The isomorphism `oppositeJoinPointIso` is the identity on the base. -/
theorem simplicialJoinInl_oppositeJoinPointIso_inv (K : SSet.{u}) :
    simplicialJoinInl K.op Δ[0] ≫ (oppositeJoinPointIso K).inv =
      opFunctor.map (simplicialJoinInr Δ[0] K) :=
  simplicialLeftConeOpIso_inv_diagram K

/-- The cone point of a left cone becomes the cone point of the right cone on the opposite
base. -/
theorem oppositeVertex_simplicialJoinInl (K : SSet.{u}) :
    oppositeVertex (simplicialJoinInl Δ[0] K) ≫ (oppositeJoinPointIso K).hom =
      simplicialJoinInr K.op Δ[0] := by
  change ((stdSimplex.opIso ⦋0⦌).inv ≫
      opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K)) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinOpIso Δ[0] K).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (Prod.mkHom (𝟙 K.op) (stdSimplex.opIso ⦋0⦌).hom) = _
  rw [Category.assoc, ← Category.assoc (opFunctor.map _),
    LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Iso.inv_hom_id_assoc]
  rfl

/-- The vertex `v` is the cone point of `X` for some isomorphism from a left cone to `X`. -/
@[expose] def IsLeftConePoint {X : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ X) : Prop :=
  ∃ (K : SSet.{u}) (e : simplicialJoin Δ[0] K ≅ X), simplicialJoinInl Δ[0] K ≫ e.hom = v

/-- The right cone on the opposite base that comes from a left cone. -/
@[expose] def oppositeConeIso {K X : SSet.{u}} (e : simplicialJoin Δ[0] K ≅ X) :
    simplicialJoin K.op Δ[0] ≅ X.op :=
  (oppositeJoinPointIso K).symm ≪≫ opFunctor.mapIso e

/-- The opposite of a left cone has the opposite cone point. -/
theorem simplicialJoinInr_oppositeConeIso {K X : SSet.{u}} (e : simplicialJoin Δ[0] K ≅ X) :
    simplicialJoinInr K.op Δ[0] ≫ (oppositeConeIso e).hom =
      oppositeVertex (simplicialJoinInl Δ[0] K ≫ e.hom) := by
  rw [oppositeVertex_comp, ← oppositeVertex_simplicialJoinInl, oppositeConeIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

private theorem simplicialJoinInl_oppositeConeIso {K X : SSet.{u}}
    (e : simplicialJoin Δ[0] K ≅ X) :
    simplicialJoinInl K.op Δ[0] ≫ (oppositeConeIso e).hom =
      opFunctor.map (simplicialJoinInr Δ[0] K ≫ e.hom) := by
  rw [oppositeConeIso, Iso.trans_hom, Iso.symm_hom, Functor.map_comp, ← Category.assoc,
    simplicialJoinInl_oppositeJoinPointIso_inv]
  rfl

variable {X : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ X}

/-- The opposite of a left cone point is a right cone point. -/
theorem IsLeftConePoint.oppositeVertex (h : IsLeftConePoint v) :
    IsRightConePoint (oppositeVertex v) := by
  obtain ⟨K, e, rfl⟩ := h
  exact ⟨_, oppositeConeIso e, simplicialJoinInr_oppositeConeIso e⟩

private theorem puncture_oppositeVertex : puncture (oppositeVertex v) =
    HigherToposTheory.fullSubcategory X.op (oppositeObjectProperty fun x ↦
      HomotopyCategory.objEquiv x ≠ yonedaEquiv v) := by
  refine congrArg (HigherToposTheory.fullSubcategory X.op) (funext fun x ↦ ?_)
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
  refine propext (Iff.trans ?_ (oppositeObjectProperty_mk _ x).symm)
  rw [yonedaEquiv_oppositeVertex]
  exact not_congr opObjEquiv.symm.injective.eq_iff

private theorem exists_iso (h : IsRightConePoint (oppositeVertex v)) :
    ∃ e : simplicialJoin Δ[0] (puncture v : SSet.{u}) ≅ X,
      simplicialJoinInr _ _ ≫ e.hom = (puncture v).ι ∧ simplicialJoinInl _ _ ≫ e.hom = v := by
  obtain ⟨i, hi⟩ : ∃ i : (puncture v : SSet.{u}).op ≅ (puncture (oppositeVertex v) : SSet.{u}),
      i.hom ≫ (puncture (oppositeVertex v)).ι = opFunctor.map (puncture v).ι := by
    rw [puncture_oppositeVertex]
    exact ⟨fullSubcategoryOppositeIso _, fullSubcategoryOppositeIso_hom_ι _⟩
  obtain ⟨e, ⟨h₁, h₂⟩, -⟩ := h.existsUnique_iso
  let g : simplicialJoin (puncture v : SSet.{u}).op Δ[0] ≅ X.op :=
    simplicialJoinBifunctor.mapIso (i.prod (Iso.refl Δ[0])) ≪≫ e
  have g₁ : simplicialJoinInl _ _ ≫ g.hom = opFunctor.map (puncture v).ι := by
    rw [Iso.trans_hom, ← Category.assoc]
    exact (congrArg (· ≫ e.hom) (simplicialJoinInl_naturality i.hom (𝟙 Δ[0]))).trans
      ((Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·) h₁).trans hi))
  have g₂ : simplicialJoinInr _ _ ≫ g.hom = oppositeVertex v := by
    rw [Iso.trans_hom, ← Category.assoc]
    exact (congrArg (· ≫ e.hom) (simplicialJoinInr_naturality i.hom (𝟙 Δ[0]))).trans
      ((Category.assoc _ _ _).trans ((Category.id_comp _).trans h₂))
  have hF : opFunctor.{u}.FullyFaithful := opEquivalence.fullyFaithfulFunctor
  let e' := hF.preimageIso (oppositeJoinPointIso _ ≪≫ g)
  have he' : opFunctor.map e'.hom = (oppositeJoinPointIso _).hom ≫ g.hom :=
    hF.map_preimage _
  refine ⟨e', hF.map_injective ?_, hF.map_injective ?_⟩
  · refine (Functor.map_comp _ _ _).trans ?_
    rw [he', ← g₁, ← simplicialJoinInl_oppositeJoinPointIso_inv, Category.assoc,
      Iso.inv_hom_id_assoc]
  · refine (Functor.map_comp _ _ _).trans ?_
    rw [he', ← cancel_epi (stdSimplex.opIso ⦋0⦌).inv]
    refine Eq.trans ?_ g₂
    rw [← oppositeVertex_simplicialJoinInl, HigherAlgebra.SimplicialSet.oppositeVertex,
      Category.assoc, Category.assoc]

/-- A vertex whose opposite is a right cone point is a left cone point. -/
theorem isLeftConePoint_of_oppositeVertex (h : IsRightConePoint (oppositeVertex v)) :
    IsLeftConePoint v :=
  let ⟨e, he⟩ := exists_iso h
  ⟨_, e, he.2⟩

/-- If `v` is a left cone point, then exactly one isomorphism from the left cone on `puncture v`
to `X` is the inclusion on the base and sends the cone point to `v`. -/
theorem IsLeftConePoint.existsUnique_iso (h : IsLeftConePoint v) :
    ∃! e : simplicialJoin Δ[0] (puncture v : SSet.{u}) ≅ X,
      simplicialJoinInr _ _ ≫ e.hom = (puncture v).ι ∧ simplicialJoinInl _ _ ≫ e.hom = v := by
  obtain ⟨e, he⟩ := exists_iso h.oppositeVertex
  refine ⟨e, he, fun e' he' ↦ Iso.ext (opEquivalence.fullyFaithfulFunctor.map_injective ?_)⟩
  have := h.oppositeVertex.hom_ext (a := (oppositeConeIso e').hom) (b := (oppositeConeIso e).hom)
    (by rw [simplicialJoinInl_oppositeConeIso, simplicialJoinInl_oppositeConeIso, he.1, he'.1])
    (by rw [simplicialJoinInr_oppositeConeIso, he'.2])
    (by rw [simplicialJoinInr_oppositeConeIso, he.2])
  exact (cancel_epi (oppositeJoinPointIso _).inv).1 this

/-- Isomorphisms preserve left cone points. -/
theorem IsLeftConePoint.comp_iso {Y : SSet.{u}} (h : IsLeftConePoint v) (e : X ≅ Y) :
    IsLeftConePoint (v ≫ e.hom) := by
  obtain ⟨K, g, hg⟩ := h
  exact ⟨K, g ≪≫ e, by rw [Iso.trans_hom, reassoc_of% hg]⟩

/-- The opposite of a vertex of a product is the pair of the opposite vertices. -/
theorem lift_oppositeVertex_comp_inv {Y : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ X)
    (w : (Δ[0] : SSet.{u}) ⟶ Y) :
    lift (oppositeVertex v) (oppositeVertex w) ≫ (opTensorIso X Y).inv =
      oppositeVertex (lift v w) := by
  rw [Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
    exact ((congrArg (_ ≫ ·) (CartesianMonoidalCategory.lift_fst _ _)).trans (by
      rw [← oppositeVertex_comp, CartesianMonoidalCategory.lift_fst])).symm
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
    exact ((congrArg (_ ≫ ·) (CartesianMonoidalCategory.lift_snd _ _)).trans (by
      rw [← oppositeVertex_comp, CartesianMonoidalCategory.lift_snd])).symm

/-- A pair of left cone points is a left cone point of the product. -/
theorem IsLeftConePoint.prod {Y : SSet.{u}} {w : (Δ[0] : SSet.{u}) ⟶ Y}
    (hv : IsLeftConePoint v) (hw : IsLeftConePoint w) : IsLeftConePoint (lift v w) := by
  apply isLeftConePoint_of_oppositeVertex
  rw [← lift_oppositeVertex_comp_inv]
  exact (hv.oppositeVertex.prod hw.oppositeVertex).comp_iso (opTensorIso X Y).symm

/-- The point is a left cone point of itself. -/
theorem isLeftConePoint_id : IsLeftConePoint (𝟙 (Δ[0] : SSet.{u})) := by
  apply isLeftConePoint_of_oppositeVertex
  have h := isRightConePoint_id.{u}.comp_iso (stdSimplex.opIso ⦋0⦌).symm
  rwa [Category.id_comp, Iso.symm_hom, ← Category.comp_id (stdSimplex.opIso ⦋0⦌).inv,
    ← CategoryTheory.Functor.map_id] at h

/-- The vertex `0` is a left cone point of the interval. -/
theorem isLeftConePoint_const_zero :
    IsLeftConePoint (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  refine ⟨_, simplicialJoinStdIso 0 0, ?_⟩
  rw [simplicialJoinStdIso_inl]
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i
  rfl

end

end HigherAlgebra.SimplicialSet
