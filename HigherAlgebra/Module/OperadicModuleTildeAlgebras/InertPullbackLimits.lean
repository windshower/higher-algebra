module

public import HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
public import HigherAlgebra.Operad.DirectSum
public import HigherAlgebra.Operad.Generalized.InertProducts
public import HigherAlgebra.Operad.InertLimit
public import HigherAlgebra.Operad.OperadFibrationCriterion
public import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherAlgebra.Quasicategory.RelativeLimit
public import HigherAlgebra.Quasicategory.RelativeLimitFinality
public import HigherAlgebra.Quasicategory.RelativeProduct
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
-- `functionSpaceOpIso` is not exposed, and only its naturality in the source is stated.
import all HigherToposTheory.Chapter6.FiniteLimitCompletion
-- `oppositeFullSubcategoryDiagram` is not exposed.
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
-- `IsCompositeTriangle` is not exposed.
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import HigherAlgebra.Limits.SquareCone
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.SliceCounitSquares
import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Generalized relative right Kan extension criterion and inert pullback limits (HA Lemma 3.4.1.12)

This helper module proves two general ingredients needed for the right Kan extension half of
Higher Algebra, Proposition 3.4.1.3:

1. `trivialKanFibrations_of_isPointwiseRelativeRightKanExtension_subcomplex`: the generalization of
   `HigherAlgebra.Quasicategory.trivialKanFibrations_of_isPointwiseRelativeRightKanExtension` to a
   prescribed full subcomplex `Q₀` of maps on the subcategory `A ⊆ B`.
2. `isRelativeProduct_iff_forall_isInertEdge`, `inertSquare_isRelativeLimitDiagram_iff`, and
   `exists_inertSquare_isRelativeLimitDiagram`: Higher Algebra, Lemma 3.4.1.12 characterizing
   `q`-limit squares over inert squares with equivalence vertical edges and constructing them.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge IsSquareWithSides bookCospanInSquare
  fullSubcategory horn22LeftConeIsoSquare nerveEdge overMappingSpace simplicialJoinBifunctor
  simplicialJoinInl simplicialJoinInr simplicialJoinStdIso simplicialLeftCone
  simplicialLeftConePoint simplicialOvercategory simplicialOvercategoryHomEquiv
  simplicialOvercategoryPostcomp simplicialOvercategoryProjection
  simplicialOvercategoryRelativeComparison simplicialOvercategoryVertexEquiv
  trivialKanFibrations)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.FiniteLimitCompletion (functionSpaceOpIso functionSpaceOpIso_pre
  functionSpaceOpIso_vertex opOpIso)
open HigherToposTheory.PointwiseKanExtension (HasRelativeCommaColimits HasRelativeCommaLimits
  IsPointwiseRelativeLeftKanExtension IsPointwiseRelativeRightKanExtension IsRelativeLimitDiagram
  fullSubcategoryOppositeIso fullSubcategoryOppositeIso_hom_ι
  hasRelativeCommaLimits_iff_opposite isPointwiseRelativeRightKanExtension_iff_opposite
  oppositeFullSubcategoryDiagram oppositeObjectProperty pointwiseExtensions pointwiseRestriction
  pointwiseRestriction_ι_assoc strictSectionVertexEquiv strictSectionVertex_projection
  trivialKanFibrations_pointwiseRestriction)
open HigherToposTheory.PullbackStableSaturation (IsCompositeTriangle)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareBottomEdge squareLeftEdge
  squareRightEdge)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Module.OperadicModuleTildeAlgebras

noncomputable section

/-! ### Part 1: Generalized relative right Kan extension trivial Kan fibration -/

section RightKanSubcomplex

variable {P X S B D E : SSet.{u}}

private theorem functionSpaceOpIso_post (P : SSet.{u}) (p : X ⟶ S) :
    opFunctor.map ((ihom P).map p) ≫ (functionSpaceOpIso P S).hom =
      (functionSpaceOpIso P X).hom ≫ (ihom P.op).map (opFunctor.map p) :=
  (expComparison opFunctor P).naturality p

private theorem symm_functionSpaceOpIso_app (y : ((ihom P).obj X) _⦋0⦌) :
    (functionSpaceVertexEquiv P.op X.op).symm
        ((functionSpaceOpIso P X).hom.app (op ⦋0⦌) (opObjEquiv.symm y)) =
      opFunctor.map ((functionSpaceVertexEquiv P X).symm y) := by
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv P X).surjective y
  rw [Equiv.symm_apply_apply]
  exact (Equiv.symm_apply_eq _).2 (functionSpaceOpIso_vertex F)

private theorem opFunctor_map_diagramPoint (a : P ⟶ S) (T : SSet.{u}) :
    opFunctor.map (stdSimplex.isTerminalObj₀.from T ≫ functionSpaceDiagramPoint a) ≫
      (functionSpaceOpIso P S).hom = stdSimplex.isTerminalObj₀.from T.op ≫
        functionSpaceDiagramPoint (opFunctor.map a) := by
  have h {A : SSet.{u}} (b : A ⟶ S) (T : SSet.{u}) : stdSimplex.isTerminalObj₀.from T ≫
      functionSpaceDiagramPoint b = SSet.const (functionSpaceVertexEquiv A S b) := by
    rw [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have h' : opFunctor.map (SSet.const (functionSpaceVertexEquiv P S a) : T ⟶ _) =
      SSet.const (opObjEquiv.symm (functionSpaceVertexEquiv P S a)) := by
    ext n x
    apply opObjEquiv.injective
    change ((ihom P).obj S).map _ _ = ((ihom P).obj S).map _ _
    congr 1
  rw [h, h', SSet.const_comp, functionSpaceOpIso_vertex]
  refine Eq.symm ?_
  rw [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem functionSpaceDiagramPoint_comp_pre (j : P ⟶ X) (a : X ⟶ S) :
    functionSpaceDiagramPoint a ≫ (pre j).app S = functionSpaceDiagramPoint (j ≫ a) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, functionSpaceVertexEquiv_pre,
    Equiv.apply_symm_apply]

private theorem symm_app_comp {T : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} {G : T ⟶ (ihom P).obj X}
    (hG : G ≫ (ihom P).map p = stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a)
    (t : T _⦋0⦌) : (functionSpaceVertexEquiv P X).symm (G.app (op ⦋0⦌) t) ≫ p = a := by
  obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv P X).surjective (G.app (op ⦋0⦌) t)
  apply (functionSpaceVertexEquiv P S).injective
  rw [← hF, Equiv.symm_apply_apply, ← functionSpaceVertexEquiv_post, hF]
  refine (ConcreteCategory.congr_hom (congr_app hG (op ⦋0⦌)) t).trans ?_
  rw [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  refine (congrArg (fun k : ⦋0⦌ ⟶ ⦋0⦌ ↦ ((ihom P).obj S).map k.op _)
    (Subsingleton.elim _ (𝟙 _))).trans ?_
  exact ConcreteCategory.congr_hom (((ihom P).obj S).map_id _) _

private theorem prop_comp_mapsOverInclusion {T : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S}
    {Q : (P ⟶ X) → Prop} (k : T ⟶ (mapsOverSubcomplex a p Q : SSet.{u})) (t : T _⦋0⦌) :
    Q ((functionSpaceVertexEquiv P X).symm ((k ≫ mapsOverInclusion a p Q).app (op ⦋0⦌) t)) :=
  prop_of_mapsOverSubcomplex (k.app (op ⦋0⦌) t)

private theorem mapsOverSubcomplex_eq (G : B ⟶ E) (p : D ⟶ E) (Q : (B ⟶ D) → Prop) :
    mapsOverSubcomplex G p Q = fullSubcategory _ fun x ↦
      Q (strictSectionVertexEquiv p G (HomotopyCategory.objEquiv x)).val := by
  refine congrArg (fullSubcategory _) (funext fun x ↦ congrArg Q ?_)
  let y : (mapsOverSubcomplex G p fun _ ↦ True : SSet.{u}) _⦋0⦌ :=
    ⟨HomotopyCategory.objEquiv x, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 trivial⟩
  exact (functionSpaceVertexEquiv_symm_mapsOverInclusion y).symm.trans
    ((Equiv.symm_apply_eq _).2 (strictSectionVertex_projection p G _).symm)

private theorem exists_trivialKanFibrations_leftKanExtension [B.Quasicategory] [D.Quasicategory]
    [E.Quasicategory] (T : ObjectProperty B.HomotopyCategory) (p : D ⟶ E) (G : B ⟶ E)
    (hp : categoricalFibrations p) :
    ∃ r : (mapsOverSubcomplex G p fun F ↦ IsPointwiseRelativeLeftKanExtension T
          ((fullSubcategory B T).ι ≫ F) p G F : SSet.{u}) ⟶
        (mapsOverSubcomplex ((fullSubcategory B T).ι ≫ G) p fun F ↦
          HasRelativeCommaColimits T F p G : SSet.{u}),
      trivialKanFibrations r ∧ r ≫ mapsOverInclusion _ _ _ =
        mapsOverInclusion _ _ _ ≫ (pre (fullSubcategory B T).ι).app D := by
  let e₁ := Subcomplex.eqToIso (mapsOverSubcomplex_eq G p fun F ↦
    IsPointwiseRelativeLeftKanExtension T ((fullSubcategory B T).ι ≫ F) p G F)
  let e₂ := Subcomplex.eqToIso (mapsOverSubcomplex_eq ((fullSubcategory B T).ι ≫ G) p fun F ↦
    HasRelativeCommaColimits T F p G)
  have h := trivialKanFibrations_pointwiseRestriction T p G hp
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at h ⊢
  refine ⟨e₁.hom ≫ pointwiseRestriction T p G ≫ e₂.inv,
    MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
      (MorphismProperty.comp_mem _ _ _ h (MorphismProperty.of_isIso _ _)), ?_⟩
  exact congrArg (e₁.hom ≫ ·) ((pointwiseRestriction_ι_assoc T p G _).trans
    (congrArg ((pointwiseExtensions T p G).ι ≫ ·) (pullback.lift_fst _ _ _)))

private theorem oppositeFullSubcategoryDiagram_eq (T : ObjectProperty B.HomotopyCategory)
    (F₀ : (fullSubcategory B T : SSet.{u}) ⟶ D) : oppositeFullSubcategoryDiagram T F₀ =
      (fullSubcategoryOppositeIso T).inv ≫ opFunctor.map F₀ :=
  rfl

/-- **Generalized dual of [HTT, Proposition 4.3.2.15] over a base with a target subcomplex `Q₀`.**
Suppose every map `F₀ : A ⟶ D` over `E` satisfying `Q₀ F₀` admits the relative limits computing its
right Kan extension along `A ↪ B`, and `Q F ↔ Q₀ (i ≫ F) ∧ IsPointwiseRelativeRightKanExtension`.
Then restriction `mapsOverSubcomplex G p Q ⟶ mapsOverSubcomplex (i ≫ G) p Q₀` is a trivial Kan
fibration. -/
theorem trivialKanFibrations_of_isPointwiseRelativeRightKanExtension_subcomplex
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {T : ObjectProperty B.HomotopyCategory} {p : D ⟶ E}
    (hp : categoricalFibrations p) {G : B ⟶ E}
    {Q₀ : ((fullSubcategory B T : SSet.{u}) ⟶ D) → Prop}
    (hT : ∀ F₀ : (fullSubcategory B T : SSet.{u}) ⟶ D,
      F₀ ≫ p = (fullSubcategory B T).ι ≫ G → Q₀ F₀ → HasRelativeCommaLimits T F₀ p G)
    {Q : (B ⟶ D) → Prop}
    (hQ : ∀ F, F ≫ p = G →
      (Q F ↔ Q₀ ((fullSubcategory B T).ι ≫ F) ∧
        IsPointwiseRelativeRightKanExtension T ((fullSubcategory B T).ι ≫ F) p G F))
    {R : (mapsOverSubcomplex G p Q : SSet.{u}) ⟶
      (mapsOverSubcomplex ((fullSubcategory B T).ι ≫ G) p Q₀ : SSet.{u})}
    (hR : R ≫ mapsOverInclusion ((fullSubcategory B T).ι ≫ G) p Q₀ =
      mapsOverInclusion G p Q ≫ (pre (fullSubcategory B T).ι).app D) :
    trivialKanFibrations R := by
  let : B.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : E.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : InnerFibration p := ((quasicategoryIsofibrations_iff p).1
    (categoricalFibrations_le_quasicategoryIsofibrations p hp)).1
  have hp' : categoricalFibrations (opFunctor.map p) := by
    intro A₁ B₁ i hi
    have : Mono i := hi.1
    exact (opEquivalence.toAdjunction.hasLiftingProperty_iff i p).1
      (hp _ ⟨inferInstanceAs (Mono (opEquivalence.functor.map i)),
        (categoricalEquivalences_op_iff i).2 hi.2⟩)
  let T' := oppositeObjectProperty T
  let i := (fullSubcategory B T).ι
  let i' := (fullSubcategory B.op T').ι
  let e := fullSubcategoryOppositeIso T
  have he : e.inv ≫ opFunctor.map i = i' := by
    rw [← fullSubcategoryOppositeIso_hom_ι T, Iso.inv_hom_id_assoc]
  obtain ⟨r, hr, hr'⟩ := exists_trivialKanFibrations_leftKanExtension T' (opFunctor.map p)
    (opFunctor.map G) hp'
  let Q' : (B.op ⟶ D.op) → Prop := fun F ↦
    IsPointwiseRelativeLeftKanExtension T' (i' ≫ F) (opFunctor.map p) (opFunctor.map G) F
  let L_ext := (mapsOverSubcomplex (opFunctor.map G) (opFunctor.map p) Q' : SSet.{u})
  let IB := functionSpaceOpIso B D
  obtain ⟨l, hl⟩ := exists_comp_mapsOverInclusion (a := opFunctor.map G) (p := opFunctor.map p)
    (Q := Q') (opFunctor.map (mapsOverInclusion G p Q) ≫ IB.hom) (by
      rw [Category.assoc, ← functionSpaceOpIso_post, ← Functor.map_comp_assoc,
        mapsOverInclusion_comp_map, opFunctor_map_diagramPoint]) (fun t ↦ by
      obtain ⟨t, rfl⟩ := opObjEquiv.symm.surjective t
      have hFt : (functionSpaceVertexEquiv B D).symm ((mapsOverInclusion G p Q).app (op ⦋0⦌) t) ≫ p = G :=
        symm_app_comp (mapsOverInclusion_comp_map _ _ _) t
      have hKan := ((hQ _ hFt).1 (prop_of_mapsOverSubcomplex t)).2
      rw [isPointwiseRelativeRightKanExtension_iff_opposite, oppositeFullSubcategoryDiagram_eq,
        Functor.map_comp, ← Category.assoc, he] at hKan
      exact (congrArg Q' (symm_functionSpaceOpIso_app _)).mpr hKan)
  have : Mono l := by
    have : Mono (opFunctor.map (mapsOverInclusion G p Q)) :=
      inferInstanceAs (Mono (opEquivalence.functor.map _))
    have : Mono (l ≫ mapsOverInclusion _ _ _) := hl ▸ mono_comp _ _
    exact mono_of_mono l (mapsOverInclusion _ _ _)
  let f := mapsOverInclusion (i ≫ G) p Q₀
  have hf : f ≫ (ihom _).map p = stdSimplex.isTerminalObj₀.from _ ≫
      functionSpaceDiagramPoint (i ≫ G) := mapsOverInclusion_comp_map _ _ _
  let I := functionSpaceOpIso (fullSubcategory B T : SSet.{u}) D
  let c := (pre e.inv).app D.op
  have : IsIso c := ⟨(pre e.hom).app D.op, by
    rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl, by
    rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl⟩
  obtain ⟨b, hb⟩ := exists_comp_mapsOverInclusion (a := i' ≫ opFunctor.map G)
    (p := opFunctor.map p) (Q := fun F ↦ HasRelativeCommaColimits T' F (opFunctor.map p)
      (opFunctor.map G)) (opFunctor.map f ≫ I.hom ≫ c) (by
    have h : c ≫ (ihom _).map (opFunctor.map p) = _ :=
      ((pre e.inv).naturality (opFunctor.map p)).symm
    rw [Category.assoc, Category.assoc, h, ← reassoc_of% (functionSpaceOpIso_post _ p),
      ← Functor.map_comp_assoc, hf, reassoc_of% (opFunctor_map_diagramPoint (i ≫ G)),
      functionSpaceDiagramPoint_comp_pre, Functor.map_comp, reassoc_of% he]) (fun t ↦ by
    obtain ⟨t, rfl⟩ := opObjEquiv.symm.surjective t
    have h := (hasRelativeCommaLimits_iff_opposite T _ p G).1
      (hT _ (symm_app_comp hf t) (prop_of_mapsOverSubcomplex t))
    rw [oppositeFullSubcategoryDiagram_eq, ← symm_functionSpaceOpIso_app] at h
    obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv _ _).surjective
      (I.hom.app (op ⦋0⦌) (opObjEquiv.symm (f.app (op ⦋0⦌) t)))
    refine (congrArg (fun F ↦ HasRelativeCommaColimits T' F _ _) ?_).mpr h
    rw [← hF, Equiv.symm_apply_apply, Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_pre, hF]
    rfl)
  have : Mono b := by
    have : Mono (opFunctor.map f) := inferInstanceAs (Mono (opEquivalence.functor.map f))
    have : Mono (b ≫ mapsOverInclusion _ _ _) := hb ▸ mono_comp _ _
    exact mono_of_mono b (mapsOverInclusion _ _ _)
  have sq : l ≫ r = opFunctor.map R ≫ b := by
    rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, Category.assoc, hb, hr',
      reassoc_of% hl, ← Functor.map_comp_assoc, hR, Functor.map_comp, Category.assoc,
      reassoc_of% (functionSpaceOpIso_pre (D := D) i), ← NatTrans.comp_app, ← pre_map, he]
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hr ⊢
  rw [← LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff]
  intro K K' k hk
  have := hr k hk
  refine ⟨fun {x y} s ↦ ?_⟩
  have s' : CommSq (x ≫ l) k r (y ≫ b) := ⟨by rw [Category.assoc, sq, reassoc_of% s.w]⟩
  let u : K' ⟶ L_ext := s'.lift
  have hu_left : k ≫ u = x ≫ l := s'.fac_left
  have hu_right : u ≫ r = y ≫ b := s'.fac_right
  -- Pull `u : K' ⟶ L_ext` back to `g : K'.op ⟶ (ihom B).obj D` and show it lands in `Q`.
  let g : K'.op ⟶ (ihom B).obj D := opEquivalence.fullyFaithfulFunctor.preimage
    ((opOpIso K').hom ≫ u ≫ mapsOverInclusion _ _ _ ≫ IB.inv)
  have hg : opFunctor.map g ≫ IB.hom = (opOpIso K').hom ≫ u ≫ mapsOverInclusion _ _ _ := by
    have hpre : opFunctor.map g = (opOpIso K').hom ≫ u ≫ mapsOverInclusion _ _ _ ≫ IB.inv :=
      opEquivalence.fullyFaithfulFunctor.map_preimage _
    rw [hpre, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hg' : g ≫ (ihom B).map p =
      stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint G := by
    apply opEquivalence.functor.map_injective
    change opFunctor.map _ = opFunctor.map _
    rw [← cancel_mono (functionSpaceOpIso B E).hom, opFunctor_map_diagramPoint, Functor.map_comp,
      Category.assoc, functionSpaceOpIso_post, ← Category.assoc]
    refine (congrArg (· ≫ _) hg).trans ?_
    rw [Category.assoc, Category.assoc, mapsOverInclusion_comp_map, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  -- Restricting `g` along `i` factors through `mapsOverInclusion (i ≫ G) p Q₀` via `y`.
  let y' : K'.op ⟶ (mapsOverSubcomplex (i ≫ G) p Q₀ : SSet.{u}) :=
    opEquivalence.fullyFaithfulFunctor.preimage ((opOpIso K').hom ≫ y)
  have hy' : opFunctor.map y' = (opOpIso K').hom ≫ y :=
    opEquivalence.fullyFaithfulFunctor.map_preimage _
  have hgi : g ≫ (pre i).app D = y' ≫ f := by
    apply opEquivalence.functor.map_injective
    change opFunctor.map _ = opFunctor.map _
    rw [← cancel_mono (I.hom ≫ c), Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc, ← Category.assoc (opFunctor.map ((pre i).app D)),
      functionSpaceOpIso_pre (D := D) i, Category.assoc, ← NatTrans.comp_app, ← pre_map, he,
      ← Category.assoc (opFunctor.map g), hg, Category.assoc, Category.assoc, ← hr',
      ← Category.assoc u, hu_right, Category.assoc, hb, ← Category.assoc, ← hy']
  obtain ⟨m, hm⟩ := exists_comp_mapsOverInclusion (a := G) (p := p) (Q := Q) g hg' fun t ↦ by
    refine (hQ _ (symm_app_comp hg' t)).2 ⟨?_, ?_⟩
    · have hpt := prop_comp_mapsOverInclusion y' t
      have heq : (functionSpaceVertexEquiv _ _).symm ((y' ≫ f).app (op ⦋0⦌) t) =
          i ≫ (functionSpaceVertexEquiv B D).symm (g.app (op ⦋0⦌) t) := by
        rw [← hgi]
        obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv B D).surjective (g.app (op ⦋0⦌) t)
        rw [← hF, Equiv.symm_apply_apply, Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_pre, hF]
        rfl
      exact heq ▸ hpt
    · rw [isPointwiseRelativeRightKanExtension_iff_opposite, oppositeFullSubcategoryDiagram_eq,
        Functor.map_comp, ← Category.assoc, he]
      have h := prop_comp_mapsOverInclusion ((opOpIso K').hom ≫ u) (opObjEquiv.symm t)
      rw [Category.assoc, ← hg] at h
      exact (congrArg Q' (symm_functionSpaceOpIso_app (g.app (op ⦋0⦌) t))).mp h
  let lift : K' ⟶ (mapsOverSubcomplex G p Q : SSet.{u}).op := (opOpIso K').inv ≫ opFunctor.map m
  have hlift_l : lift ≫ l = u := by
    apply (cancel_mono (mapsOverInclusion _ _ _)).1
    dsimp only [lift]
    rw [Category.assoc, Category.assoc, hl, ← Functor.map_comp_assoc, hm, hg, Iso.inv_hom_id_assoc]
  refine CommSq.HasLift.mk' ⟨lift, ?_, ?_⟩
  · apply (cancel_mono l).1
    rw [Category.assoc, hlift_l, hu_left]
  · apply (cancel_mono b).1
    rw [Category.assoc, ← sq, ← Category.assoc, hlift_l, hu_right]

end RightKanSubcomplex

/-! ### Part 2: Inert products and Lemma 3.4.1.12 -/

section InertPullbackLimits

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

private def inertComplementObj {M N : FinitePointed.{u}} (k : M ⟶ N)
    (o : Option {j : ULift.{u} (Fin M.arity) // k.toFun (some j) = none}) : FinitePointed.{u} :=
  o.elim N fun _ ↦ FinitePointed.obj 1

private def inertComplement {M N : FinitePointed.{u}} (k : M ⟶ N) (o) :
    M ⟶ inertComplementObj k o :=
  match o with
  | none => k
  | some j => FinitePointed.ρ M j.1

private theorem isInertPartition_inertComplement {M N : FinitePointed.{u}} {k : M ⟶ N}
    (hk : FinitePointed.IsInert k) : FinitePointed.IsInertPartition (inertComplement k) := by
  have hρ (i j : ULift.{u} (Fin M.arity)) :
      (FinitePointed.ρ M i).toFun (some j) ≠ none ↔ j = i := by
    rw [FinitePointed.ρ_toFun]
    split_ifs with h
    · exact iff_of_true (Option.some_ne_none _) (Option.some.inj h)
    · exact iff_of_false (fun h ↦ h rfl) fun h' ↦ h (congrArg some h')
  refine ⟨fun o ↦ ?_, fun m ↦ ?_⟩
  · cases o with
    | none => exact hk
    | some j => exact FinitePointed.isInert_ρ M j.1
  · by_cases h : k.toFun (some m) = none
    · refine ⟨some ⟨m, h⟩, (hρ _ _).2 rfl, fun o ho ↦ ?_⟩
      cases o with
      | none => exact absurd h ho
      | some j => exact congrArg some (Subtype.ext ((hρ _ _).1 ho).symm)
    · refine ⟨none, h, fun o ho ↦ ?_⟩
      cases o with
      | none => rfl
      | some j => exact absurd ((hρ _ _).1 ho ▸ j.2) h

private theorem δ_one_eq_const_δ_one {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (X.δ 1 (SSet.yonedaEquiv e)) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const]

private theorem δ_zero_eq_const_δ_zero {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (X.δ 0 (SSet.yonedaEquiv e)) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const]

private theorem nerveEdge_δ_one_app {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {M N : FinitePointed.{u}} {f : M ⟶ N} {e : (Δ[1] : SSet.{u}) ⟶ X}
    (he : e ≫ p = nerveEdge f) :
    p.app (op ⦋0⦌) (X.δ 1 (SSet.yonedaEquiv e)) = ComposableArrows.mk₀ M := by
  have h := congrArg (fun g ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g)) he
  rw [← Category.assoc, δ_one_eq_const_δ_one, SSet.const_comp, SSet.yonedaEquiv_const] at h
  exact h.trans (nerve.edgeMk f).src_eq

private theorem nerveEdge_δ_zero_app {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {M N : FinitePointed.{u}} {f : M ⟶ N} {e : (Δ[1] : SSet.{u}) ⟶ X}
    (he : e ≫ p = nerveEdge f) :
    p.app (op ⦋0⦌) (X.δ 0 (SSet.yonedaEquiv e)) = ComposableArrows.mk₀ N := by
  have h := congrArg (fun g ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g)) he
  rw [← Category.assoc, δ_zero_eq_const_δ_zero, SSet.const_comp, SSet.yonedaEquiv_const] at h
  exact h.trans (nerve.edgeMk f).tgt_eq

private theorem δ_one_squareBottom_eq_δ_zero_squareLeft {X : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    stdSimplex.δ (1 : Fin 2) ≫ squareBottomEdge σ = stdSimplex.δ (0 : Fin 2) ≫ squareLeftEdge σ := by
  simp only [squareBottomEdge, squareLeftEdge, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem δ_one_squareLeft_eq_δ_one_squareTop {X : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    stdSimplex.δ (1 : Fin 2) ≫ squareLeftEdge σ = stdSimplex.δ (1 : Fin 2) ≫ squareTopEdge σ := by
  simp only [squareLeftEdge, squareTopEdge, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [stdSimplex.δ_one_eq_const, SSet.comp_const]

/-- Given an ∞-operad `s : C ⟶ N(Fin∗)`, an inert partition `k : ∀ j, N ⟶ K j`, and objects
`y j` over `K j`, there exists an object `P` over `N` with inert edges `f j : P ⟶ y j` over `k j`. -/
theorem exists_inertPartition_source {s : C ⟶ FinitePointed.nerve.{u}} (hs : IsInfinityOperad s)
    {J : Type u} {N : FinitePointed.{u}} {K : J → FinitePointed.{u}} {k : ∀ j, N ⟶ K j}
    (hk : FinitePointed.IsInertPartition k) {y : J → C _⦋0⦌}
    (hy : ∀ j, s.app (op ⦋0⦌) (y j) = ComposableArrows.mk₀ (K j)) :
    ∃ (P : C _⦋0⦌) (f : ∀ j, Edge P (y j)),
      s.app (op ⦋0⦌) P = ComposableArrows.mk₀ N ∧
      ∀ j, IsCocartesianLift s (f j) (k j) := by
  have : InnerFibration s := (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 ‹_›
  -- Obtain equivalence `α : (Σ j, Fin (K j).arity) ≃ Fin N.arity` from the inert partition `hk`.
  have key (t : Σ j, ULift.{u} (Fin (K j).arity)) : ∃ m, (k t.1).toFun (some m) = some t.2 := by
    obtain ⟨x, hx, -⟩ := hk.1 t.1 t.2
    cases x with
    | none => exact absurd ((k t.1).map_point.symm.trans hx) (Option.some_ne_none _).symm
    | some m => exact ⟨m, hx⟩
  choose α0 hα0 using key
  let α : (Σ j, ULift.{u} (Fin (K j).arity)) ≃ ULift.{u} (Fin N.arity) :=
    Equiv.ofBijective α0 ⟨fun a b hab ↦ by
      obtain ⟨j, i⟩ := a
      obtain ⟨j', i'⟩ := b
      obtain rfl : j = j' := (hk.2 (α0 ⟨j, i⟩)).unique
        ((hα0 ⟨j, i⟩).trans_ne (Option.some_ne_none _))
        (by rw [hab]; exact (hα0 ⟨j', i'⟩).trans_ne (Option.some_ne_none _))
      have h₁ := (hα0 ⟨j, i⟩).symm.trans (hab ▸ hα0 ⟨j, i'⟩)
      rw [show i = i' from Option.some.inj h₁], fun m ↦ by
      obtain ⟨j, hj, -⟩ := hk.2 m
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hj
      exact ⟨⟨j, i⟩, Option.some.inj ((hk.1 j i).unique (hα0 ⟨j, i⟩) hi)⟩⟩
  have hα (t : Σ j, ULift.{u} (Fin (K j).arity)) : (k t.1).toFun (some (α t)) = some t.2 := hα0 t
  -- Decompose each `y j` as a direct sum of objects `z j l` over `⟨1⟩`.
  choose z d hz hd using fun j ↦ hs.1.exists_isDirectSum (hy j)
  let z' (i : ULift.{u} (Fin N.arity)) : C _⦋0⦌ := z (α.symm i).1 (α.symm i).2
  have hz' (i : ULift.{u} (Fin N.arity)) :
      s.app (op ⦋0⦌) (z' i) = ComposableArrows.mk₀ (FinitePointed.obj 1) :=
    hz (α.symm i).1 (α.symm i).2
  -- Form the direct sum `P` of `z'` over `N`.
  obtain ⟨P, p, hP_over, hp⟩ := hs.2.2 N z' hz'
  -- For each `j`, take an inert lift `f' j : P ⟶ y' j` of `k j` and compare `y' j` with `y j`.
  have hex (j : J) : ∃ f : Edge P (y j), IsCocartesianLift s f (k j) := by
    obtain ⟨y', f', hf'⟩ := hs.1 N (K j) (k j) (hk.1 j) P hP_over
    have hcomp_ρ (l : ULift.{u} (Fin (K j).arity)) :
        k j ≫ FinitePointed.ρ (K j) l = FinitePointed.ρ N (α ⟨j, l⟩) :=
      comp_ρ_eq (hk.1 j) (hα ⟨j, l⟩)
    -- Transport `p (α ⟨j, l⟩)` to an edge `P ⟶ z j l` and factor through the coCartesian lift `f'`.
    have hz_eq (l : ULift.{u} (Fin (K j).arity)) : z' (α ⟨j, l⟩) = z j l := by
      dsimp only [z']
      rw [α.symm_apply_apply]
    let p' (l : ULift.{u} (Fin (K j).arity)) : Edge P (z j l) :=
      (p (α ⟨j, l⟩)).ofEq rfl (hz_eq l)
    have hp' (l : ULift.{u} (Fin (K j).arity)) :
        IsCocartesianLift s (p' l) (k j ≫ FinitePointed.ρ (K j) l) := by
      rw [hcomp_ρ l]
      exact ⟨(hp (α ⟨j, l⟩)).1, (hp (α ⟨j, l⟩)).2⟩
    -- Use `HasSegalMappingSpaces` at `y j` to get `f : P ⟶ y j` over `k j` with `f ≫ d j l ≃ p' l`.
    have hSeg := hs.2.1 N (K j) (k j) P (y j) hP_over (hy j) (z j) (d j) (hd j).2
    obtain ⟨f, hf_over, hf_comp⟩ := hSeg.exists_edge p' (fun l ↦ (hp' l).1)
    -- Factor `f` through the coCartesian lift `f'` as `f' ≫ u` with `u : y' ⟶ y j` over `𝟙 (K j)`.
    obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff (k j) (𝟙 (K j)) (k j)).2 (Category.comp_id _)
    obtain ⟨u, hu_over', ⟨τu⟩⟩ := exists_edge_of_compStruct hf'.2 f σ hf'.1 hf_over
    have hu_over : EdgeOver s u (𝟙 (K j)) := hu_over'
    -- Show `u` is invertible by comparing direct sum structures on `y'` and `y j`.
    choose d' τd' using fun l ↦ exists_compStruct u (d j l)
    have hd'_sum : IsDirectSum s (z j) y' d' := by
      refine ⟨hf'.1.target, fun l ↦ ⟨?_, ?_⟩⟩
      · simpa [Category.id_comp] using hu_over.comp (τd' l).some ((hd j).2 l).1
      · obtain ⟨τl⟩ := hf_comp l
        have hcomp_hom : HomotopyCategory.homMk f' ≫ HomotopyCategory.homMk (d' l) =
            HomotopyCategory.homMk (p' l) := by
          rw [← HomotopyCategory.homMk_comp_homMk (τd' l).some, ← Category.assoc,
            HomotopyCategory.homMk_comp_homMk τu, HomotopyCategory.homMk_comp_homMk τl]
        obtain ⟨τf'⟩ := nonempty_compStruct_iff.2 hcomp_hom
        exact (isCocartesianEdge_iff_of_compStruct τf' hf'.2).2 (hp' l).2
    obtain ⟨g, hg_inv, hg_over, hg_comp, hg_uniq⟩ := hd'_sum.exists_invStruct hs.2.1 (hd j)
    have hu_eq := hg_uniq u (fun l ↦ ⟨(τd' l).some⟩)
    have hu_inv : Nonempty u.InvStruct := by
      rw [← HigherToposTheory.isIso_homMk_iff_nonempty_invStruct]
      have hgu : HomotopyCategory.homMk g = HomotopyCategory.homMk u := by
        have := HomotopyCategory.homMk_comp_homMk hu_eq.some
        simpa [HomotopyCategory.homMk_id] using this
      rw [← hgu]
      exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct g).2 hg_inv
    refine ⟨f, hf_over, (isCocartesianEdge_iff_of_compStruct τu hf'.2).1 ?_⟩
    exact (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct s _
        ⟨hu_inv.some.ofEq (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm⟩)
  choose f hf using hex
  exact ⟨P, f, hP_over, hf⟩

/-- In an ∞-operad `s : C ⟶ N(Fin∗)`, a family of edges `g j` starting at `x` over an inert
partition `k j : N ⟶ K j` exhibits `x` as an `s`-relative product if and only if every `g j` is
inert. -/
theorem isRelativeProduct_iff_forall_isInertEdge {s : C ⟶ FinitePointed.nerve.{u}}
    (hs : IsInfinityOperad s) {J : Type u} {N : FinitePointed.{u}} {K : J → FinitePointed.{u}}
    {k : ∀ j, N ⟶ K j} (hk : FinitePointed.IsInertPartition k) {x : C _⦋0⦌}
    (hx : s.app (op ⦋0⦌) x = ComposableArrows.mk₀ N) {g : J → ((Δ[1] : SSet.{u}) ⟶ C)}
    (hsrc : ∀ j, stdSimplex.δ 1 ≫ g j = SSet.const x)
    (hover : ∀ j, g j ≫ s = nerveEdge (k j)) :
    IsRelativeProduct s x g ↔ ∀ j, IsInertEdge s (g j) := by
  have : InnerFibration s := (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 ‹_›
  -- Equivalence `α` of ordinary elements from the inert partition `hk`.
  have key (t : Σ j, ULift.{u} (Fin (K j).arity)) : ∃ m, (k t.1).toFun (some m) = some t.2 := by
    obtain ⟨a, ha, -⟩ := hk.1 t.1 t.2
    cases a with
    | none => exact absurd ((k t.1).map_point.symm.trans ha) (Option.some_ne_none _).symm
    | some m => exact ⟨m, ha⟩
  choose α0 hα0 using key
  let α : (Σ j, ULift.{u} (Fin (K j).arity)) ≃ ULift.{u} (Fin N.arity) :=
    Equiv.ofBijective α0 ⟨fun a b hab ↦ by
      obtain ⟨j, i⟩ := a
      obtain ⟨j', i'⟩ := b
      obtain rfl : j = j' := (hk.2 (α0 ⟨j, i⟩)).unique
        ((hα0 ⟨j, i⟩).trans_ne (Option.some_ne_none _))
        (by rw [hab]; exact (hα0 ⟨j', i'⟩).trans_ne (Option.some_ne_none _))
      have h₁ := (hα0 ⟨j, i⟩).symm.trans (hab ▸ hα0 ⟨j, i'⟩)
      rw [show i = i' from Option.some.inj h₁], fun m ↦ by
      obtain ⟨j, hj, -⟩ := hk.2 m
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hj
      exact ⟨⟨j, i⟩, Option.some.inj ((hk.1 j i).unique (hα0 ⟨j, i⟩) hi)⟩⟩
  have hα (t : Σ j, ULift.{u} (Fin (K j).arity)) : (k t.1).toFun (some (α t)) = some t.2 := hα0 t
  constructor
  · intro hProd
    let y (j : J) : C _⦋0⦌ := C.δ 0 (SSet.yonedaEquiv (g j))
    let e (j : J) : Edge x (y j) :=
      Edge.mk (SSet.yonedaEquiv (g j))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hsrc j, SSet.yonedaEquiv_const]) rfl
    have he_eq (j : J) : SSet.yonedaEquiv.symm (e j).edge = g j := Equiv.symm_apply_apply _ _
    have he_over (j : J) : EdgeOver s (e j) (k j) :=
      (symm_edge_comp_eq_nerveEdge_iff (e j) (k j)).1 (by rw [he_eq j]; exact hover j)
    have hy (j : J) : s.app (op ⦋0⦌) (y j) = ComposableArrows.mk₀ (K j) := (he_over j).target
    obtain ⟨c, hc₀, hcg, hcLim⟩ := hProd
    have hMP_x := (isRelativeLimitDiagram_iff_isMappingSpaceProduct (p := s) (e := e) hc₀
      (fun j ↦ (hcg j).trans (he_eq j).symm) he_over hx).1 hcLim
    -- Construct the inert source `P` with inert edges `f j : P ⟶ y j` over `k j`.
    obtain ⟨P, f, hP_over, hf⟩ := exists_inertPartition_source hs hk hy
    have hMP_P (z : C _⦋0⦌) (M : FinitePointed.{u}) (m : M ⟶ N)
        (hz : s.app (op ⦋0⦌) z = ComposableArrows.mk₀ M) :
        IsMappingSpaceProduct s k m z P y f :=
      isMappingSpaceProduct_of_isInert hs.1 hs.2.1 α hk.1 hα hf hP_over m hz
    -- Compare `x` and `P` over `𝟙 N` via `IsMappingSpaceProduct`.
    have Px := hMP_x P N (𝟙 N) hP_over
    have xP := hMP_P x N (𝟙 N) hx
    obtain ⟨u, hu_over, hu_comp⟩ := xP.exists_edge e (fun j ↦ by simpa using he_over j)
    obtain ⟨v, hv_over, hv_comp⟩ := Px.exists_edge f (fun j ↦ by simpa using (hf j).1)
    have huv : HomotopyCategory.homMk u ≫ HomotopyCategory.homMk v = 𝟙 _ := by
      obtain ⟨w, ⟨τ⟩⟩ := exists_compStruct u v
      have hw := hu_over.comp τ hv_over
      rw [Category.id_comp] at hw
      rw [HomotopyCategory.homMk_comp_homMk τ, ← HomotopyCategory.homMk_id]
      refine (hMP_x x N (𝟙 N) hx).homMk_eq hw (EdgeOver.id hx) fun j ↦ ?_
      rw [← HomotopyCategory.homMk_comp_homMk τ, Category.assoc,
        nonempty_compStruct_iff.1 (hv_comp j), nonempty_compStruct_iff.1 (hu_comp j),
        HomotopyCategory.homMk_id, Category.id_comp]
    have hvu : HomotopyCategory.homMk v ≫ HomotopyCategory.homMk u = 𝟙 _ := by
      obtain ⟨w, ⟨τ⟩⟩ := exists_compStruct v u
      have hw := hv_over.comp τ hu_over
      rw [Category.id_comp] at hw
      rw [HomotopyCategory.homMk_comp_homMk τ, ← HomotopyCategory.homMk_id]
      refine (hMP_P P N (𝟙 N) hP_over).homMk_eq hw (EdgeOver.id hP_over) fun j ↦ ?_
      rw [← HomotopyCategory.homMk_comp_homMk τ, Category.assoc,
        nonempty_compStruct_iff.1 (hu_comp j), nonempty_compStruct_iff.1 (hv_comp j),
        HomotopyCategory.homMk_id, Category.id_comp]
    have hu_iso : IsIso (HomotopyCategory.homMk u) := ⟨HomotopyCategory.homMk v, huv, hvu⟩
    have hu_cocart : IsCocartesianEdge s (SSet.yonedaEquiv.symm u.edge) :=
      isCocartesianEdge_of_isIso_homMk s u
    intro j
    refine ⟨⟨N, K j, k j, hover j, hk.1 j⟩, ?_⟩
    rw [← he_eq j]
    exact (isCocartesianEdge_iff_of_compStruct (hu_comp j).some hu_cocart).1 (hf j).2
  · intro hg
    obtain ⟨c, ⟨hc₀, hcg⟩, -⟩ := existsUnique_discreteCone x g hsrc
    refine (isRelativeProduct_iff hc₀ hcg).2 ?_
    exact Operad.isRelativeLimitDiagram_of_isInertEdge hs.1 hs.2.1 α hα hx hc₀
      (fun j ↦ by rw [hcg j]; exact hg j) (fun j ↦ by rw [hcg j]; exact hover j)

/-- A square in an ∞-operad `r : O ⟶ N(Fin∗)` whose top and bottom edges are inert over an inert
morphism `β_bar : N ⟶ K` and whose left and right edges are equivalence edges over `𝟙 N` and `𝟙 K`
is an `r`-limit diagram. -/
theorem inertSquare_base_isRelativeLimitDiagram (hr : IsInfinityOperad r)
    {N K : FinitePointed.{u}} {β_bar : N ⟶ K} (hβ : FinitePointed.IsInert β_bar)
    (σ_O : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O)
    (htop : IsInertEdge r (squareTopEdge σ_O)) (htop_over : squareTopEdge σ_O ≫ r = nerveEdge β_bar)
    (hbot : IsInertEdge r (squareBottomEdge σ_O)) (hbot_over : squareBottomEdge σ_O ≫ r = nerveEdge β_bar)
    (hleft : IsEquivalenceEdge (squareLeftEdge σ_O))
    (hleft_over : squareLeftEdge σ_O ≫ r = nerveEdge (𝟙 N)) :
    IsRelativeLimitDiagram r (horn22LeftConeIsoSquare.hom ≫ σ_O) := by
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  let x : O _⦋0⦌ := O.δ 1 (SSet.yonedaEquiv (squareTopEdge σ_O))
  let y' : O _⦋0⦌ := O.δ 0 (SSet.yonedaEquiv (squareLeftEdge σ_O))
  have hx : stdSimplex.δ 1 ≫ squareTopEdge σ_O = SSet.const x := δ_one_eq_const_δ_one _
  have hy' : stdSimplex.δ 0 ≫ squareLeftEdge σ_O = SSet.const y' := δ_zero_eq_const_δ_zero _
  have hx_over : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ N := nerveEdge_δ_one_app htop_over
  have hy'_over : r.app (op ⦋0⦌) y' = ComposableArrows.mk₀ N := nerveEdge_δ_zero_app hleft_over
  have hbot_src : stdSimplex.δ 1 ≫ squareBottomEdge σ_O = SSet.const y' :=
    (δ_one_squareBottom_eq_δ_zero_squareLeft σ_O).trans hy'
  let A := {i : ULift.{u} (Fin N.arity) // β_bar.toFun (some i) = none}
  choose z di hdi using fun i : A ↦ hr.1 N _ (FinitePointed.ρ N i.1)
    (FinitePointed.isInert_ρ N i.1) y' hy'_over
  let d : Option A → ((Δ[1] : SSet.{u}) ⟶ O) := fun o ↦
    match o with
    | none => squareBottomEdge σ_O
    | some i => SSet.yonedaEquiv.symm (di i).edge
  have hd_src (o : Option A) : stdSimplex.δ 1 ≫ d o = SSet.const y' := by
    cases o with
    | none => exact hbot_src
    | some i => rw [(di i).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hd_over (o : Option A) : d o ≫ r = nerveEdge (inertComplement β_bar o) := by
    cases o with
    | none => exact hbot_over
    | some i => exact (symm_edge_comp_eq_nerveEdge_iff (di i) _).2 (hdi i).1
  have hd_inert (o : Option A) : IsInertEdge r (d o) := by
    cases o with
    | none => exact hbot
    | some i => exact ⟨⟨N, FinitePointed.obj 1, FinitePointed.ρ N i.1, hd_over (some i),
        FinitePointed.isInert_ρ N i.1⟩, (hdi i).2⟩
  have hd_prod : IsRelativeProduct r y' d :=
    (isRelativeProduct_iff_forall_isInertEdge hr (isInertPartition_inertComplement hβ)
      hy'_over hd_src hd_over).2 hd_inert
  -- Form composites `g (some i)` of `squareLeftEdge σ_O` and `d (some i)`.
  let leftE : Edge x y' := Edge.mk (SSet.yonedaEquiv (squareLeftEdge σ_O))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, δ_one_squareLeft_eq_δ_one_squareTop, hx,
        SSet.yonedaEquiv_const]) rfl
  have hleftE_eq : SSet.yonedaEquiv.symm leftE.edge = squareLeftEdge σ_O := Equiv.symm_apply_apply _ _
  have hleftE_over : EdgeOver r leftE (𝟙 N) :=
    (symm_edge_comp_eq_nerveEdge_iff leftE _).1 (by rw [hleftE_eq]; exact hleft_over)
  have hleft_cocart : IsCocartesianEdge r (squareLeftEdge σ_O) := by
    rw [← hleftE_eq]
    have : IsIso (HomotopyCategory.homMk leftE) := (isEquivalenceEdge_edge_iff leftE).1
      (by rwa [hleftE_eq])
    exact isCocartesianEdge_of_isIso_homMk r leftE
  choose gi τgi using fun i : A ↦ exists_compStruct leftE (di i)
  let g : Option A → ((Δ[1] : SSet.{u}) ⟶ O) := fun o ↦
    match o with
    | none => squareTopEdge σ_O
    | some i => SSet.yonedaEquiv.symm (gi i).edge
  have hg_src (o : Option A) : stdSimplex.δ 1 ≫ g o = SSet.const x := by
    cases o with
    | none => exact hx
    | some i => rw [(gi i).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hg_over (o : Option A) : g o ≫ r = nerveEdge (inertComplement β_bar o) := by
    cases o with
    | none => exact htop_over
    | some i =>
      dsimp only [inertComplementObj, inertComplement]
      refine (symm_edge_comp_eq_nerveEdge_iff (gi i) _).2 ?_
      simpa [Category.id_comp] using hleftE_over.comp (τgi i).some (hdi i).1
  have hg_inert (o : Option A) : IsInertEdge r (g o) := by
    cases o with
    | none => exact htop
    | some i =>
      refine ⟨⟨N, FinitePointed.obj 1, FinitePointed.ρ N i.1, hg_over (some i),
        FinitePointed.isInert_ρ N i.1⟩, ?_⟩
      exact (isCocartesianEdge_iff_of_compStruct (τgi i).some
        (hleftE_eq.symm ▸ hleft_cocart)).1 (hdi i).2
  rw [isRelativeLimitDiagram_square_iff (d := d) (g := g) σ_O hx hy' rfl hd_prod rfl fun i ↦ ?_]
  · exact (isRelativeProduct_iff_forall_isInertEdge hr
      (isInertPartition_inertComplement hβ) hx_over hg_src hg_over).2 hg_inert
  · rw [← hleftE_eq]
    exact isCompositeTriangle_of_compStruct (τgi i).some

private lemma stdSimplex_δ1_δ1 :
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
  (stdSimplex.δ_comp_δ (i := 1) (j := 1) (by decide)).symm

private lemma stdSimplex_δ0_δ1 :
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
  (stdSimplex.δ_comp_δ (i := 0) (j := 0) (by decide)).symm

private lemma stdSimplex_δ1_δ0 :
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
  (stdSimplex.δ_comp_δ (i := 0) (j := 1) (by decide)).symm

/-- **Higher Algebra, Lemma 3.4.1.12 (Part 1).** Let `q : C ⟶ O` be a fibration of ∞-operads and
let `σ : Δ[1] ⊗ Δ[1] ⟶ C` be a square whose image in `O` has inert top/bottom edges over an inert
morphism `β_bar : N ⟶ K` and equivalence left/right edges over `𝟙 N` and `𝟙 K`, and whose bottom
edge `squareBottomEdge σ` is inert in `C`. Then `σ` is a `q`-limit diagram if and only if
`squareTopEdge σ` is inert and for every `i` with `β_bar(i) = ∗`, the composite of
`squareLeftEdge σ` with an inert lift of `ρ N i` is inert. -/
theorem inertSquare_isRelativeLimitDiagram_iff (hr : IsInfinityOperad r)
    (hs : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    {N K : FinitePointed.{u}} {β_bar : N ⟶ K} (hβ : FinitePointed.IsInert β_bar)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (htop_O : IsInertEdge r (squareTopEdge (σ ≫ q)))
    (htop_over : squareTopEdge (σ ≫ q) ≫ r = nerveEdge β_bar)
    (hbot : IsInertEdge (q ≫ r) (squareBottomEdge σ))
    (hbot_over : squareBottomEdge σ ≫ q ≫ r = nerveEdge β_bar)
    (hleft_O : IsEquivalenceEdge (squareLeftEdge (σ ≫ q)))
    (hleft_over : squareLeftEdge (σ ≫ q) ≫ r = nerveEdge (𝟙 N)) :
    IsRelativeLimitDiagram q (horn22LeftConeIsoSquare.hom ≫ σ) ↔
      IsInertEdge (q ≫ r) (squareTopEdge σ) ∧
      ∀ (i : ULift.{u} (Fin N.arity)), β_bar.toFun (some i) = none →
        ∀ (d c : (Δ[1] : SSet.{u}) ⟶ C),
          stdSimplex.δ 1 ≫ d = stdSimplex.δ 0 ≫ squareLeftEdge σ →
          IsInertEdge (q ≫ r) d → d ≫ q ≫ r = nerveEdge (FinitePointed.ρ N i) →
          IsCompositeTriangle (squareLeftEdge σ) d c → IsInertEdge (q ≫ r) c := by
  have : InnerFibration q :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have : InnerFibration (q ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory (q ≫ r)).2 ‹_›
  have hbot_O : IsInertEdge r (squareBottomEdge (σ ≫ q)) := by
    have := hq.1.2 (squareBottomEdge σ) hbot
    simpa only [squareBottomEdge, Category.assoc] using this
  have hbot_O_over : squareBottomEdge (σ ≫ q) ≫ r = nerveEdge β_bar := by
    simpa only [squareBottomEdge, Category.assoc] using hbot_over
  have hbaseLim : IsRelativeLimitDiagram r ((horn22LeftConeIsoSquare.hom ≫ σ) ≫ q) := by
    have h := inertSquare_base_isRelativeLimitDiagram hr hβ (σ ≫ q) htop_O htop_over hbot_O
      hbot_O_over hleft_O hleft_over
    convert h using 1
    exact Category.assoc _ _ _
  rw [isRelativeLimitDiagram_iff_comp q r hbaseLim]
  let x : C _⦋0⦌ := C.δ 1 (SSet.yonedaEquiv (squareTopEdge σ))
  let y' : C _⦋0⦌ := C.δ 0 (SSet.yonedaEquiv (squareLeftEdge σ))
  have hx : stdSimplex.δ 1 ≫ squareTopEdge σ = SSet.const x := δ_one_eq_const_δ_one _
  have hy' : stdSimplex.δ 0 ≫ squareLeftEdge σ = SSet.const y' := δ_zero_eq_const_δ_zero _
  have htop_over' : squareTopEdge σ ≫ q ≫ r = nerveEdge β_bar := by
    simpa only [squareTopEdge, Category.assoc] using htop_over
  have hleft_over' : squareLeftEdge σ ≫ q ≫ r = nerveEdge (𝟙 N) := by
    simpa only [squareLeftEdge, Category.assoc] using hleft_over
  have hx_over : (q ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ N := nerveEdge_δ_one_app htop_over'
  have hy'_over : (q ≫ r).app (op ⦋0⦌) y' = ComposableArrows.mk₀ N := nerveEdge_δ_zero_app hleft_over'
  have hbot_src : stdSimplex.δ 1 ≫ squareBottomEdge σ = SSet.const y' :=
    (δ_one_squareBottom_eq_δ_zero_squareLeft σ).trans hy'
  let A := {i : ULift.{u} (Fin N.arity) // β_bar.toFun (some i) = none}
  choose z di hdi using fun i : A ↦ hs.1 N _ (FinitePointed.ρ N i.1)
    (FinitePointed.isInert_ρ N i.1) y' hy'_over
  let d : Option A → ((Δ[1] : SSet.{u}) ⟶ C) := fun o ↦
    match o with
    | none => squareBottomEdge σ
    | some i => SSet.yonedaEquiv.symm (di i).edge
  have hd_src (o : Option A) : stdSimplex.δ 1 ≫ d o = SSet.const y' := by
    cases o with
    | none => exact hbot_src
    | some i => rw [(di i).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hd_over (o : Option A) : d o ≫ q ≫ r = nerveEdge (inertComplement β_bar o) := by
    cases o with
    | none => exact hbot_over
    | some i => exact (symm_edge_comp_eq_nerveEdge_iff (di i) _).2 (hdi i).1
  have hd_inert (o : Option A) : IsInertEdge (q ≫ r) (d o) := by
    cases o with
    | none => exact hbot
    | some i => exact ⟨⟨N, FinitePointed.obj 1, FinitePointed.ρ N i.1, hd_over (some i),
        FinitePointed.isInert_ρ N i.1⟩, (hdi i).2⟩
  have hd_prod : IsRelativeProduct (q ≫ r) y' d :=
    (isRelativeProduct_iff_forall_isInertEdge hs (isInertPartition_inertComplement hβ)
      hy'_over hd_src hd_over).2 hd_inert
  let leftE : Edge x y' := Edge.mk (SSet.yonedaEquiv (squareLeftEdge σ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, δ_one_squareLeft_eq_δ_one_squareTop, hx,
        SSet.yonedaEquiv_const]) rfl
  have hleftE_eq : SSet.yonedaEquiv.symm leftE.edge = squareLeftEdge σ := Equiv.symm_apply_apply _ _
  have hleftE_over : EdgeOver (q ≫ r) leftE (𝟙 N) :=
    (symm_edge_comp_eq_nerveEdge_iff leftE _).1 (by rw [hleftE_eq]; exact hleft_over')
  choose gi τgi using fun i : A ↦ exists_compStruct leftE (di i)
  let g : Option A → ((Δ[1] : SSet.{u}) ⟶ C) := fun o ↦
    match o with
    | none => squareTopEdge σ
    | some i => SSet.yonedaEquiv.symm (gi i).edge
  have hg_src (o : Option A) : stdSimplex.δ 1 ≫ g o = SSet.const x := by
    cases o with
    | none => exact hx
    | some i => rw [(gi i).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hg_over (o : Option A) : g o ≫ q ≫ r = nerveEdge (inertComplement β_bar o) := by
    cases o with
    | none => exact htop_over'
    | some i =>
      dsimp only [inertComplementObj, inertComplement]
      refine (symm_edge_comp_eq_nerveEdge_iff (gi i) _).2 ?_
      simpa [Category.id_comp] using hleftE_over.comp (τgi i).some (hdi i).1
  rw [isRelativeLimitDiagram_square_iff (d := d) (g := g) σ hx hy' rfl hd_prod rfl (fun i ↦ by
    rw [← hleftE_eq]; exact isCompositeTriangle_of_compStruct (τgi i).some)]
  rw [isRelativeProduct_iff_forall_isInertEdge hs
    (isInertPartition_inertComplement hβ) hx_over hg_src hg_over]
  constructor
  · intro hg
    refine ⟨hg none, fun i hi d0 c0 hd0_src hd0_inert hd0_over hcomp ↦ ?_⟩
    -- Compare the inert lift `d0` with our chosen inert lift `di ⟨i, hi⟩`: they differ by an
    -- invertible edge `k`, so `c0` differs from `gi ⟨i, hi⟩` by `k`, hence is inert.
    let w0 : C _⦋0⦌ := C.δ 0 (SSet.yonedaEquiv d0)
    let d0E : Edge y' w0 := Edge.mk (SSet.yonedaEquiv d0)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd0_src, hy', SSet.yonedaEquiv_const]) rfl
    have hd0E_eq : SSet.yonedaEquiv.symm d0E.edge = d0 := Equiv.symm_apply_apply _ _
    have hd0E_lift : IsCocartesianLift (q ≫ r) d0E (FinitePointed.ρ N i) :=
      ⟨(symm_edge_comp_eq_nerveEdge_iff d0E _).1 (by rw [hd0E_eq]; exact hd0_over),
        by rw [hd0E_eq]; exact hd0_inert.2⟩
    obtain ⟨k, hk_inv, ⟨τk⟩, _⟩ := (hdi ⟨i, hi⟩).exists_invStruct hd0E_lift
    -- Build a composite triangle `gi ⟨i, hi⟩ ≫ k ≃ c0`.
    obtain ⟨s2, hs2, hs0, hs1⟩ := hcomp
    let c0E : Edge x w0 := Edge.mk (SSet.yonedaEquiv c0)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← hs1, ← Category.assoc, stdSimplex_δ1_δ1,
          Category.assoc, hs2, ← hleftE_eq, leftE.δ_one_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← hs1, ← Category.assoc, stdSimplex_δ0_δ1,
          Category.assoc, hs0, stdSimplex.yonedaEquiv_δ_comp])
    have hc0E_eq : SSet.yonedaEquiv.symm c0E.edge = c0 := Equiv.symm_apply_apply _ _
    have hcomp_c0 : Edge.CompStruct leftE d0E c0E :=
      Edge.CompStruct.mk (SSet.yonedaEquiv s2)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hs2, ← hleftE_eq, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hs0, ← hd0E_eq, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hs1, ← hc0E_eq, Equiv.apply_symm_apply])
    have hhom : HomotopyCategory.homMk (gi ⟨i, hi⟩) ≫ HomotopyCategory.homMk k =
        HomotopyCategory.homMk c0E := by
      rw [← HomotopyCategory.homMk_comp_homMk (τgi ⟨i, hi⟩).some, Category.assoc,
        HomotopyCategory.homMk_comp_homMk τk, HomotopyCategory.homMk_comp_homMk hcomp_c0]
    obtain ⟨τc⟩ := nonempty_compStruct_iff.2 hhom
    have : IsIso (HomotopyCategory.homMk k) :=
      (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 hk_inv
    have hk_cocart : IsCocartesianEdge (q ≫ r) (SSet.yonedaEquiv.symm k.edge) :=
      isCocartesianEdge_of_isIso_homMk (q ≫ r) k
    have hc0_cocart : IsCocartesianEdge (q ≫ r) c0 := by
      rw [← hc0E_eq]
      exact (isCocartesianEdge_iff_of_compStruct τc (hg (some ⟨i, hi⟩)).2).1 hk_cocart
    have hc0_over : c0 ≫ q ≫ r = nerveEdge (FinitePointed.ρ N i) := by
      rw [← hc0E_eq]
      refine (symm_edge_comp_eq_nerveEdge_iff c0E _).2 ?_
      simpa [Category.id_comp] using hleftE_over.comp hcomp_c0 hd0E_lift.1
    exact ⟨⟨N, FinitePointed.obj 1, FinitePointed.ρ N i, hc0_over,
      FinitePointed.isInert_ρ N i⟩, hc0_cocart⟩
  · rintro ⟨htop, hcomp⟩ (_ | i)
    · exact htop
    · exact hcomp i.1 i.2 (d (some i)) (g (some i)) (by rw [hd_src (some i), hy']) (hd_inert (some i))
        (hd_over (some i)) (by rw [← hleftE_eq]; exact isCompositeTriangle_of_compStruct (τgi i).some)

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by omega

private theorem exists_relLim_edge {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {D : SSet.{u}} (dD : D ⟶ O)
    (v₀ v₁ : (simplicialOvercategory dD) _⦋0⦌)
    (hImg : (simplicialOvercategoryPostcomp dD r).app (op ⦋0⦌) v₀ =
      (simplicialOvercategoryPostcomp dD r).app (op ⦋0⦌) v₁)
    (hlim₁ : IsRelativeLimitDiagram r (simplicialOvercategoryVertexEquiv dD v₁).val) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory dD,
      stdSimplex.δ 1 ≫ e = SSet.const v₀ ∧ stdSimplex.δ 0 ≫ e = SSet.const v₁ ∧
      e ≫ simplicialOvercategoryPostcomp dD r =
        SSet.const ((simplicialOvercategoryPostcomp dD r).app (op ⦋0⦌) v₁) := by
  let pPost := simplicialOvercategoryPostcomp dD r
  let vB := pPost.app (op ⦋0⦌) v₁
  let a : (∂Δ[1] : SSet.{u}) ⟶ simplicialOvercategory dD :=
    { app := fun n ↦ TypeCat.ofHom fun ⟨s, hs⟩ ↦
        if stdSimplex.asOrderHom s 0 = 0 then
          (simplicialOvercategory dD).map (SimplexCategory.const n.unop ⦋0⦌ 0).op v₀
        else
          (simplicialOvercategory dD).map (SimplexCategory.const n.unop ⦋0⦌ 0).op v₁
      naturality := fun n m g ↦ ConcreteCategory.hom_ext _ _ fun ⟨s, hs⟩ ↦ by
        have hconst : ∀ i : Fin (n.unop.len + 1),
            stdSimplex.asOrderHom s i = stdSimplex.asOrderHom s 0 := by
          intro i
          by_contra hne
          apply hs
          intro y
          rcases fin2_cases (stdSimplex.asOrderHom s 0) with h0 | h0 <;>
            rcases fin2_cases (stdSimplex.asOrderHom s i) with hi | hi <;>
            rcases fin2_cases y with hy | hy
          · exact absurd (hi.trans h0.symm) hne
          · exact absurd (hi.trans h0.symm) hne
          · exact ⟨0, h0.trans hy.symm⟩
          · exact ⟨i, hi.trans hy.symm⟩
          · exact ⟨i, hi.trans hy.symm⟩
          · exact ⟨0, h0.trans hy.symm⟩
          · exact absurd (hi.trans h0.symm) hne
          · exact absurd (hi.trans h0.symm) hne
        have hgf : stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map g s) 0 =
            stdSimplex.asOrderHom s 0 := hconst (g.unop.toOrderHom 0)
        simp only [ConcreteCategory.comp_apply]
        change (if stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map g s) 0 = 0 then _ else _) =
          (simplicialOvercategory dD).map g (if stdSimplex.asOrderHom s 0 = 0 then _ else _)
        rw [hgf]
        split_ifs <;>
        · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          exact congrArg (fun k ↦ (simplicialOvercategory dD).map k _) (Subsingleton.elim _ _) }
  have ha0 : a.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryFirstVertex.{u} 0) = v₀ := by
    change (if stdSimplex.asOrderHom
        ((LeanFormalizations.Quasicategories.boundaryFirstVertex.{u} 0).1) 0 = 0 then
        (simplicialOvercategory dD).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v₀ else
        (simplicialOvercategory dD).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v₁) = v₀
    have h0 : stdSimplex.asOrderHom
        ((LeanFormalizations.Quasicategories.boundaryFirstVertex.{u} 0).1) 0 = 0 := rfl
    rw [ite_eq_left h0,
      show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id]; rfl
  have ha1 : a.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex.{u} 0) = v₁ := by
    change (if stdSimplex.asOrderHom
        ((LeanFormalizations.Quasicategories.boundaryLastVertex.{u} 0).1) 0 = 0 then
        (simplicialOvercategory dD).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v₀ else
        (simplicialOvercategory dD).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v₁) = v₁
    have h1 : stdSimplex.asOrderHom
        ((LeanFormalizations.Quasicategories.boundaryLastVertex.{u} 0).1) 0 = 1 := rfl
    rw [ite_eq_right (fun h ↦ absurd (h1.symm.trans h) (by decide)),
      show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id]; rfl
  have ha_comm : a ≫ pPost = (boundary 1).ι ≫ SSet.const vB := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun ⟨s, hs⟩ ↦ ?_)
    change pPost.app n (if stdSimplex.asOrderHom s 0 = 0 then
      (simplicialOvercategory dD).map (SimplexCategory.const n.unop ⦋0⦌ 0).op v₀ else
      (simplicialOvercategory dD).map (SimplexCategory.const n.unop ⦋0⦌ 0).op v₁) =
      (SSet.const vB).app n s
    split_ifs
    · have hnat := ConcreteCategory.congr_hom
        (pPost.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) v₀
      simp only [ConcreteCategory.comp_apply] at hnat
      exact hnat.trans (by change _ = (simplicialOvercategory (dD ≫ r)).map _ vB; exact congrArg _ hImg)
    · have hnat := ConcreteCategory.congr_hom
        (pPost.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) v₁
      simp only [ConcreteCategory.comp_apply] at hnat
      exact hnat
  obtain ⟨e, he_bnd, he_post⟩ :=
    exists_boundary_lift_of_relativeLimit r dD 0 a (SSet.const vB) ha_comm (by rw [ha1]; exact hlim₁)
  refine ⟨e, ?_, ?_, he_post⟩
  · have hδ1 : stdSimplex.δ (1 : Fin 2) =
        SSet.const (LeanFormalizations.Quasicategories.boundaryFirstVertex 0) ≫
          (boundary 1).ι := by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp]; rfl
    rw [hδ1, Category.assoc, he_bnd, SSet.const_comp, ha0]
  · have hδ0 : stdSimplex.δ (0 : Fin 2) =
        SSet.const (LeanFormalizations.Quasicategories.boundaryLastVertex 0) ≫
          (boundary 1).ι := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]; rfl
    rw [hδ0, Category.assoc, he_bnd, SSet.const_comp, ha1]

private lemma boundary2_factor (n : SimplexCategoryᵒᵖ) (s : (∂Δ[2] : SSet.{u}).obj n) :
    ∃ (i : Fin 3) (f : n.unop ⟶ ⦋1⦌), s.1 = stdSimplex.objEquiv.symm (f ≫ SimplexCategory.δ i) := by
  have hns : ¬ Function.Surjective (stdSimplex.asOrderHom s.1) := s.2
  rw [Function.Surjective, not_forall] at hns
  obtain ⟨i, hi⟩ := hns
  have hle : ∀ k : Fin (n.unop.len + 1), stdSimplex.asOrderHom s.1 k ≠ i := fun k hk ↦ hi ⟨k, hk⟩
  let f0 : Fin (n.unop.len + 1) → Fin 2 := fun k ↦
    if h : (stdSimplex.asOrderHom s.1 k).val < i.val then
      ⟨(stdSimplex.asOrderHom s.1 k).val, by omega⟩
    else
      ⟨(stdSimplex.asOrderHom s.1 k).val - 1, by
        have hne : (stdSimplex.asOrderHom s.1 k).val ≠ i.val := fun heq ↦ hle k (Fin.ext heq)
        have hlt := (stdSimplex.asOrderHom s.1 k).isLt
        omega⟩
  have hf0_mono : Monotone f0 := by
    intro a b hab
    have hm : (stdSimplex.asOrderHom s.1 a).val ≤ (stdSimplex.asOrderHom s.1 b).val :=
      (stdSimplex.asOrderHom s.1).monotone hab
    change (f0 a).val ≤ (f0 b).val
    dsimp only [f0]
    split_ifs with h1 h2 h2
    · exact hm
    · have hne : (stdSimplex.asOrderHom s.1 b).val ≠ i.val := fun heq ↦ hle b (Fin.ext heq)
      dsimp only; omega
    · omega
    · dsimp only; omega
  refine ⟨i, SimplexCategory.Hom.mk ⟨f0, hf0_mono⟩, ?_⟩
  apply stdSimplex.objEquiv.injective
  ext k
  change (stdSimplex.asOrderHom s.1 k).val = (i.succAbove (f0 k)).val
  have hne : (stdSimplex.asOrderHom s.1 k).val ≠ i.val := fun heq ↦ hle k (Fin.ext heq)
  dsimp only [f0]
  by_cases h1 : (stdSimplex.asOrderHom s.1 k).val < i.val
  · rw [dite_eq_left h1]
    have hlt : (⟨(stdSimplex.asOrderHom s.1 k).val, by omega⟩ : Fin 2).castSucc < i := h1
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
  · rw [dite_eq_right h1]
    have hge : i ≤ (⟨(stdSimplex.asOrderHom s.1 k).val - 1, by
        have := (stdSimplex.asOrderHom s.1 k).isLt; omega⟩ : Fin 2).castSucc := by
      change i.val ≤ (stdSimplex.asOrderHom s.1 k).val - 1; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hge]
    change (stdSimplex.asOrderHom s.1 k).val = (stdSimplex.asOrderHom s.1 k).val - 1 + 1
    omega

private lemma const_of_δ_comp_eq_δ {n : SimplexCategory} {f₁ f₂ : n ⟶ ⦋1⦌}
    {i j : Fin 3} (hij : i < j) (heq : f₁ ≫ SimplexCategory.δ i = f₂ ≫ SimplexCategory.δ j) :
    (i = 0 ∧ j = 1 ∧ f₁ = SimplexCategory.const n ⦋1⦌ 1 ∧ f₂ = SimplexCategory.const n ⦋1⦌ 1) ∨
    (i = 0 ∧ j = 2 ∧ f₁ = SimplexCategory.const n ⦋1⦌ 0 ∧ f₂ = SimplexCategory.const n ⦋1⦌ 1) ∨
    (i = 1 ∧ j = 2 ∧ f₁ = SimplexCategory.const n ⦋1⦌ 0 ∧ f₂ = SimplexCategory.const n ⦋1⦌ 0) := by
  have hval (k : Fin (n.len + 1)) :
      i.succAbove (f₁.toOrderHom k) = j.succAbove (f₂.toOrderHom k) :=
    congrArg (fun g : n ⟶ ⦋2⦌ ↦ g.toOrderHom k) heq
  have h3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases h3 i with rfl | rfl | rfl <;> rcases h3 j with rfl | rfl | rfl
  · exact absurd hij (by decide)
  · left; refine ⟨rfl, rfl, ?_, ?_⟩
    · ext k; have hk := hval k
      rcases fin2_cases (f₁.toOrderHom k) with h1 | h1 <;>
        rcases fin2_cases (f₂.toOrderHom k) with h2 | h2 <;>
        rw [h1, h2] at hk
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact congrArg Fin.val h1
    · ext k; have hk := hval k
      rcases fin2_cases (f₁.toOrderHom k) with h1 | h1 <;>
        rcases fin2_cases (f₂.toOrderHom k) with h2 | h2 <;>
        rw [h1, h2] at hk
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact congrArg Fin.val h2
  · right; left; refine ⟨rfl, rfl, ?_, ?_⟩
    · ext k; have hk := hval k
      rcases fin2_cases (f₁.toOrderHom k) with h1 | h1 <;>
        rcases fin2_cases (f₂.toOrderHom k) with h2 | h2 <;>
        rw [h1, h2] at hk
      · exact absurd hk (by decide)
      · exact congrArg Fin.val h1
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
    · ext k; have hk := hval k
      rcases fin2_cases (f₁.toOrderHom k) with h1 | h1 <;>
        rcases fin2_cases (f₂.toOrderHom k) with h2 | h2 <;>
        rw [h1, h2] at hk
      · exact absurd hk (by decide)
      · exact congrArg Fin.val h2
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · right; right; refine ⟨rfl, rfl, ?_, ?_⟩
    · ext k; have hk := hval k
      rcases fin2_cases (f₁.toOrderHom k) with h1 | h1 <;>
        rcases fin2_cases (f₂.toOrderHom k) with h2 | h2 <;>
        rw [h1, h2] at hk
      · exact congrArg Fin.val h1
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
    · ext k; have hk := hval k
      rcases fin2_cases (f₁.toOrderHom k) with h1 | h1 <;>
        rcases fin2_cases (f₂.toOrderHom k) with h2 | h2 <;>
        rw [h1, h2] at hk
      · exact congrArg Fin.val h2
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)

private theorem exists_relLim_comp_id {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {D : SSet.{u}} (dD : D ⟶ O)
    (v₀ v₁ : (simplicialOvercategory dD) _⦋0⦌)
    (e₁ e₂ : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory dD)
    (he₁_src : stdSimplex.δ 1 ≫ e₁ = SSet.const v₀)
    (he₁_tgt : stdSimplex.δ 0 ≫ e₁ = SSet.const v₁)
    (he₂_src : stdSimplex.δ 1 ≫ e₂ = SSet.const v₁)
    (he₂_tgt : stdSimplex.δ 0 ≫ e₂ = SSet.const v₀)
    (he₁_post : e₁ ≫ simplicialOvercategoryPostcomp dD r =
      SSet.const ((simplicialOvercategoryPostcomp dD r).app (op ⦋0⦌) v₀))
    (he₂_post : e₂ ≫ simplicialOvercategoryPostcomp dD r =
      SSet.const ((simplicialOvercategoryPostcomp dD r).app (op ⦋0⦌) v₀))
    (hlim₀ : IsRelativeLimitDiagram r (simplicialOvercategoryVertexEquiv dD v₀).val) :
    ∃ s2 : (Δ[2] : SSet.{u}) ⟶ simplicialOvercategory dD,
      stdSimplex.δ 2 ≫ s2 = e₁ ∧ stdSimplex.δ 0 ≫ s2 = e₂ ∧
      stdSimplex.δ 1 ≫ s2 = SSet.const v₀ := by
  let pPost := simplicialOvercategoryPostcomp dD r
  let vB := pPost.app (op ⦋0⦌) v₀
  let faceMap (i : Fin 3) : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory dD :=
    match i with
    | ⟨0, _⟩ => e₂
    | ⟨1, _⟩ => SSet.const v₀
    | ⟨2, _⟩ => e₁
  have happ_const (e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory dD) (w : (simplicialOvercategory dD) _⦋0⦌)
      (k : Fin 2) (h : stdSimplex.δ k ≫ e = SSet.const w) (n : SimplexCategoryᵒᵖ) :
      e.app n (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋1⦌
        (if k = 0 then 1 else 0))) =
      (SSet.const w : (Δ[n.unop.len] : SSet.{u}) ⟶ _).app n (stdSimplex.objEquiv.symm (𝟙 n.unop)) := by
    have := ConcreteCategory.congr_hom
      (congr_app (congrArg (stdSimplex.isTerminalObj₀.from Δ[n.unop.len] ≫ ·) h) n)
      (stdSimplex.objEquiv.symm (𝟙 n.unop))
    rw [SSet.comp_const] at this
    refine Eq.trans ?_ this
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    congr 1; apply stdSimplex.objEquiv.injective; ext t
    rcases fin2_cases k with rfl | rfl <;> rfl
  have hface_compat (i j : Fin 3) (hij : i ≤ j) :
      ∀ (n : SimplexCategoryᵒᵖ) (x : (Δ[2] : SSet.{u}).obj n)
        (f₁ : n.unop ⟶ ⦋1⦌) (f₂ : n.unop ⟶ ⦋1⦌),
        x = stdSimplex.objEquiv.symm (f₁ ≫ SimplexCategory.δ i) →
        x = stdSimplex.objEquiv.symm (f₂ ≫ SimplexCategory.δ j) →
        (faceMap i).app n (stdSimplex.objEquiv.symm f₁) =
          (faceMap j).app n (stdSimplex.objEquiv.symm f₂) := by
    intro n x f₁ f₂ h₁ h₂
    have heq : f₁ ≫ SimplexCategory.δ i = f₂ ≫ SimplexCategory.δ j :=
      stdSimplex.objEquiv.symm.injective (h₁.symm.trans h₂)
    by_cases hlt : i = j
    · subst hlt
      have hf : f₁ = f₂ := (cancel_mono (SimplexCategory.δ i)).1 heq
      subst hf; rfl
    · rcases const_of_δ_comp_eq_δ (lt_of_le_of_ne hij hlt) heq with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact happ_const e₂ v₀ 0 he₂_tgt n
      · exact (happ_const e₂ v₁ 1 he₂_src n).trans (happ_const e₁ v₁ 0 he₁_tgt n).symm
      · exact (happ_const e₁ v₀ 1 he₁_src n).symm
  have hface_any (i j : Fin 3) (n : SimplexCategoryᵒᵖ) (x : (Δ[2] : SSet.{u}).obj n)
      (f₁ f₂ : n.unop ⟶ ⦋1⦌) (h₁ : x = stdSimplex.objEquiv.symm (f₁ ≫ SimplexCategory.δ i))
      (h₂ : x = stdSimplex.objEquiv.symm (f₂ ≫ SimplexCategory.δ j)) :
      (faceMap i).app n (stdSimplex.objEquiv.symm f₁) =
        (faceMap j).app n (stdSimplex.objEquiv.symm f₂) := by
    rcases le_total i j with hij | hji
    · exact hface_compat i j hij n x f₁ f₂ h₁ h₂
    · exact (hface_compat j i hji n x f₂ f₁ h₂ h₁).symm
  let a : (∂Δ[2] : SSet.{u}) ⟶ simplicialOvercategory dD :=
    { app := fun n ↦ TypeCat.ofHom fun s ↦
        let i := (boundary2_factor n s).choose
        let f := (boundary2_factor n s).choose_spec.choose
        (faceMap i).app n (stdSimplex.objEquiv.symm f)
      naturality := fun n m g ↦ ConcreteCategory.hom_ext _ _ fun s ↦ by
        simp only [ConcreteCategory.comp_apply]
        let i₁ := (boundary2_factor n s).choose
        let f₁ := (boundary2_factor n s).choose_spec.choose
        have hf₁ : s.1 = stdSimplex.objEquiv.symm (f₁ ≫ SimplexCategory.δ i₁) :=
          (boundary2_factor n s).choose_spec.choose_spec
        let s' := (∂Δ[2] : SSet.{u}).map g s
        let i₂ := (boundary2_factor m s').choose
        let f₂ := (boundary2_factor m s').choose_spec.choose
        have hf₂ : s'.1 = stdSimplex.objEquiv.symm (f₂ ≫ SimplexCategory.δ i₂) :=
          (boundary2_factor m s').choose_spec.choose_spec
        have hs' : s'.1 = stdSimplex.objEquiv.symm ((g.unop ≫ f₁) ≫ SimplexCategory.δ i₁) := by
          change (Δ[2] : SSet.{u}).map g s.1 = _
          rw [hf₁]; rfl
        have heq := hface_any i₂ i₁ m s'.1 f₂ (g.unop ≫ f₁) hf₂ hs'
        change (faceMap i₂).app m (stdSimplex.objEquiv.symm f₂) =
          (simplicialOvercategory dD).map g ((faceMap i₁).app n (stdSimplex.objEquiv.symm f₁))
        rw [heq]
        have hnat := ConcreteCategory.congr_hom ((faceMap i₁).naturality g)
          (stdSimplex.objEquiv.symm f₁)
        simp only [ConcreteCategory.comp_apply] at hnat
        have hmap : (Δ[1] : SSet.{u}).map g (stdSimplex.objEquiv.symm f₁) =
            stdSimplex.objEquiv.symm (g.unop ≫ f₁) := by
          apply stdSimplex.objEquiv.injective; ext k; rfl
        rw [hmap] at hnat
        exact hnat }
  have ha_face (i : Fin 3) : SSet.boundary.ι i ≫ a = faceMap i := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    let s := (SSet.boundary.ι i).app n x
    change (faceMap _).app n (stdSimplex.objEquiv.symm _) = (faceMap i).app n x
    have hs : s.1 = stdSimplex.objEquiv.symm (stdSimplex.objEquiv x ≫ SimplexCategory.δ i) := by
      change ((SSet.boundary.ι i ≫ (boundary 2).ι).app n x) = _
      rw [SSet.boundary.ι_ι]
      change (stdSimplex.δ i).app n x = _
      rw [← Equiv.symm_apply_apply stdSimplex.objEquiv x]; rfl
    have := hface_any (boundary2_factor n s).choose i n s.1 (boundary2_factor n s).choose_spec.choose
      (stdSimplex.objEquiv x) (boundary2_factor n s).choose_spec.choose_spec hs
    simpa only [Equiv.symm_apply_apply] using this
  have ha_comm : a ≫ pPost = (boundary 2).ι ≫ SSet.const vB := by
    have hpost (j : Fin 3) : faceMap j ≫ pPost = SSet.const vB := by
      fin_cases j
      · exact he₂_post
      · exact SSet.const_comp v₀ pPost
      · exact he₁_post
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    let i := (boundary2_factor n s).choose
    let f := (boundary2_factor n s).choose_spec.choose
    change pPost.app n ((faceMap i).app n (stdSimplex.objEquiv.symm f)) = (SSet.const vB).app n s.1
    exact ConcreteCategory.congr_hom (congr_app (hpost i) n) (stdSimplex.objEquiv.symm f)
  have ha_last : a.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex 1) = v₀ := by
    let s := LeanFormalizations.Quasicategories.boundaryLastVertex 1
    have hs : s.1 = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (1 : Fin 3)) := by
      apply stdSimplex.objEquiv.injective; ext k; fin_cases k; rfl
    change (faceMap _).app (op ⦋0⦌) (stdSimplex.objEquiv.symm _) = v₀
    refine (hface_any (boundary2_factor (op ⦋0⦌) s).choose 1 (op ⦋0⦌) s.1
      (boundary2_factor (op ⦋0⦌) s).choose_spec.choose (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (boundary2_factor (op ⦋0⦌) s).choose_spec.choose_spec hs).trans ?_
    change (SSet.const v₀ : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋0⦌) _ = v₀
    simp [SSet.const_app]
  obtain ⟨s2, hs2_bnd, _⟩ :=
    exists_boundary_lift_of_relativeLimit r dD 1 a (SSet.const vB) ha_comm
      (by rw [ha_last]; exact hlim₀)
  have hδ (i : Fin 3) : stdSimplex.δ i ≫ s2 = faceMap i := by
    rw [← SSet.boundary.ι_ι i, Category.assoc, hs2_bnd, ha_face i]
  exact ⟨s2, hδ 2, hδ 0, hδ 1⟩

private theorem overcategoryEdge_leftConeEdge_triangle {C D : SSet.{u}}
    (σ₀ : D ⟶ C) (d_lift : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory σ₀)
    (c₁ c : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) D ⟶ C)
    (hc₁ : (simplicialOvercategoryHomEquiv σ₀ Δ[0] (stdSimplex.δ 1 ≫ d_lift)).val = c₁)
    (hc : (simplicialOvercategoryHomEquiv σ₀ Δ[0] (stdSimplex.δ 0 ≫ d_lift)).val = c)
    (g : (Δ[1] : SSet.{u}) ⟶ C) (hg : d_lift ≫ simplicialOvercategoryProjection σ₀ = g)
    (k : D _⦋0⦌) :
    IsCompositeTriangle g (HigherToposTheory.leftConeEdge c k)
      (HigherToposTheory.leftConeEdge c₁ k) := by
  let H : HigherToposTheory.simplicialJoin (Δ[1] : SSet.{u}) D ⟶ C :=
    (simplicialOvercategoryHomEquiv σ₀ Δ[1] d_lift).val
  let τ : (Δ[2] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.const k) ≫ H
  refine ⟨τ, ?_, ?_, ?_⟩
  · dsimp only [τ]
    have hd2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.const k) =
        simplicialJoinInl (Δ[1] : SSet.{u}) D := by
      rw [← Category.assoc,
        show stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
          simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] by
        rw [Iso.comp_inv_eq, HigherToposTheory.simplicialJoinStdIso_inl]
        exact congrArg stdSimplex.map (by ext i; fin_cases i <;> rfl),
        HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ 2), hd2]
    exact (HigherToposTheory.simplicialOvercategoryProjection_homEquiv σ₀ d_lift).symm.trans hg
  · dsimp only [τ]
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0]) := by
      rw [Iso.comp_inv_eq, Category.assoc,
        show (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.map (𝟙 ⦋0⦌) from (stdSimplex.map_id ⦋0⦌).symm,
        show stdSimplex.δ (0 : Fin 2) = stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) from rfl,
        HigherToposTheory.simplicialJoinStdIso_naturality, Iso.inv_hom_id_assoc]
      exact congrArg stdSimplex.map (by ext i; fin_cases i <;> rfl)
    have hswap : (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.const k) =
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k) ≫ (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 D) := by
      apply CategoryTheory.Prod.hom_ext
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact (Category.id_comp _).trans (Category.comp_id _).symm
    have hc_nat : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 D) ≫ H = c :=
      (HigherToposTheory.simplicialOvercategoryHomEquiv_naturality σ₀ (stdSimplex.δ 0) d_lift).symm.trans hc
    dsimp only [HigherToposTheory.leftConeEdge]
    rw [← Category.assoc, ← Category.assoc, h0, Category.assoc, Category.assoc,
      ← HigherToposTheory.simplicialJoinBifunctor.map_comp_assoc, hswap,
      HigherToposTheory.simplicialJoinBifunctor.map_comp, Category.assoc,
      hc_nat, SSet.yonedaEquiv_symm_zero]
  · dsimp only [τ]
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0]) := by
      rw [Iso.comp_inv_eq, Category.assoc,
        show (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.map (𝟙 ⦋0⦌) from (stdSimplex.map_id ⦋0⦌).symm,
        show stdSimplex.δ (1 : Fin 2) = stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) from rfl,
        HigherToposTheory.simplicialJoinStdIso_naturality, Iso.inv_hom_id_assoc]
      exact congrArg stdSimplex.map (by ext i; fin_cases i <;> rfl)
    have hswap : (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.const k) =
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k) ≫ (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 D) := by
      apply CategoryTheory.Prod.hom_ext
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact (Category.id_comp _).trans (Category.comp_id _).symm
    have hc1_nat : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 D) ≫ H = c₁ :=
      (HigherToposTheory.simplicialOvercategoryHomEquiv_naturality σ₀ (stdSimplex.δ 1) d_lift).symm.trans hc₁
    dsimp only [HigherToposTheory.leftConeEdge]
    rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, Category.assoc,
      ← HigherToposTheory.simplicialJoinBifunctor.map_comp_assoc, hswap,
      HigherToposTheory.simplicialJoinBifunctor.map_comp, Category.assoc,
      hc1_nat, SSet.yonedaEquiv_symm_zero]

private theorem exists_cone_lift_of_relLim {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    (hq : IsOperadFibration (q ≫ r) r q)
    {D : SSet.{u}} (σ₀ : D ⟶ C)
    (c₁ : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) D ⟶ C)
    (c_O : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) D ⟶ O)
    (hc₁_inr : simplicialJoinInr (Δ[0] : SSet.{u}) D ≫ c₁ = σ₀)
    (hc_O_inr : simplicialJoinInr (Δ[0] : SSet.{u}) D ≫ c_O = σ₀ ≫ q)
    (hc₁_r : c₁ ≫ q ≫ r = c_O ≫ r)
    (hc₁_q_lim : IsRelativeLimitDiagram r (c₁ ≫ q))
    (hc_O_lim : IsRelativeLimitDiagram r c_O) :
    ∃ (c : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) D ⟶ C)
      (g : (Δ[1] : SSet.{u}) ⟶ C),
      simplicialJoinInr (Δ[0] : SSet.{u}) D ≫ c = σ₀ ∧
      c ≫ q = c_O ∧
      IsEquivalenceEdge g ∧
      ∀ k : D _⦋0⦌, IsCompositeTriangle g (HigherToposTheory.leftConeEdge c k)
        (HigherToposTheory.leftConeEdge c₁ k) := by
  have : InnerFibration q :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  let v_c₁ : (simplicialOvercategory (σ₀ ≫ q)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (σ₀ ≫ q)).symm ⟨c₁ ≫ q, by rw [← Category.assoc, hc₁_inr]⟩
  let v_cO : (simplicialOvercategory (σ₀ ≫ q)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (σ₀ ≫ q)).symm ⟨c_O, hc_O_inr⟩
  have hImg_eq : (simplicialOvercategoryPostcomp (σ₀ ≫ q) r).app (op ⦋0⦌) v_c₁ =
      (simplicialOvercategoryPostcomp (σ₀ ≫ q) r).app (op ⦋0⦌) v_cO := by
    apply (simplicialOvercategoryVertexEquiv ((σ₀ ≫ q) ≫ r)).injective
    apply Subtype.ext
    rw [HigherToposTheory.simplicialOvercategoryVertexEquiv_apply_val,
      HigherToposTheory.simplicialOvercategoryVertexEquiv_apply_val,
      ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      HigherToposTheory.simplicialOvercategoryHomEquiv_postcomp,
      HigherToposTheory.simplicialOvercategoryHomEquiv_postcomp,
      ← HigherToposTheory.simplicialOvercategoryVertexEquiv_apply_val,
      ← HigherToposTheory.simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simpa [Category.assoc] using hc₁_r
  have hlim_cO : IsRelativeLimitDiagram r (simplicialOvercategoryVertexEquiv (σ₀ ≫ q) v_cO).val := by
    rw [Equiv.apply_symm_apply]; exact hc_O_lim
  have hlim_c₁ : IsRelativeLimitDiagram r (simplicialOvercategoryVertexEquiv (σ₀ ≫ q) v_c₁).val := by
    rw [Equiv.apply_symm_apply]; exact hc₁_q_lim
  obtain ⟨e_O, heO_src, heO_tgt, heO_post⟩ := exists_relLim_edge (σ₀ ≫ q) v_c₁ v_cO hImg_eq hlim_cO
  obtain ⟨e_O', heO'_src, heO'_tgt, heO'_post⟩ :=
    exists_relLim_edge (σ₀ ≫ q) v_cO v_c₁ hImg_eq.symm hlim_c₁
  obtain ⟨s2_1, hs2_1_d2, hs2_1_d0, hs2_1_d1⟩ :=
    exists_relLim_comp_id (σ₀ ≫ q) v_c₁ v_cO e_O e_O' heO_src heO_tgt heO'_src heO'_tgt
      (by rw [heO_post, hImg_eq]) heO'_post hlim_c₁
  obtain ⟨s2_2, hs2_2_d2, hs2_2_d0, hs2_2_d1⟩ :=
    exists_relLim_comp_id (σ₀ ≫ q) v_cO v_c₁ e_O' e_O heO'_src heO'_tgt heO_src heO_tgt
      (by rw [heO'_post, hImg_eq]) heO_post hlim_cO
  let u_O := e_O ≫ simplicialOvercategoryProjection (σ₀ ≫ q)
  let u_O' := e_O' ≫ simplicialOvercategoryProjection (σ₀ ≫ q)
  have huO_equiv : IsEquivalenceEdge u_O := by
    have hproj_src : stdSimplex.δ 1 ≫ u_O =
        SSet.const ((simplicialOvercategoryProjection (σ₀ ≫ q)).app (op ⦋0⦌) v_c₁) := by
      rw [← Category.assoc, heO_src, SSet.const_comp]
    have hproj_tgt : stdSimplex.δ 0 ≫ u_O =
        SSet.const ((simplicialOvercategoryProjection (σ₀ ≫ q)).app (op ⦋0⦌) v_cO) := by
      rw [← Category.assoc, heO_tgt, SSet.const_comp]
    have hproj'_src : stdSimplex.δ 1 ≫ u_O' =
        SSet.const ((simplicialOvercategoryProjection (σ₀ ≫ q)).app (op ⦋0⦌) v_cO) := by
      rw [← Category.assoc, heO'_src, SSet.const_comp]
    have hproj'_tgt : stdSimplex.δ 0 ≫ u_O' =
        SSet.const ((simplicialOvercategoryProjection (σ₀ ≫ q)).app (op ⦋0⦌) v_c₁) := by
      rw [← Category.assoc, heO'_tgt, SSet.const_comp]
    let eU : Edge ((simplicialOvercategoryProjection (σ₀ ≫ q)).app (op ⦋0⦌) v_c₁)
        ((simplicialOvercategoryProjection (σ₀ ≫ q)).app (op ⦋0⦌) v_cO) :=
      Edge.mk (SSet.yonedaEquiv u_O)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hproj_src, SSet.yonedaEquiv_const])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hproj_tgt, SSet.yonedaEquiv_const])
    let eU' : Edge ((simplicialOvercategoryProjection (σ₀ ≫ q)).app (op ⦋0⦌) v_cO)
        ((simplicialOvercategoryProjection (σ₀ ≫ q)).app (op ⦋0⦌) v_c₁) :=
      Edge.mk (SSet.yonedaEquiv u_O')
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hproj'_src, SSet.yonedaEquiv_const])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hproj'_tgt, SSet.yonedaEquiv_const])
    have heU_eq : SSet.yonedaEquiv.symm eU.edge = u_O := Equiv.symm_apply_apply _ _
    have hc1 : Edge.CompStruct eU eU' (Edge.id _) :=
      Edge.CompStruct.mk (SSet.yonedaEquiv (s2_1 ≫ simplicialOvercategoryProjection (σ₀ ≫ q)))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hs2_1_d2]; rfl)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hs2_1_d0]; rfl)
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hs2_1_d1, SSet.const_comp]
          exact SSet.yonedaEquiv.symm.injective
            ((Equiv.symm_apply_apply _ _).trans (const_eq_yonedaEquiv_symm_edgeId _)))
    have hc2 : Edge.CompStruct eU' eU (Edge.id _) :=
      Edge.CompStruct.mk (SSet.yonedaEquiv (s2_2 ≫ simplicialOvercategoryProjection (σ₀ ≫ q)))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hs2_2_d2]; rfl)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hs2_2_d0]; rfl)
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hs2_2_d1, SSet.const_comp]
          exact SSet.yonedaEquiv.symm.injective
            ((Equiv.symm_apply_apply _ _).trans (const_eq_yonedaEquiv_symm_edgeId _)))
    rw [← heU_eq, isEquivalenceEdge_edge_iff]
    exact ⟨HomotopyCategory.homMk eU',
      (HomotopyCategory.homMk_comp_homMk hc1).trans (HomotopyCategory.homMk_id _),
      (HomotopyCategory.homMk_comp_homMk hc2).trans (HomotopyCategory.homMk_id _)⟩
  let bC : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory σ₀ :=
    (simplicialOvercategoryHomEquiv σ₀ Δ[0]).symm ⟨c₁, hc₁_inr⟩
  have hbC_post : bC ≫ simplicialOvercategoryPostcomp σ₀ q = stdSimplex.δ 1 ≫ e_O := by
    rw [heO_src]
    apply (simplicialOvercategoryHomEquiv (σ₀ ≫ q) Δ[0]).injective
    apply Subtype.ext
    rw [HigherToposTheory.simplicialOvercategoryHomEquiv_postcomp]
    dsimp only [bC]
    rw [Equiv.apply_symm_apply]
    dsimp only [v_c₁]
    rw [← SSet.yonedaEquiv_symm_zero, ← HigherToposTheory.simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply]
  let xC := SSet.yonedaEquiv (bC ≫ simplicialOvercategoryProjection σ₀)
  have hxC_src : q.app (op ⦋0⦌) xC = O.δ 1 (SSet.yonedaEquiv u_O) := by
    have h1 : stdSimplex.δ 1 ≫ u_O = bC ≫ simplicialOvercategoryProjection σ₀ ≫ q := by
      dsimp only [u_O]
      rw [← Category.assoc, ← hbC_post, Category.assoc,
        HigherToposTheory.simplicialOvercategoryPostcomp_projection]
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp] at h2
    exact h2.symm
  let uOE : Edge (q.app (op ⦋0⦌) xC) (O.δ 0 (SSet.yonedaEquiv u_O)) :=
    Edge.mk (SSet.yonedaEquiv u_O) hxC_src.symm rfl
  obtain ⟨xC', gE, hgE_equiv, hgE_q⟩ :=
    ((isOperadFibration_iff_exists_edge hq.1).1 hq).2 xC _ uOE
      (by rwa [show SSet.yonedaEquiv.symm uOE.edge = u_O from Equiv.symm_apply_apply _ _])
  let g : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm gE.edge
  have hg_src : stdSimplex.δ 1 ≫ g = bC ≫ simplicialOvercategoryProjection σ₀ := by
    dsimp only [g]
    rw [gE.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const])
  have hg_q : g ≫ q = u_O := by
    dsimp only [g]
    rw [SSet.yonedaEquiv_symm_comp, hgE_q]
    exact Equiv.symm_apply_apply _ _
  have hg_cocart : LeanFormalizations.Quasicategories.IsCocartesianEdge q g := by
    rw [← HigherToposTheory.isCocartesianEdge_iff_shared]
    have : IsIso (HomotopyCategory.homMk gE) := (isEquivalenceEdge_edge_iff gE).1 hgE_equiv
    exact isCocartesianEdge_of_isIso_homMk q gE
  obtain ⟨d_lift, hd_src, hd_post, hd_proj⟩ :=
    HigherToposTheory.exists_simplicialOvercategoryPostcomp_of_isCocartesianEdge σ₀ q
      bC e_O hg_cocart hg_src hg_q hbC_post
  let c : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) D ⟶ C :=
    (simplicialOvercategoryHomEquiv σ₀ Δ[0] (stdSimplex.δ 0 ≫ d_lift)).val
  have hc_inr : simplicialJoinInr (Δ[0] : SSet.{u}) D ≫ c = σ₀ :=
    (simplicialOvercategoryHomEquiv σ₀ Δ[0] (stdSimplex.δ 0 ≫ d_lift)).property
  have hc_q : c ≫ q = c_O := by
    have h1 := HigherToposTheory.simplicialOvercategoryHomEquiv_postcomp σ₀ q (stdSimplex.δ 0 ≫ d_lift)
    rw [Category.assoc, hd_post, heO_tgt] at h1
    dsimp only [c]
    rw [← h1]
    dsimp only [v_cO]
    rw [← SSet.yonedaEquiv_symm_zero, ← HigherToposTheory.simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply]
  have hc₁_eq : (simplicialOvercategoryHomEquiv σ₀ Δ[0] (stdSimplex.δ 1 ≫ d_lift)).val = c₁ := by
    rw [hd_src]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  exact ⟨c, g, hc_inr, hc_q, hgE_equiv,
    fun k ↦ overcategoryEdge_leftConeEdge_triangle σ₀ d_lift c₁ c hc₁_eq rfl g hd_proj k⟩

private def squareUpperTriangle : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
    (stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))

private theorem δ1_squareUpperTriangle :
    stdSimplex.δ (1 : Fin 3) ≫ squareUpperTriangle.{u} =
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, squareUpperTriangle, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_fst]
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = _
    rw [← CategoryTheory.Functor.map_comp,
      show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ by
        ext k; rcases fin2_cases k with rfl | rfl <;> rfl,
      CategoryTheory.Functor.map_id]
  · rw [Category.assoc, squareUpperTriangle, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_snd]
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = _
    rw [← CategoryTheory.Functor.map_comp,
      show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ by
        ext k; rcases fin2_cases k with rfl | rfl <;> rfl,
      CategoryTheory.Functor.map_id]

private theorem δ2_squareUpperTriangle :
    stdSimplex.δ (2 : Fin 3) ≫ squareUpperTriangle.{u} = squareTopEdge (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, squareUpperTriangle, CartesianMonoidalCategory.lift_fst, squareTopEdge,
      Category.comp_id, CartesianMonoidalCategory.lift_fst]
    change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = _
    rw [← CategoryTheory.Functor.map_comp,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ by
        ext k; rcases fin2_cases k with rfl | rfl <;> rfl,
      CategoryTheory.Functor.map_id]
  · rw [Category.assoc, squareUpperTriangle, CartesianMonoidalCategory.lift_snd, squareTopEdge,
      Category.comp_id, CartesianMonoidalCategory.lift_snd]
    change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = _
    rw [← CategoryTheory.Functor.map_comp,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 by
        ext k; rcases fin2_cases k with rfl | rfl <;> rfl]
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply stdSimplex.objEquiv.injective; ext k; rfl

private theorem δ0_squareUpperTriangle :
    stdSimplex.δ (0 : Fin 3) ≫ squareUpperTriangle.{u} = squareRightEdge (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, squareUpperTriangle, CartesianMonoidalCategory.lift_fst, squareRightEdge,
      Category.comp_id, CartesianMonoidalCategory.lift_fst]
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = _
    rw [← CategoryTheory.Functor.map_comp,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 by
        ext k; rcases fin2_cases k with rfl | rfl <;> rfl]
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply stdSimplex.objEquiv.injective; ext k; rfl
  · rw [Category.assoc, squareUpperTriangle, CartesianMonoidalCategory.lift_snd, squareRightEdge,
      Category.comp_id, CartesianMonoidalCategory.lift_snd]
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = _
    rw [← CategoryTheory.Functor.map_comp,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ by
        ext k; rcases fin2_cases k with rfl | rfl <;> rfl,
      CategoryTheory.Functor.map_id]

private theorem square_nerve_ext {E : Type u} [SmallCategory E]
    {f g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve E}
    (htop : squareTopEdge f = squareTopEdge g)
    (hbot : squareBottomEdge f = squareBottomEdge g)
    (hleft : squareLeftEdge f = squareLeftEdge g)
    (hright : squareRightEdge f = squareRightEdge g) : f = g := by
  refine HigherAlgebra.nerve_hom_ext_of_edges fun ⟨a, b⟩ ↦ ?_
  have h1 (x : (Δ[1] : SSet.{u}) _⦋1⦌) :
      x = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) ∨
      x = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) ∨
      x = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    rcases fin2_cases (stdSimplex.asOrderHom x 0) with h0 | h0 <;>
      rcases fin2_cases (stdSimplex.asOrderHom x 1) with h1 | h1
    · left; apply stdSimplex.objEquiv.injective; ext k
      rcases fin2_cases k with rfl | rfl <;> [exact congrArg Fin.val h0; exact congrArg Fin.val h1]
    · right; right; apply stdSimplex.objEquiv.injective; ext k
      rcases fin2_cases k with rfl | rfl <;> [exact congrArg Fin.val h0; exact congrArg Fin.val h1]
    · have := (stdSimplex.asOrderHom x).monotone (show (0 : Fin 2) ≤ 1 by decide)
      rw [h0, h1] at this; exact absurd this (by decide)
    · right; left; apply stdSimplex.objEquiv.injective; ext k
      rcases fin2_cases k with rfl | rfl <;> [exact congrArg Fin.val h0; exact congrArg Fin.val h1]
  have hv (p : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : f.app (op ⦋0⦌) p = g.app (op ⦋0⦌) p := by
    have hpt (x : (Δ[1] : SSet.{u}) _⦋0⦌) (i : Fin 2) (h : stdSimplex.obj₀Equiv x = i) :
        x = stdSimplex.obj₀Equiv.symm i :=
      stdSimplex.obj₀Equiv.injective (h.trans (Equiv.apply_symm_apply _ _).symm)
    rcases fin2_cases (stdSimplex.obj₀Equiv p.1) with h1 | h1 <;>
      rcases fin2_cases (stdSimplex.obj₀Equiv p.2) with h2 | h2
    · have hp : p = (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) :=
        Prod.ext (hpt p.1 0 h1) (hpt p.2 0 h2)
      rw [hp]
      exact ConcreteCategory.congr_hom (congr_app htop (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
    · have hp : p = (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) :=
        Prod.ext (hpt p.1 0 h1) (hpt p.2 1 h2)
      rw [hp]
      exact ConcreteCategory.congr_hom (congr_app hbot (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
    · have hp : p = (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) :=
        Prod.ext (hpt p.1 1 h1) (hpt p.2 0 h2)
      rw [hp]
      exact ConcreteCategory.congr_hom (congr_app htop (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
    · have hp : p = (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) :=
        Prod.ext (hpt p.1 1 h1) (hpt p.2 1 h2)
      rw [hp]
      exact ConcreteCategory.congr_hom (congr_app hbot (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
  have hdeg (p : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
      f.app (op ⦋1⦌) ((Δ[1] ⊗ Δ[1] : SSet.{u}).σ 0 p) =
      g.app (op ⦋1⦌) ((Δ[1] ⊗ Δ[1] : SSet.{u}).σ 0 p) := by
    rw [SSet.σ_naturality_apply, SSet.σ_naturality_apply, hv p]
  rcases h1 a with rfl | rfl | rfl <;> rcases h1 b with rfl | rfl | rfl
  · exact hdeg (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  · exact hdeg (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)
  · exact ConcreteCategory.congr_hom (congr_app hleft (op ⦋1⦌)) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  · exact hdeg (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)
  · exact hdeg (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)
  · exact ConcreteCategory.congr_hom (congr_app hright (op ⦋1⦌)) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  · exact ConcreteCategory.congr_hom (congr_app htop (op ⦋1⦌)) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  · exact ConcreteCategory.congr_hom (congr_app hbot (op ⦋1⦌)) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  · -- Diagonal `(id, id)` = `d₁` of `squareUpperTriangle`.
    have h2 : SSet.yonedaEquiv (squareUpperTriangle ≫ f) =
        SSet.yonedaEquiv (squareUpperTriangle ≫ g) := by
      apply (Nerve.strictSegal E).spineInjective
      refine SSet.Path.ext' fun i ↦ ?_
      rcases fin2_cases i with rfl | rfl
      · change (nerve E).map (SimplexCategory.mkOfSucc (0 : Fin 2)).op _ =
          (nerve E).map (SimplexCategory.mkOfSucc (0 : Fin 2)).op _
        rw [SimplexCategory.mkOfSucc_zero_eq_δ]
        change (nerve E).δ (2 : Fin 3) (SSet.yonedaEquiv (squareUpperTriangle ≫ f)) =
          (nerve E).δ (2 : Fin 3) (SSet.yonedaEquiv (squareUpperTriangle ≫ g))
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
          ← Category.assoc, ← Category.assoc, δ2_squareUpperTriangle]
        exact congrArg SSet.yonedaEquiv htop
      · change (nerve E).map (SimplexCategory.mkOfSucc (1 : Fin 2)).op _ =
          (nerve E).map (SimplexCategory.mkOfSucc (1 : Fin 2)).op _
        rw [SimplexCategory.mkOfSucc_one_eq_δ]
        change (nerve E).δ (0 : Fin 3) (SSet.yonedaEquiv (squareUpperTriangle ≫ f)) =
          (nerve E).δ (0 : Fin 3) (SSet.yonedaEquiv (squareUpperTriangle ≫ g))
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
          ← Category.assoc, ← Category.assoc, δ0_squareUpperTriangle]
        exact congrArg SSet.yonedaEquiv hright
    have h1eq := congrArg ((nerve E).δ (1 : Fin 3)) h2
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc, δ1_squareUpperTriangle,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h1eq
    exact h1eq

omit [C.Quasicategory] in
private theorem isRelativeLimitDiagram_inertSquare_image (hr : IsInfinityOperad r)
    (hq : IsOperadFibration (q ≫ r) r q)
    {N K : FinitePointed.{u}} {β_bar : N ⟶ K} (hβ : FinitePointed.IsInert β_bar)
    {P y y' w : C _⦋0⦌} (hP_over : (q ≫ r).app (op ⦋0⦌) P = ComposableArrows.mk₀ N)
    {z : {i : ULift.{u} (Fin N.arity) // β_bar.toFun (some i) = none} → C _⦋0⦌}
    (di : ∀ i, Edge y' (z i)) (hdi : ∀ i, IsCocartesianLift (q ≫ r) (di i) (FinitePointed.ρ N i.1))
    (f : ∀ o, Edge P (o.elim y z))
    (hf : ∀ o, IsCocartesianLift (q ≫ r) (f o) (inertComplement β_bar o))
    (e₁₂ : Edge y' w) (he₁₂_over : EdgeOver (q ≫ r) e₁₂ β_bar)
    (he₁₂_inert : IsInertEdge (q ≫ r) (SSet.yonedaEquiv.symm e₁₂.edge))
    (b : Edge P y')
    (hb_comp : ∀ i, Nonempty (b.CompStruct (di i) (f (some i))))
    (σ₁ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hσ₁_top : squareTopEdge σ₁ = SSet.yonedaEquiv.symm (f none).edge)
    (hσ₁_bot : squareBottomEdge σ₁ = SSet.yonedaEquiv.symm e₁₂.edge)
    (hσ₁_left : squareLeftEdge σ₁ = SSet.yonedaEquiv.symm b.edge) :
    IsRelativeLimitDiagram r ((horn22LeftConeIsoSquare.hom ≫ σ₁) ≫ q) := by
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  suffices hlim : IsRelativeLimitDiagram r (horn22LeftConeIsoSquare.hom ≫ (σ₁ ≫ q)) by
    convert hlim using 1
    exact Category.assoc _ _ _
  let A := {i : ULift.{u} (Fin N.arity) // β_bar.toFun (some i) = none}
  let xO : O _⦋0⦌ := q.app (op ⦋0⦌) P
  let y'O : O _⦋0⦌ := q.app (op ⦋0⦌) y'
  have hxO : stdSimplex.δ 1 ≫ squareTopEdge (σ₁ ≫ q) = SSet.const xO := by
    change stdSimplex.δ 1 ≫ squareTopEdge σ₁ ≫ q = _
    rw [← Category.assoc, hσ₁_top, (f none).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.const_comp]
  have hy'O : stdSimplex.δ 0 ≫ squareLeftEdge (σ₁ ≫ q) = SSet.const y'O := by
    change stdSimplex.δ 0 ≫ squareLeftEdge σ₁ ≫ q = _
    rw [← Category.assoc, hσ₁_left, b.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.const_comp]
  let dO : Option A → ((Δ[1] : SSet.{u}) ⟶ O) := fun o ↦
    match o with
    | none => squareBottomEdge (σ₁ ≫ q)
    | some i => SSet.yonedaEquiv.symm (di i).edge ≫ q
  let gO : Option A → ((Δ[1] : SSet.{u}) ⟶ O) := fun o ↦
    match o with
    | none => squareTopEdge (σ₁ ≫ q)
    | some i => SSet.yonedaEquiv.symm (f (some i)).edge ≫ q
  have hdO_prod : IsRelativeProduct r y'O dO := by
    refine (isRelativeProduct_iff_forall_isInertEdge hr
      (isInertPartition_inertComplement hβ) he₁₂_over.source ?_ ?_).2 ?_
    · rintro (_ | i)
      · change stdSimplex.δ 1 ≫ squareBottomEdge σ₁ ≫ q = _
        rw [← Category.assoc, hσ₁_bot, e₁₂.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.const_comp]; rfl
      · rw [← Category.assoc, (di i).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.const_comp]; rfl
    · rintro (_ | i)
      · change (squareBottomEdge σ₁ ≫ q) ≫ r = _
        rw [Category.assoc, hσ₁_bot]
        exact (symm_edge_comp_eq_nerveEdge_iff e₁₂ _).2 he₁₂_over
      · rw [Category.assoc]
        exact (symm_edge_comp_eq_nerveEdge_iff (di i) _).2 (hdi i).1
    · rintro (_ | i)
      · change IsInertEdge r (squareBottomEdge σ₁ ≫ q)
        exact hq.1.2 _ (by rw [hσ₁_bot]; exact he₁₂_inert)
      · exact hq.1.2 _ ⟨⟨N, FinitePointed.obj 1, FinitePointed.ρ N i.1,
          (symm_edge_comp_eq_nerveEdge_iff (di i) _).2 (hdi i).1,
          FinitePointed.isInert_ρ N i.1⟩, (hdi i).2⟩
  have hgO_prod : IsRelativeProduct r xO gO := by
    refine (isRelativeProduct_iff_forall_isInertEdge hr
      (isInertPartition_inertComplement hβ) hP_over ?_ ?_).2 ?_
    · rintro (_ | i)
      · exact hxO
      · rw [← Category.assoc, (f (some i)).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.const_comp]; rfl
    · rintro (_ | i)
      · change (squareTopEdge σ₁ ≫ q) ≫ r = _
        rw [Category.assoc, hσ₁_top]
        exact (symm_edge_comp_eq_nerveEdge_iff (f none) _).2 (hf none).1
      · rw [Category.assoc]
        exact (symm_edge_comp_eq_nerveEdge_iff (f (some i)) _).2 (hf (some i)).1
    · rintro (_ | i)
      · change IsInertEdge r (squareTopEdge σ₁ ≫ q)
        exact hq.1.2 _ ⟨⟨N, K, β_bar, by rw [hσ₁_top]; exact (symm_edge_comp_eq_nerveEdge_iff (f none) _).2 (hf none).1, hβ⟩,
          by rw [hσ₁_top]; exact (hf none).2⟩
      · exact hq.1.2 _ ⟨⟨N, FinitePointed.obj 1, FinitePointed.ρ N i.1,
          (symm_edge_comp_eq_nerveEdge_iff (f (some i)) _).2 (hf (some i)).1,
          FinitePointed.isInert_ρ N i.1⟩, (hf (some i)).2⟩
  refine (isRelativeLimitDiagram_square_iff (d := dO) (g := gO) (σ₁ ≫ q) hxO hy'O rfl hdO_prod rfl fun i ↦ ?_).2 hgO_prod
  obtain ⟨t, ht₂, ht₀, ht₁⟩ := isCompositeTriangle_of_compStruct (hb_comp i).some
  refine ⟨t ≫ q, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ht₂, ← hσ₁_left]; exact Category.assoc _ _ _
  · rw [← Category.assoc, ht₀]
  · rw [← Category.assoc, ht₁]; rfl

private theorem isCocartesianEdge_of_isCompositeTriangle_right {C S : SSet.{u}} [C.Quasicategory]
    [S.Quasicategory] {p : C ⟶ S} [InnerFibration p] {a b0 c0 : (Δ[1] : SSet.{u}) ⟶ C}
    (ht : IsCompositeTriangle a b0 c0) (ha : IsCocartesianEdge p a)
    (hc0 : IsCocartesianEdge p c0) : IsCocartesianEdge p b0 := by
  obtain ⟨s2, hs2, hs0, hs1⟩ := ht
  let p0 := C.δ 1 (SSet.yonedaEquiv a)
  let p1 := C.δ 0 (SSet.yonedaEquiv a)
  let p2 := C.δ 0 (SSet.yonedaEquiv b0)
  let eA : Edge p0 p1 := Edge.mk (SSet.yonedaEquiv a) rfl rfl
  let eB : Edge p1 p2 := Edge.mk (SSet.yonedaEquiv b0)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← hs0, ← Category.assoc, stdSimplex_δ1_δ0,
        Category.assoc, hs2, stdSimplex.yonedaEquiv_δ_comp]) rfl
  let eC : Edge p0 p2 := Edge.mk (SSet.yonedaEquiv c0)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← hs1, ← Category.assoc, stdSimplex_δ1_δ1,
        Category.assoc, hs2, stdSimplex.yonedaEquiv_δ_comp])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← hs1, ← Category.assoc, stdSimplex_δ0_δ1,
        Category.assoc, hs0, stdSimplex.yonedaEquiv_δ_comp])
  have hcs : Edge.CompStruct eA eB eC :=
    Edge.CompStruct.mk (SSet.yonedaEquiv s2)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hs2]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hs0]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hs1]; rfl)
  have hres := (isCocartesianEdge_iff_of_compStruct hcs
    (by rwa [show SSet.yonedaEquiv.symm eA.edge = a from Equiv.symm_apply_apply _ _])).2
    (by rwa [show SSet.yonedaEquiv.symm eC.edge = c0 from Equiv.symm_apply_apply _ _])
  rwa [show SSet.yonedaEquiv.symm eB.edge = b0 from Equiv.symm_apply_apply _ _] at hres

private theorem leftConeEdge_comp_hom {K X Y : SSet.{u}}
    (f : simplicialJoinBifunctor.obj ((Δ[0] : SSet.{u}), K) ⟶ X) (g : X ⟶ Y) (k : K _⦋0⦌) :
    HigherToposTheory.leftConeEdge (f ≫ g) k = HigherToposTheory.leftConeEdge f k ≫ g := by
  dsimp only [HigherToposTheory.leftConeEdge]
  rw [Category.assoc, Category.assoc]
  rfl

private theorem leftConeEdge_horn22_comp_top {X : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    HigherToposTheory.leftConeEdge (K := (Λ[2, 2] : SSet.{u}))
      (horn22LeftConeIsoSquare.hom ≫ σ)
      (horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = squareTopEdge σ :=
  (leftConeEdge_comp_hom (K := (Λ[2, 2] : SSet.{u})) horn22LeftConeIsoSquare.hom σ _).trans
    (by rw [Limits.leftConeEdge_horn22LeftConeIsoSquare_top]; rfl)

private theorem leftConeEdge_horn22_comp_left {X : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    HigherToposTheory.leftConeEdge (K := (Λ[2, 2] : SSet.{u}))
      (horn22LeftConeIsoSquare.hom ≫ σ)
      (horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = squareLeftEdge σ :=
  (leftConeEdge_comp_hom (K := (Λ[2, 2] : SSet.{u})) horn22LeftConeIsoSquare.hom σ _).trans
    (by rw [Limits.leftConeEdge_horn22LeftConeIsoSquare_left]; rfl)

omit [O.Quasicategory] in
private theorem isInertEdge_squareLeft_comp_ρ
    {N : FinitePointed.{u}} (i : ULift.{u} (Fin N.arity))
    {P y' z : C _⦋0⦌} (di : Edge y' z) (hdi : IsCocartesianLift (q ≫ r) di (FinitePointed.ρ N i))
    (fi : Edge P z) (hfi : IsCocartesianLift (q ≫ r) fi (FinitePointed.ρ N i))
    (b : Edge P y') (hb_comp : Nonempty (b.CompStruct di fi))
    (g leftE d0 c0 : (Δ[1] : SSet.{u}) ⟶ C)
    (hg_s_cocart : IsCocartesianEdge (q ≫ r) g)
    (hleft_tri : IsCompositeTriangle g leftE (SSet.yonedaEquiv.symm b.edge))
    (hleft_over : leftE ≫ q ≫ r = nerveEdge (𝟙 N))
    (hy'_eq : stdSimplex.δ 0 ≫ leftE = SSet.const y')
    (hd0_src : stdSimplex.δ 1 ≫ d0 = stdSimplex.δ 0 ≫ leftE)
    (hd0_inert : IsInertEdge (q ≫ r) d0)
    (hd0_over : d0 ≫ q ≫ r = nerveEdge (FinitePointed.ρ N i))
    (hcomp : IsCompositeTriangle leftE d0 c0) :
    IsInertEdge (q ≫ r) c0 := by
  have : InnerFibration (q ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory (q ≫ r)).2 ‹_›
  let w0 := C.δ 0 (SSet.yonedaEquiv d0)
  let d0E : Edge y' w0 := Edge.mk (SSet.yonedaEquiv d0)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd0_src, hy'_eq, SSet.yonedaEquiv_const]) rfl
  have hd0E_eq : SSet.yonedaEquiv.symm d0E.edge = d0 := Equiv.symm_apply_apply _ _
  have hd0E_lift : IsCocartesianLift (q ≫ r) d0E (FinitePointed.ρ N i) :=
    ⟨(symm_edge_comp_eq_nerveEdge_iff d0E _).1 (by rw [hd0E_eq]; exact hd0_over),
      by rw [hd0E_eq]; exact hd0_inert.2⟩
  obtain ⟨k, hk_inv, ⟨τk⟩, _⟩ := hdi.exists_invStruct hd0E_lift
  obtain ⟨sl, hsl2, hsl0, hsl1⟩ := hleft_tri
  obtain ⟨sc, hsc2, hsc0, hsc1⟩ := hcomp
  let p_g0 := C.δ 1 (SSet.yonedaEquiv g)
  let p_g1 := C.δ 0 (SSet.yonedaEquiv g)
  have hpg0 : p_g0 = P := by
    have h1 : stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm b.edge = SSet.const P := by
      rw [b.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    have h2 : stdSimplex.δ 1 ≫ g = stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm b.edge := by
      rw [← hsl2, ← hsl1, ← Category.assoc, ← Category.assoc, stdSimplex_δ1_δ1.symm]
    rw [h1] at h2
    have h3 := congrArg SSet.yonedaEquiv h2
    rwa [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h3
  let gEdge : Edge P p_g1 := Edge.mk (SSet.yonedaEquiv g) hpg0 rfl
  let leftEdge : Edge p_g1 y' := Edge.mk (SSet.yonedaEquiv leftE)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← hsl0, ← Category.assoc, stdSimplex_δ1_δ0,
        Category.assoc, hsl2, stdSimplex.yonedaEquiv_δ_comp])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hy'_eq, SSet.yonedaEquiv_const])
  let c0Edge : Edge p_g1 w0 := Edge.mk (SSet.yonedaEquiv c0)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← hsc1, ← Category.assoc, stdSimplex_δ1_δ1,
        Category.assoc, hsc2, stdSimplex.yonedaEquiv_δ_comp]
      exact leftEdge.src_eq)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← hsc1, ← Category.assoc, stdSimplex_δ0_δ1,
        Category.assoc, hsc0, stdSimplex.yonedaEquiv_δ_comp])
  have hcs_l : Edge.CompStruct gEdge leftEdge b :=
    Edge.CompStruct.mk (SSet.yonedaEquiv sl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hsl2]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hsl0]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hsl1, Equiv.apply_symm_apply])
  have hcs_c : Edge.CompStruct leftEdge d0E c0Edge :=
    Edge.CompStruct.mk (SSet.yonedaEquiv sc)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hsc2]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hsc0, ← hd0E_eq, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hsc1]; rfl)
  obtain ⟨fk, ⟨τfk⟩⟩ := exists_compStruct fi k
  have hhom_eq : HomotopyCategory.homMk gEdge ≫ HomotopyCategory.homMk c0Edge =
      HomotopyCategory.homMk fk := by
    rw [← HomotopyCategory.homMk_comp_homMk hcs_c, ← Category.assoc,
      HomotopyCategory.homMk_comp_homMk hcs_l, ← HomotopyCategory.homMk_comp_homMk τk,
      ← Category.assoc, nonempty_compStruct_iff.1 hb_comp]
    exact HomotopyCategory.homMk_comp_homMk τfk
  obtain ⟨τgc⟩ := nonempty_compStruct_iff.2 hhom_eq
  have : IsIso (HomotopyCategory.homMk k) :=
    (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 hk_inv
  have hfk_cocart : IsCocartesianEdge (q ≫ r) (SSet.yonedaEquiv.symm fk.edge) :=
    (isCocartesianEdge_iff_of_compStruct τfk hfi.2).1 (isCocartesianEdge_of_isIso_homMk (q ≫ r) k)
  have hc0_cocart : IsCocartesianEdge (q ≫ r) c0 := by
    have hres := (isCocartesianEdge_iff_of_compStruct τgc
      (by rwa [show SSet.yonedaEquiv.symm gEdge.edge = g from Equiv.symm_apply_apply _ _])).2
      hfk_cocart
    rwa [show SSet.yonedaEquiv.symm c0Edge.edge = c0 from Equiv.symm_apply_apply _ _] at hres
  have hc0_over : c0 ≫ q ≫ r = nerveEdge (FinitePointed.ρ N i) := by
    have hleft_over' : EdgeOver (q ≫ r) leftEdge (𝟙 N) :=
      (symm_edge_comp_eq_nerveEdge_iff leftEdge _).1 (by
        rwa [show SSet.yonedaEquiv.symm leftEdge.edge = leftE from Equiv.symm_apply_apply _ _])
    rw [← show SSet.yonedaEquiv.symm c0Edge.edge = c0 from Equiv.symm_apply_apply _ _]
    refine (symm_edge_comp_eq_nerveEdge_iff c0Edge _).2 ?_
    simpa [Category.id_comp] using hleft_over'.comp hcs_c hd0E_lift.1
  exact ⟨⟨N, FinitePointed.obj 1, FinitePointed.ρ N i, hc0_over,
    FinitePointed.isInert_ρ N i⟩, hc0_cocart⟩

private theorem isRelativeLimitDiagram_of_cone_lift (hr : IsInfinityOperad r)
    (hs : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    {N K : FinitePointed.{u}} {β_bar : N ⟶ K} (hβ : FinitePointed.IsInert β_bar)
    (σ_O : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O)
    (htop_O : IsInertEdge r (squareTopEdge σ_O)) (htop_over : squareTopEdge σ_O ≫ r = nerveEdge β_bar)
    (hbot_over : squareBottomEdge σ_O ≫ r = nerveEdge β_bar)
    (hleft_O : IsEquivalenceEdge (squareLeftEdge σ_O))
    (hleft_over : squareLeftEdge σ_O ≫ r = nerveEdge (𝟙 N))
    (σ₀ : (Λ[2, 2] : SSet.{u}) ⟶ C)
    (hσ₀_q : σ₀ ≫ q = bookCospanInSquare ≫ σ_O)
    (hσ₀_inert : IsInertEdge (q ≫ r) (horn₂₂.ι₁₂ ≫ σ₀))
    {P y y' w : C _⦋0⦌}
    {z : {i : ULift.{u} (Fin N.arity) // β_bar.toFun (some i) = none} → C _⦋0⦌}
    (di : ∀ i, Edge y' (z i)) (hdi : ∀ i, IsCocartesianLift (q ≫ r) (di i) (FinitePointed.ρ N i.1))
    (f : ∀ o, Edge P (o.elim y z))
    (hf : ∀ o, IsCocartesianLift (q ≫ r) (f o) (inertComplement β_bar o))
    (e₁₂ : Edge y' w) (he₁₂_eq : SSet.yonedaEquiv.symm e₁₂.edge = horn₂₂.ι₁₂ ≫ σ₀)
    (b : Edge P y') (hb_comp : ∀ i, Nonempty (b.CompStruct (di i) (f (some i))))
    (σ₁ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hσ₁_top : squareTopEdge σ₁ = SSet.yonedaEquiv.symm (f none).edge)
    (hσ₁_left : squareLeftEdge σ₁ = SSet.yonedaEquiv.symm b.edge)
    (c : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ C)
    (hc_inr : simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ c = σ₀)
    (hc_q : c ≫ q = horn22LeftConeIsoSquare.hom ≫ σ_O)
    (hg_equiv : IsEquivalenceEdge g)
    (htri : ∀ k : (Λ[2, 2] : SSet.{u}) _⦋0⦌,
      IsCompositeTriangle g (HigherToposTheory.leftConeEdge c k)
        (HigherToposTheory.leftConeEdge (horn22LeftConeIsoSquare.hom ≫ σ₁) k)) :
    IsRelativeLimitDiagram q c := by
  have : InnerFibration (q ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory (q ≫ r)).2 ‹_›
  let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := horn22LeftConeIsoSquare.inv ≫ c
  have hσ_cone : horn22LeftConeIsoSquare.hom ≫ σ = c := Iso.hom_inv_id_assoc _ _
  have hσ_q : σ ≫ q = σ_O := by
    apply (cancel_epi horn22LeftConeIsoSquare.hom).1
    rw [← Category.assoc, hσ_cone, hc_q]
  have hσ_cospan : bookCospanInSquare ≫ σ = σ₀ := by
    rw [← Limits.simplicialJoinInr_horn22LeftConeIsoSquare_hom, Category.assoc, hσ_cone, hc_inr]
  have hσ_bot : squareBottomEdge σ = horn₂₂.ι₁₂ ≫ σ₀ := by
    rw [← hσ_cospan, ← Category.assoc, HigherToposTheory.bookCospanInSquare_second]; rfl
  have hg_s_cocart : IsCocartesianEdge (q ≫ r) g :=
    (isInertEdge_of_isEquivalenceEdge (p := q ≫ r) hg_equiv).2
  rw [← hσ_cone]
  refine (inertSquare_isRelativeLimitDiagram_iff hr hs hq hβ σ
    (by rwa [hσ_q]) (by rwa [hσ_q]) (by rwa [hσ_bot])
    (by rw [hσ_bot, ← Category.assoc, Category.assoc horn₂₂.ι₁₂, hσ₀_q, ← Category.assoc,
      HigherToposTheory.bookCospanInSquare_second]; exact hbot_over)
    (by rwa [hσ_q]) (by rwa [hσ_q])).2 ⟨?_, ?_⟩
  · have htop_tri : IsCompositeTriangle g (squareTopEdge σ) (squareTopEdge σ₁) := by
      have h0 := htri (horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      rw [← hσ_cone] at h0
      exact (leftConeEdge_horn22_comp_top σ) ▸ (leftConeEdge_horn22_comp_top σ₁) ▸ h0
    refine ⟨⟨N, K, β_bar, (by
      rw [← Category.assoc, show squareTopEdge σ ≫ q = squareTopEdge σ_O by rw [← hσ_q]; rfl]
      exact htop_over), hβ⟩, ?_⟩
    exact isCocartesianEdge_of_isCompositeTriangle_right htop_tri hg_s_cocart
      (by rw [hσ₁_top]; exact (hf none).2)
  · intro i hi d0 c0 hd0_src hd0_inert hd0_over hcomp
    have hleft_tri : IsCompositeTriangle g (squareLeftEdge σ) (SSet.yonedaEquiv.symm b.edge) := by
      have h0 := htri (horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      rw [← hσ_cone] at h0
      rw [← hσ₁_left]
      exact (leftConeEdge_horn22_comp_left σ) ▸ (leftConeEdge_horn22_comp_left σ₁) ▸ h0
    have hy'_eq : stdSimplex.δ 0 ≫ squareLeftEdge σ = SSet.const y' := by
      rw [← δ_one_squareBottom_eq_δ_zero_squareLeft σ, hσ_bot, ← he₁₂_eq,
        e₁₂.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    exact isInertEdge_squareLeft_comp_ρ i (di ⟨i, hi⟩) (hdi ⟨i, hi⟩)
      (f (some ⟨i, hi⟩)) (hf (some ⟨i, hi⟩)) b (hb_comp ⟨i, hi⟩) g (squareLeftEdge σ) d0 c0
      hg_s_cocart hleft_tri
      (by rw [← Category.assoc, show squareLeftEdge σ ≫ q = squareLeftEdge σ_O by rw [← hσ_q]; rfl]
          exact hleft_over)
      hy'_eq hd0_src hd0_inert hd0_over hcomp

/-- **Higher Algebra, Lemma 3.4.1.12 (Part 2).** Given a cospan `σ₀ : Λ[2, 2] ⟶ C` lying over
`bookCospanInSquare ≫ σ_O` with `horn₂₂.ι₁₂ ≫ σ₀` inert, there exists an extension
`c : simplicialLeftCone Λ[2, 2] ⟶ C` lying strictly over `horn22LeftConeIsoSquare.hom ≫ σ_O`
that is a `q`-limit diagram. -/
theorem exists_inertSquare_isRelativeLimitDiagram (hr : IsInfinityOperad r)
    (hs : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    {N K : FinitePointed.{u}} {β_bar : N ⟶ K} (hβ : FinitePointed.IsInert β_bar)
    (σ_O : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O)
    (htop_O : IsInertEdge r (squareTopEdge σ_O)) (htop_over : squareTopEdge σ_O ≫ r = nerveEdge β_bar)
    (hbot_O : IsInertEdge r (squareBottomEdge σ_O)) (hbot_over : squareBottomEdge σ_O ≫ r = nerveEdge β_bar)
    (hleft_O : IsEquivalenceEdge (squareLeftEdge σ_O))
    (hleft_over : squareLeftEdge σ_O ≫ r = nerveEdge (𝟙 N))
    (hright_over : squareRightEdge σ_O ≫ r = nerveEdge (𝟙 K))
    (σ₀ : (Λ[2, 2] : SSet.{u}) ⟶ C)
    (hσ₀_q : σ₀ ≫ q = bookCospanInSquare ≫ σ_O)
    (hσ₀_inert : IsInertEdge (q ≫ r) (horn₂₂.ι₁₂ ≫ σ₀)) :
    ∃ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ C,
      simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ c = σ₀ ∧
      c ≫ q = horn22LeftConeIsoSquare.hom ≫ σ_O ∧
      IsRelativeLimitDiagram q c := by
  have : InnerFibration q :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have : InnerFibration (q ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory (q ≫ r)).2 ‹_›
  -- Extract the two edges of `σ₀` (`e₀₂ : y ⟶ w` over `𝟙 K`, `e₁₂ : y' ⟶ w` inert over `β_bar`).
  let y : C _⦋0⦌ := C.δ 1 (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ σ₀))
  let y' : C _⦋0⦌ := C.δ 1 (SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ σ₀))
  let w : C _⦋0⦌ := C.δ 0 (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ σ₀))
  have hw_eq : C.δ 0 (SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ σ₀)) = w := by
    change C.δ 0 (SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ σ₀)) = C.δ 0 (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ σ₀))
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ σ₀)) horn₂₂.isPushout.w.symm
  let e₀₂ : Edge y w := Edge.mk (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ σ₀)) rfl rfl
  let e₁₂ : Edge y' w := Edge.mk (SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ σ₀)) rfl hw_eq
  have he₀₂_eq : SSet.yonedaEquiv.symm e₀₂.edge = horn₂₂.ι₀₂ ≫ σ₀ := Equiv.symm_apply_apply _ _
  have he₁₂_eq : SSet.yonedaEquiv.symm e₁₂.edge = horn₂₂.ι₁₂ ≫ σ₀ := Equiv.symm_apply_apply _ _
  have he₀₂_over : EdgeOver (q ≫ r) e₀₂ (𝟙 K) := by
    refine (symm_edge_comp_eq_nerveEdge_iff e₀₂ _).1 ?_
    rw [he₀₂_eq, ← Category.assoc, Category.assoc horn₂₂.ι₀₂, hσ₀_q, ← Category.assoc,
      HigherToposTheory.bookCospanInSquare_first]
    exact hright_over
  have he₁₂_over : EdgeOver (q ≫ r) e₁₂ β_bar := by
    refine (symm_edge_comp_eq_nerveEdge_iff e₁₂ _).1 ?_
    rw [he₁₂_eq, ← Category.assoc, Category.assoc horn₂₂.ι₁₂, hσ₀_q, ← Category.assoc,
      HigherToposTheory.bookCospanInSquare_second]
    exact hbot_over
  -- Step 1: Build an `s`-limit square `σ₁ : Δ[1] ⊗ Δ[1] ⟶ C` extending `σ₀` over `σ_O ≫ r`.
  let A := {i : ULift.{u} (Fin N.arity) // β_bar.toFun (some i) = none}
  choose z di hdi using fun i : A ↦ hs.1 N _ (FinitePointed.ρ N i.1)
    (FinitePointed.isInert_ρ N i.1) y' he₁₂_over.source
  let Yfam : Option A → C _⦋0⦌ := fun o ↦ o.elim y z
  have hYfam (o : Option A) :
      (q ≫ r).app (op ⦋0⦌) (Yfam o) = ComposableArrows.mk₀ (inertComplementObj β_bar o) := by
    cases o with
    | none => exact he₀₂_over.source
    | some i => exact (hdi i).1.target
  obtain ⟨P, f, hP_over, hf⟩ :=
    exists_inertPartition_source hs (isInertPartition_inertComplement hβ) hYfam
  obtain ⟨comp₀, ⟨τcomp₀⟩⟩ := exists_compStruct (f none) e₀₂
  -- `y'` is an `s`-relative product with `d' none = e₁₂` and `d' (some i) = di i`.
  let Wfam : Option A → C _⦋0⦌ := fun o ↦ o.elim w z
  let d' : ∀ o : Option A, Edge y' (Wfam o) := fun o ↦
    match o with
    | none => e₁₂
    | some i => di i
  have hd'_lift (o : Option A) : IsCocartesianLift (q ≫ r) (d' o) (inertComplement β_bar o) := by
    cases o with
    | none =>
      refine ⟨he₁₂_over, ?_⟩
      show IsCocartesianEdge (q ≫ r) (SSet.yonedaEquiv.symm e₁₂.edge)
      rw [he₁₂_eq]; exact hσ₀_inert.2
    | some i => exact hdi i
  have hMP_y' : IsMappingSpaceProduct (q ≫ r) (inertComplement β_bar) (𝟙 N)
      P y' Wfam d' := by
    have key (t : Σ o : Option A, ULift.{u} (Fin (inertComplementObj β_bar o).arity)) :
        ∃ m, (inertComplement β_bar t.1).toFun (some m) = some t.2 := by
      obtain ⟨a, ha, -⟩ := (isInertPartition_inertComplement hβ).1 t.1 t.2
      cases a with
      | none =>
        exact absurd ((inertComplement β_bar t.1).map_point.symm.trans ha)
          (Option.some_ne_none _).symm
      | some m => exact ⟨m, ha⟩
    choose α0 hα0 using key
    let α : (Σ o : Option A, ULift.{u} (Fin (inertComplementObj β_bar o).arity)) ≃
        ULift.{u} (Fin N.arity) :=
      Equiv.ofBijective α0 ⟨fun a b hab ↦ by
        obtain ⟨j, i⟩ := a
        obtain ⟨j', i'⟩ := b
        obtain rfl : j = j' := ((isInertPartition_inertComplement hβ).2 (α0 ⟨j, i⟩)).unique
          ((hα0 ⟨j, i⟩).trans_ne (Option.some_ne_none _))
          (by rw [hab]; exact (hα0 ⟨j', i'⟩).trans_ne (Option.some_ne_none _))
        have h₁ := (hα0 ⟨j, i⟩).symm.trans (hab ▸ hα0 ⟨j, i'⟩)
        cases Option.some.inj h₁; rfl, fun m ↦ by
        obtain ⟨j, hj, -⟩ := (isInertPartition_inertComplement hβ).2 m
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hj
        exact ⟨⟨j, i⟩, Option.some.inj (((isInertPartition_inertComplement hβ).1 j i).unique
          (hα0 ⟨j, i⟩) hi)⟩⟩
    exact isMappingSpaceProduct_of_isInert hs.1 hs.2.1 α
      (isInertPartition_inertComplement hβ).1 hα0 hd'_lift he₁₂_over.source (𝟙 N) hP_over
  let targetEdges : ∀ o : Option A, Edge P (Wfam o) := fun o ↦
    match o with
    | none => comp₀
    | some i => f (some i)
  have htargetEdges (o : Option A) :
      EdgeOver (q ≫ r) (targetEdges o) (𝟙 N ≫ inertComplement β_bar o) := by
    cases o with
    | none =>
      have hf0 : EdgeOver (q ≫ r) (f none) β_bar := (hf none).1
      change EdgeOver (q ≫ r) comp₀ (𝟙 N ≫ β_bar)
      simpa only [Category.id_comp, Category.comp_id] using hf0.comp τcomp₀ he₀₂_over
    | some i =>
      have hfi : EdgeOver (q ≫ r) (f (some i)) (FinitePointed.ρ N i.1) := (hf (some i)).1
      change EdgeOver (q ≫ r) (f (some i)) (𝟙 N ≫ FinitePointed.ρ N i.1)
      simpa only [Category.id_comp] using hfi
  obtain ⟨b, hb_over, hb_comp⟩ := hMP_y'.exists_edge targetEdges htargetEdges
  have hsq_hom : HomotopyCategory.homMk (f none) ≫ HomotopyCategory.homMk e₀₂ =
      HomotopyCategory.homMk b ≫ HomotopyCategory.homMk e₁₂ := by
    have h0 : Nonempty (b.CompStruct e₁₂ comp₀) := hb_comp none
    rw [HomotopyCategory.homMk_comp_homMk τcomp₀, ← nonempty_compStruct_iff.1 h0]
  obtain ⟨σ₁, hσ₁⟩ := HigherToposTheory.SliceClassification.exists_square_of_comp_eq (f none) b e₀₂ e₁₂ hsq_hom
  have hσ₁_top : squareTopEdge σ₁ = SSet.yonedaEquiv.symm (f none).edge := hσ₁.left.symm
  have hσ₁_bot : squareBottomEdge σ₁ = SSet.yonedaEquiv.symm e₁₂.edge := hσ₁.right.symm
  have hσ₁_left : squareLeftEdge σ₁ = SSet.yonedaEquiv.symm b.edge := hσ₁.top.symm
  have hσ₁_right : squareRightEdge σ₁ = SSet.yonedaEquiv.symm e₀₂.edge := hσ₁.bottom.symm
  have hσ₁_cospan : bookCospanInSquare ≫ σ₁ = σ₀ := by
    refine horn₂₂.isPushout.hom_ext ?_ ?_
    · rw [← Category.assoc, HigherToposTheory.bookCospanInSquare_first, ← he₀₂_eq]
      exact hσ₁.bottom.symm
    · rw [← Category.assoc, HigherToposTheory.bookCospanInSquare_second, ← he₁₂_eq]
      exact hσ₁.right.symm
  -- Step 2: Compare `c₁ ≫ q` with `c_O` in `O_{/(σ₀ ≫ q)}` via `c_O` being an `r`-limit.
  let c₁ : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ C :=
    horn22LeftConeIsoSquare.hom ≫ σ₁
  let c_O : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ O :=
    horn22LeftConeIsoSquare.hom ≫ σ_O
  have hc₁_inr : simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ c₁ = σ₀ := by
    dsimp only [c₁]
    rw [← Category.assoc, Limits.simplicialJoinInr_horn22LeftConeIsoSquare_hom, hσ₁_cospan]
  have hc_O_inr : simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ c_O = σ₀ ≫ q := by
    dsimp only [c_O]
    rw [← Category.assoc, Limits.simplicialJoinInr_horn22LeftConeIsoSquare_hom, hσ₀_q]
  have hc₁_r : c₁ ≫ q ≫ r = c_O ≫ r := by
    suffices hsq : σ₁ ≫ q ≫ r = σ_O ≫ r by
      dsimp only [c₁, c_O]
      rw [Category.assoc, Category.assoc, hsq]
    refine square_nerve_ext ?_ ?_ ?_ ?_
    · change squareTopEdge σ₁ ≫ q ≫ r = squareTopEdge σ_O ≫ r
      rw [hσ₁_top, (symm_edge_comp_eq_nerveEdge_iff (f none) _).2 (hf none).1, htop_over]; rfl
    · change squareBottomEdge σ₁ ≫ q ≫ r = squareBottomEdge σ_O ≫ r
      rw [hσ₁_bot, (symm_edge_comp_eq_nerveEdge_iff e₁₂ _).2 he₁₂_over, hbot_over]
    · change squareLeftEdge σ₁ ≫ q ≫ r = squareLeftEdge σ_O ≫ r
      rw [hσ₁_left, (symm_edge_comp_eq_nerveEdge_iff b _).2 hb_over, hleft_over]
    · change squareRightEdge σ₁ ≫ q ≫ r = squareRightEdge σ_O ≫ r
      rw [hσ₁_right, (symm_edge_comp_eq_nerveEdge_iff e₀₂ _).2 he₀₂_over, hright_over]
  have hc_O_lim : IsRelativeLimitDiagram r c_O :=
    inertSquare_base_isRelativeLimitDiagram hr hβ σ_O htop_O htop_over hbot_O hbot_over hleft_O hleft_over
  have hc₁_q_lim : IsRelativeLimitDiagram r (c₁ ≫ q) :=
    isRelativeLimitDiagram_inertSquare_image hr hq hβ hP_over di hdi f hf e₁₂ he₁₂_over
      (he₁₂_eq.symm ▸ hσ₀_inert) b (fun i ↦ hb_comp (some i)) σ₁ hσ₁_top hσ₁_bot hσ₁_left
  obtain ⟨c, g, hc_inr, hc_q, hg_equiv, htri⟩ :=
    exists_cone_lift_of_relLim (D := (Λ[2, 2] : SSet.{u})) hq σ₀ c₁ c_O
      hc₁_inr hc_O_inr hc₁_r hc₁_q_lim hc_O_lim
  exact ⟨c, hc_inr, hc_q,
    isRelativeLimitDiagram_of_cone_lift hr hs hq hβ σ_O htop_O htop_over hbot_over hleft_O hleft_over
      σ₀ hσ₀_q hσ₀_inert di hdi f hf e₁₂ he₁₂_eq b (fun i ↦ hb_comp (some i)) σ₁ hσ₁_top hσ₁_left
      c g hc_inr hc_q hg_equiv htri⟩

end InertPullbackLimits

end

end HigherAlgebra.Module.OperadicModuleTildeAlgebras
