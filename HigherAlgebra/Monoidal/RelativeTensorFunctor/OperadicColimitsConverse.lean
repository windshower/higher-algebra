module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.OperadicColimitsForward
public import HigherAlgebra.Operad.InfinityOperad
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.RelativeColimitMappingFibers
public import HigherToposTheory.Chapter5.PresentableFibrations
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.InertActiveFactorization
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceOver
import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.RelativeSliceFibrations
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy
import HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.SimplicialJoin

/-!
# Converse direction: operadic colimits with unary apex imply relative colimits

Proves `isWeakOperadicColimit_iff_of_cocartesianHomotopy`,
`isColimitDiagram_of_isWeakOperadicColimit_fiber`, and
`isRelativeColimitDiagram_of_isOperadicColimit`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory hiding simplicialJoin simplicialJoinInl simplicialJoinInr
  simplicialJoinBifunctor
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open SSet.HomotopyCategory (homMk)
open HigherAlgebra.Operad (IsInfinityOperad symm_edge_comp_eq_nerveEdge_iff)
open HigherAlgebra.Quasicategory (EdgeOver IsCocartesianLift IsEdgeTransport
  isCocartesianEdge_of_isIso_homMk nonempty_invStruct_of_isCocartesianEdge
  quasicategory_strictFiber)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SliceClassification (homEdge_yoneda)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsColimitDiagram
  IsEquivalenceEdge IsLeftFibration
  IsRelativeColimitDiagram IsRightAnodyne
  innerFibration_nerve_iff_quasicategory
  isCocartesianEdge_of_isPullback
  isCocartesianFibration_iff_exists_isCocartesianEdge
  isColimitDiagram_iff_trivialKanFibrations_restrict
  isIso_homMk_iff_nonempty_invStruct isIso_homMk_nerve_iff isIso_homMk_of_edge_eq
  isLeftFibration_iff_leftFibrations
  isLeftFibration_simplicialUndercategoryRelativeComparison
  isLeftFibration_simplicialUndercategoryRestrict
  isRightAnodyne_iff_rightAnodyneExtensions
  mem_innerFibrations nerveEdge
  quasicategory_of_innerFibration quasicategory_stdSimplex
  relativeSimplicialUndercategory relativeSimplicialUndercategoryProjection
  simplicialUndercategory simplicialUndercategoryChange simplicialUndercategoryChange_comp
  simplicialUndercategoryHomEquiv_change simplicialUndercategoryChange_projection
  simplicialUndercategoryHomEquiv simplicialUndercategoryHomEquiv_naturality
  simplicialUndercategoryProjection simplicialUndercategoryProjection_homEquiv
  simplicialUndercategoryRelativeComparison
  simplicialUndercategoryRelativeComparison_fst
  simplicialUndercategoryRelativeComparison_projection
  simplicialUndercategoryRelativeComparison_snd trivialKanFibrations
  trivialKanFibrations_eq_rlp_monomorphisms
  trivialKanFibrations_of_isLeftFibration_of_comp_right
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_isCocartesian_natTrans
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne
  trivialKanFibrations_simplicialUndercategoryRestrict
  trivialKanFibrations_simplicialUndercategoryRestrict_of_isCocartesianEdge_degenerate)
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinBifunctor
  simplicialJoinInl simplicialJoinInr)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

theorem underEv_eq_projection {K X : SSet.{u}} (d : K ⟶ X) :
    underEv d = simplicialUndercategoryProjection d := by
  have h := (simplicialUndercategoryProjection_homEquiv d (𝟙 (simplicialUndercategory d))).symm
  rw [Category.id_comp] at h
  exact h

abbrev restrictedUnder {A B X Y V : SSet.{u}} (i : A ⟶ B) (d : B ⟶ X)
    (q : X ⟶ Y) (v : V ⟶ X) :=
  pullback.map (simplicialUndercategoryProjection d) v
    (relativeSimplicialUndercategoryProjection i d q) v
    (simplicialUndercategoryRelativeComparison i d q) (𝟙 V) (𝟙 X)
    (by rw [Category.comp_id, simplicialUndercategoryRelativeComparison_projection])
    (by simp)

omit [O.Quasicategory] [C.Quasicategory] in
theorem isWeakOperadicColimit_iff_restrictedUnder {K : SSet.{u}}
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})) :
    isWeakOperadicColimit r q p ↔
      trivialKanFibrations (restrictedUnder (simplicialJoinInl K (Δ[0] : SSet.{u})) p
        (activeMap q rfl) (fiberOneSubcomplex (q ≫ r)).ι) := by
  let qAct := activeMap (pX := q ≫ r) (pY := r) q rfl
  let i := simplicialJoinInl K (Δ[0] : SSet.{u})
  let ψ := simplicialUndercategoryRelativeComparison i p qAct
  let evRel : relativeSimplicialUndercategory i p qAct ⟶ (activeSubcomplex r : SSet.{u}) :=
    pullback.snd _ _ ≫ underEv (p ≫ qAct)
  let evC : relativeSimplicialUndercategory i p qAct ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}) :=
    relativeSimplicialUndercategoryProjection i p qAct
  have hev : evRel = evC ≫ qAct := by
    dsimp only [evRel, evC, relativeSimplicialUndercategoryProjection]
    rw [underEv_eq_projection]
    have hcond := congrArg (· ≫ simplicialUndercategoryProjection (i ≫ p ≫ qAct))
      (pullback.condition (f := simplicialUndercategoryChange (r := i ≫ p ≫ qAct) (i ≫ p) (𝟙 K) qAct (by simp))
        (g := simplicialUndercategoryChange (r := i ≫ p ≫ qAct) (p ≫ qAct) i (𝟙 _) (by simp)))
    simp only [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id] at hcond
    exact hcond.symm
  have hfibPre : fiberOneSubcomplex (q ≫ r) = (fiberOneSubcomplex r).preimage qAct := by
    ext n s; refine forall_congr' fun v ↦ ?_
    change r.app (op ⦋0⦌) (q.app (op ⦋0⦌) (((activeSubcomplex (q ≫ r) : SSet.{u}).map v.op s).1)) = _ ↔
      r.app (op ⦋0⦌) (((activeSubcomplex r : SSet.{u}).map v.op (qAct.app n s)).1) = _
    have hn := ConcreteCategory.congr_hom (qAct.naturality v.op) s
    change _ ↔ r.app (op ⦋0⦌) ((qAct.app (op ⦋0⦌) ((activeSubcomplex (q ≫ r) : SSet.{u}).map v.op s)).1) = _
    rw [← hn]; rfl
  let eqFib : (fiberOneSubcomplex (q ≫ r) : SSet.{u}) ≅ ((fiberOneSubcomplex r).preimage qAct : SSet.{u}) :=
    Subcomplex.eqToIso hfibPre
  let qFib : (fiberOneSubcomplex (q ≫ r) : SSet.{u}) ⟶ (fiberOneSubcomplex r : SSet.{u}) :=
    eqFib.hom ≫ (fiberOneSubcomplex r).fromPreimage qAct
  have hpbFib : IsPullback (fiberOneSubcomplex (q ≫ r)).ι qFib qAct (fiberOneSubcomplex r).ι := by
    have h1 := ((fiberOneSubcomplex r).isPullback_fromPreimage qAct).flip
    have h2 : eqFib.hom ≫ ((fiberOneSubcomplex r).preimage qAct).ι = (fiberOneSubcomplex (q ≫ r)).ι := by
      cases hfibPre; exact Category.id_comp _
    simpa only [qFib, h2] using h1.paste_vert (IsPullback.of_vert_isIso ⟨by simp [h2]⟩)
  have hpbBot : IsPullback (pullback.fst evC (fiberOneSubcomplex (q ≫ r)).ι)
      (pullback.snd evC (fiberOneSubcomplex (q ≫ r)).ι ≫ qFib) evRel (fiberOneSubcomplex r).ι := by
    simpa only [hev] using (IsPullback.of_hasPullback evC (fiberOneSubcomplex (q ≫ r)).ι).paste_horiz hpbFib
  let eBot : pullback evC (fiberOneSubcomplex (q ≫ r)).ι ≅ pullback evRel (fiberOneSubcomplex r).ι :=
    hpbBot.isoPullback
  have heBot_fst : eBot.hom ≫ pullback.fst evRel (fiberOneSubcomplex r).ι =
      pullback.fst evC (fiberOneSubcomplex (q ≫ r)).ι :=
    IsPullback.isoPullback_hom_fst hpbBot
  have hpbRes : IsPullback (pullback.fst (simplicialUndercategoryProjection p) (fiberOneSubcomplex (q ≫ r)).ι)
      (restrictedUnder i p qAct (fiberOneSubcomplex (q ≫ r)).ι) ψ
      (pullback.fst evC (fiberOneSubcomplex (q ≫ r)).ι) := by
    have outer : IsPullback (restrictedUnder i p qAct (fiberOneSubcomplex (q ≫ r)).ι ≫
        pullback.snd evC (fiberOneSubcomplex (q ≫ r)).ι)
        (pullback.fst (simplicialUndercategoryProjection p) (fiberOneSubcomplex (q ≫ r)).ι)
        (fiberOneSubcomplex (q ≫ r)).ι (ψ ≫ evC) := by
      simpa [restrictedUnder, ψ, evC, simplicialUndercategoryRelativeComparison_projection] using
        (IsPullback.of_hasPullback (simplicialUndercategoryProjection p)
          (fiberOneSubcomplex (q ≫ r)).ι).flip
    exact (IsPullback.of_right outer (by simp [restrictedUnder])
      (IsPullback.of_hasPullback evC (fiberOneSubcomplex (q ≫ r)).ι).flip).flip
  have hpbRes' : IsPullback (pullback.fst (simplicialUndercategoryProjection p) (fiberOneSubcomplex (q ≫ r)).ι)
      (restrictedUnder i p qAct (fiberOneSubcomplex (q ≫ r)).ι ≫ eBot.hom) ψ
      (pullback.fst evRel (fiberOneSubcomplex r).ι) := by
    simpa only [← heBot_fst] using hpbRes.paste_vert (IsPullback.of_vert_isIso ⟨by simp [heBot_fst]⟩)
  let eTop : pullback (simplicialUndercategoryProjection p) (fiberOneSubcomplex (q ≫ r)).ι ≅
      pullback ψ (pullback.fst evRel (fiberOneSubcomplex r).ι) :=
    hpbRes'.isoPullback
  have hArr : Arrow.mk (pullback.snd ψ (pullback.fst evRel (fiberOneSubcomplex r).ι)) ≅
      Arrow.mk (restrictedUnder i p qAct (fiberOneSubcomplex (q ≫ r)).ι) :=
    Arrow.isoMk eTop.symm eBot.symm (by
      rw [Iso.symm_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact (IsPullback.isoPullback_hom_snd hpbRes').symm)
  exact trivialKanFibrations.arrow_mk_iso_iff hArr

theorem isEquivalenceEdge_of_cocartesian {X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : IsCocartesianEdge p e) (hp : IsEquivalenceEdge (e ≫ p)) :
    IsEquivalenceEdge e := by
  let f := Edge.mk' (SSet.yonedaEquiv e)
  have hf : SSet.yonedaEquiv.symm f.edge = e := SSet.yonedaEquiv.symm_apply_apply e
  have hfp : SSet.yonedaEquiv.symm (f.map p).edge = e ≫ p := by
    rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hf]
  rw [← hf, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
  exact (isIso_homMk_iff_nonempty_invStruct f).2
    (nonempty_invStruct_of_isCocartesianEdge f (hf.symm ▸ he)
      ((isIso_homMk_iff_nonempty_invStruct (f.map p)).1
        ((HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff (f.map p)).1 (hfp.symm ▸ hp))))

private theorem isIso_of_isEquivalenceEdge {D : Type u} [Category.{u} D] {X Y : D} {f : X ⟶ Y}
    (hf : IsEquivalenceEdge (HigherToposTheory.NerveSimplices.edge f)) : IsIso f := by
  have hsv : SSet.yonedaEquiv (HigherToposTheory.NerveSimplices.edge f) = ComposableArrows.mk₁ f :=
    Equiv.apply_symm_apply _ _
  rw [IsEquivalenceEdge, hsv] at hf
  have h1 := isIso_homMk_of_edge_eq (SSet.Edge.mk' (ComposableArrows.mk₁ f)) (nerve.edgeMk f)
    (by change ComposableArrows.mk₁ f = (nerve.edgeMk f).edge; exact (nerve.edgeMk_edge f).symm) hf
  have h2 := (isIso_homMk_nerve_iff (nerve.edgeMk f)).1 h1
  rwa [nerve.homEquiv_edgeMk] at h2

theorem isEquivalenceEdge_activeSubcomplex {Y : SSet.{u}} [Y.Quasicategory]
    (p : Y ⟶ FinitePointed.nerve.{u}) (e : (Δ[1] : SSet.{u}) ⟶ (activeSubcomplex p : SSet.{u}))
    (he : IsEquivalenceEdge (e ≫ (activeSubcomplex p).ι)) : IsEquivalenceEdge e := by
  let : InnerFibration (activeSubcomplex p).ι := innerFibration_activeSubcomplex p
  let : (activeSubcomplex p : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (activeSubcomplex p).ι
  obtain ⟨g, hg⟩ := (LeanFormalizations.Quasicategories.nonempty_invStruct_iff_exists_coherentIso_extension
    (e ≫ (activeSubcomplex p).ι)).1 ((isIso_homMk_iff_nonempty_invStruct _).1 he)
  let g' : SSet.coherentIso.{u} ⟶ (activeSubcomplex p : SSet.{u}) :=
    SSet.Subcomplex.lift g (by
      rintro n s ⟨t, rfl⟩ θ
      have hnat := ConcreteCategory.congr_hom (g.naturality θ.op) t
      change g.app (op ⦋1⦌) (SSet.coherentIso.{u}.map θ.op t) = Y.map θ.op (g.app n t) at hnat
      let z := SSet.yonedaEquiv.symm (SSet.coherentIso.{u}.map θ.op t)
      have hz : IsEquivalenceEdge z := by
        obtain ⟨M, N, f, hf⟩ := HigherToposTheory.NerveSimplices.edge_exists z
        rw [← hf]
        have hsv : SSet.yonedaEquiv (HigherToposTheory.NerveSimplices.edge f) =
            ComposableArrows.mk₁ f := Equiv.apply_symm_apply _ _
        rw [IsEquivalenceEdge, hsv]
        refine isIso_homMk_of_edge_eq (nerve.edgeMk f) _ (nerve.edgeMk_edge f) ?_
        exact (isIso_homMk_nerve_iff (nerve.edgeMk f)).2 (by
          rw [nerve.homEquiv_edgeMk]
          exact ⟨(Codiscrete.iso M N).inv, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
      obtain ⟨M, N, f, hf⟩ := HigherToposTheory.NerveSimplices.edge_exists (z ≫ g ≫ p)
      have hi : IsIso f := isIso_of_isEquivalenceEdge
        (hf ▸ HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hz (g ≫ p))
      refine ⟨M, N, f, ?_, (isActive_iff_preimage f).2 (FinitePointed.active_iso _ _ (asIso f))⟩
      have h1 : SSet.yonedaEquiv.symm (p.app (op ⦋1⦌) (Y.map θ.op (g.app n t))) = z ≫ g ≫ p := by
        rw [← hnat, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
      exact (SSet.yonedaEquiv.symm.injective (h1.trans hf.symm)))
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  apply (LeanFormalizations.Quasicategories.nonempty_invStruct_iff_exists_coherentIso_extension e).2
  refine ⟨g', (cancel_mono (activeSubcomplex p).ι).1 ?_⟩
  rw [Category.assoc]; exact hg

abbrev underRestrict {A B X : SSet.{u}} (a : A ⟶ B) (d : B ⟶ X) :
    simplicialUndercategory d ⟶ simplicialUndercategory (a ≫ d) :=
  simplicialUndercategoryChange d a (𝟙 X) (by simp)

abbrev underPost {A X Y : SSet.{u}} (d : A ⟶ X) (q : X ⟶ Y) :
    simplicialUndercategory d ⟶ simplicialUndercategory (d ≫ q) :=
  simplicialUndercategoryChange d (𝟙 A) q (by simp)

private abbrev overPullbackMap {X Y Z V : SSet.{u}} {p : X ⟶ Z} {q : Y ⟶ Z}
    (f : X ⟶ Y) (h : f ≫ q = p) (v : V ⟶ Z) : pullback p v ⟶ pullback q v :=
  pullback.map _ _ _ _ f (𝟙 V) (𝟙 Z) (by simp [h]) (by simp)

private theorem isPullback_overPullbackMap {X Y Z V : SSet.{u}} {p : X ⟶ Z} {q : Y ⟶ Z}
    (f : X ⟶ Y) (h : f ≫ q = p) (v : V ⟶ Z) :
    IsPullback (pullback.fst p v) (overPullbackMap f h v) f (pullback.fst q v) := by
  have outer : IsPullback (overPullbackMap f h v ≫ pullback.snd q v)
      (pullback.fst p v) v (f ≫ q) := by
    simpa [overPullbackMap, h] using (IsPullback.of_hasPullback p v).flip
  exact (IsPullback.of_right outer (by simp [overPullbackMap])
    (IsPullback.of_hasPullback q v).flip).flip

private theorem trivialKanFibrations_iff_of_square {X₀ X₁ Y₀ Y₁ : SSet.{u}}
    {f₀ : X₀ ⟶ Y₀} {f₁ : X₁ ⟶ Y₁} {t : X₀ ⟶ X₁} {b : Y₀ ⟶ Y₁}
    (sq : t ≫ f₁ = f₀ ≫ b) (ht : trivialKanFibrations t) (hb : trivialKanFibrations b)
    (hf₀ : IsLeftFibration f₀) (hf₁ : IsLeftFibration f₁) :
    trivialKanFibrations f₀ ↔ trivialKanFibrations f₁ := by
  have criterion {X Y : SSet.{u}} (f : X ⟶ Y) (hf : IsLeftFibration f) :
      trivialKanFibrations f ↔ SSet.categoricalEquivalences f := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms,
      ← SSet.categoricalFibrations_inf_categoricalEquivalences]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hf.isCocartesianFibration.categoricalFibrations_of_arbitrary_base, h⟩⟩
  rw [criterion f₀ hf₀, criterion f₁ hf₁]
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht hb
  have ht' := SSet.categoricalEquivalence_of_rlp_monomorphisms ht
  have hb' := SSet.categoricalEquivalence_of_rlp_monomorphisms hb
  exact ⟨fun h ↦ SSet.categoricalEquivalences.of_precomp t f₁ ht'
      (sq ▸ SSet.categoricalEquivalences.comp_mem f₀ b h hb'),
    fun h ↦ SSet.categoricalEquivalences.of_postcomp f₀ b hb'
      (sq ▸ SSet.categoricalEquivalences.comp_mem t f₁ ht' h)⟩

private theorem underChange_congr {A B X Y : SSet.{u}} (d : B ⟶ X) (q : X ⟶ Y)
    {r : A ⟶ Y} {a b : A ⟶ B} (w : a = b)
    (ha : a ≫ d ≫ q = r) (hb : b ≫ d ≫ q = r) :
    simplicialUndercategoryChange d a q ha = simplicialUndercategoryChange d b q hb := by
  subst b; rfl

private theorem trivialKanFibrations_pullbackMap_of_relativeComparison_and_right
    {X₀ Y₀ Z₀ X₁ Y₁ Z₁ : SSet.{u}} {f₀ : X₀ ⟶ Z₀} {g₀ : Y₀ ⟶ Z₀}
    {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {l : X₀ ⟶ X₁} {r : Y₀ ⟶ Y₁} {b : Z₀ ⟶ Z₁}
    (wL : f₀ ≫ b = l ≫ f₁) (wR : g₀ ≫ b = r ≫ g₁)
    (hrel : trivialKanFibrations (pullback.lift l f₀ wL.symm : X₀ ⟶ pullback f₁ b))
    (hr : trivialKanFibrations r) :
    trivialKanFibrations (pullback.map f₀ g₀ f₁ g₁ l r b wL wR) := by
  let rel : X₀ ⟶ pullback f₁ b := pullback.lift l f₀ wL.symm
  let u : pullback f₀ g₀ ⟶ pullback (pullback.snd f₁ b) g₀ :=
    pullback.lift (pullback.fst f₀ g₀ ≫ rel) (pullback.snd f₀ g₀)
      (by rw [Category.assoc, pullback.lift_snd, pullback.condition])
  let v : pullback (pullback.snd f₁ b) g₀ ⟶ pullback f₁ g₁ :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst f₁ b) (pullback.snd _ _ ≫ r)
      (by rw [Category.assoc, pullback.condition, Category.assoc, ← wR,
        ← Category.assoc, pullback.condition, Category.assoc])
  have hfac : u ≫ v = pullback.map f₀ g₀ f₁ g₁ l r b wL wR := by
    apply pullback.hom_ext
    · simp only [u, v, rel, pullback.map, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
    · simp only [u, v, pullback.map, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc]
  have hpb1 : IsPullback (pullback.fst f₀ g₀) u rel (pullback.fst (pullback.snd f₁ b) g₀) := by
    have outer : IsPullback (u ≫ pullback.snd (pullback.snd f₁ b) g₀) (pullback.fst f₀ g₀)
        g₀ (rel ≫ pullback.snd f₁ b) := by
      simpa only [u, rel, pullback.lift_snd] using (IsPullback.of_hasPullback f₀ g₀).flip
    exact (IsPullback.of_right outer (by simp [u])
      (IsPullback.of_hasPullback (pullback.snd f₁ b) g₀).flip).flip
  have hpb2 : IsPullback (pullback.snd (pullback.snd f₁ b) g₀) v r (pullback.snd f₁ g₁) := by
    have outer : IsPullback (v ≫ pullback.fst f₁ g₁) (pullback.snd (pullback.snd f₁ b) g₀)
        f₁ (r ≫ g₁) := by
      have hp := (IsPullback.of_hasPullback (pullback.snd f₁ b) g₀).paste_horiz
        (IsPullback.of_hasPullback f₁ b)
      simpa only [v, pullback.lift_fst, ← wR] using hp
    exact (IsPullback.of_right outer (by simp [v]) (IsPullback.of_hasPullback f₁ g₁)).flip
  rw [← hfac]
  exact trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations.of_isPullback hpb1 hrel)
    (trivialKanFibrations.of_isPullback hpb2 hr)

theorem restrictedUnder_iff_of_square {A B A' B' X Y V : SSet.{u}}
    (i : A ⟶ B) (j : A' ⟶ B') [Mono i] [Mono j]
    (a : A ⟶ A') (b : B ⟶ B') (w : i ≫ b = a ≫ j)
    (d : B' ⟶ X) (q : X ⟶ Y) [InnerFibration q] (v : V ⟶ X)
    (hA : trivialKanFibrations (simplicialUndercategoryRelativeComparison a (j ≫ d) q))
    (hB : trivialKanFibrations (underRestrict b d))
    (hY : trivialKanFibrations (underRestrict b (d ≫ q))) :
    trivialKanFibrations (restrictedUnder j d q v) ↔
      trivialKanFibrations (restrictedUnder i (b ≫ d) q v) := by
  let d₀ := i ≫ b ≫ d
  let d₁ := j ≫ d
  let left : simplicialUndercategory d₁ ⟶ simplicialUndercategory d₀ :=
    simplicialUndercategoryChange d₁ a (𝟙 X) (by simpa [d₀, d₁, Category.assoc] using
      (congrArg (· ≫ d) w.symm))
  let base : simplicialUndercategory (d₁ ≫ q) ⟶ simplicialUndercategory (d₀ ≫ q) :=
    simplicialUndercategoryChange (d₁ ≫ q) a (𝟙 Y) (by
      simpa [d₀, d₁, Category.assoc] using congrArg (· ≫ d ≫ q) w.symm)
  have wL : underPost d₁ q ≫ base = left ≫ underPost d₀ q := by
    dsimp only [left, base]
    rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
    simp only [Category.comp_id, Category.id_comp]
  have wR : underRestrict j (d ≫ q) ≫ base =
      underRestrict b (d ≫ q) ≫ underRestrict i ((b ≫ d) ≫ q) := by
    dsimp only [base, underRestrict]
    erw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
    exact underChange_congr _ _ w.symm _ _
  let bot : relativeSimplicialUndercategory j d q ⟶
      relativeSimplicialUndercategory i (b ≫ d) q :=
    pullback.map _ _ _ _ left (underRestrict b (d ≫ q)) base wL wR
  have hrel : trivialKanFibrations (pullback.lift left (underPost d₁ q) wL.symm :
      simplicialUndercategory d₁ ⟶ pullback (underPost d₀ q) base) := by
    have prove {g : A ⟶ X} (hg : a ≫ d₁ = g) :
        trivialKanFibrations (pullback.lift
          (simplicialUndercategoryChange d₁ a (𝟙 X) (by simpa using hg))
          (underPost d₁ q)
          (show _ = _ from by
            rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
            simp only [Category.comp_id, Category.id_comp]) :
          simplicialUndercategory d₁ ⟶ pullback (underPost g q)
            (simplicialUndercategoryChange (d₁ ≫ q) a (𝟙 Y) (by
              simpa [Category.assoc] using congrArg (· ≫ q) hg))) := by
      subst g
      have e' : simplicialUndercategoryRelativeComparison a d₁ q = pullback.lift
          (underRestrict a d₁) (underPost d₁ q) (by
            rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
            simp only [Category.comp_id, Category.id_comp]) := by
        apply pullback.hom_ext
        · rw [simplicialUndercategoryRelativeComparison_fst, pullback.lift_fst]
        · rw [simplicialUndercategoryRelativeComparison_snd, pullback.lift_snd]
      rw [← e']; exact hA
    exact prove (congrArg (· ≫ d) w.symm)
  have hbot : trivialKanFibrations bot :=
    trivialKanFibrations_pullbackMap_of_relativeComparison_and_right wL wR hrel hY
  have wBot : bot ≫ relativeSimplicialUndercategoryProjection i (b ≫ d) q =
      relativeSimplicialUndercategoryProjection j d q := by
    simp only [bot, pullback.map, relativeSimplicialUndercategoryProjection, pullback.lift_fst_assoc, left]
    rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id]
  have wTop : underRestrict b d ≫ simplicialUndercategoryProjection (b ≫ d) =
      simplicialUndercategoryProjection d := by
    rw [simplicialUndercategoryChange_projection, Category.comp_id]
  have wNat : underRestrict b d ≫ simplicialUndercategoryRelativeComparison i (b ≫ d) q =
      simplicialUndercategoryRelativeComparison j d q ≫ bot := by
    apply pullback.hom_ext
    · simp only [Category.assoc, simplicialUndercategoryRelativeComparison_fst, bot, pullback.map,
        pullback.lift_fst, simplicialUndercategoryRelativeComparison_fst_assoc, left, underRestrict]
      rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
      exact underChange_congr _ _ w _ _
    · simp only [Category.assoc, simplicialUndercategoryRelativeComparison_snd, bot, pullback.map,
        pullback.lift_snd, simplicialUndercategoryRelativeComparison_snd_assoc]
      rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
      simp only [Category.comp_id, Category.id_comp]
  have square : overPullbackMap (underRestrict b d) wTop v ≫ restrictedUnder i (b ≫ d) q v =
      restrictedUnder j d q v ≫ overPullbackMap bot wBot v := by
    apply pullback.hom_ext
    · simp only [overPullbackMap, pullback.map, restrictedUnder, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, wNat]
    · simp [overPullbackMap, restrictedUnder]
  apply trivialKanFibrations_iff_of_square square
    (trivialKanFibrations.of_isPullback (isPullback_overPullbackMap _ wTop v) hB)
    (trivialKanFibrations.of_isPullback (isPullback_overPullbackMap _ wBot v) hbot)
  · exact (isLeftFibration_iff_leftFibrations _).2
      (LeanFormalizations.Quasicategories.leftFibrations.of_isPullback
        (isPullback_overPullbackMap _ _ _)
        ((isLeftFibration_iff_leftFibrations _).1
          (isLeftFibration_simplicialUndercategoryRelativeComparison j d q)))
  · exact (isLeftFibration_iff_leftFibrations _).2
      (LeanFormalizations.Quasicategories.leftFibrations.of_isPullback
        (isPullback_overPullbackMap _ _ _)
        ((isLeftFibration_iff_leftFibrations _).1
          (isLeftFibration_simplicialUndercategoryRelativeComparison i (b ≫ d) q)))

private theorem trivialKanFibrations_restrict_equivalenceEdge {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsEquivalenceEdge e) :
    trivialKanFibrations
      (simplicialUndercategoryChange (r := stdSimplex.δ (1 : Fin 2) ≫ e) e
        (stdSimplex.δ (1 : Fin 2)) (𝟙 X) (by simp)) := by
  let p : X ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from X
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : InnerFibration p := (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 ‹X.Quasicategory›
  have hc : IsCocartesianEdge p e := by
    let f := Edge.mk' (SSet.yonedaEquiv e)
    have hf : SSet.yonedaEquiv.symm f.edge = e := SSet.yonedaEquiv.symm_apply_apply e
    rw [← hf]
    have : IsIso (homMk f) :=
      ((HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff f).1 (hf.symm ▸ he))
    exact isCocartesianEdge_of_isIso_homMk p f
  exact trivialKanFibrations_simplicialUndercategoryRestrict_of_isCocartesianEdge_degenerate p e hc
    ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem isRightAnodyne_apexEdge (K : SSet.{u}) :
    IsRightAnodyne (lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from _ ≫ simplicialRightConePoint.app K)) := by
  have hpt : IsRightAnodyne (simplicialRightConePoint.app K) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2
      (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point K)
  have hw : IsRightAnodyne ((Δ[1] : SSet.{u}) ◁ simplicialRightConePoint.app K) :=
    hpt.whiskerLeft (Δ[1] : SSet.{u})
  let e : (Δ[1] : SSet.{u}) ≅ Δ[1] ⊗ Δ[0] :=
    { hom := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
      inv := fst _ _
      hom_inv_id := lift_fst _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hfac : e.hom ≫ ((Δ[1] : SSet.{u}) ◁ simplicialRightConePoint.app K) =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _ ≫ simplicialRightConePoint.app K) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [e]
  have arr : Arrow.mk ((Δ[1] : SSet.{u}) ◁ simplicialRightConePoint.app K) ≅
      Arrow.mk (lift (𝟙 (Δ[1] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from _ ≫ simplicialRightConePoint.app K)) :=
    Arrow.isoMk e.symm (Iso.refl _) (by simp [← hfac])
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at hw ⊢
  exact fun _ _ r hr ↦ (HasLiftingProperty.iff_of_arrow_iso_left arr r).1 (hw r hr)

private theorem isRightAnodyne_incl₁ (A : SSet.{u}) :
    IsRightAnodyne (lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 A)) := by
  have hfac : SSet.ι₁ ≫ (β_ A (Δ[1] : SSet.{u})).hom =
      lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 A) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    · simp
  have arr : Arrow.mk (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ≅
      Arrow.mk (lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 A)) :=
    Arrow.isoMk (Iso.refl A) (β_ A (Δ[1] : SSet.{u})) (by simpa using hfac.symm)
  rw [isRightAnodyne_iff_rightAnodyneExtensions]
  exact fun _ _ r hr ↦ (HasLiftingProperty.iff_of_arrow_iso_left arr r).1
    (LeanFormalizations.Quasicategories.rightAnodyneExtensions_terminalCylinderEndpoint A r hr)

theorem isWeakOperadicColimit_iff_of_cocartesianHomotopy {K : SSet.{u}}
    (hq : IsCocartesianFibration q)
    {p₀ p₁ : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})}
    (H : SSet.Homotopy p₀ p₁)
    (hCoc : ∀ x, IsCocartesianEdge q
      (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h ≫ (activeSubcomplex (q ≫ r)).ι))
    (hApexEq : IsEquivalenceEdge
      (lift (SSet.const (simplicialRightConeVertex K)) (𝟙 (Δ[1] : SSet.{u})) ≫
        H.h ≫ (activeSubcomplex (q ≫ r)).ι ≫ q)) :
    isWeakOperadicColimit r q p₀ ↔ isWeakOperadicColimit r q p₁ := by
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let : InnerFibration (activeSubcomplex (q ≫ r)).ι := innerFibration_activeSubcomplex (q ≫ r)
  let : InnerFibration (activeSubcomplex r).ι := innerFibration_activeSubcomplex r
  let : (activeSubcomplex (q ≫ r) : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (activeSubcomplex (q ≫ r)).ι
  let : (activeSubcomplex r : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (activeSubcomplex r).ι
  let qAct := activeMap (pX := q ≫ r) (pY := r) q rfl
  let : InnerFibration qAct :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (isPullback_activeSubcomplex r q) (mem_innerFibrations q))
  rw [isWeakOperadicColimit_iff_restrictedUnder, isWeakOperadicColimit_iff_restrictedUnder]
  let H' : (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}) :=
    (β_ (Δ[1] : SSet.{u}) (simplicialRightCone K)).hom ≫ H.h
  let leftEndpoint (i : Fin 2) (A : SSet.{u}) : A ⟶ (Δ[1] : SSet.{u}) ⊗ A :=
    lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ i) (𝟙 A)
  let coneApexEdge : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ simplicialRightCone K :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ simplicialRightConePoint.app K)
  have hConeApex : coneApexEdge = lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (simplicialRightConeVertex K)) := by
    have h : simplicialRightConePoint.app K = SSet.const (simplicialRightConeVertex K) :=
      (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (SSet.yonedaEquiv_symm_zero _)
    dsimp only [coneApexEdge]; rw [h, SSet.comp_const]
  have hH'0 : leftEndpoint 1 (simplicialRightCone K) ≫ H' = p₀ := by
    have h : leftEndpoint 1 (simplicialRightCone K) ≫ (β_ _ _).hom = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftEndpoint]
      · simp [leftEndpoint, SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    dsimp only [H']; erw [← Category.assoc, h]; exact H.h₀
  have hH'1 : leftEndpoint 0 (simplicialRightCone K) ≫ H' = p₁ := by
    have h : leftEndpoint 0 (simplicialRightCone K) ≫ (β_ _ _).hom = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftEndpoint]
      · simp [leftEndpoint, SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    dsimp only [H']; erw [← Category.assoc, h]; exact H.h₁
  have hCocAct : ∀ x : (simplicialRightCone K) _⦋0⦌,
      IsCocartesianEdge qAct (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ H') := by
    intro x
    refine isCocartesianEdge_of_isPullback (isPullback_activeSubcomplex r q) _ ?_
    have hswap : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ (β_ _ _).hom =
        lift (SSet.const x) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    dsimp only [H']
    erw [Category.assoc, ← Category.assoc (lift _ _), hswap]
    exact hCoc x
  have heAct : IsEquivalenceEdge ((coneApexEdge ≫ H') ≫ qAct) := by
    refine isEquivalenceEdge_activeSubcomplex r _ ?_
    rw [Category.assoc, Category.assoc, activeMap_ι]
    have hswap : coneApexEdge ≫ (β_ _ _).hom = lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) := by
      rw [hConeApex]; apply CartesianMonoidalCategory.hom_ext <;> simp
    dsimp only [H']
    erw [← Category.assoc coneApexEdge, hswap, Category.assoc]
    exact hApexEq
  have hepAct : IsEquivalenceEdge (coneApexEdge ≫ H') :=
    isEquivalenceEdge_of_cocartesian qAct _ (by rw [hConeApex]; exact hCocAct _) heAct
  have hInit : ∀ {X : SSet.{u}} [X.Quasicategory] (M : (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K ⟶ X),
      IsEquivalenceEdge (coneApexEdge ≫ M) →
      trivialKanFibrations (underRestrict (leftEndpoint 1 (simplicialRightCone K)) M) := by
    intro X _ M hM
    let a : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K := simplicialRightConePoint.app K
    let iL := leftEndpoint 1 (simplicialRightCone K)
    have w : a ≫ iL = stdSimplex.δ (1 : Fin 2) ≫ coneApexEdge := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [iL, leftEndpoint, coneApexEdge, Category.assoc, lift_fst, Category.comp_id]
        rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (a ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
          Category.id_comp]
      · simp only [iL, leftEndpoint, coneApexEdge, Category.assoc, lift_snd, Category.comp_id]
        rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
          (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
        exact (Category.id_comp _).symm
    let bot : simplicialUndercategory (coneApexEdge ≫ M) ⟶ simplicialUndercategory (a ≫ iL ≫ M) :=
      simplicialUndercategoryChange (coneApexEdge ≫ M) (stdSimplex.δ (1 : Fin 2)) (𝟙 X)
        (by simpa [Category.assoc] using congrArg (· ≫ M) w.symm)
    have hbot : trivialKanFibrations bot := by
      have aux {f : (Δ[0] : SSet.{u}) ⟶ X} (hf : stdSimplex.δ (1 : Fin 2) ≫ (coneApexEdge ≫ M) = f) :
          trivialKanFibrations
            (simplicialUndercategoryChange (coneApexEdge ≫ M) (stdSimplex.δ (1 : Fin 2)) (𝟙 X)
              (by simpa using hf)) := by
        subst f; exact trivialKanFibrations_restrict_equivalenceEdge (coneApexEdge ≫ M) hM
      exact aux (by rw [← Category.assoc, ← w, Category.assoc])
    have ha : IsRightAnodyne a :=
      (isRightAnodyne_iff_rightAnodyneExtensions _).2
        (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point K)
    have hcomp : underRestrict iL M ≫ underRestrict a (iL ≫ M) = underRestrict coneApexEdge M ≫ bot := by
      dsimp only [underRestrict, bot]
      rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
      exact underChange_congr _ _ w _ _
    let : Mono iL := mono_of_mono_fac (lift_snd _ _ : iL ≫ snd _ _ = 𝟙 _)
    apply trivialKanFibrations_of_isLeftFibration_of_comp_right
      (isLeftFibration_simplicialUndercategoryRestrict iL M)
      (trivialKanFibrations_simplicialUndercategoryRestrict a ha (iL ≫ M))
    rw [hcomp]
    exact trivialKanFibrations.comp_mem _ _
      (trivialKanFibrations_simplicialUndercategoryRestrict _ (isRightAnodyne_apexEdge K) M) hbot
  let k : K ⟶ simplicialRightCone K := simplicialRightConeDiagram.app K
  let j : (Δ[1] : SSet.{u}) ⊗ K ⟶ (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K := (Δ[1] : SSet.{u}) ◁ k
  let : Mono k := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  let : Mono j := ⟨fun g₁ g₂ h ↦ CartesianMonoidalCategory.hom_ext
    (by simpa [j] using congrArg (· ≫ fst _ _) h)
    ((cancel_mono k).1 (by simpa [j] using congrArg (· ≫ snd _ _) h))⟩
  have w (b : Fin 2) : k ≫ leftEndpoint b (simplicialRightCone K) = leftEndpoint b K ≫ j := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, leftEndpoint, lift_fst, j, CartesianMonoidalCategory.whiskerLeft_fst]
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (k ≫ stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from K)]
    · simp only [Category.assoc, leftEndpoint, lift_snd, j, CartesianMonoidalCategory.whiskerLeft_snd,
        Category.comp_id]
      rw [← Category.assoc, lift_snd, Category.id_comp]
  have hBase : trivialKanFibrations
      (simplicialUndercategoryRelativeComparison (leftEndpoint 1 K) (j ≫ H') qAct) := by
    apply trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_isCocartesian_natTrans
    intro x
    have eq : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ j =
        lift (𝟙 _) (SSet.const (k.app (op ⦋0⦌) x)) := by
      dsimp only [j]; rw [CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp]
    rw [← Category.assoc, eq]; exact hCocAct _
  have h₀ := restrictedUnder_iff_of_square k j (leftEndpoint 1 K) (leftEndpoint 1 _) (w 1)
    H' qAct (fiberOneSubcomplex (q ≫ r)).ι hBase (hInit H' hepAct) (hInit (H' ≫ qAct) heAct)
  have h₁ := restrictedUnder_iff_of_square k j (leftEndpoint 0 K) (leftEndpoint 0 _) (w 0)
    H' qAct (fiberOneSubcomplex (q ≫ r)).ι
    (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne _
      (isRightAnodyne_incl₁ _) _ _)
    (trivialKanFibrations_simplicialUndercategoryRestrict _ (isRightAnodyne_incl₁ _) H')
    (trivialKanFibrations_simplicialUndercategoryRestrict _ (isRightAnodyne_incl₁ _) (H' ≫ qAct))
  have hRes0 : trivialKanFibrations (restrictedUnder (simplicialJoinInl K (Δ[0] : SSet.{u})) p₀
      qAct (fiberOneSubcomplex (q ≫ r)).ι) ↔
      trivialKanFibrations (restrictedUnder k (leftEndpoint 1 (simplicialRightCone K) ≫ H')
        qAct (fiberOneSubcomplex (q ≫ r)).ι) :=
    iff_of_eq (congrArg (fun u ↦ trivialKanFibrations
      (restrictedUnder k u qAct (fiberOneSubcomplex (q ≫ r)).ι)) hH'0.symm)
  have hRes1 : trivialKanFibrations (restrictedUnder (simplicialJoinInl K (Δ[0] : SSet.{u})) p₁
      qAct (fiberOneSubcomplex (q ≫ r)).ι) ↔
      trivialKanFibrations (restrictedUnder k (leftEndpoint 0 (simplicialRightCone K) ≫ H')
        qAct (fiberOneSubcomplex (q ≫ r)).ι) :=
    iff_of_eq (congrArg (fun u ↦ trivialKanFibrations
      (restrictedUnder k u qAct (fiberOneSubcomplex (q ≫ r)).ι)) hH'1.symm)
  exact hRes0.trans (h₀.symm.trans (h₁.trans hRes1.symm))

/-- If a diagram `pFib` in a unary fiber `strictFiber q X` is a weak operadic `q`-colimit,
then it is a colimit diagram in `strictFiber q X`. -/
theorem isColimitDiagram_of_isWeakOperadicColimit_fiber {K : SSet.{u}}
    (hq : IsCocartesianFibration q)
    {X : O _⦋0⦌} (hX : r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1))
    (pFib : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber q X)
    (pAct : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}))
    (hp : pAct ≫ (activeSubcomplex (q ≫ r)).ι = pFib ≫ pullback.fst q (SSet.const X))
    (hw : isWeakOperadicColimit r q pAct) :
    IsColimitDiagram pFib := by
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let := quasicategory_strictFiber (p := q)
  let qAct := activeMap (pX := q ≫ r) (pY := r) q rfl
  let i := simplicialJoinInl K (Δ[0] : SSet.{u})
  let ψ := simplicialUndercategoryRelativeComparison i pAct qAct
  let evRel : relativeSimplicialUndercategory i pAct qAct ⟶ (activeSubcomplex r : SSet.{u}) :=
    pullback.snd _ _ ≫ underEv (pAct ≫ qAct)
  let incl := pullback.fst evRel (fiberOneSubcomplex r).ι
  have : Mono (pullback.fst q (SSet.const X)) :=
    ⟨fun _ _ w ↦ pullback.hom_ext w (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  let incX : strictFiber q X ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}) :=
    SSet.Subcomplex.lift (pullback.fst q (SSet.const X)) (by
      rintro ⟨n⟩ s ⟨t, rfl⟩ θ
      refine ⟨FinitePointed.obj 1, FinitePointed.obj 1, 𝟙 _, ?_, fun j ↦ ⟨j, rfl⟩⟩
      have hq' := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := q) (g := SSet.const X)) (op n)) t
      have hnat := ConcreteCategory.congr_hom ((q ≫ r).naturality θ.op) ((pullback.fst q _).app (op n) t)
      change (q ≫ r).app (op ⦋1⦌) (C.map θ.op ((pullback.fst q _).app (op n) t)) =
        FinitePointed.nerve.map θ.op ((q ≫ r).app (op n) ((pullback.fst q _).app (op n) t)) at hnat
      rw [hnat]
      have hq1 : (q ≫ r).app (op n) ((pullback.fst q (SSet.const X)).app (op n) t) =
          (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
            (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve).app (op n) ((pullback.snd q (SSet.const X)).app (op n) t) := by
        change r.app (op n) ((pullback.fst q (SSet.const X) ≫ q).app (op n) t) = _
        rw [hq']
        have hcr := ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.const_comp X r) (op n))
          ((pullback.snd q (SSet.const X)).app (op n) t)
        simpa [hX] using hcr
      rw [hq1]
      have hconst := ConcreteCategory.congr_hom ((SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve).naturality θ.op) ((pullback.snd q _).app (op n) t)
      change FinitePointed.nerve.map θ.op
        ((SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))).app (op n)
          ((pullback.snd q _).app (op n) t)) = _
      rw [← hconst]
      exact ComposableArrows.ext (by intro j; fin_cases j <;> rfl)
        (by intro j hj; cases j with | zero => rfl | succ m => dsimp at hj; omega))
  have hincX : incX ≫ (activeSubcomplex (q ≫ r)).ι = pullback.fst q (SSet.const X) :=
    SSet.Subcomplex.lift_ι _ _
  have hp_eq : pFib ≫ incX = pAct := (cancel_mono (activeSubcomplex (q ≫ r)).ι).1 (by
    rw [Category.assoc, hincX, hp])
  let XAct : (activeSubcomplex r : SSet.{u}) _⦋0⦌ :=
    ⟨X, fun θ ↦ ⟨FinitePointed.obj 1, FinitePointed.obj 1, 𝟙 _, by
      let z : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ :=
        SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
      have hθ : θ = z := by ext j; exact congrArg Fin.val (Fin.eq_zero _)
      subst hθ
      have hnat := ConcreteCategory.congr_hom (r.naturality z.op) X
      change r.app (op ⦋1⦌) (O.map z.op X) = FinitePointed.nerve.map z.op (r.app (op ⦋0⦌) X) at hnat
      rw [hnat, hX]
      exact ComposableArrows.ext (by intro j; fin_cases j <;> rfl)
        (by intro j hj; cases j with | zero => rfl | succ m => dsimp at hj; omega),
      fun j ↦ ⟨j, rfl⟩⟩⟩
  have hincX_q : incX ≫ qAct = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const XAct := by
    apply (cancel_mono (activeSubcomplex r).ι).1
    rw [Category.assoc, activeMap_ι, ← Category.assoc, hincX, pullback.condition,
      Category.assoc, SSet.const_comp]
    congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hpAct_q : pAct ≫ qAct = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const XAct := by
    rw [← hp_eq, Category.assoc, hincX_q, ← Category.assoc]
    congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let constConePt : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (pAct ≫ qAct) :=
    (simplicialUndercategoryHomEquiv (pAct ≫ qAct) Δ[0]).symm
      ⟨stdSimplex.isTerminalObj₀.from _ ≫ SSet.const XAct, by
        rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext _ (stdSimplex.isTerminalObj₀.from _),
          hpAct_q]⟩
  have hconstConePt_ev : constConePt ≫ underEv (pAct ≫ qAct) = SSet.const XAct := by
    rw [underEv_eq_projection, simplicialUndercategoryProjection_homEquiv]
    dsimp only [constConePt]
    rw [Equiv.apply_symm_apply, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 Δ[0]), Category.id_comp]
  let cX : simplicialUndercategory (i ≫ pFib) ⟶ relativeSimplicialUndercategory i pAct qAct :=
    pullback.lift
      (simplicialUndercategoryChange (i ≫ pFib) (𝟙 K) incX (by simp [hp_eq]))
      (stdSimplex.isTerminalObj₀.from _ ≫ constConePt)
      (by
        rw [simplicialUndercategoryChange_comp, Category.assoc]
        apply (simplicialUndercategoryHomEquiv (i ≫ pAct ≫ qAct) _).injective
        apply Subtype.ext
        have hL : (simplicialUndercategoryHomEquiv (i ≫ pAct ≫ qAct) _
            (simplicialUndercategoryChange (i ≫ pFib) (𝟙 K ≫ 𝟙 K) (incX ≫ qAct) _)).val =
            stdSimplex.isTerminalObj₀.from _ ≫ SSet.const XAct := by
          erw [simplicialUndercategoryHomEquiv_change]
          rw [hincX_q, ← Category.assoc]
          congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
        have hR : (simplicialUndercategoryHomEquiv (i ≫ pAct ≫ qAct) _
            (stdSimplex.isTerminalObj₀.from _ ≫ constConePt ≫
              simplicialUndercategoryChange (pAct ≫ qAct) i (𝟙 _) (by simp))).val =
            stdSimplex.isTerminalObj₀.from _ ≫ SSet.const XAct := by
          rw [← Category.assoc]
          erw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_change,
            Category.comp_id, simplicialUndercategoryHomEquiv_naturality]
          have h2 : (simplicialUndercategoryHomEquiv (pAct ≫ qAct) Δ[0] constConePt).val =
              stdSimplex.isTerminalObj₀.from _ ≫ SSet.const XAct := by
            dsimp only [constConePt]; rw [Equiv.apply_symm_apply]
          rw [h2, ← Category.assoc, ← Category.assoc]
          congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
        exact hL.trans hR.symm)
  let XFib1 : (fiberOneSubcomplex r : SSet.{u}) _⦋0⦌ :=
    ⟨XAct, fun v ↦ by
      have hv : v = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      subst hv
      change r.app (op ⦋0⦌) (((activeSubcomplex r : SSet.{u}).map (𝟙 _) XAct).1) = _
      rw [Functor.map_id]; exact hX⟩
  let cX' : simplicialUndercategory (i ≫ pFib) ⟶ pullback evRel (fiberOneSubcomplex r).ι :=
    pullback.lift cX (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const XFib1) (by
      dsimp only [evRel, cX]
      rw [pullback.lift_snd_assoc, Category.assoc, hconstConePt_ev, Category.assoc, SSet.const_comp]; rfl)
  let topMap : simplicialUndercategory pFib ⟶ simplicialUndercategory pAct :=
    simplicialUndercategoryChange pFib (𝟙 _) incX (by simp [hp_eq])
  have hsq : topMap ≫ ψ = underRestrict i pFib ≫ cX := by
    apply pullback.hom_ext
    · rw [Category.assoc, simplicialUndercategoryRelativeComparison_fst, Category.assoc,
        pullback.lift_fst]
      dsimp only [topMap, underRestrict]
      rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
      simp only [Category.id_comp, Category.comp_id]
    · rw [Category.assoc, simplicialUndercategoryRelativeComparison_snd, Category.assoc,
        pullback.lift_snd]
      apply (simplicialUndercategoryHomEquiv (pAct ≫ qAct) _).injective
      apply Subtype.ext
      dsimp only [topMap]
      rw [simplicialUndercategoryChange_comp]
      have hL : (simplicialUndercategoryHomEquiv (pAct ≫ qAct) _
          (simplicialUndercategoryChange pFib (𝟙 _ ≫ 𝟙 _) (incX ≫ qAct) _)).val =
          stdSimplex.isTerminalObj₀.from _ ≫ SSet.const XAct := by
        erw [simplicialUndercategoryHomEquiv_change]
        rw [hincX_q, ← Category.assoc]
        congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hR : (simplicialUndercategoryHomEquiv (pAct ≫ qAct) _
          (underRestrict i pFib ≫ stdSimplex.isTerminalObj₀.from _ ≫ constConePt)).val =
          stdSimplex.isTerminalObj₀.from _ ≫ SSet.const XAct := by
        rw [← Category.assoc]
        erw [simplicialUndercategoryHomEquiv_naturality]
        have h2 : (simplicialUndercategoryHomEquiv (pAct ≫ qAct) Δ[0] constConePt).val =
            stdSimplex.isTerminalObj₀.from _ ≫ SSet.const XAct := by
          dsimp only [constConePt]; rw [Equiv.apply_symm_apply]
        rw [h2, ← Category.assoc]
        congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
      exact hL.trans hR.symm
  have hpb : IsPullback topMap (underRestrict i pFib) ψ cX := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hsq) fun s ↦ ?_)
    let fCone := (simplicialUndercategoryHomEquiv pAct s.pt s.fst).val
    have hfCone_inl : HigherToposTheory.simplicialJoinInl _ s.pt ≫ fCone = pAct :=
      (simplicialUndercategoryHomEquiv pAct s.pt s.fst).property
    have hfCone_q : fCone ≫ (activeSubcomplex (q ≫ r)).ι ≫ q =
        stdSimplex.isTerminalObj₀.from _ ≫ SSet.const X := by
      have h2 := congrArg (· ≫ pullback.snd _ _) s.condition
      simp only [Category.assoc, simplicialUndercategoryRelativeComparison_snd, cX,
        pullback.lift_snd] at h2
      have h3 := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv (pAct ≫ qAct) s.pt u).val) h2
      dsimp only at h3
      erw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_change,
        ← Category.assoc, simplicialUndercategoryHomEquiv_naturality] at h3
      have h4 : (simplicialUndercategoryHomEquiv (pAct ≫ qAct) Δ[0] constConePt).val =
          stdSimplex.isTerminalObj₀.from _ ≫ SSet.const XAct := by
        dsimp only [constConePt]; rw [Equiv.apply_symm_apply]
      rw [h4, ← Category.assoc] at h3
      have h5 := congrArg (· ≫ (activeSubcomplex r).ι) h3
      simp only [Category.assoc, activeMap_ι, SSet.const_comp] at h5
      have h5' : fCone ≫ (activeSubcomplex (q ≫ r)).ι ≫ q =
          (HigherToposTheory.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (s.snd ≫ stdSimplex.isTerminalObj₀.from _)) ≫
            stdSimplex.isTerminalObj₀.from _) ≫ SSet.const X := by
        have hLHS : HigherToposTheory.simplicialJoinBifunctor.map (𝟙 _ ×ₘ s.fst) ≫
            HigherToposTheory.simplicialJoinBifunctor.map (𝟙 _ ×ₘ 𝟙 _) ≫
            (simplicialUndercategoryHomEquiv pAct _ (𝟙 _)).val = fCone := by
          rw [← HigherToposTheory.simplicialJoinBifunctor.map_comp,
            Category.comp_id, ← Category.comp_id (𝟙 _)]
          have hn := (simplicialUndercategoryHomEquiv_naturality pAct s.fst (𝟙 _)).symm
          rw [Category.comp_id] at hn; exact hn
        simpa [Category.assoc, hLHS] using h5
      rw [h5']; congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let fFib : HigherToposTheory.simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) s.pt ⟶ strictFiber q X :=
      pullback.lift (fCone ≫ (activeSubcomplex (q ≫ r)).ι) (stdSimplex.isTerminalObj₀.from _) hfCone_q
    have hfFib_inc : fFib ≫ incX = fCone := (cancel_mono (activeSubcomplex (q ≫ r)).ι).1 (by
      rw [Category.assoc, hincX, pullback.lift_fst])
    have hfFib_inl : HigherToposTheory.simplicialJoinInl _ s.pt ≫ fFib = pFib := by
      apply (cancel_mono (pullback.fst q (SSet.const X))).1
      rw [Category.assoc, ← hincX, ← Category.assoc, hfFib_inc, hfCone_inl, hp]
    let l : s.pt ⟶ simplicialUndercategory pFib :=
      (simplicialUndercategoryHomEquiv pFib s.pt).symm ⟨fFib, hfFib_inl⟩
    have hl1 : l ≫ topMap = s.fst := by
      apply (simplicialUndercategoryHomEquiv pAct s.pt).injective
      apply Subtype.ext
      erw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_change]
      change HigherToposTheory.simplicialJoinBifunctor.map (𝟙 _ ×ₘ l) ≫
        HigherToposTheory.simplicialJoinBifunctor.map (𝟙 _ ×ₘ 𝟙 _) ≫
        (simplicialUndercategoryHomEquiv pFib _ (𝟙 _)).val ≫ incX = fCone
      rw [← Category.assoc, ← Category.assoc,
        HigherToposTheory.simplicialJoinBifunctor.map_id, Category.comp_id,
        ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id]
      dsimp only [l]; rw [Equiv.apply_symm_apply]; exact hfFib_inc
    have hl2 : l ≫ underRestrict i pFib = s.snd := by
      apply (simplicialUndercategoryHomEquiv (i ≫ pFib) s.pt).injective
      apply Subtype.ext
      have h1 := congrArg (· ≫ pullback.fst _ _) s.condition
      simp only [Category.assoc, simplicialUndercategoryRelativeComparison_fst, cX,
        pullback.lift_fst] at h1
      have h2 := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv (i ≫ pAct) s.pt u).val) h1
      apply (cancel_mono (pullback.fst q (SSet.const X))).1
      rw [← hincX, ← Category.assoc, ← Category.assoc]
      have hL : (simplicialUndercategoryHomEquiv (i ≫ pFib) s.pt (l ≫ underRestrict i pFib)).val ≫ incX =
          (simplicialUndercategoryHomEquiv (i ≫ pAct) s.pt (s.fst ≫ underRestrict i pAct)).val := by
        rw [← hl1, Category.assoc]
        have hnat := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv (i ≫ pAct) s.pt u).val)
          (show l ≫ topMap ≫ underRestrict i pAct =
            l ≫ underRestrict i pFib ≫
              simplicialUndercategoryChange (i ≫ pFib) (𝟙 K) incX (by simp [hp_eq]) by
            dsimp only [topMap, underRestrict]
            rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
            simp only [Category.id_comp, Category.comp_id])
        dsimp only at hnat
        rw [hnat, ← Category.assoc]
        erw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_change]
        rw [HigherToposTheory.simplicialJoinBifunctor.map_id, Category.id_comp, ← Category.assoc,
          ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id]
      have hR : (simplicialUndercategoryHomEquiv (i ≫ pFib) s.pt s.snd).val ≫ incX =
          (simplicialUndercategoryHomEquiv (i ≫ pAct) s.pt
            (s.snd ≫ simplicialUndercategoryChange (i ≫ pFib) (𝟙 K) incX (by simp [hp_eq]))).val := by
        erw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_change]
        rw [HigherToposTheory.simplicialJoinBifunctor.map_id, Category.id_comp, ← Category.assoc,
          ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id]
      rw [hL, h2, ← hR]
    refine ⟨l, hl1, hl2, fun {l'} h1 h2 ↦ ?_⟩
    apply (simplicialUndercategoryHomEquiv pFib s.pt).injective
    apply Subtype.ext
    apply (cancel_mono (pullback.fst q (SSet.const X))).1
    rw [← hincX, ← Category.assoc, ← Category.assoc]
    have hEq (u : s.pt ⟶ simplicialUndercategory pFib) :
        (simplicialUndercategoryHomEquiv pFib s.pt u).val ≫ incX =
          (simplicialUndercategoryHomEquiv pAct s.pt (u ≫ topMap)).val := by
      dsimp only [topMap]
      erw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_change]
      rw [HigherToposTheory.simplicialJoinBifunctor.map_id, Category.id_comp, ← Category.assoc,
        ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id]
    rw [hEq l', hEq l, h1, hl1]
  have hpb' : IsPullback (pullback.lift topMap (underRestrict i pFib ≫ cX') (by
      rw [Category.assoc, pullback.lift_fst]; exact hsq))
      (underRestrict i pFib) (pullback.snd ψ incl) cX' := by
    have outer : IsPullback topMap (underRestrict i pFib) ψ (cX' ≫ incl) := by
      simpa [cX', incl] using hpb
    exact IsPullback.of_right outer (by simp) (IsPullback.of_hasPullback ψ incl)
  exact (isColimitDiagram_iff_trivialKanFibrations_restrict pFib).2
    (trivialKanFibrations.of_isPullback hpb' hw)

/-- Converse: an operadic `q`-colimit diagram in `activeSubcomplex (q ≫ r)` whose apex lies over
`FinitePointed.obj 1` is an ordinary `q`-colimit diagram. -/
theorem isRelativeColimitDiagram_of_isOperadicColimit {K : SSet.{u}}
    (hr : IsInfinityOperad r) (hq : IsCocartesianFibration q) (hqr : IsInfinityOperad (q ≫ r))
    (hPres : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H → Preserves K F)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}))
    (hApex1 : r.app (op ⦋0⦌) ((p ≫ (activeSubcomplex (q ≫ r)).ι ≫ q).app (op ⦋0⦌)
      (simplicialRightConeVertex K)) = ComposableArrows.mk₀ (FinitePointed.obj 1))
    (hp : isOperadicColimit r q p) :
    IsRelativeColimitDiagram q (p ≫ (activeSubcomplex (q ≫ r)).ι) := by
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 ‹_›
  obtain ⟨Y₀, -, hY₀, -⟩ := hqr.2.2 (FinitePointed.obj 0) (fun i ↦ Fin.elim0 i.down)
    (fun i ↦ Fin.elim0 i.down)
  obtain ⟨G, ⟨N, hN, π₁, _, hVert, _⟩, hwG⟩ := hp Y₀
  have hN0 : N = FinitePointed.obj 0 := by
    have h := hN.symm.trans hY₀
    exact congrArg (fun c : ComposableArrows FinitePointed.{u} 0 ↦ c.obj 0) h
  subst hN0
  have hfinProj1_active : ∀ (M : FinitePointed.{u}), isActive (finProj₁ M (FinitePointed.obj 0)) := by
    intro M k
    have hk : k.down.val < M.arity := by have := k.down.isLt; dsimp at this; omega
    exact ⟨⟨⟨k.down.val, hk⟩⟩, by simp [finProj₁]⟩
  have hπ₁_range : SSet.Subcomplex.range π₁.h ≤ activeSubcomplex (q ≫ r) := by
    rintro ⟨n⟩ _ ⟨⟨s, t⟩, rfl⟩ θ
    let s' : (activeSubcomplex (q ≫ r) : SSet.{u}) _⦋1⦌ := (activeSubcomplex (q ≫ r) : SSet.{u}).map θ.op s
    let t' : (Δ[1] : SSet.{u}) _⦋1⦌ := (Δ[1] : SSet.{u}).map θ.op t
    have hnat : (q ≫ r).app (op ⦋1⦌) (C.map θ.op (π₁.h.app (op n) (s, t))) =
        (q ≫ r).app (op ⦋1⦌) (π₁.h.app (op ⦋1⦌) (s', t')) := by
      have h1 := ConcreteCategory.congr_hom (π₁.h.naturality θ.op) (s, t)
      exact congrArg ((q ≫ r).app (op ⦋1⦌)) h1.symm
    rw [hnat]
    rcases Fin.le_or_lt (stdSimplex.objEquiv t' 0) (stdSimplex.objEquiv t' 1) with _ | _
    · by_cases ht0 : stdSimplex.objEquiv t' 0 = stdSimplex.objEquiv t' 1
      · by_cases hval : stdSimplex.objEquiv t' 0 = 0
        · have ht' : (SSet.yonedaEquiv.symm (s', t') : (Δ[1] : SSet.{u}) ⟶ _) =
              SSet.yonedaEquiv.symm s' ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext
            · apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; simp
            · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
              ext z; fin_cases z
              · exact hval
              · exact ht0.symm.trans hval
          obtain ⟨M, M', α, hα, hact⟩ := (G.app (op ⦋1⦌) s').2 (𝟙 ⦋1⦌)
          refine ⟨M, M', α, ?_, hact⟩
          have heq : π₁.h.app (op ⦋1⦌) (s', t') = (G.app (op ⦋1⦌) s').1 := by
            have h1 := congrArg SSet.yonedaEquiv (congrArg (· ≫ π₁.h) ht')
            rw [Category.assoc, π₁.h₀, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
            exact h1
          rw [heq]; simpa using hα
        · have hval1 : stdSimplex.objEquiv t' 0 = 1 := by
            have hlt : (stdSimplex.objEquiv t' 0).val < 2 := (stdSimplex.objEquiv t' 0).isLt
            have hne : (stdSimplex.objEquiv t' 0).val ≠ 0 := fun h ↦ hval (Fin.ext h)
            exact Fin.ext (by omega)
          have ht' : (SSet.yonedaEquiv.symm (s', t') : (Δ[1] : SSet.{u}) ⟶ _) =
              SSet.yonedaEquiv.symm s' ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; simp
            · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
              ext z; fin_cases z
              · exact hval1
              · exact ht0.symm.trans hval1
          obtain ⟨M, M', α, hα, hact⟩ := s'.2 (𝟙 ⦋1⦌)
          refine ⟨M, M', α, ?_, hact⟩
          have heq : π₁.h.app (op ⦋1⦌) (s', t') = s'.1 := by
            have h1 := congrArg SSet.yonedaEquiv (congrArg (· ≫ π₁.h) ht')
            rw [Category.assoc, π₁.h₁, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
            exact h1
          rw [heq]; simpa using hα
      · have hval0 : stdSimplex.objEquiv t' 0 = 0 := by
          have hm : (stdSimplex.objEquiv t' 0).val ≤ (stdSimplex.objEquiv t' 1).val :=
            (stdSimplex.objEquiv t').toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
          have h1 : (stdSimplex.objEquiv t' 0).val < 2 := (stdSimplex.objEquiv t' 0).isLt
          have h2 : (stdSimplex.objEquiv t' 1).val < 2 := (stdSimplex.objEquiv t' 1).isLt
          have hne : (stdSimplex.objEquiv t' 0).val ≠ (stdSimplex.objEquiv t' 1).val :=
            fun h ↦ ht0 (Fin.ext h)
          exact Fin.ext (by dsimp; omega)
        have hval1 : stdSimplex.objEquiv t' 1 = 1 := by
          have hm : (stdSimplex.objEquiv t' 0).val ≤ (stdSimplex.objEquiv t' 1).val :=
            (stdSimplex.objEquiv t').toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
          have h1 : (stdSimplex.objEquiv t' 0).val < 2 := (stdSimplex.objEquiv t' 0).isLt
          have h2 : (stdSimplex.objEquiv t' 1).val < 2 := (stdSimplex.objEquiv t' 1).isLt
          have hne : (stdSimplex.objEquiv t' 0).val ≠ (stdSimplex.objEquiv t' 1).val :=
            fun h ↦ ht0 (Fin.ext h)
          exact Fin.ext (by dsimp; omega)
        let σ : (Δ[2] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}) ⊗ Δ[1] :=
          lift (stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm s')
            (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩))
        have hσ1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (s', t') := by
          apply CartesianMonoidalCategory.hom_ext
          · apply SSet.yonedaEquiv.injective
            have hds : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
              apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
              ext z; fin_cases z <;> rfl
            rw [Category.assoc, lift_fst, ← Category.assoc, hds, Category.id_comp,
              Equiv.apply_symm_apply]
            erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
          · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
            rw [Category.assoc, lift_snd]
            erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            ext z; fin_cases z
            · exact hval0.symm
            · exact hval1.symm
        have hσ2 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm s' ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · apply SSet.yonedaEquiv.injective
            rw [Category.assoc, lift_fst, ← Category.assoc]
            have hds : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
              apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
              ext z; fin_cases z <;> rfl
            rw [hds, Category.id_comp]; simp
          · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
            ext z; fin_cases z <;> rfl
        let v₁ : (activeSubcomplex (q ≫ r) : SSet.{u}) _⦋0⦌ :=
          (activeSubcomplex (q ≫ r) : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op s'
        have hσ0 : stdSimplex.δ (0 : Fin 3) ≫ σ = lift (SSet.const v₁) (𝟙 Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply SSet.yonedaEquiv.injective
            rw [Category.assoc, lift_fst, ← Category.assoc]
            have h1 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
                stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2) := by
              apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
              ext z; fin_cases z <;> rfl
            rw [h1, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
              SSet.comp_const]
            simp [v₁]
          · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
            ext z; fin_cases z <;> rfl
        let comp2 : ComposableArrows FinitePointed.{u} 2 :=
          SSet.yonedaEquiv (σ ≫ π₁.h ≫ q ≫ r)
        obtain ⟨M, M', α, hα, hactα⟩ := (G.app (op ⦋1⦌) s').2 (𝟙 ⦋1⦌)
        obtain ⟨M₂, hM₂⟩ := ComposableArrows.mk₀_surjective ((q ≫ r).app (op ⦋0⦌) v₁.1)
        have hcomp_d0 := congrArg SSet.yonedaEquiv (congrArg (· ≫ π₁.h ≫ q ≫ r) hσ0)
        rw [← Category.assoc (lift (SSet.const v₁) (𝟙 Δ[1])), (hVert v₁ M₂ hM₂).2.1] at hcomp_d0
        refine ⟨comp2.obj 0, comp2.obj 2, comp2.map' 0 2, ?_, ?_⟩
        · have hd1 := congrArg SSet.yonedaEquiv (congrArg (· ≫ π₁.h ≫ q ≫ r) hσ1)
          have hL : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ ≫ π₁.h ≫ q ≫ r) =
              ComposableArrows.mk₁ (comp2.map' 0 2) := by
            rw [stdSimplex.δ_comp_yonedaEquiv]
            exact ComposableArrows.ext (by intro j; fin_cases j <;> rfl)
              (by intro j hj; cases j with | zero => simp [comp2] | succ m => dsimp at hj; omega)
          rw [Category.assoc, hL] at hd1
          erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hd1
          exact hd1.symm
        · have h01 : isActive (comp2.map' 0 1) := by
            have hd2 := congrArg SSet.yonedaEquiv (congrArg (· ≫ π₁.h ≫ q ≫ r) hσ2)
            rw [Category.assoc, Category.assoc, π₁.h₀_assoc] at hd2
            have hL : FinitePointed.nerve.map (SimplexCategory.δ (2 : Fin 3)).op comp2 =
                ComposableArrows.mk₁ α := by
              rw [← stdSimplex.δ_comp_yonedaEquiv]
              have h2 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm s' ≫ G ≫ (activeSubcomplex (q ≫ r)).ι ≫ q ≫ r) =
                  ComposableArrows.mk₁ α := by
                erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; simpa using hα
              exact hd2.trans h2
            have h0 : comp2.obj 0 = M := Functor.congr_obj hL 0
            have h1 : comp2.obj 1 = M' := Functor.congr_obj hL 1
            have hm := Functor.congr_hom hL (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
            rw [isActive_iff_preimage]
            have h01_eq : comp2.map' 0 1 = eqToHom h0 ≫ α ≫ eqToHom h1.symm := by
              simpa [ComposableArrows.mk₁] using hm
            rw [h01_eq]
            exact FinitePointed.active_comp _ _ _ _ _ (FinitePointed.active_iso _ _ (eqToIso _))
              (FinitePointed.active_comp _ _ _ _ _ ((isActive_iff_preimage α).1 hactα)
                (FinitePointed.active_iso _ _ (eqToIso _)))
          have h12 : isActive (comp2.map' 1 2) := by
            have hL : FinitePointed.nerve.map (SimplexCategory.δ (0 : Fin 3)).op comp2 =
                ComposableArrows.mk₁ (finProj₁ M₂ (FinitePointed.obj 0)) := by
              rw [← stdSimplex.δ_comp_yonedaEquiv]
              rw [Category.assoc] at hcomp_d0
              simpa [nerveEdge] using hcomp_d0
            have h0 : comp2.obj 1 = FinitePointed.obj (M₂.arity + (FinitePointed.obj 0).arity) :=
              Functor.congr_obj hL 0
            have h1 : comp2.obj 2 = M₂ := Functor.congr_obj hL 1
            have hm := Functor.congr_hom hL (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
            rw [isActive_iff_preimage]
            have h12_eq : comp2.map' 1 2 =
                eqToHom h0 ≫ finProj₁ M₂ (FinitePointed.obj 0) ≫ eqToHom h1.symm := by
              simpa [ComposableArrows.mk₁] using hm
            rw [h12_eq]
            exact FinitePointed.active_comp _ _ _ _ _ (FinitePointed.active_iso _ _ (eqToIso _))
              (FinitePointed.active_comp _ _ _ _ _ ((isActive_iff_preimage _).1 (hfinProj1_active M₂))
                (FinitePointed.active_iso _ _ (eqToIso _)))
          have hcomp_eq : comp2.map' 0 2 = comp2.map' 0 1 ≫ comp2.map' 1 2 :=
            (comp2.map_comp (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
              (homOfLE (show (1 : Fin 3) ≤ 2 by decide))).symm
          rw [hcomp_eq, isActive_iff_preimage]
          exact FinitePointed.active_comp _ _ _ _ _
            ((isActive_iff_preimage _).1 h01) ((isActive_iff_preimage _).1 h12)
    · exfalso; exact not_lt_of_ge ((stdSimplex.objEquiv t').toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)) ‹_›
  let π₁Act : SSet.Homotopy (p ≫ G) p :=
    { h := (p ▷ Δ[1]) ≫ SSet.Subcomplex.lift π₁.h hπ₁_range
      h₀ := (cancel_mono (activeSubcomplex (q ≫ r)).ι).1 (by
        change (SSet.ι₀ ≫ (p ▷ Δ[1]) ≫ SSet.Subcomplex.lift π₁.h hπ₁_range) ≫ _ = (p ≫ G) ≫ _
        rw [Category.assoc, Category.assoc, SSet.Subcomplex.lift_ι, SSet.ι₀_comp_assoc, π₁.h₀,
          Category.assoc])
      h₁ := (cancel_mono (activeSubcomplex (q ≫ r)).ι).1 (by
        change (SSet.ι₁ ≫ (p ▷ Δ[1]) ≫ SSet.Subcomplex.lift π₁.h hπ₁_range) ≫ _ = p ≫ _
        rw [Category.assoc, Category.assoc, SSet.Subcomplex.lift_ι, SSet.ι₁_comp_assoc, π₁.h₁])
      rel := by ext _ ⟨x, _⟩; exact x.property.elim }
  have hInert0 : ∀ (M' : FinitePointed.{u}), FinitePointed.IsInert (finProj₁ M' (FinitePointed.obj 0)) := by
    intro M' j
    refine ⟨some ⟨⟨j.down.val, by have := j.down.isLt; dsimp; omega⟩⟩, ?_, fun x hx ↦ ?_⟩
    · dsimp only [finProj₁]; simp
    · rcases x with - | ⟨⟨x⟩⟩
      · cases hx
      · dsimp only [finProj₁] at hx
        have h1 : x.val < M'.arity := by have := x.isLt; dsimp at this; omega
        simp only [Option.bind_some, h1, ↓reduceDIte] at hx
        have hval := congrArg (fun z : ULift.{u} (Fin M'.arity) ↦ z.down.val) (Option.some.inj hx)
        exact congrArg (fun v ↦ some (ULift.up v)) (Fin.ext hval)
  have hLiftSplit : ∀ {M' : FinitePointed.{u}} (e : (Δ[1] : SSet.{u}) ⟶ C),
      e ≫ q ≫ r = nerveEdge (finProj₁ M' (FinitePointed.obj 0)) → IsCocartesianEdge (q ≫ r) e →
      IsCocartesianEdge q e ∧ IsCocartesianEdge r (e ≫ q) := by
    intro M' e he_base he_coc
    let eEdge : SSet.Edge (C.δ (1 : Fin 2) (SSet.yonedaEquiv e))
        (C.δ (0 : Fin 2) (SSet.yonedaEquiv e)) :=
      SSet.Edge.mk (SSet.yonedaEquiv e) rfl rfl
    have heOver : EdgeOver (q ≫ r) eEdge (finProj₁ M' (FinitePointed.obj 0)) := by
      apply (symm_edge_comp_eq_nerveEdge_iff _ _).1
      simpa [eEdge] using he_base
    have heLift : IsCocartesianLift (q ≫ r) eEdge (finProj₁ M' (FinitePointed.obj 0)) :=
      ⟨heOver, by simpa [eEdge] using he_coc⟩
    have hsplit := hr.1.isCocartesianLift_map hq (hInert0 M') heLift
    refine ⟨by simpa [eEdge] using hsplit.2, ?_⟩
    have h2 := hsplit.1.2
    rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] at h2
    simpa [eEdge] using h2
  have hwp : isWeakOperadicColimit r q p := by
    refine (isWeakOperadicColimit_iff_of_cocartesianHomotopy hq π₁Act ?_ ?_).1 hwG
    · intro x
      change IsCocartesianEdge q (lift (SSet.const x) (𝟙 Δ[1]) ≫
        ((p ▷ Δ[1]) ≫ SSet.Subcomplex.lift π₁.h hπ₁_range) ≫ (activeSubcomplex (q ≫ r)).ι)
      rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc,
        CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      obtain ⟨Mx, hMx⟩ := ComposableArrows.mk₀_surjective ((q ≫ r).app (op ⦋0⦌) (p.app (op ⦋0⦌) x).1)
      exact (hLiftSplit _ (hVert (p.app (op ⦋0⦌) x) Mx hMx).2.1 (hVert (p.app (op ⦋0⦌) x) Mx hMx).2.2.1).1
    · change IsEquivalenceEdge (lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫
        ((p ▷ Δ[1]) ≫ SSet.Subcomplex.lift π₁.h hπ₁_range) ≫ (activeSubcomplex (q ≫ r)).ι ≫ q)
      erw [Category.assoc, ← Category.assoc (SSet.Subcomplex.lift _ _), SSet.Subcomplex.lift_ι,
        ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      let x₀ := p.app (op ⦋0⦌) (simplicialRightConeVertex K)
      obtain ⟨Mx, hMx⟩ := ComposableArrows.mk₀_surjective ((q ≫ r).app (op ⦋0⦌) x₀.1)
      have hr_coc := (hLiftSplit _ (hVert x₀ Mx hMx).2.1 (hVert x₀ Mx hMx).2.2.1).2
      have hover : (lift (SSet.const x₀) (𝟙 Δ[1]) ≫ π₁.h ≫ q) ≫ r = nerveEdge (finProj₁ Mx (FinitePointed.obj 0)) := by
        simpa [Category.assoc] using (hVert x₀ Mx hMx).2.1
      have hisoFin : IsIso (finProj₁ Mx (FinitePointed.obj 0)) := by
        refine ⟨⟨fun a ↦ a.map fun k ↦ ⟨⟨k.down.val, by have := k.down.isLt; dsimp; omega⟩⟩, rfl⟩, ?_, ?_⟩
        · apply Pointed.Hom.ext; funext a; cases a with
          | none => rfl
          | some k =>
            have hk : k.down.val < Mx.arity := by have := k.down.isLt; dsimp at this; omega
            simp [finProj₁, hk]
        · apply Pointed.Hom.ext; funext a; cases a with
          | none => rfl
          | some k => simp [finProj₁, k.down.isLt]
      have heqN : IsEquivalenceEdge (nerveEdge (finProj₁ Mx (FinitePointed.obj 0))) := by
        rw [HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
        exact (isIso_homMk_nerve_iff (nerve.edgeMk _)).2 (by rw [nerve.homEquiv_edgeMk]; exact hisoFin)
      exact isEquivalenceEdge_of_cocartesian r _ (by simpa [Category.assoc] using hr_coc) (hover ▸ heqN)
  let c : simplicialRightCone K ⟶ C := p ≫ (activeSubcomplex (q ≫ r)).ι
  obtain ⟨cFib, Hc, hHcq, hHccoc, hHcap⟩ := exists_cocartesian_push_to_apex_fiber hq c
  have hHc_range : SSet.Subcomplex.range Hc.h ≤ activeSubcomplex (q ≫ r) := by
    rintro ⟨n⟩ _ ⟨st, rfl⟩ θ
    have hq' := ConcreteCategory.congr_hom (NatTrans.congr_app hHcq (op n)) st
    have hnat : (q ≫ r).app (op ⦋1⦌) (C.map θ.op (Hc.h.app (op n) st)) =
        r.app (op ⦋1⦌) (O.map θ.op ((rightConeContraction K ≫ c ≫ q).app (op n) st)) := by
      have h1 := ConcreteCategory.congr_hom (q.naturality θ.op) (Hc.h.app (op n) st)
      change q.app (op ⦋1⦌) (C.map θ.op (Hc.h.app (op n) st)) =
        O.map θ.op (q.app (op n) (Hc.h.app (op n) st)) at h1
      change r.app (op ⦋1⦌) (q.app (op ⦋1⦌) (C.map θ.op (Hc.h.app (op n) st))) = _
      rw [h1]; exact congrArg (fun u ↦ r.app (op ⦋1⦌) (O.map θ.op u)) hq'
    rw [hnat]
    let u := ((rightConeContraction K ≫ p ≫ activeMap (pX := q ≫ r) (pY := r) q rfl).app (op n) st)
    obtain ⟨M, N', α, hα, hact⟩ := u.2 θ
    refine ⟨M, N', α, ?_, hact⟩
    have hu_eq : u.1 = (rightConeContraction K ≫ c ≫ q).app (op n) st := by
      change (rightConeContraction K ≫ p ≫ activeMap (pX := q ≫ r) (pY := r) q rfl ≫
        (activeSubcomplex r).ι).app (op n) st = _
      rw [activeMap_ι]; rfl
    rw [← hu_eq]; exact hα
  let HcAct : SSet.Homotopy p (SSet.Subcomplex.lift (cFib ≫ pullback.fst q (SSet.const _)) (by
      rintro ⟨n⟩ _ ⟨x, rfl⟩
      rw [← Hc.h₁]
      exact hHc_range (op n) ⟨(x, stdSimplex.objMk (OrderHom.const _ (1 : Fin 2))), rfl⟩)) :=
    { h := SSet.Subcomplex.lift Hc.h hHc_range
      h₀ := (cancel_mono (activeSubcomplex (q ≫ r)).ι).1 (by
        change (SSet.ι₀ ≫ SSet.Subcomplex.lift Hc.h hHc_range) ≫ _ = p ≫ _
        rw [Category.assoc, SSet.Subcomplex.lift_ι, Hc.h₀]; rfl)
      h₁ := (cancel_mono (activeSubcomplex (q ≫ r)).ι).1 (by
        change (SSet.ι₁ ≫ SSet.Subcomplex.lift Hc.h hHc_range) ≫ _ = _ ≫ _
        erw [Category.assoc, SSet.Subcomplex.lift_ι, Hc.h₁, SSet.Subcomplex.lift_ι])
      rel := by ext _ ⟨x, _⟩; exact x.property.elim }
  have hwcFib : isWeakOperadicColimit r q
      (SSet.Subcomplex.lift (cFib ≫ pullback.fst q (SSet.const _)) _) := by
    refine (isWeakOperadicColimit_iff_of_cocartesianHomotopy hq HcAct ?_ ?_).1 hwp
    · intro x
      rw [Category.assoc, SSet.Subcomplex.lift_ι, ← homEdge_yoneda Hc x]; exact hHccoc x
    · rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc,
        ← homEdge_yoneda Hc (simplicialRightConeVertex K), hHcap]
      exact isEquivalenceEdge_const _
  have hcFib_colim : IsColimitDiagram cFib :=
    isColimitDiagram_of_isWeakOperadicColimit_fiber hq hApex1 cFib _
      (SSet.Subcomplex.lift_ι _ _) hwcFib
  exact (isRelativeColimitDiagram_iff_apex_fiber_colimit hq hPres c cFib Hc hHccoc hHcap).2 hcFib_colim

end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
