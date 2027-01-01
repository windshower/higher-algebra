module

public import HigherAlgebra.BarrBeck.PlanarStrings
public import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherAlgebra.Operad.NerveCriterion
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.NerveFiberIso
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import HigherAlgebra.Quasicategory.SectionRestriction
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter2.NerveCartesianFibrations
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter3.RelativeNerveCocartesian
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Enriched string fibrations for strict simplicial monoid actions

This module constructs the enriched string fibrations `StrM_all`, `StrM_en`, `StrM_0`,
and the endomorphism operad `EndOpG` over `nerve DeltaOp` for a strict simplicial monoid
action, proving that `q_G : EndOpG A G₀ hG₀ ⟶ nerve DeltaOp` is a coCartesian fibration
(Higher Algebra, Lemma 4.7.1.27(4)-(5)).
-/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift isTerminalTensorUnit)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv relativeNerve
  relativeNerveFiberInclusion relativeNerveFiberIso relativeNerveMap relativeNerveProjection
  relativeNerveReindex isPullback_relativeNerveFiber isPullback_relativeNerveReindex)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal boundaryLastVertex rightMappingSpace
   rightMappingSpaceMap rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

@[expose] public section

namespace HigherAlgebra.BarrBeck

noncomputable section

namespace SimplicialMonoidAction

variable (A : SimplicialMonoidAction.{u})

abbrev F0 : DeltaOp.{u} ⥤ SSet.{u} := cutTrue ⋙ A.functor

abbrev FE : DeltaOp.{u} ⥤ SSet.{u} := cutFalse ⋙ A.functor

abbrev πE : A.F0 ⟶ A.FE := CategoryTheory.Functor.whiskerRight cutDropMod A.functor

abbrev M0 : SSet.{u} := relativeNerve A.F0

abbrev p0 : A.M0 ⟶ nerve DeltaOp.{u} := relativeNerveProjection A.F0

abbrev ME : SSet.{u} := relativeNerve A.FE

abbrev pE : A.ME ⟶ nerve DeltaOp.{u} := relativeNerveProjection A.FE

abbrev L_E : A.M0 ⟶ A.ME := relativeNerveMap A.πE

theorem L_E_comp_pE : A.L_E ≫ A.pE = A.p0 :=
  HigherToposTheory.relativeNerveMap_projection A.πE

theorem quasicategory_F0 [A.E.Quasicategory] [A.M.Quasicategory] (n : DeltaOp.{u}) :
    (A.F0.obj n).Quasicategory :=
  A.quasicategory_fiberObj (cutTrue.obj n)

theorem quasicategory_FE [A.E.Quasicategory] [A.M.Quasicategory] (n : DeltaOp.{u}) :
    (A.FE.obj n).Quasicategory :=
  A.quasicategory_fiberObj (cutFalse.obj n)

theorem quasicategory_M0 [A.E.Quasicategory] [A.M.Quasicategory] : A.M0.Quasicategory :=
  HigherToposTheory.RelativeNerve.quasicategory_relativeNerve A.quasicategory_F0

theorem quasicategory_ME [A.E.Quasicategory] [A.M.Quasicategory] : A.ME.Quasicategory :=
  HigherToposTheory.RelativeNerve.quasicategory_relativeNerve A.quasicategory_FE

theorem isCocartesianFibration_p0 [A.E.Quasicategory] [A.M.Quasicategory] :
    IsCocartesianFibration A.p0 :=
  HigherToposTheory.RelativeNerve.isCocartesianFibration_relativeNerveProjection A.quasicategory_F0

theorem isCocartesianFibration_pE [A.E.Quasicategory] [A.M.Quasicategory] :
    IsCocartesianFibration A.pE :=
  HigherToposTheory.RelativeNerve.isCocartesianFibration_relativeNerveProjection A.quasicategory_FE

/-- `L_E : M0 ⟶ ME` preserves coCartesian edges. -/
theorem isCocartesianEdge_comp_LE [A.E.Quasicategory] [A.M.Quasicategory]
    {e : (Δ[1] : SSet.{u}) ⟶ A.M0} (he : IsCocartesianEdge A.p0 e) :
    IsCocartesianEdge A.pE (e ≫ A.L_E) := by
  have hF0 := A.quasicategory_F0
  have hFE := A.quasicategory_FE
  obtain ⟨inv⟩ := (HigherToposTheory.RelativeNerve.isCocartesianEdge_iff_isEquivalenceInTarget
    hF0 e).1 he
  apply HigherToposTheory.RelativeNerve.isCocartesianEdge_of_isEquivalenceInTarget hFE
  refine ⟨(inv.map (A.πE.app _)).ofEq ?_⟩
  rw [SSet.Edge.map_edge]
  exact (SSet.yonedaEquiv_comp (HigherToposTheory.RelativeNerve.edgeTargetValue e)
    (A.πE.app _)).symm

/-! ### Enriched string fibrations `StrM_all`, `StrM_en`, `StrM_0`, and `EndOpG` -/

open HigherToposTheory.CocartesianSliceExponentials

def σPoOver :
    Over.mk (𝟙 (nerve DeltaOp.{u})) ⟶ exponential (nerveMap πPo.{u}) (nerve DeltaOp.{u}) :=
  (transposeEquiv (nerveMap πPo.{u}) (𝟙 (nerve DeltaOp.{u})) (nerve DeltaOp.{u})).symm
    (pullback.fst (nerveMap πPo.{u}) (𝟙 _) ≫ nerveMap jPo.{u})

abbrev σPo : nerve DeltaOp.{u} ⟶
    (exponential (nerveMap πPo.{u}) (nerve DeltaOp.{u})).left :=
  σPoOver.{u}.left

theorem σPo_over : σPo.{u} ≫ (exponential (nerveMap πPo.{u}) (nerve DeltaOp.{u})).hom =
    𝟙 (nerve DeltaOp.{u}) :=
  Over.w σPoOver.{u}

def σPo0Over :
    Over.mk (𝟙 (nerve DeltaOp.{u})) ⟶ exponential (nerveMap πPo0.{u}) (nerve DeltaOp.{u}) :=
  (transposeEquiv (nerveMap πPo0.{u}) (𝟙 (nerve DeltaOp.{u})) (nerve DeltaOp.{u})).symm
    (pullback.fst (nerveMap πPo0.{u}) (𝟙 _) ≫ nerveMap jPo0.{u})

abbrev σPo0 : nerve DeltaOp.{u} ⟶
    (exponential (nerveMap πPo0.{u}) (nerve DeltaOp.{u})).left :=
  σPo0Over.{u}.left

theorem σPo0_over : σPo0.{u} ≫ (exponential (nerveMap πPo0.{u}) (nerve DeltaOp.{u})).hom =
    𝟙 (nerve DeltaOp.{u}) :=
  Over.w σPo0Over.{u}

abbrev StrM_all : SSet.{u} :=
  pullback (postcompose (nerveMap πPo.{u}) A.p0) σPo.{u}

abbrev q_all : A.StrM_all ⟶ nerve DeltaOp.{u} :=
  pullback.snd (postcompose (nerveMap πPo.{u}) A.p0) σPo.{u}

abbrev StrM_0 : SSet.{u} :=
  pullback (postcompose (nerveMap πPo0.{u}) A.p0) σPo0.{u}

abbrev q_0 : A.StrM_0 ⟶ nerve DeltaOp.{u} :=
  pullback.snd (postcompose (nerveMap πPo0.{u}) A.p0) σPo0.{u}

theorem isCocartesianFibration_q_all [A.E.Quasicategory] [A.M.Quasicategory] :
    IsCocartesianFibration A.q_all := by
  have : A.M0.Quasicategory := A.quasicategory_M0
  have hp : IsCocartesianFibration (postcompose (nerveMap πPo.{u}) A.p0) :=
    isCocartesianFibration_postcompose (nerveMap πPo.{u}) A.p0
      isCartesianFibration_nerveMap_πPo A.isCocartesianFibration_p0
  exact HigherToposTheory.isCocartesianFibration_of_isPullback
    (IsPullback.of_hasPullback _ _) hp

theorem isCocartesianFibration_q_0 [A.E.Quasicategory] [A.M.Quasicategory] :
    IsCocartesianFibration A.q_0 := by
  have : A.M0.Quasicategory := A.quasicategory_M0
  have hp : IsCocartesianFibration (postcompose (nerveMap πPo0.{u}) A.p0) :=
    isCocartesianFibration_postcompose (nerveMap πPo0.{u}) A.p0
      isCartesianFibration_nerveMap_πPo0 A.isCocartesianFibration_p0
  exact HigherToposTheory.isCocartesianFibration_of_isPullback
    (IsPullback.of_hasPullback _ _) hp

def strAllOverMap {K : SSet.{u}} (f : K ⟶ A.StrM_all) :
    Over.mk (f ≫ A.q_all) ⟶ exponential (nerveMap πPo.{u}) A.M0 :=
  Over.homMk (f ≫ pullback.fst _ _) (by
    rw [Category.assoc, ← postcompose_hom (nerveMap πPo.{u}) A.p0,
      ← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc,
      σPo_over, Category.comp_id]; rfl)

def strAllTranspose {K : SSet.{u}} (f : K ⟶ A.StrM_all) :
    pullback (nerveMap πPo.{u}) (f ≫ A.q_all) ⟶ A.M0 :=
  transposeEquiv (nerveMap πPo.{u}) (f ≫ A.q_all) A.M0 (A.strAllOverMap f)

theorem strAllTranspose_over {K : SSet.{u}} (f : K ⟶ A.StrM_all) :
    A.strAllTranspose f ≫ A.p0 = pullback.fst (nerveMap πPo.{u}) (f ≫ A.q_all) ≫ nerveMap jPo.{u} := by
  have h1 := transposeEquiv_postcompose (nerveMap πPo.{u}) (f ≫ A.q_all) (A.strAllOverMap f) A.p0
  have h2 : A.strAllOverMap f ≫ postcomposeOver (nerveMap πPo.{u}) A.p0 =
      Over.homMk (f ≫ A.q_all) (Category.comp_id _) ≫ σPoOver.{u} := by
    apply CommaMorphism.ext
    · change (f ≫ pullback.fst _ _) ≫ postcompose (nerveMap πPo.{u}) A.p0 = (f ≫ A.q_all) ≫ σPo.{u}
      rw [Category.assoc, pullback.condition, Category.assoc]
    · exact Subsingleton.elim _ _
  dsimp only [strAllTranspose]
  rw [← h1, h2]
  have h3 := transposeEquiv_precompose (nerveMap πPo.{u})
    (Over.homMk (f ≫ A.q_all) (Category.comp_id _) :
      Over.mk (f ≫ A.q_all) ⟶ Over.mk (𝟙 (nerve DeltaOp.{u})))
    σPoOver.{u}
  rw [h3]
  have h4 : transposeEquiv (nerveMap πPo.{u}) (𝟙 (nerve DeltaOp.{u})) (nerve DeltaOp.{u})
      σPoOver.{u} = pullback.fst (nerveMap πPo.{u}) (𝟙 _) ≫ nerveMap jPo.{u} :=
    Equiv.apply_symm_apply _ _
  rw [h4, ← Category.assoc]
  congr 1
  exact Over.whiskerLeft_left_fst (Over.homMk (f ≫ A.q_all) (Category.comp_id _) :
    Over.mk (f ≫ A.q_all) ⟶ Over.mk (𝟙 (nerve DeltaOp.{u})))

def strAllLift {K : SSet.{u}} (k : K ⟶ nerve DeltaOp.{u})
    (g : pullback (nerveMap πPo.{u}) k ⟶ A.M0)
    (hg : g ≫ A.p0 = pullback.fst (nerveMap πPo.{u}) k ≫ nerveMap jPo.{u}) :
    K ⟶ A.StrM_all :=
  let φ : Over.mk k ⟶ exponential (nerveMap πPo.{u}) A.M0 :=
    (transposeEquiv (nerveMap πPo.{u}) k A.M0).symm g
  pullback.lift φ.left k (by
    have hφ : φ ≫ postcomposeOver (nerveMap πPo.{u}) A.p0 =
        Over.homMk k (Category.comp_id _) ≫ σPoOver.{u} := by
      apply (transposeEquiv (nerveMap πPo.{u}) k (nerve DeltaOp.{u})).injective
      rw [transposeEquiv_postcompose, Equiv.apply_symm_apply, hg,
        transposeEquiv_precompose]
      have h4 : transposeEquiv (nerveMap πPo.{u}) (𝟙 (nerve DeltaOp.{u})) (nerve DeltaOp.{u})
          σPoOver.{u} = pullback.fst (nerveMap πPo.{u}) (𝟙 _) ≫ nerveMap jPo.{u} :=
        Equiv.apply_symm_apply _ _
      rw [h4, ← Category.assoc]
      symm; congr 1
      exact Over.whiskerLeft_left_fst (Over.homMk k (Category.comp_id _) :
        Over.mk k ⟶ Over.mk (𝟙 (nerve DeltaOp.{u})))
    exact congrArg CommaMorphism.left hφ)

theorem strAllLift_q_all {K : SSet.{u}} (k : K ⟶ nerve DeltaOp.{u})
    (g : pullback (nerveMap πPo.{u}) k ⟶ A.M0)
    (hg : g ≫ A.p0 = pullback.fst (nerveMap πPo.{u}) k ≫ nerveMap jPo.{u}) :
    A.strAllLift k g hg ≫ A.q_all = k :=
  pullback.lift_snd _ _ _

def str0OverMap {K : SSet.{u}} (f : K ⟶ A.StrM_0) :
    Over.mk (f ≫ A.q_0) ⟶ exponential (nerveMap πPo0.{u}) A.M0 :=
  Over.homMk (f ≫ pullback.fst _ _) (by
    rw [Category.assoc, ← postcompose_hom (nerveMap πPo0.{u}) A.p0,
      ← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc,
      σPo0_over, Category.comp_id]; rfl)

def str0Transpose {K : SSet.{u}} (f : K ⟶ A.StrM_0) :
    pullback (nerveMap πPo0.{u}) (f ≫ A.q_0) ⟶ A.M0 :=
  transposeEquiv (nerveMap πPo0.{u}) (f ≫ A.q_0) A.M0 (A.str0OverMap f)

theorem str0Transpose_over {K : SSet.{u}} (f : K ⟶ A.StrM_0) :
    A.str0Transpose f ≫ A.p0 = pullback.fst (nerveMap πPo0.{u}) (f ≫ A.q_0) ≫ nerveMap jPo0.{u} := by
  have h1 := transposeEquiv_postcompose (nerveMap πPo0.{u}) (f ≫ A.q_0) (A.str0OverMap f) A.p0
  have h2 : A.str0OverMap f ≫ postcomposeOver (nerveMap πPo0.{u}) A.p0 =
      Over.homMk (f ≫ A.q_0) (Category.comp_id _) ≫ σPo0Over.{u} := by
    apply CommaMorphism.ext
    · change (f ≫ pullback.fst _ _) ≫ postcompose (nerveMap πPo0.{u}) A.p0 = (f ≫ A.q_0) ≫ σPo0.{u}
      rw [Category.assoc, pullback.condition, Category.assoc]
    · exact Subsingleton.elim _ _
  dsimp only [str0Transpose]
  rw [← h1, h2, transposeEquiv_precompose]
  have h4 : transposeEquiv (nerveMap πPo0.{u}) (𝟙 (nerve DeltaOp.{u})) (nerve DeltaOp.{u})
      σPo0Over.{u} = pullback.fst (nerveMap πPo0.{u}) (𝟙 _) ≫ nerveMap jPo0.{u} :=
    Equiv.apply_symm_apply _ _
  rw [h4, ← Category.assoc]
  congr 1
  exact Over.whiskerLeft_left_fst (Over.homMk (f ≫ A.q_0) (Category.comp_id _) :
    Over.mk (f ≫ A.q_0) ⟶ Over.mk (𝟙 (nerve DeltaOp.{u})))

def str0Lift {K : SSet.{u}} (k : K ⟶ nerve DeltaOp.{u})
    (g : pullback (nerveMap πPo0.{u}) k ⟶ A.M0)
    (hg : g ≫ A.p0 = pullback.fst (nerveMap πPo0.{u}) k ≫ nerveMap jPo0.{u}) :
    K ⟶ A.StrM_0 :=
  let φ : Over.mk k ⟶ exponential (nerveMap πPo0.{u}) A.M0 :=
    (transposeEquiv (nerveMap πPo0.{u}) k A.M0).symm g
  pullback.lift φ.left k (by
    have hφ : φ ≫ postcomposeOver (nerveMap πPo0.{u}) A.p0 =
        Over.homMk k (Category.comp_id _) ≫ σPo0Over.{u} := by
      apply (transposeEquiv (nerveMap πPo0.{u}) k (nerve DeltaOp.{u})).injective
      rw [transposeEquiv_postcompose, Equiv.apply_symm_apply, hg, transposeEquiv_precompose]
      have h4 : transposeEquiv (nerveMap πPo0.{u}) (𝟙 (nerve DeltaOp.{u})) (nerve DeltaOp.{u})
          σPo0Over.{u} = pullback.fst (nerveMap πPo0.{u}) (𝟙 _) ≫ nerveMap jPo0.{u} :=
        Equiv.apply_symm_apply _ _
      rw [h4, ← Category.assoc]
      symm; congr 1
      exact Over.whiskerLeft_left_fst (Over.homMk k (Category.comp_id _) :
        Over.mk k ⟶ Over.mk (𝟙 (nerve DeltaOp.{u})))
    exact congrArg CommaMorphism.left hφ)

theorem str0Lift_q_0 {K : SSet.{u}} (k : K ⟶ nerve DeltaOp.{u})
    (g : pullback (nerveMap πPo0.{u}) k ⟶ A.M0)
    (hg : g ≫ A.p0 = pullback.fst (nerveMap πPo0.{u}) k ≫ nerveMap jPo0.{u}) :
    A.str0Lift k g hg ≫ A.q_0 = k :=
  pullback.lift_snd _ _ _

theorem nerveMap_comp_eq {C₁ C₂ C₃ : Type u} [SmallCategory C₁] [SmallCategory C₂]
    [SmallCategory C₃] (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

def po0ToPoPullback {K : SSet.{u}} (k : K ⟶ nerve DeltaOp.{u}) :
    pullback (nerveMap πPo0.{u}) k ⟶ pullback (nerveMap πPo.{u}) k :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap inclPo0.{u}) (pullback.snd _ _)
    (by
      rw [Category.assoc, nerveMap_comp_eq, inclPo0_comp_πPo]
      exact pullback.condition)

def restAll : A.StrM_all ⟶ A.StrM_0 :=
  A.str0Lift A.q_all (po0ToPoPullback A.q_all ≫
    pullback.map (nerveMap πPo.{u}) A.q_all (nerveMap πPo.{u}) (𝟙 A.StrM_all ≫ A.q_all)
      (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
    A.strAllTranspose (𝟙 A.StrM_all)) (by
    rw [Category.assoc, Category.assoc, A.strAllTranspose_over (𝟙 A.StrM_all),
      ← Category.assoc (pullback.map _ _ _ _ _ _ _ _ _), pullback.lift_fst, Category.comp_id,
      ← Category.assoc, po0ToPoPullback, pullback.lift_fst, Category.assoc, nerveMap_comp_eq])

theorem restAll_comp_q_0 : A.restAll ≫ A.q_0 = A.q_all :=
  A.str0Lift_q_0 _ _ _

def evalFiberEdge (v : A.StrM_all _⦋0⦌)
    {n : DeltaOp.{u}} (hn : A.q_all.app (op ⦋0⦌) v = ComposableArrows.mk₀ n)
    {i i' j' j : Fin (n.len.down + 1)} (hi : i ≤ i') (hij' : i' ≤ j') (hj : j' ≤ j) :
    (Δ[1] : SSet.{u}) ⟶ A.M0 :=
  let vMap : (Δ[0] : SSet.{u}) ⟶ A.StrM_all := SSet.const v
  let inc : (Δ[1] : SSet.{u}) ⟶ pullback (nerveMap πPo.{u}) (vMap ≫ A.q_all) :=
    pullback.lift (nerveEdge (poFiberHom n hi hij' hj)) (stdSimplex.isTerminalObj₀.from _) (by
      have hv : vMap ≫ A.q_all = SSet.const (HigherToposTheory.nerveVertex n) := by
        rw [SSet.const_comp]; exact congrArg SSet.const hn
      rw [hv, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      have h1 : SSet.yonedaEquiv (nerveEdge (poFiberHom n hi hij' hj)) =
          ComposableArrows.mk₁ (poFiberHom n hi hij' hj) :=
        Equiv.apply_symm_apply _ _
      rw [h1]
      refine ComposableArrows.ext₁ rfl rfl ?_
      change 𝟙 n = (𝟙 n ≫ 𝟙 n) ≫ 𝟙 n
      simp)
  inc ≫ A.strAllTranspose vMap

def IsEnrichedString (v : A.StrM_all _⦋0⦌) : Prop :=
  ∀ (n : DeltaOp.{u}) (hn : A.q_all.app (op ⦋0⦌) v = ComposableArrows.mk₀ n),
    (∀ (i i' j : Fin (n.len.down + 1)) (hi : i ≤ i') (hj : i' ≤ j),
      IsCocartesianEdge A.p0 (A.evalFiberEdge v hn hi hj (le_refl j))) ∧
    (∀ (i i' j' j : Fin (n.len.down + 1)) (hi : i ≤ i') (hij' : i' ≤ j') (hj : j' ≤ j),
      IsCocartesianEdge A.pE (A.evalFiberEdge v hn hi hij' hj ≫ A.L_E))

abbrev StrM_en : A.StrM_all.Subcomplex :=
  fullSubcategory A.StrM_all fun x ↦ A.IsEnrichedString (HomotopyCategory.objEquiv x)

abbrev q_en : (A.StrM_en : SSet.{u}) ⟶ nerve DeltaOp.{u} :=
  A.StrM_en.ι ≫ A.q_all

abbrev restEn : (A.StrM_en : SSet.{u}) ⟶ A.StrM_0 :=
  A.StrM_en.ι ≫ A.restAll

def constStr0 (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) :
    nerve DeltaOp.{u} ⟶ A.StrM_0 :=
  A.str0Lift (𝟙 (nerve DeltaOp.{u})) (SSet.const G₀) (by
    have hconst : (SSet.const G₀ : pullback (nerveMap πPo0.{u}) (𝟙 _) ⟶ A.M0) ≫ A.p0 =
        SSet.const (HigherToposTheory.nerveVertex (deltaObj 0)) := by
      rw [SSet.const_comp]; exact congrArg SSet.const hG₀
    rw [hconst]
    apply SSet.hom_ext; intro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro x
    refine ComposableArrows.ext (fun i ↦ (jPo0_obj _).symm) (fun i hi ↦ ?_)
    change DeltaOpHom.mk _ = DeltaOpHom.mk _
    congr 1; ext t
    have h1 : ∀ a b : Fin 1, a.val = b.val := fun a b ↦ congrArg Fin.val (Subsingleton.elim a b)
    exact h1 _ _)

theorem constStr0_comp_q_0 (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) :
    A.constStr0 G₀ hG₀ ≫ A.q_0 = 𝟙 (nerve DeltaOp.{u}) :=
  A.str0Lift_q_0 _ _ _

abbrev EndOpG (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) :
    SSet.{u} :=
  pullback A.restEn (A.constStr0 G₀ hG₀)

abbrev q_G (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) :
    A.EndOpG G₀ hG₀ ⟶ nerve DeltaOp.{u} :=
  pullback.snd A.restEn (A.constStr0 G₀ hG₀)

/-! ### CoCartesian fibration proofs for `StrM_en` and `EndOpG` -/

/-- Naturality of `strAllTranspose` under precomposition `u : K' ⟶ K`. -/
theorem strAllTranspose_precomp {K' K : SSet.{u}} (u : K' ⟶ K) (f : K ⟶ A.StrM_all) :
    A.strAllTranspose (u ≫ f) =
      pullback.map (nerveMap πPo.{u}) ((u ≫ f) ≫ A.q_all) (nerveMap πPo.{u}) (f ≫ A.q_all)
        (𝟙 _) u (𝟙 _) (by simp) (by simp [Category.assoc]) ≫ A.strAllTranspose f := by
  let uOver : Over.mk ((u ≫ f) ≫ A.q_all) ⟶ Over.mk (f ≫ A.q_all) :=
    Over.homMk u (Category.assoc u f A.q_all).symm
  have h1 : A.strAllOverMap (u ≫ f) = uOver ≫ A.strAllOverMap f := by
    apply CommaMorphism.ext
    · change (u ≫ f) ≫ pullback.fst _ _ = u ≫ f ≫ pullback.fst _ _
      rw [Category.assoc]
    · exact Subsingleton.elim _ _
  dsimp only [strAllTranspose]
  rw [h1, transposeEquiv_precompose]
  congr 1

/-- Naturality of `strAllTranspose` with an equality `u ≫ f = g`. -/
theorem strAllTranspose_precomp_eq {K' K : SSet.{u}} (u : K' ⟶ K)
    (f : K ⟶ A.StrM_all) (g : K' ⟶ A.StrM_all) (h : u ≫ f = g) :
    A.strAllTranspose g =
      pullback.map (nerveMap πPo.{u}) (g ≫ A.q_all) (nerveMap πPo.{u}) (f ≫ A.q_all)
        (𝟙 _) u (𝟙 _) (by simp) (by simp [← h, Category.assoc]) ≫ A.strAllTranspose f := by
  subst h
  exact A.strAllTranspose_precomp u f

/-- Naturality of `str0Transpose` under precomposition `u : K' ⟶ K`. -/
theorem str0Transpose_precomp {K' K : SSet.{u}} (u : K' ⟶ K) (f : K ⟶ A.StrM_0) :
    A.str0Transpose (u ≫ f) =
      pullback.map (nerveMap πPo0.{u}) ((u ≫ f) ≫ A.q_0) (nerveMap πPo0.{u}) (f ≫ A.q_0)
        (𝟙 _) u (𝟙 _) (by simp) (by simp [Category.assoc]) ≫ A.str0Transpose f := by
  let uOver : Over.mk ((u ≫ f) ≫ A.q_0) ⟶ Over.mk (f ≫ A.q_0) :=
    Over.homMk u (Category.assoc u f A.q_0).symm
  have h1 : A.str0OverMap (u ≫ f) = uOver ≫ A.str0OverMap f := by
    apply CommaMorphism.ext
    · change (u ≫ f) ≫ pullback.fst _ _ = u ≫ f ≫ pullback.fst _ _
      rw [Category.assoc]
    · exact Subsingleton.elim _ _
  dsimp only [str0Transpose]
  rw [h1, transposeEquiv_precompose]
  congr 1

/-- `strAllTranspose` of `strAllLift` recovers the original diagram. -/
theorem strAllTranspose_strAllLift {K : SSet.{u}} (k : K ⟶ nerve DeltaOp.{u})
    (g : pullback (nerveMap πPo.{u}) k ⟶ A.M0)
    (hg : g ≫ A.p0 = pullback.fst (nerveMap πPo.{u}) k ≫ nerveMap jPo.{u}) :
    A.strAllTranspose (A.strAllLift k g hg) =
      pullback.map (nerveMap πPo.{u}) (A.strAllLift k g hg ≫ A.q_all) (nerveMap πPo.{u}) k
        (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [strAllLift_q_all]) ≫ g := by
  have hq : A.strAllLift k g hg ≫ A.q_all = k := A.strAllLift_q_all k g hg
  let e : Over.mk (A.strAllLift k g hg ≫ A.q_all) ⟶ Over.mk k := Over.homMk (𝟙 K) (by simp [hq])
  have h1 : A.strAllOverMap (A.strAllLift k g hg) =
      e ≫ (transposeEquiv (nerveMap πPo.{u}) k A.M0).symm g := by
    apply CommaMorphism.ext
    · change A.strAllLift k g hg ≫ pullback.fst _ _ = 𝟙 K ≫ _
      rw [Category.id_comp]; exact pullback.lift_fst _ _ _
    · exact Subsingleton.elim _ _
  dsimp only [strAllTranspose]
  rw [h1, transposeEquiv_precompose, Equiv.apply_symm_apply]
  congr 1

/-- `str0Transpose` of `str0Lift` recovers the original diagram. -/
theorem str0Transpose_str0Lift {K : SSet.{u}} (k : K ⟶ nerve DeltaOp.{u})
    (g : pullback (nerveMap πPo0.{u}) k ⟶ A.M0)
    (hg : g ≫ A.p0 = pullback.fst (nerveMap πPo0.{u}) k ≫ nerveMap jPo0.{u}) :
    A.str0Transpose (A.str0Lift k g hg) =
      pullback.map (nerveMap πPo0.{u}) (A.str0Lift k g hg ≫ A.q_0) (nerveMap πPo0.{u}) k
        (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [str0Lift_q_0]) ≫ g := by
  have hq : A.str0Lift k g hg ≫ A.q_0 = k := A.str0Lift_q_0 k g hg
  let e : Over.mk (A.str0Lift k g hg ≫ A.q_0) ⟶ Over.mk k := Over.homMk (𝟙 K) (by simp [hq])
  have h1 : A.str0OverMap (A.str0Lift k g hg) =
      e ≫ (transposeEquiv (nerveMap πPo0.{u}) k A.M0).symm g := by
    apply CommaMorphism.ext
    · change A.str0Lift k g hg ≫ pullback.fst _ _ = 𝟙 K ≫ _
      rw [Category.id_comp]; exact pullback.lift_fst _ _ _
    · exact Subsingleton.elim _ _
  dsimp only [str0Transpose]
  rw [h1, transposeEquiv_precompose, Equiv.apply_symm_apply]
  congr 1

/-- `restAll` corresponds to restricting `strAllTranspose` along `po0ToPoPullback`. -/
theorem str0Transpose_comp_restAll {K : SSet.{u}} (f : K ⟶ A.StrM_all) :
    A.str0Transpose (f ≫ A.restAll) =
      pullback.map (nerveMap πPo0.{u}) ((f ≫ A.restAll) ≫ A.q_0)
        (nerveMap πPo0.{u}) (f ≫ A.q_all) (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
        (by simp [Category.assoc, restAll_comp_q_0]) ≫
        po0ToPoPullback (f ≫ A.q_all) ≫ A.strAllTranspose f := by
  have h2 := A.strAllTranspose_precomp_eq f (𝟙 A.StrM_all) f (Category.comp_id f)
  have hrest : A.str0Transpose A.restAll =
      pullback.map (nerveMap πPo0.{u}) (A.restAll ≫ A.q_0)
        (nerveMap πPo0.{u}) A.q_all (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
        (by simp [restAll_comp_q_0]) ≫
        po0ToPoPullback A.q_all ≫
        pullback.map (nerveMap πPo.{u}) A.q_all (nerveMap πPo.{u}) (𝟙 A.StrM_all ≫ A.q_all)
          (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        A.strAllTranspose (𝟙 A.StrM_all) :=
    A.str0Transpose_str0Lift _ _ _
  rw [A.str0Transpose_precomp f A.restAll, hrest, h2]
  simp only [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp [po0ToPoPullback]
  · simp [po0ToPoPullback]

/-- Characterization of `q_all`-coCartesian edges: `e : Δ[1] ⟶ StrM_all` is `q_all`-coCartesian
iff for every `a` whose first projection is `πPo`-Cartesian, `a ≫ strAllTranspose e` is `p0`-coCartesian. -/
theorem isCocartesianEdge_q_all_iff [A.E.Quasicategory] [A.M.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ A.StrM_all) :
    IsCocartesianEdge A.q_all e ↔
      ∀ a : (Δ[1] : SSet.{u}) ⟶ pullback (nerveMap πPo.{u}) (e ≫ A.q_all),
        HigherToposTheory.IsCartesianEdge (nerveMap πPo.{u})
          (a ≫ pullback.fst (nerveMap πPo.{u}) (e ≫ A.q_all)) →
        IsCocartesianEdge A.p0 (a ≫ A.strAllTranspose e) := by
  have : A.M0.Quasicategory := A.quasicategory_M0
  have hpost : IsCocartesianFibration (postcompose (nerveMap πPo.{u}) A.p0) :=
    isCocartesianFibration_postcompose (nerveMap πPo.{u}) A.p0
      isCartesianFibration_nerveMap_πPo A.isCocartesianFibration_p0
  rw [isCocartesianEdge_iff_of_isPullback hpost (IsPullback.of_hasPullback _ _) e,
    isCocartesianEdge_iff_isSpecialEdge isCartesianFibration_nerveMap_πPo A.isCocartesianFibration_p0]
  dsimp only [IsSpecialEdge, simplexTranspose]
  have hbase : (e ≫ pullback.fst (postcompose (nerveMap πPo.{u}) A.p0) σPo.{u}) ≫
      (exponential (nerveMap πPo.{u}) A.M0).hom = e ≫ A.q_all := by
    rw [Category.assoc, ← postcompose_hom (nerveMap πPo.{u}) A.p0,
      ← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc,
      σPo_over, Category.comp_id]
  have htr : ∀ (k : (Δ[1] : SSet.{u}) ⟶ nerve DeltaOp.{u}) (hk : k = e ≫ A.q_all),
      (∀ a : (Δ[1] : SSet.{u}) ⟶ pullback (nerveMap πPo.{u}) k,
        HigherToposTheory.IsCartesianEdge (nerveMap πPo.{u}) (a ≫ pullback.fst (nerveMap πPo.{u}) k) →
        IsCocartesianEdge A.p0 (a ≫ transposeEquiv (nerveMap πPo.{u}) k A.M0
          (Over.homMk (e ≫ pullback.fst _ _) (by rw [hk]; exact hbase)))) ↔
      (∀ a : (Δ[1] : SSet.{u}) ⟶ pullback (nerveMap πPo.{u}) (e ≫ A.q_all),
        HigherToposTheory.IsCartesianEdge (nerveMap πPo.{u})
          (a ≫ pullback.fst (nerveMap πPo.{u}) (e ≫ A.q_all)) →
        IsCocartesianEdge A.p0 (a ≫ A.strAllTranspose e)) := by
    rintro _ rfl; rfl
  exact htr _ hbase

/-- Characterization of `q_0`-coCartesian edges. -/
theorem isCocartesianEdge_q_0_iff [A.E.Quasicategory] [A.M.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ A.StrM_0) :
    IsCocartesianEdge A.q_0 e ↔
      ∀ a : (Δ[1] : SSet.{u}) ⟶ pullback (nerveMap πPo0.{u}) (e ≫ A.q_0),
        HigherToposTheory.IsCartesianEdge (nerveMap πPo0.{u})
          (a ≫ pullback.fst (nerveMap πPo0.{u}) (e ≫ A.q_0)) →
        IsCocartesianEdge A.p0 (a ≫ A.str0Transpose e) := by
  have : A.M0.Quasicategory := A.quasicategory_M0
  have hpost : IsCocartesianFibration (postcompose (nerveMap πPo0.{u}) A.p0) :=
    isCocartesianFibration_postcompose (nerveMap πPo0.{u}) A.p0
      isCartesianFibration_nerveMap_πPo0 A.isCocartesianFibration_p0
  rw [isCocartesianEdge_iff_of_isPullback hpost (IsPullback.of_hasPullback _ _) e,
    isCocartesianEdge_iff_isSpecialEdge isCartesianFibration_nerveMap_πPo0 A.isCocartesianFibration_p0]
  dsimp only [IsSpecialEdge, simplexTranspose]
  have hbase : (e ≫ pullback.fst (postcompose (nerveMap πPo0.{u}) A.p0) σPo0.{u}) ≫
      (exponential (nerveMap πPo0.{u}) A.M0).hom = e ≫ A.q_0 := by
    rw [Category.assoc, ← postcompose_hom (nerveMap πPo0.{u}) A.p0,
      ← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc,
      σPo0_over, Category.comp_id]
  have htr : ∀ (k : (Δ[1] : SSet.{u}) ⟶ nerve DeltaOp.{u}) (hk : k = e ≫ A.q_0),
      (∀ a : (Δ[1] : SSet.{u}) ⟶ pullback (nerveMap πPo0.{u}) k,
        HigherToposTheory.IsCartesianEdge (nerveMap πPo0.{u}) (a ≫ pullback.fst (nerveMap πPo0.{u}) k) →
        IsCocartesianEdge A.p0 (a ≫ transposeEquiv (nerveMap πPo0.{u}) k A.M0
          (Over.homMk (e ≫ pullback.fst _ _) (by rw [hk]; exact hbase)))) ↔
      (∀ a : (Δ[1] : SSet.{u}) ⟶ pullback (nerveMap πPo0.{u}) (e ≫ A.q_0),
        HigherToposTheory.IsCartesianEdge (nerveMap πPo0.{u})
          (a ≫ pullback.fst (nerveMap πPo0.{u}) (e ≫ A.q_0)) →
        IsCocartesianEdge A.p0 (a ≫ A.str0Transpose e)) := by
    rintro _ rfl; rfl
  exact htr _ hbase

/-- Helper: a 2-simplex in `nerve C` from two composable morphisms `f : a ⟶ b` and `g : b ⟶ c`. -/
def nerveTriangle {C : Type u} [SmallCategory C] {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (Δ[2] : SSet.{u}) ⟶ nerve C :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₂ f g : (nerve C) _⦋2⦌)

theorem δ_comp_nerveTriangle {C : Type u} [SmallCategory C] {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) :
    stdSimplex.δ (2 : Fin 3) ≫ nerveTriangle f g = nerveEdge f ∧
    stdSimplex.δ (0 : Fin 3) ≫ nerveTriangle f g = nerveEdge g ∧
    stdSimplex.δ (1 : Fin 3) ≫ nerveTriangle f g = nerveEdge (f ≫ g) := by
  have htri : SSet.yonedaEquiv (nerveTriangle f g) = ComposableArrows.mk₂ f g :=
    SSet.yonedaEquiv.apply_symm_apply _
  refine ⟨?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, htri]
    have he : SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f :=
      SSet.yonedaEquiv.apply_symm_apply _
    rw [he]
    exact ComposableArrows.ext₁ rfl rfl (by
      change (ComposableArrows.mk₂ f g).map' 0 1 = eqToHom _ ≫ f ≫ eqToHom _
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, htri]
    have he : SSet.yonedaEquiv (nerveEdge g) = ComposableArrows.mk₁ g :=
      SSet.yonedaEquiv.apply_symm_apply _
    rw [he]
    exact ComposableArrows.ext₁ rfl rfl (by
      change (ComposableArrows.mk₂ f g).map' 1 2 = eqToHom _ ≫ g ≫ eqToHom _
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, htri]
    have he : SSet.yonedaEquiv (nerveEdge (f ≫ g)) = ComposableArrows.mk₁ (f ≫ g) :=
      SSet.yonedaEquiv.apply_symm_apply _
    rw [he]
    exact ComposableArrows.ext₁ rfl rfl (by
      change (ComposableArrows.mk₂ f g).map' 0 2 = eqToHom _ ≫ (f ≫ g) ≫ eqToHom _
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      simp [ComposableArrows.mk₂, ComposableArrows.Precomp.map])

theorem nerveTriangle_comp_nerveMap {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    nerveTriangle f g ≫ nerveMap F = nerveTriangle (F.map f) (F.map g) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have h1 : SSet.yonedaEquiv (nerveTriangle f g) = ComposableArrows.mk₂ f g :=
    SSet.yonedaEquiv.apply_symm_apply _
  have h2 : SSet.yonedaEquiv (nerveTriangle (F.map f) (F.map g)) =
      ComposableArrows.mk₂ (F.map f) (F.map g) :=
    SSet.yonedaEquiv.apply_symm_apply _
  rw [h1, h2]
  exact ComposableArrows.ext₂ rfl rfl rfl
    (by
      change F.map ((ComposableArrows.mk₂ f g).map' 0 1) = eqToHom _ ≫ F.map f ≫ eqToHom _
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    (by
      change F.map ((ComposableArrows.mk₂ f g).map' 1 2) = eqToHom _ ≫ F.map g ≫ eqToHom _
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

theorem nerveEdge_comp_nerveMap_eq {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) {a b : C} (f : a ⟶ b) :
    nerveEdge f ≫ nerveMap F = nerveEdge (F.map f) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have h1 : SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f :=
    SSet.yonedaEquiv.apply_symm_apply _
  have h2 : SSet.yonedaEquiv (nerveEdge (F.map f)) = ComposableArrows.mk₁ (F.map f) :=
    SSet.yonedaEquiv.apply_symm_apply _
  rw [h1, h2]
  exact ComposableArrows.ext₁ rfl rfl (by
    change F.map ((ComposableArrows.mk₁ f).map' 0 1) = eqToHom _ ≫ F.map f ≫ eqToHom _
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

theorem isCocartesianEdge_last_iff_long {X Y : SSet.{u}} [Y.Quasicategory]
    (q : X ⟶ Y) [InnerFibration q] (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (h : IsCocartesianEdge q (stdSimplex.δ (2 : Fin 3) ≫ σ)) :
    IsCocartesianEdge q (stdSimplex.δ (0 : Fin 3) ≫ σ) ↔
      IsCocartesianEdge q (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  simp only [HigherToposTheory.isCocartesianEdge_iff_shared] at h ⊢
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
    q σ h

theorem isCocartesianEdge_of_comp {X Y Z : SSet.{u}} (q : X ⟶ Y) [InnerFibration q]
    (r : Y ⟶ Z) {e : (Δ[1] : SSet.{u}) ⟶ X}
    (h : IsCocartesianEdge (q ≫ r) e) (h' : IsCocartesianEdge r (e ≫ q)) :
    IsCocartesianEdge q e := by
  have : InnerFibration (opFunctor.map q) := (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations q).1
      (mem_innerFibrations q))
  refine HigherToposTheory.isCartesianEdge_of_isCartesianEdge_comp
    (opFunctor.map q) (opFunctor.map r) _ ?_ ?_
  · rwa [← LeanFormalizations.Quasicategories.opEdgeMap_comp]
  · rwa [← Functor.map_comp]

theorem isCocartesianEdge_fullSubcategory_ι {X : SSet.{u}}
    (P : ObjectProperty X.HomotopyCategory)
    (e : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u})) :
    IsCocartesianEdge (fullSubcategory X P).ι e := by
  refine (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2 fun n d c sq _ ↦ ?_
  have hc : Subcomplex.range c ≤ fullSubcategory X P := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices P c fun v ↦ ?_
    let v' : (Λ[0 + n + 2, 0] : SSet.{u}) _⦋0⦌ := ⟨v, by rw [horn_obj_zero]; trivial⟩
    have hv : (d.app (op ⦋0⦌) v').val = c.app (op ⦋0⦌) v :=
      (ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v' :)
    exact hv ▸ (HigherToposTheory.mem_fullSubcategory_obj_zero P _).1 (d.app (op ⦋0⦌) v').property
  exact CommSq.HasLift.mk' ⟨Subcomplex.lift c hc,
    by rw [← cancel_mono (fullSubcategory X P).ι, Category.assoc, Subcomplex.lift_ι, sq.w],
    Subcomplex.lift_ι _ _⟩

theorem isCocartesianEdge_of_isEquivalenceEdge {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] (q : X ⟶ Y) [InnerFibration q] {e : (Δ[1] : SSet.{u}) ⟶ X}
    (h : HigherToposTheory.IsEquivalenceEdge e) : IsCocartesianEdge q e :=
  (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct q e
      ((HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 h))

theorem isCocartesianEdge_comp {X Y Z : SSet.{u}} (q : X ⟶ Y) (r : Y ⟶ Z)
    {e : (Δ[1] : SSet.{u}) ⟶ X} (hq : IsCocartesianEdge q e) (hr : IsCocartesianEdge r (e ≫ q)) :
    IsCocartesianEdge (q ≫ r) e := by
  change HigherToposTheory.IsCartesianEdge (opFunctor.map (q ≫ r)) _
  rw [Functor.map_comp]
  exact HigherToposTheory.isCartesianEdge_comp (opFunctor.map q) (opFunctor.map r) _ hq
    (by rwa [← LeanFormalizations.Quasicategories.opEdgeMap_comp])

theorem categoricalFibrations_of_op {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : SSet.categoricalFibrations (opFunctor.map p)) : SSet.categoricalFibrations p := by
  intro A B i hi
  have : Mono i := hi.1
  have : Mono (opFunctor.map i) := inferInstanceAs (Mono (opEquivalence.functor.map i))
  have h1 : HasLiftingProperty (opFunctor.map i) (opFunctor.map p) :=
    hp _ ⟨inferInstance, (SSet.categoricalEquivalences_op_iff i).2 hi.2⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  have sq' : CommSq (opFunctor.map f) (opFunctor.map i) (opFunctor.map p) (opFunctor.map g) :=
    ⟨by rw [← Functor.map_comp, ← Functor.map_comp, sq.w]⟩
  let l : B ⟶ X := opEquivalence.fullyFaithfulFunctor.preimage sq'.lift
  have hl : opFunctor.map l = sq'.lift := opEquivalence.fullyFaithfulFunctor.map_preimage _
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply opEquivalence.functor.map_injective
    change opFunctor.map (i ≫ l) = opFunctor.map f
    rw [Functor.map_comp, hl, sq'.fac_left]
  · apply opEquivalence.functor.map_injective
    change opFunctor.map (l ≫ p) = opFunctor.map g
    rw [Functor.map_comp, hl, sq'.fac_right]

theorem firstOuterHornInitialEdge_zero :
    (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge 0 :
      (Δ[1] : SSet.{u}) ⟶ (Λ[0 + 0 + 2, 0] : SSet.{u})) = horn₂₀.ι₀₁ := by
  rw [← cancel_mono (horn (0 + 0 + 2) 0).ι,
    LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
  decide

theorem exists_triangle_of_isCocartesianEdge {C D : SSet.{u}} (p : C ⟶ D)
    {e h : (Δ[1] : SSet.{u}) ⟶ C} (he : IsCocartesianEdge p e)
    (hs : stdSimplex.δ (1 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ h)
    (τ : (Δ[2] : SSet.{u}) ⟶ D) (h₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = e ≫ p)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = h ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ C, stdSimplex.δ (2 : Fin 3) ≫ σ = e ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = h ∧ σ ≫ p = τ := by
  let d := horn₂₀.isPushout.desc e h hs
  have d₂ : horn₂₀.ι₀₁ ≫ d = e := horn₂₀.isPushout.inl_desc _ _ _
  have d₁ : horn₂₀.ι₀₂ ≫ d = h := horn₂₀.isPushout.inr_desc _ _ _
  have sq : CommSq d (horn 2 0).ι p τ := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, d₂, ← Category.assoc, horn.ι_ι, h₂]
    · rw [← Category.assoc, d₁, ← Category.assoc, horn.ι_ι, h₁]⟩
  have hd : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 ≫ d = e := by
    rw [firstOuterHornInitialEdge_zero]
    exact d₂
  obtain ⟨⟨σ, hσ, hσ'⟩⟩ := (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn p e).1
    he 0 sq hd
  have hσ₀ : (horn 2 (0 : Fin 3)).ι ≫ σ = d := hσ
  refine ⟨σ, ?_, ?_, hσ'⟩
  · rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, hσ₀]; exact d₂
  · rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, hσ₀]; exact d₁

theorem exists_triangle_of_innerFibration {X Y : SSet.{u}} (q : X ⟶ Y) [InnerFibration q]
    {f g : (Δ[1] : SSet.{u}) ⟶ X} (h : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g)
    (s : (Δ[2] : SSet.{u}) ⟶ Y) (h₂ : stdSimplex.δ (2 : Fin 3) ≫ s = f ≫ q)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ s = g ≫ q) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ (2 : Fin 3) ≫ τ = f ∧
      stdSimplex.δ (0 : Fin 3) ≫ τ = g ∧ τ ≫ q = s := by
  obtain ⟨a, ha₂, ha₀⟩ := horn₂₁.isPushout.exists_desc f g h
  have sq : CommSq a (horn 2 1).ι q s := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, ha₂, ← Category.assoc, horn.ι_ι, h₂]
    · rw [← Category.assoc, ha₀, ← Category.assoc, horn.ι_ι, h₀]⟩
  obtain ⟨l⟩ := ((mem_innerFibrations q _
    (innerHornInclusions.intro (1 : Fin 3) (by decide) (by decide))).sq_hasLift sq).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι_assoc (1 : Fin 3) (2 : Fin 3) (by decide), l.fac_left, ha₂]
  · rw [← horn.ι_ι_assoc (1 : Fin 3) (0 : Fin 3) (by decide), l.fac_left, ha₀]

theorem innerFibration_of_isCocartesianFibration {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : IsCocartesianFibration p) : InnerFibration p :=
  ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1

/-- **HA Lemma 4.7.1.22(6)**: every `q_all`-coCartesian edge starting at an enriched string
has target an enriched string. -/
theorem isCocartesianEdge_q_all_preserves_enriched [A.E.Quasicategory] [A.M.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ A.StrM_all) (he : IsCocartesianEdge A.q_all e)
    {v₀ v₁ : A.StrM_all _⦋0⦌}
    (hv₀ : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const v₀)
    (hv₁ : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const v₁)
    (hen : A.IsEnrichedString v₀) : A.IsEnrichedString v₁ := by
  have : A.M0.Quasicategory := A.quasicategory_M0
  have : A.ME.Quasicategory := A.quasicategory_ME
  have : InnerFibration A.p0 := innerFibration_of_isCocartesianFibration A.isCocartesianFibration_p0
  have : InnerFibration A.pE := innerFibration_of_isCocartesianFibration A.isCocartesianFibration_pE
  have hspec := (A.isCocartesianEdge_q_all_iff e).1 he
  obtain ⟨m, n, α, hα⟩ := HigherToposTheory.NerveSimplices.edge_exists (e ≫ A.q_all)
  have hα' : e ≫ A.q_all = nerveEdge α := hα.symm
  have hm : A.q_all.app (op ⦋0⦌) v₀ = ComposableArrows.mk₀ m := by
    have h := congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) hα'
    rw [← Category.assoc, hv₀, SSet.const_comp] at h
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ nerveEdge α =
        SSet.const (HigherToposTheory.nerveVertex m) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const]
      exact ComposableArrows.ext₀ rfl
    have h' : SSet.const (A.q_all.app (op ⦋0⦌) v₀) =
        SSet.const (HigherToposTheory.nerveVertex m) := h.trans hδ
    exact SSet.yonedaEquiv.symm.injective
      ((SSet.yonedaEquiv_symm_zero _).trans (h'.trans (SSet.yonedaEquiv_symm_zero _).symm))
  have hn₀ : A.q_all.app (op ⦋0⦌) v₁ = ComposableArrows.mk₀ n := by
    have h := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) hα'
    rw [← Category.assoc, hv₁, SSet.const_comp] at h
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ nerveEdge α =
        SSet.const (HigherToposTheory.nerveVertex n) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const]
      exact ComposableArrows.ext₀ rfl
    have h' : SSet.const (A.q_all.app (op ⦋0⦌) v₁) =
        SSet.const (HigherToposTheory.nerveVertex n) := h.trans hδ
    exact SSet.yonedaEquiv.symm.injective
      ((SSet.yonedaEquiv_symm_zero _).trans (h'.trans (SSet.yonedaEquiv_symm_zero _).symm))
  intro n' hn'
  have hneq : n = n' := congrArg (fun c : ComposableArrows DeltaOp.{u} 0 ↦ c.obj 0) (hn₀.symm.trans hn')
  subst hneq
  have square_triangles : ∀ (i i' j' j : Fin (n.len.down + 1)) (hi : i ≤ i') (hij' : i' ≤ j')
      (hj : j' ≤ j),
      ∃ (τ₁ τ₂ : (Δ[2] : SSet.{u}) ⟶ A.M0),
        IsCocartesianEdge A.p0 (stdSimplex.δ (2 : Fin 3) ≫ τ₁) ∧
        stdSimplex.δ (0 : Fin 3) ≫ τ₁ = A.evalFiberEdge v₁ hn' hi hij' hj ∧
        stdSimplex.δ (2 : Fin 3) ≫ τ₂ =
          A.evalFiberEdge v₀ hm (α.down.monotone hi) (α.down.monotone hij') (α.down.monotone hj) ∧
        IsCocartesianEdge A.p0 (stdSimplex.δ (0 : Fin 3) ≫ τ₂) ∧
        stdSimplex.δ (1 : Fin 3) ≫ τ₁ = stdSimplex.δ (1 : Fin 3) ≫ τ₂ := by
    intro i i' j' j hi hij' hj
    let Yij : PoOp.{u} := ⟨n, i, j, le_trans hi (le_trans hij' hj)⟩
    let Yi'j' : PoOp.{u} := ⟨n, i', j', hij'⟩
    let fTop : poCartObj Yij α ⟶ Yij := poCartLift Yij α
    let fBot : poCartObj Yi'j' α ⟶ Yi'j' := poCartLift Yi'j' α
    let fRight : Yij ⟶ Yi'j' := poFiberHom n hi hij' hj
    let fLeft : poCartObj Yij α ⟶ poCartObj Yi'j' α :=
      poFiberHom m (α.down.monotone hi) (α.down.monotone hij') (α.down.monotone hj)
    have hsq : fTop ≫ fRight = fLeft ≫ fBot := Subtype.ext (by
      change α ≫ 𝟙 n = 𝟙 m ≫ α; simp)
    let s₀ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.σ (1 : Fin 2))
    let s₁ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.σ (0 : Fin 2))
    have hσ₁ : nerveTriangle fTop fRight ≫ nerveMap πPo.{u} = s₀ ≫ (e ≫ A.q_all) := by
      rw [hα', nerveTriangle_comp_nerveMap]
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (nerveTriangle (πPo.map fTop) (πPo.map fRight)) =
        SSet.yonedaEquiv (stdSimplex.σ (1 : Fin 2) ≫ nerveEdge α)
      rw [stdSimplex.yonedaEquiv_σ_comp]
      have h1 : SSet.yonedaEquiv (nerveTriangle (πPo.map fTop) (πPo.map fRight)) =
          ComposableArrows.mk₂ (πPo.map fTop) (πPo.map fRight) :=
        SSet.yonedaEquiv.apply_symm_apply _
      have h2 : SSet.yonedaEquiv (nerveEdge α) = ComposableArrows.mk₁ α :=
        SSet.yonedaEquiv.apply_symm_apply _
      rw [h1, h2]
      refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
      · change α = eqToHom _ ≫ (ComposableArrows.mk₁ α).map' 0 1 ≫ eqToHom _
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      · change 𝟙 n = eqToHom _ ≫ (ComposableArrows.mk₁ α).map' 1 1 ≫ eqToHom _
        erw [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    have hσ₂ : nerveTriangle fLeft fBot ≫ nerveMap πPo.{u} = s₁ ≫ (e ≫ A.q_all) := by
      rw [hα', nerveTriangle_comp_nerveMap]
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (nerveTriangle (πPo.map fLeft) (πPo.map fBot)) =
        SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 2) ≫ nerveEdge α)
      rw [stdSimplex.yonedaEquiv_σ_comp]
      have h1 : SSet.yonedaEquiv (nerveTriangle (πPo.map fLeft) (πPo.map fBot)) =
          ComposableArrows.mk₂ (πPo.map fLeft) (πPo.map fBot) :=
        SSet.yonedaEquiv.apply_symm_apply _
      have h2 : SSet.yonedaEquiv (nerveEdge α) = ComposableArrows.mk₁ α :=
        SSet.yonedaEquiv.apply_symm_apply _
      rw [h1, h2]
      refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
      · change 𝟙 m = eqToHom _ ≫ (ComposableArrows.mk₁ α).map' 0 0 ≫ eqToHom _
        erw [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      · change α = eqToHom _ ≫ (ComposableArrows.mk₁ α).map' 0 1 ≫ eqToHom _
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    let t₁ : (Δ[2] : SSet.{u}) ⟶ pullback (nerveMap πPo.{u}) (e ≫ A.q_all) :=
      pullback.lift (nerveTriangle fTop fRight) s₀ hσ₁
    let t₂ : (Δ[2] : SSet.{u}) ⟶ pullback (nerveMap πPo.{u}) (e ≫ A.q_all) :=
      pullback.lift (nerveTriangle fLeft fBot) s₁ hσ₂
    refine ⟨t₁ ≫ A.strAllTranspose e, t₂ ≫ A.strAllTranspose e, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc]
      apply hspec
      rw [Category.assoc, pullback.lift_fst, (δ_comp_nerveTriangle fTop fRight).1]
      exact (HigherToposTheory.isCartesianEdge_nerveMap_iff_isStronglyCartesian πPo.{u} _).2
        (poCartLift_isStronglyCartesian Yij α)
    · rw [← Category.assoc]
      have h0 : stdSimplex.δ (0 : Fin 3) ≫ s₀ =
          stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2) := by
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
          stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
          stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
            stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
        rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
        congr 1; ext k; fin_cases k <;> rfl
      have htr1 := A.strAllTranspose_precomp_eq (stdSimplex.δ (0 : Fin 2)) e (SSet.const v₁) hv₁
      dsimp only [evalFiberEdge]
      rw [htr1, ← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, (δ_comp_nerveTriangle fTop fRight).2.1,
          Category.assoc, pullback.lift_fst, Category.comp_id, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, h0, Category.assoc, pullback.lift_snd,
          pullback.lift_snd_assoc]
    · rw [← Category.assoc]
      have h2 : stdSimplex.δ (2 : Fin 3) ≫ s₁ =
          stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2) := by
        change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
          stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
          stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
            stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
        rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
        congr 1; ext k; fin_cases k <;> rfl
      have htr0 := A.strAllTranspose_precomp_eq (stdSimplex.δ (1 : Fin 2)) e (SSet.const v₀) hv₀
      dsimp only [evalFiberEdge]
      rw [htr0, ← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, (δ_comp_nerveTriangle fLeft fBot).1,
          Category.assoc, pullback.lift_fst, Category.comp_id, pullback.lift_fst]
        rfl
      · rw [Category.assoc, pullback.lift_snd, h2, Category.assoc, pullback.lift_snd,
          pullback.lift_snd_assoc]
    · rw [← Category.assoc]
      apply hspec
      rw [Category.assoc, pullback.lift_fst, (δ_comp_nerveTriangle fLeft fBot).2.1]
      exact (HigherToposTheory.isCartesianEdge_nerveMap_iff_isStronglyCartesian πPo.{u} _).2
        (poCartLift_isStronglyCartesian Yi'j' α)
    · rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, (δ_comp_nerveTriangle fTop fRight).2.2,
          Category.assoc, pullback.lift_fst, (δ_comp_nerveTriangle fLeft fBot).2.2, hsq]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd]
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
          stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
          stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
            stdSimplex.map (SimplexCategory.σ (0 : Fin 2))
        rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
        congr 1; ext k; fin_cases k <;> rfl
  refine ⟨fun i i' j hi hj ↦ ?_, fun i i' j' j hi hij' hj ↦ ?_⟩
  · obtain ⟨τ₁, τ₂, h1, h2, h3, h4, hdiag⟩ := square_triangles i i' j j hi hj (le_refl j)
    have hleft : IsCocartesianEdge A.p0 (stdSimplex.δ (2 : Fin 3) ≫ τ₂) := by
      rw [h3]; exact (hen m hm).1 _ _ _ (α.down.monotone hi) (α.down.monotone hj)
    have hlong : IsCocartesianEdge A.p0 (stdSimplex.δ (1 : Fin 3) ≫ τ₁) := by
      rw [hdiag]
      exact (isCocartesianEdge_last_iff_long A.p0 τ₂ hleft).1 h4
    rw [← h2]
    exact (isCocartesianEdge_last_iff_long A.p0 τ₁ h1).2 hlong
  · obtain ⟨τ₁, τ₂, h1, h2, h3, h4, hdiag⟩ := square_triangles i i' j' j hi hij' hj
    have hleft : IsCocartesianEdge A.pE (stdSimplex.δ (2 : Fin 3) ≫ (τ₂ ≫ A.L_E)) := by
      rw [← Category.assoc, h3]
      exact (hen m hm).2 _ _ _ _ (α.down.monotone hi) (α.down.monotone hij') (α.down.monotone hj)
    have hbot : IsCocartesianEdge A.pE (stdSimplex.δ (0 : Fin 3) ≫ (τ₂ ≫ A.L_E)) := by
      rw [← Category.assoc]; exact A.isCocartesianEdge_comp_LE h4
    have htop : IsCocartesianEdge A.pE (stdSimplex.δ (2 : Fin 3) ≫ (τ₁ ≫ A.L_E)) := by
      rw [← Category.assoc]; exact A.isCocartesianEdge_comp_LE h1
    have hlong : IsCocartesianEdge A.pE (stdSimplex.δ (1 : Fin 3) ≫ (τ₁ ≫ A.L_E)) := by
      rw [← Category.assoc, hdiag, Category.assoc]
      exact (isCocartesianEdge_last_iff_long A.pE (τ₂ ≫ A.L_E) hleft).1 hbot
    rw [← h2, Category.assoc]
    exact (isCocartesianEdge_last_iff_long A.pE (τ₁ ≫ A.L_E) htop).2 hlong

/-- `IsEnrichedString` is closed under isomorphisms in `StrM_all.HomotopyCategory`. -/
theorem isClosedUnderIsomorphisms_enriched [A.E.Quasicategory] [A.M.Quasicategory] :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun x : A.StrM_all.HomotopyCategory ↦ A.IsEnrichedString (HomotopyCategory.objEquiv x)) := by
  have : InnerFibration A.q_all := innerFibration_of_isCocartesianFibration A.isCocartesianFibration_q_all
  have : A.StrM_all.Quasicategory := quasicategory_of_innerFibration A.q_all
  refine ⟨fun {X Y} e hX ↦ ?_⟩
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective X
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective Y
  obtain ⟨f, hf⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom e.hom
  let ef : (Δ[1] : SSet.{u}) ⟶ A.StrM_all := SSet.yonedaEquiv.symm f.edge
  have hIso : IsIso (SSet.HomotopyCategory.homMk f) := by
    rw [hf]; exact Iso.isIso_hom e
  have hEq : HigherToposTheory.IsEquivalenceEdge ef :=
    HigherToposTheory.isIso_homMk_of_edge_eq f _ (Equiv.apply_symm_apply _ _).symm hIso
  have hCocart : IsCocartesianEdge A.q_all ef := isCocartesianEdge_of_isEquivalenceEdge A.q_all hEq
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ ef = SSet.const x := by
    rw [f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]; rfl
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ ef = SSet.const y := by
    rw [f.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]; rfl
  have hX' : A.IsEnrichedString x := by
    rwa [Equiv.apply_symm_apply] at hX
  rw [Equiv.apply_symm_apply]
  exact A.isCocartesianEdge_q_all_preserves_enriched ef hCocart h0 h1 hX'

/-- Every edge in `nerve DeltaOp` starting at an enriched string lifts to an edge in `StrM_en`
that is both `q_en`-coCartesian and `q_all`-coCartesian. -/
theorem exists_isCocartesianLift_q_en [A.E.Quasicategory] [A.M.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ nerve DeltaOp.{u}) (x : (Δ[0] : SSet.{u}) ⟶ (A.StrM_en : SSet.{u}))
    (hx : x ≫ A.q_en = stdSimplex.δ (1 : Fin 2) ≫ e) :
    ∃ l' : (Δ[1] : SSet.{u}) ⟶ (A.StrM_en : SSet.{u}),
      stdSimplex.δ (1 : Fin 2) ≫ l' = x ∧ l' ≫ A.q_en = e ∧
      IsCocartesianEdge A.q_en l' ∧ IsCocartesianEdge A.q_all (l' ≫ A.StrM_en.ι) := by
  have hq := A.isCocartesianFibration_q_all
  have hq' := (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge A.q_all).1 hq
  have : InnerFibration A.q_all := hq'.1
  have : A.StrM_all.Quasicategory := quasicategory_of_innerFibration A.q_all
  obtain ⟨l, hl0, hlp, hlCocart⟩ := hq'.2 e (x ≫ A.StrM_en.ι) (by rw [Category.assoc]; exact hx)
  let x₀ : (A.StrM_en : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv x
  have hx_eq : x = SSet.const x₀ :=
    (Equiv.symm_apply_apply SSet.yonedaEquiv x).symm.trans (SSet.yonedaEquiv_symm_zero x₀)
  have hl0' : stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const x₀.val := by
    rw [hl0, hx_eq, SSet.const_comp]; rfl
  have hl1 : A.IsEnrichedString (l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    apply A.isCocartesianEdge_q_all_preserves_enriched l hlCocart hl0'
    · rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]
    · exact (HigherToposTheory.mem_fullSubcategory_obj_zero _ x₀.val).1 x₀.property
  have hle : Subcomplex.range l ≤ A.StrM_en := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ l fun v ↦ ?_
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases k
    · have h0 : l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x₀.val := by
        have h := ConcreteCategory.congr_hom (congr_app hl0' (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
        simpa [stdSimplex.δ_one_eq_const] using h
      exact h0 ▸ (HigherToposTheory.mem_fullSubcategory_obj_zero _ x₀.val).1 x₀.property
    · exact hl1
  let l' : (Δ[1] : SSet.{u}) ⟶ (A.StrM_en : SSet.{u}) := Subcomplex.lift l hle
  have hl'ι : l' ≫ A.StrM_en.ι = l := Subcomplex.lift_ι l hle
  refine ⟨l', ?_, by rw [← Category.assoc, hl'ι, hlp], ?_, hl'ι.symm ▸ hlCocart⟩
  · rw [← cancel_mono A.StrM_en.ι, Category.assoc, hl'ι, hl0]
  · exact isCocartesianEdge_comp A.StrM_en.ι A.q_all
      (isCocartesianEdge_fullSubcategory_ι _ l') (hl'ι.symm ▸ hlCocart)

/-- `q_en : StrM_en ⟶ nerve DeltaOp` is a coCartesian fibration. -/
theorem isCocartesianFibration_q_en [A.E.Quasicategory] [A.M.Quasicategory] :
    IsCocartesianFibration A.q_en := by
  have : InnerFibration A.q_all := innerFibration_of_isCocartesianFibration A.isCocartesianFibration_q_all
  have : A.StrM_all.Quasicategory := quasicategory_of_innerFibration A.q_all
  have := A.isClosedUnderIsomorphisms_enriched
  have hi : InnerFibration A.StrM_en.ι :=
    ((SSet.quasicategoryIsofibrations_iff _).1
      (HigherToposTheory.quasicategoryIsofibrations_fullSubcategory_ι _)).1
  have hqen_inner : InnerFibration A.q_en :=
    (innerFibration_iff _).2 (MorphismProperty.comp_mem _ _ _
      (mem_innerFibrations A.StrM_en.ι) (mem_innerFibrations A.q_all))
  refine (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge A.q_en).2
    ⟨hqen_inner, fun e x hx ↦ ?_⟩
  obtain ⟨l', h1, h2, h3, _⟩ := A.exists_isCocartesianLift_q_en e x hx
  exact ⟨l', h1, h2, h3⟩

/-- `restAll : StrM_all ⟶ StrM_0` sends `q_all`-coCartesian edges to `q_0`-coCartesian edges. -/
theorem isCocartesianEdge_comp_restAll [A.E.Quasicategory] [A.M.Quasicategory]
    {e : (Δ[1] : SSet.{u}) ⟶ A.StrM_all} (he : IsCocartesianEdge A.q_all e) :
    IsCocartesianEdge A.q_0 (e ≫ A.restAll) := by
  rw [A.isCocartesianEdge_q_0_iff]
  intro a ha
  rw [A.str0Transpose_comp_restAll, ← Category.assoc, ← Category.assoc]
  apply (A.isCocartesianEdge_q_all_iff e).1 he
  obtain ⟨X, Y, f, hf⟩ := HigherToposTheory.NerveSimplices.edge_exists (a ≫ pullback.fst _ _)
  have h1 : HigherToposTheory.IsCartesianEdge (nerveMap πPo0.{u}) (nerveEdge f) := by
    have : nerveEdge f = a ≫ pullback.fst _ _ := hf
    rwa [this]
  have hX : X = po0CartObj Y f.1 := by
    rcases X with ⟨m, px⟩
    rcases Y with ⟨n, py⟩
    dsimp [po0CartObj]
    congr 1
    exact f.2.symm
  have hcartPo : HigherToposTheory.IsCartesianEdge (nerveMap πPo.{u})
      ((a ≫ pullback.map (nerveMap πPo0.{u}) ((e ≫ A.restAll) ≫ A.q_0) (nerveMap πPo0.{u})
        (e ≫ A.q_all) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [Category.assoc, restAll_comp_q_0]) ≫
        po0ToPoPullback (e ≫ A.q_all)) ≫ pullback.fst _ _) := by
    have heq : (a ≫ pullback.map (nerveMap πPo0.{u}) ((e ≫ A.restAll) ≫ A.q_0)
        (nerveMap πPo0.{u}) (e ≫ A.q_all) (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
        (by simp [Category.assoc, restAll_comp_q_0]) ≫ po0ToPoPullback (e ≫ A.q_all)) ≫
        pullback.fst _ _ = (a ≫ pullback.fst _ _) ≫ nerveMap inclPo0.{u} := by
      simp [po0ToPoPullback]
    rw [heq, ← hf, show HigherToposTheory.NerveSimplices.edge f = nerveEdge f from rfl,
      nerveEdge_comp_nerveMap_eq]
    have hstrong : πPo.IsStronglyCartesian (πPo.map (inclPo0.map f)) (inclPo0.map f) := by
      have aux : ∀ (m n : DeltaOp.{u}) (py : Fin (n.len.down + 1)) (α : m ⟶ n)
          (px : Fin (m.len.down + 1)) (hα : α.down py = px),
          πPo.IsStronglyCartesian
            (πPo.map (inclPo0.map (X := ⟨m, px⟩) (Y := ⟨n, py⟩) ⟨α, hα⟩))
            (inclPo0.map (X := ⟨m, px⟩) (Y := ⟨n, py⟩) ⟨α, hα⟩) := by
        rintro m n py α _ rfl
        exact poCartLift_isStronglyCartesian (inclPo0.obj ⟨n, py⟩) α
      exact aux X.simplex Y.simplex Y.pt f.1 X.pt f.2
    exact (HigherToposTheory.isCartesianEdge_nerveMap_iff_isStronglyCartesian πPo.{u}
      (inclPo0.map f)).2 hstrong
  exact hcartPo

/-- **HA Lemma 4.7.1.27(1)**: `restAll : StrM_all ⟶ StrM_0` is a categorical fibration. -/
theorem categoricalFibrations_restAll [A.E.Quasicategory] [A.M.Quasicategory] :
    SSet.categoricalFibrations A.restAll := by
  let _ := HigherToposTheory.joyalModelCategory.{u}
  have : (nerve DeltaOp.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  have hp0 : SSet.categoricalFibrations A.p0 :=
    categoricalFibrations_of_op A.isCocartesianFibration_p0.categoricalFibrations
  rw [← HigherToposTheory.joyalModelCategory_classes.2.2,
    ← HomotopicalAlgebra.trivialCofibrations_rlp]
  intro K L i hiTriv
  obtain ⟨hiCof, hiWeq⟩ := (HomotopicalAlgebra.mem_trivialCofibrations_iff i).1 hiTriv
  rw [HomotopicalAlgebra.cofibration_iff, HigherToposTheory.joyalModelCategory_classes.1] at hiCof
  rw [HomotopicalAlgebra.weakEquivalence_iff, HigherToposTheory.joyalModelCategory_classes.2.1] at hiWeq
  have : Mono i := hiCof
  refine ⟨fun {u v} sq ↦ ?_⟩
  let b : L ⟶ nerve DeltaOp.{u} := v ≫ A.q_0
  have hub : u ≫ A.q_all = i ≫ b := by
    rw [← A.restAll_comp_q_0, ← Category.assoc, sq.w, Category.assoc]
  let P := pullback (nerveMap πPo.{u}) b
  let P₀ := pullback (nerveMap πPo0.{u}) b
  let PK := pullback (nerveMap πPo.{u}) (u ≫ A.q_all)
  let PK₀ := pullback (nerveMap πPo0.{u}) (u ≫ A.q_all)
  let j₁ : PK ⟶ P := pullback.map (nerveMap πPo.{u}) (u ≫ A.q_all) (nerveMap πPo.{u}) b
    (𝟙 _) i (𝟙 _) (by simp) (by simp [hub])
  let j₂ : P₀ ⟶ P := po0ToPoPullback b
  let j₀₁ : PK₀ ⟶ PK := po0ToPoPullback (u ≫ A.q_all)
  let j₀₂ : PK₀ ⟶ P₀ := pullback.map (nerveMap πPo0.{u}) (u ≫ A.q_all) (nerveMap πPo0.{u}) b
    (𝟙 _) i (𝟙 _) (by simp) (by simp [hub])
  have : Mono j₁ := by
    refine ⟨fun _ _ h ↦ pullback.hom_ext ?_ ((cancel_mono i).1 ?_)⟩
    · simpa [j₁] using congrArg (· ≫ pullback.fst _ _) h
    · simpa [j₁] using congrArg (· ≫ pullback.snd _ _) h
  have : inclPo0.{u}.Faithful :=
    ⟨fun {X Y} {f g} h ↦ Subtype.ext (congrArg (fun k : inclPo0.obj X ⟶ inclPo0.obj Y ↦ k.1) h)⟩
  have : Mono (nerveMap inclPo0.{u}) := by
    refine HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective inclPo0.{u} fun x y h ↦ ?_
    cases x; cases y; cases h; rfl
  have : Mono j₂ := by
    refine ⟨fun _ _ h ↦ pullback.hom_ext ((cancel_mono (nerveMap inclPo0.{u})).1 ?_) ?_⟩
    · simpa [j₂, po0ToPoPullback] using congrArg (· ≫ pullback.fst _ _) h
    · simpa [j₂, po0ToPoPullback] using congrArg (· ≫ pullback.snd _ _) h
  have : Mono j₀₁ := by
    refine ⟨fun _ _ h ↦ pullback.hom_ext ((cancel_mono (nerveMap inclPo0.{u})).1 ?_) ?_⟩
    · simpa [j₀₁, po0ToPoPullback] using congrArg (· ≫ pullback.fst _ _) h
    · simpa [j₀₁, po0ToPoPullback] using congrArg (· ≫ pullback.snd _ _) h
  have : Mono j₀₂ := by
    refine ⟨fun _ _ h ↦ pullback.hom_ext ?_ ((cancel_mono i).1 ?_)⟩
    · simpa [j₀₂] using congrArg (· ≫ pullback.fst _ _) h
    · simpa [j₀₂] using congrArg (· ≫ pullback.snd _ _) h
  have hsq1 : IsPullback j₁ (pullback.snd _ _) (pullback.snd _ _) i := by
    refine ⟨⟨by simp [j₁]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ pullback.lift (s.fst ≫ pullback.fst _ _) s.snd (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, s.condition, Category.assoc, ← hub]))
      (fun s ↦ by
        apply pullback.hom_ext
        · simp [j₁]
        · simp [j₁, s.condition])
      (fun s ↦ pullback.lift_snd _ _ _)
      (fun s m hm1 hm2 ↦ by
        apply pullback.hom_ext
        · simpa [j₁] using congrArg (· ≫ pullback.fst _ _) hm1
        · rw [pullback.lift_snd]; exact hm2)⟩⟩
  have hsq2 : IsPullback j₀₂ (pullback.snd _ _) (pullback.snd _ _) i := by
    refine ⟨⟨by simp [j₀₂]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ pullback.lift (s.fst ≫ pullback.fst _ _) s.snd (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, s.condition, Category.assoc, ← hub]))
      (fun s ↦ by
        apply pullback.hom_ext
        · simp [j₀₂]
        · simp [j₀₂, s.condition])
      (fun s ↦ pullback.lift_snd _ _ _)
      (fun s m hm1 hm2 ↦ by
        apply pullback.hom_ext
        · simpa [j₀₂] using congrArg (· ≫ pullback.fst _ _) hm1
        · rw [pullback.lift_snd]; exact hm2)⟩⟩
  have hcartP : HigherToposTheory.IsCartesianFibration (pullback.snd (nerveMap πPo.{u}) b) :=
    HigherToposTheory.isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      isCartesianFibration_nerveMap_πPo
  have hcartP0 : HigherToposTheory.IsCartesianFibration (pullback.snd (nerveMap πPo0.{u}) b) :=
    HigherToposTheory.isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      isCartesianFibration_nerveMap_πPo0
  have hj₁Eq : SSet.categoricalEquivalences j₁ := by
    have hc := HigherToposTheory.IsCartesianFibration.isCategoricalEquivalence_pullback_fst
      hcartP (HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences i hiWeq)
    rw [← hsq1.isoPullback_hom_fst]
    exact SSet.categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
      hc.categoricalEquivalences
  have hj₀₂Eq : SSet.categoricalEquivalences j₀₂ := by
    have hc := HigherToposTheory.IsCartesianFibration.isCategoricalEquivalence_pullback_fst
      hcartP0 (HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences i hiWeq)
    rw [← hsq2.isoPullback_hom_fst]
    exact SSet.categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
      hc.categoricalEquivalences
  let S₁ : P.Subcomplex := Subcomplex.range j₁
  let S₂ : P.Subcomplex := Subcomplex.range j₂
  let U : P.Subcomplex := S₁ ⊔ S₂
  have hcomm0 : j₀₁ ≫ j₁ = j₀₂ ≫ j₂ := by
    apply pullback.hom_ext <;> simp [j₀₁, j₁, j₀₂, j₂, po0ToPoPullback]
  have hpb0 : IsPullback j₀₁ j₀₂ j₁ j₂ := by
    refine ⟨⟨hcomm0⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ pullback.lift (s.snd ≫ pullback.fst _ _) (s.fst ≫ pullback.snd _ _) (by
        have hf := congrArg (· ≫ pullback.fst _ _) s.condition
        simp only [Category.assoc, j₁, j₂, po0ToPoPullback, pullback.lift_fst,
          Category.comp_id] at hf
        have h1 : (s.snd ≫ pullback.fst (nerveMap πPo0.{u}) b) ≫ nerveMap πPo0.{u} =
            (s.fst ≫ pullback.fst (nerveMap πPo.{u}) (u ≫ A.q_all)) ≫ nerveMap πPo.{u} := by
          have hcomp0 : nerveMap πPo0.{u} = nerveMap inclPo0.{u} ≫ nerveMap πPo.{u} :=
            (nerveMap_comp_eq inclPo0.{u} πPo.{u}).symm
          calc
            (s.snd ≫ pullback.fst (nerveMap πPo0.{u}) b) ≫ nerveMap πPo0.{u} =
                (s.snd ≫ pullback.fst (nerveMap πPo0.{u}) b) ≫
                  (nerveMap inclPo0.{u} ≫ nerveMap πPo.{u}) := congrArg (_ ≫ ·) hcomp0
            _ = (s.snd ≫ pullback.fst (nerveMap πPo0.{u}) b ≫ nerveMap inclPo0.{u}) ≫
                  nerveMap πPo.{u} := by simp only [Category.assoc]
            _ = (s.fst ≫ pullback.fst (nerveMap πPo.{u}) (u ≫ A.q_all)) ≫ nerveMap πPo.{u} := by
              rw [← hf]
        rw [h1, Category.assoc, pullback.condition, ← Category.assoc]))
      (fun s ↦ by
        apply pullback.hom_ext
        · have hf := congrArg (· ≫ pullback.fst _ _) s.condition
          simp only [Category.assoc, j₀₁, j₁, j₂, po0ToPoPullback, pullback.lift_fst,
            Category.comp_id] at hf ⊢
          rw [pullback.lift_fst_assoc]
          exact hf.symm
        · simp [j₀₁, po0ToPoPullback])
      (fun s ↦ by
        apply pullback.hom_ext
        · simp [j₀₂]
        · have hs := congrArg (· ≫ pullback.snd _ _) s.condition
          simp only [Category.assoc, j₀₂, j₁, j₂, po0ToPoPullback, pullback.lift_snd] at hs ⊢
          rw [pullback.lift_snd_assoc]
          exact hs)
      (fun s m hm1 hm2 ↦ by
        apply pullback.hom_ext
        · simpa [j₀₂] using congrArg (· ≫ pullback.fst _ _) hm2
        · simpa [j₀₁, po0ToPoPullback] using congrArg (· ≫ pullback.snd _ _) hm1)⟩⟩
  let e₁ : PK ⟶ (U : SSet.{u}) := Subcomplex.lift j₁ (le_sup_left : S₁ ≤ U)
  let e₂ : P₀ ⟶ (U : SSet.{u}) := Subcomplex.lift j₂ (le_sup_right : S₂ ≤ U)
  have hpoU : IsPushout j₀₁ j₀₂ e₁ e₂ := by
    classical
    have hmem1 : ∀ {d} {y : P.obj d}, y ∈ S₁.obj d → ∃ a : PK.obj d, j₁.app d a = y :=
      fun hy ↦ hy
    have hmem2 : ∀ {d} {y : P.obj d}, y ∈ S₂.obj d → ∃ c : P₀.obj d, j₂.app d c = y :=
      fun hy ↦ hy
    refine ⟨⟨by
      rw [← cancel_mono U.ι, Category.assoc, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
      exact hcomm0⟩, ⟨PushoutCocone.IsColimit.mk _
      (fun s ↦ {
        app d := ↾fun x ↦
          if hx₁ : x.1 ∈ S₁.obj d then
            s.inl.app d (hmem1 hx₁).choose
          else
            have hx₂ : x.1 ∈ S₂.obj d := (x.2).resolve_left hx₁
            s.inr.app d (hmem2 hx₂).choose
        naturality d₁ d₂ θ := by
          apply ConcreteCategory.hom_ext; intro x
          have hagree : ∀ (d : SimplexCategoryᵒᵖ) (a : PK.obj d) (c : P₀.obj d),
              j₁.app d a = j₂.app d c → s.inl.app d a = s.inr.app d c := by
            intro d a c hac
            let y : (Δ[d.unop.len] : SSet.{u}) ⟶ PK₀ :=
              hpb0.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm c)
                (by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp,
                  SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hac)
            have hy1 : SSet.yonedaEquiv (y ≫ j₀₁) = a := by
              rw [hpb0.lift_fst, Equiv.apply_symm_apply]
            have hy2 : SSet.yonedaEquiv (y ≫ j₀₂) = c := by
              rw [hpb0.lift_snd, Equiv.apply_symm_apply]
            rw [← hy1, ← hy2, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
              Category.assoc, Category.assoc, s.condition]
          by_cases hx₁ : x.1 ∈ S₁.obj d₁
          · have hx₁' : P.map θ x.1 ∈ S₁.obj d₂ := S₁.map θ hx₁
            change (if h : P.map θ x.1 ∈ S₁.obj d₂ then _ else _) =
              s.pt.map θ (if h : x.1 ∈ S₁.obj d₁ then _ else _)
            simp only [hx₁, hx₁', ↓reduceDIte]
            have ha := (hmem1 hx₁).choose_spec
            have ha' := (hmem1 hx₁').choose_spec
            have heq : PK.map θ (hmem1 hx₁).choose = (hmem1 hx₁').choose := by
              apply (mono_iff_injective (j₁.app d₂)).1 inferInstance
              have hnat : j₁.app d₂ (PK.map θ (hmem1 hx₁).choose) =
                  P.map θ (j₁.app d₁ (hmem1 hx₁).choose) :=
                ConcreteCategory.congr_hom (j₁.naturality θ) (hmem1 hx₁).choose
              exact hnat.trans ((congrArg (P.map θ) ha).trans ha'.symm)
            rw [← heq]
            exact ConcreteCategory.congr_hom (s.inl.naturality θ) _
          · have hx₂ : x.1 ∈ S₂.obj d₁ := x.2.resolve_left hx₁
            have hx₂' : P.map θ x.1 ∈ S₂.obj d₂ := S₂.map θ hx₂
            have hc := (hmem2 hx₂).choose_spec
            by_cases hx₁' : P.map θ x.1 ∈ S₁.obj d₂
            · change (if h : P.map θ x.1 ∈ S₁.obj d₂ then _ else _) =
                s.pt.map θ (if h : x.1 ∈ S₁.obj d₁ then _ else _)
              simp only [hx₁, hx₁', ↓reduceDIte]
              have ha' := (hmem1 hx₁').choose_spec
              have hnat : s.inr.app d₂ (P₀.map θ (hmem2 hx₂).choose) =
                  s.pt.map θ (s.inr.app d₁ (hmem2 hx₂).choose) :=
                ConcreteCategory.congr_hom (s.inr.naturality θ) (hmem2 hx₂).choose
              rw [← hnat]
              have hjnat : j₂.app d₂ (P₀.map θ (hmem2 hx₂).choose) =
                  P.map θ (j₂.app d₁ (hmem2 hx₂).choose) :=
                ConcreteCategory.congr_hom (j₂.naturality θ) (hmem2 hx₂).choose
              exact hagree d₂ _ _ (ha'.trans ((congrArg (P.map θ) hc.symm).trans hjnat.symm))
            · change (if h : P.map θ x.1 ∈ S₁.obj d₂ then _ else _) =
                s.pt.map θ (if h : x.1 ∈ S₁.obj d₁ then _ else _)
              simp only [hx₁, hx₁', ↓reduceDIte]
              have hc' := (hmem2 hx₂').choose_spec
              have heq : P₀.map θ (hmem2 hx₂).choose = (hmem2 hx₂').choose := by
                apply (mono_iff_injective (j₂.app d₂)).1 inferInstance
                have hnat : j₂.app d₂ (P₀.map θ (hmem2 hx₂).choose) =
                    P.map θ (j₂.app d₁ (hmem2 hx₂).choose) :=
                  ConcreteCategory.congr_hom (j₂.naturality θ) (hmem2 hx₂).choose
                exact hnat.trans ((congrArg (P.map θ) hc).trans hc'.symm)
              rw [← heq]
              exact ConcreteCategory.congr_hom (s.inr.naturality θ) _ })
      (fun s ↦ by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
        have hx₁ : (e₁.app d a).1 ∈ S₁.obj d := ⟨a, rfl⟩
        change (if hx : (e₁.app d a).1 ∈ S₁.obj d then _ else _) = s.inl.app d a
        simp only [hx₁, ↓reduceDIte]
        have ha := (hmem1 hx₁).choose_spec
        have heq : (hmem1 hx₁).choose = a :=
          (mono_iff_injective (j₁.app d)).1 inferInstance ha
        rw [heq])
      (fun s ↦ by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
        change (if hx : (e₂.app d c).1 ∈ S₁.obj d then _ else _) = s.inr.app d c
        by_cases hx₁ : (e₂.app d c).1 ∈ S₁.obj d
        · simp only [hx₁, ↓reduceDIte]
          have ha := (hmem1 hx₁).choose_spec
          let y : (Δ[d.unop.len] : SSet.{u}) ⟶ PK₀ :=
            hpb0.lift (SSet.yonedaEquiv.symm (hmem1 hx₁).choose)
              (SSet.yonedaEquiv.symm c)
              (by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp,
                SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ha)
          have hy1 : SSet.yonedaEquiv (y ≫ j₀₁) = (hmem1 hx₁).choose := by
            rw [hpb0.lift_fst, Equiv.apply_symm_apply]
          have hy2 : SSet.yonedaEquiv (y ≫ j₀₂) = c := by
            rw [hpb0.lift_snd, Equiv.apply_symm_apply]
          rw [← hy1, ← hy2, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
            Category.assoc, Category.assoc, s.condition]
        · simp only [hx₁, ↓reduceDIte]
          have hx₂ : (e₂.app d c).1 ∈ S₂.obj d := ⟨c, rfl⟩
          have hc := (hmem2 hx₂).choose_spec
          have heq : (hmem2 hx₂).choose = c :=
            (mono_iff_injective (j₂.app d)).1 inferInstance hc
          rw [heq])
      (fun s m hm1 hm2 ↦ by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        change m.app d x = if h : x.1 ∈ S₁.obj d then _ else _
        by_cases hx₁ : x.1 ∈ S₁.obj d
        · simp only [hx₁, ↓reduceDIte]
          have ha := (hmem1 hx₁).choose_spec
          have hx : e₁.app d (hmem1 hx₁).choose = x := Subtype.ext ha
          have hm := ConcreteCategory.congr_hom (congr_app hm1 d) (hmem1 hx₁).choose
          change m.app d (e₁.app d (hmem1 hx₁).choose) = s.inl.app d (hmem1 hx₁).choose at hm
          rwa [hx] at hm
        · simp only [hx₁, ↓reduceDIte]
          have hx₂ : x.1 ∈ S₂.obj d := x.2.resolve_left hx₁
          have hc := (hmem2 hx₂).choose_spec
          have hx : e₂.app d (hmem2 hx₂).choose = x := Subtype.ext hc
          have hm := ConcreteCategory.congr_hom (congr_app hm2 d) (hmem2 hx₂).choose
          change m.app d (e₂.app d (hmem2 hx₂).choose) = s.inr.app d (hmem2 hx₂).choose at hm
          rwa [hx] at hm)⟩⟩
  have he₁Triv : HomotopicalAlgebra.trivialCofibrations SSet.{u} e₁ := by
    have hj₀₂Triv : HomotopicalAlgebra.trivialCofibrations SSet.{u} j₀₂ := by
      rw [HomotopicalAlgebra.mem_trivialCofibrations_iff, HomotopicalAlgebra.cofibration_iff,
        HomotopicalAlgebra.weakEquivalence_iff, HigherToposTheory.joyalModelCategory_classes.1,
        HigherToposTheory.joyalModelCategory_classes.2.1]
      exact ⟨inferInstance, hj₀₂Eq⟩
    exact MorphismProperty.of_isPushout hpoU hj₀₂Triv
  have he₁Eq : SSet.categoricalEquivalences e₁ := by
    have hweq := ((HomotopicalAlgebra.mem_trivialCofibrations_iff e₁).1 he₁Triv).2
    rwa [HomotopicalAlgebra.weakEquivalence_iff, HigherToposTheory.joyalModelCategory_classes.2.1]
      at hweq
  have hUιEq : SSet.categoricalEquivalences U.ι := by
    have hcomp : e₁ ≫ U.ι = j₁ := Subcomplex.lift_ι j₁ _
    exact (SSet.categoricalEquivalences.of_precomp e₁ U.ι he₁Eq (hcomp ▸ hj₁Eq))
  have hcompat : j₀₁ ≫ A.strAllTranspose u = j₀₂ ≫ A.str0Transpose v := by
    have hL := A.str0Transpose_comp_restAll u
    have hR := A.str0Transpose_precomp i v
    have heq0 : ∀ (f₁ f₂ : K ⟶ A.StrM_0) (hf : f₁ = f₂)
        (h₁ : u ≫ A.q_all = f₁ ≫ A.q_0) (h₂ : u ≫ A.q_all = f₂ ≫ A.q_0),
        pullback.map (nerveMap πPo0.{u}) (u ≫ A.q_all) (nerveMap πPo0.{u}) (f₁ ≫ A.q_0)
          (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [h₁]) ≫ A.str0Transpose f₁ =
        pullback.map (nerveMap πPo0.{u}) (u ≫ A.q_all) (nerveMap πPo0.{u}) (f₂ ≫ A.q_0)
          (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [h₂]) ≫ A.str0Transpose f₂ := by
      rintro f _ rfl _ _; rfl
    have hL0 : u ≫ A.q_all = (u ≫ A.restAll) ≫ A.q_0 := by
      rw [Category.assoc, A.restAll_comp_q_0]
    have hR0 : u ≫ A.q_all = (i ≫ v) ≫ A.q_0 := by
      rw [Category.assoc, hub]
    have hLR := heq0 (u ≫ A.restAll) (i ≫ v) sq.w hL0 hR0
    rw [hL, hR] at hLR
    have hidL : pullback.map (nerveMap πPo0.{u}) (u ≫ A.q_all) (nerveMap πPo0.{u})
        ((u ≫ A.restAll) ≫ A.q_0) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hL0]) ≫
        pullback.map (nerveMap πPo0.{u}) ((u ≫ A.restAll) ≫ A.q_0) (nerveMap πPo0.{u})
        (u ≫ A.q_all) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hL0]) = 𝟙 PK₀ := by
      apply pullback.hom_ext <;> simp [PK₀]
    have hidR : pullback.map (nerveMap πPo0.{u}) (u ≫ A.q_all) (nerveMap πPo0.{u})
        ((i ≫ v) ≫ A.q_0) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hR0]) ≫
        pullback.map (nerveMap πPo0.{u}) ((i ≫ v) ≫ A.q_0) (nerveMap πPo0.{u}) (v ≫ A.q_0)
        (𝟙 _) i (𝟙 _) (by simp) (by simp [Category.assoc]) = j₀₂ := by
      apply pullback.hom_ext <;> simp [j₀₂, b]
    calc
      j₀₁ ≫ A.strAllTranspose u = 𝟙 PK₀ ≫ j₀₁ ≫ A.strAllTranspose u := (Category.id_comp _).symm
      _ = (pullback.map (nerveMap πPo0.{u}) (u ≫ A.q_all) (nerveMap πPo0.{u})
            ((u ≫ A.restAll) ≫ A.q_0) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hL0]) ≫
          pullback.map (nerveMap πPo0.{u}) ((u ≫ A.restAll) ≫ A.q_0) (nerveMap πPo0.{u})
            (u ≫ A.q_all) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hL0])) ≫
          j₀₁ ≫ A.strAllTranspose u := by rw [hidL]
      _ = pullback.map (nerveMap πPo0.{u}) (u ≫ A.q_all) (nerveMap πPo0.{u})
            ((u ≫ A.restAll) ≫ A.q_0) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hL0]) ≫
          (pullback.map (nerveMap πPo0.{u}) ((u ≫ A.restAll) ≫ A.q_0) (nerveMap πPo0.{u})
            (u ≫ A.q_all) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hL0]) ≫
          j₀₁ ≫ A.strAllTranspose u) := by simp only [Category.assoc]
      _ = pullback.map (nerveMap πPo0.{u}) (u ≫ A.q_all) (nerveMap πPo0.{u})
            ((i ≫ v) ≫ A.q_0) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hR0]) ≫
          (pullback.map (nerveMap πPo0.{u}) ((i ≫ v) ≫ A.q_0) (nerveMap πPo0.{u}) (v ≫ A.q_0)
            (𝟙 _) i (𝟙 _) (by simp) (by simp [Category.assoc]) ≫ A.str0Transpose v) := hLR
      _ = (pullback.map (nerveMap πPo0.{u}) (u ≫ A.q_all) (nerveMap πPo0.{u})
            ((i ≫ v) ≫ A.q_0) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hR0]) ≫
          pullback.map (nerveMap πPo0.{u}) ((i ≫ v) ≫ A.q_0) (nerveMap πPo0.{u}) (v ≫ A.q_0)
            (𝟙 _) i (𝟙 _) (by simp) (by simp [Category.assoc])) ≫ A.str0Transpose v := by
        simp only [Category.assoc]
      _ = j₀₂ ≫ A.str0Transpose v := congrArg (· ≫ A.str0Transpose v) hidR
  let gU : (U : SSet.{u}) ⟶ A.M0 := hpoU.desc (A.strAllTranspose u) (A.str0Transpose v) hcompat
  have hgU_over : gU ≫ A.p0 = U.ι ≫ pullback.fst (nerveMap πPo.{u}) b ≫ nerveMap jPo.{u} := by
    apply hpoU.hom_ext
    · rw [← Category.assoc, hpoU.inl_desc, A.strAllTranspose_over u,
        ← Category.assoc, Subcomplex.lift_ι]
      simp [j₁]
    · rw [← Category.assoc, hpoU.inr_desc, A.str0Transpose_over v,
        ← Category.assoc, Subcomplex.lift_ι]
      dsimp only [j₂, po0ToPoPullback]
      rw [pullback.lift_fst_assoc, Category.assoc, nerveMap_comp_eq]
  have hUιTriv : HomotopicalAlgebra.trivialCofibrations SSet.{u} U.ι := by
    rw [HomotopicalAlgebra.mem_trivialCofibrations_iff, HomotopicalAlgebra.cofibration_iff,
      HomotopicalAlgebra.weakEquivalence_iff, HigherToposTheory.joyalModelCategory_classes.1,
      HigherToposTheory.joyalModelCategory_classes.2.1]
    exact ⟨inferInstance, hUιEq⟩
  have hliftP : HasLiftingProperty U.ι A.p0 := by
    have hp0' : (HomotopicalAlgebra.trivialCofibrations SSet.{u}).rlp A.p0 := by
      rw [HomotopicalAlgebra.trivialCofibrations_rlp, HigherToposTheory.joyalModelCategory_classes.2.2]
      exact hp0
    exact hp0' U.ι hUιTriv
  let sqP : CommSq gU U.ι A.p0 (pullback.fst (nerveMap πPo.{u}) b ≫ nerveMap jPo.{u}) := ⟨hgU_over⟩
  let g : P ⟶ A.M0 := sqP.lift
  let Lmap : L ⟶ A.StrM_all := A.strAllLift b g sqP.fac_right
  have hLmap_q : Lmap ≫ A.q_all = b := A.strAllLift_q_all b g sqP.fac_right
  have hLmap_tr : A.strAllTranspose Lmap =
      pullback.map (nerveMap πPo.{u}) (Lmap ≫ A.q_all) (nerveMap πPo.{u}) b
        (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hLmap_q]) ≫ g :=
    A.strAllTranspose_strAllLift b g sqP.fac_right
  refine CommSq.HasLift.mk' ⟨Lmap, ?_, ?_⟩
  · apply pullback.hom_ext
    · have htr : A.strAllTranspose (i ≫ Lmap) =
          pullback.map (nerveMap πPo.{u}) ((i ≫ Lmap) ≫ A.q_all) (nerveMap πPo.{u}) (u ≫ A.q_all)
            (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hLmap_q, hub]) ≫
            A.strAllTranspose u := by
        have hcomp : pullback.map (nerveMap πPo.{u}) ((i ≫ Lmap) ≫ A.q_all)
            (nerveMap πPo.{u}) (Lmap ≫ A.q_all) (𝟙 _) i (𝟙 _)
            (by simp) (by simp [Category.assoc]) ≫
            pullback.map (nerveMap πPo.{u}) (Lmap ≫ A.q_all)
            (nerveMap πPo.{u}) b (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hLmap_q]) =
            pullback.map (nerveMap πPo.{u}) ((i ≫ Lmap) ≫ A.q_all)
            (nerveMap πPo.{u}) (u ≫ A.q_all) (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
            (by simp [hLmap_q, hub]) ≫ e₁ ≫ U.ι := by
          rw [Subcomplex.lift_ι]
          apply pullback.hom_ext <;> simp [j₁]
        calc
          A.strAllTranspose (i ≫ Lmap) =
              (pullback.map (nerveMap πPo.{u}) ((i ≫ Lmap) ≫ A.q_all)
                (nerveMap πPo.{u}) (Lmap ≫ A.q_all) (𝟙 _) i (𝟙 _)
                (by simp) (by simp [Category.assoc]) ≫
              pullback.map (nerveMap πPo.{u}) (Lmap ≫ A.q_all)
                (nerveMap πPo.{u}) b (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hLmap_q])) ≫ g := by
            rw [A.strAllTranspose_precomp i Lmap, hLmap_tr]; simp only [Category.assoc]
          _ = pullback.map (nerveMap πPo.{u}) ((i ≫ Lmap) ≫ A.q_all)
                (nerveMap πPo.{u}) (u ≫ A.q_all) (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
                (by simp [hLmap_q, hub]) ≫ (e₁ ≫ U.ι ≫ g) := by
            rw [hcomp]; simp only [Category.assoc]
          _ = _ := by
            rw [sqP.fac_left, hpoU.inl_desc]
      have hOver : A.strAllOverMap (i ≫ Lmap) =
          Over.homMk (𝟙 K) (by simp [hLmap_q, hub]) ≫ A.strAllOverMap u := by
        apply (transposeEquiv (nerveMap πPo.{u}) ((i ≫ Lmap) ≫ A.q_all) A.M0).injective
        rw [transposeEquiv_precompose]
        change A.strAllTranspose (i ≫ Lmap) = _
        rw [htr]
        congr 1
      have hleft := congrArg CommaMorphism.left hOver
      simpa [strAllOverMap] using hleft
    · rw [Category.assoc, hLmap_q, ← hub]
  · apply pullback.hom_ext
    · have htr : A.str0Transpose (Lmap ≫ A.restAll) =
          pullback.map (nerveMap πPo0.{u}) ((Lmap ≫ A.restAll) ≫ A.q_0) (nerveMap πPo0.{u}) b
            (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [restAll_comp_q_0, hLmap_q]) ≫
            A.str0Transpose v := by
        have hcomp : pullback.map (nerveMap πPo0.{u}) ((Lmap ≫ A.restAll) ≫ A.q_0)
            (nerveMap πPo0.{u}) (Lmap ≫ A.q_all) (𝟙 _) (𝟙 _) (𝟙 _)
            (by simp) (by simp [Category.assoc, restAll_comp_q_0]) ≫
            po0ToPoPullback (Lmap ≫ A.q_all) ≫
            pullback.map (nerveMap πPo.{u}) (Lmap ≫ A.q_all)
            (nerveMap πPo.{u}) b (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hLmap_q]) =
            pullback.map (nerveMap πPo0.{u}) ((Lmap ≫ A.restAll) ≫ A.q_0)
            (nerveMap πPo0.{u}) b (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
            (by simp [Category.assoc, restAll_comp_q_0, hLmap_q]) ≫ e₂ ≫ U.ι := by
          rw [Subcomplex.lift_ι]
          apply pullback.hom_ext <;> simp [j₂, po0ToPoPullback]
        calc
          A.str0Transpose (Lmap ≫ A.restAll) =
              (pullback.map (nerveMap πPo0.{u}) ((Lmap ≫ A.restAll) ≫ A.q_0)
                (nerveMap πPo0.{u}) (Lmap ≫ A.q_all) (𝟙 _) (𝟙 _) (𝟙 _)
                (by simp) (by simp [Category.assoc, restAll_comp_q_0]) ≫
              po0ToPoPullback (Lmap ≫ A.q_all) ≫
              pullback.map (nerveMap πPo.{u}) (Lmap ≫ A.q_all)
                (nerveMap πPo.{u}) b (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hLmap_q])) ≫ g := by
            rw [A.str0Transpose_comp_restAll Lmap, hLmap_tr]; simp only [Category.assoc]
          _ = pullback.map (nerveMap πPo0.{u}) ((Lmap ≫ A.restAll) ≫ A.q_0)
                (nerveMap πPo0.{u}) b (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
                (by simp [Category.assoc, restAll_comp_q_0, hLmap_q]) ≫ (e₂ ≫ U.ι ≫ g) := by
            rw [hcomp]; simp only [Category.assoc]
          _ = _ := by
            rw [sqP.fac_left, hpoU.inr_desc]
      have hOver : A.str0OverMap (Lmap ≫ A.restAll) =
          Over.homMk (𝟙 L) (by simp [restAll_comp_q_0, hLmap_q, b]) ≫ A.str0OverMap v := by
        apply (transposeEquiv (nerveMap πPo0.{u}) ((Lmap ≫ A.restAll) ≫ A.q_0) A.M0).injective
        rw [transposeEquiv_precompose]
        change A.str0Transpose (Lmap ≫ A.restAll) = _
        rw [htr]
        congr 1
      have hleft := congrArg CommaMorphism.left hOver
      simpa [str0OverMap] using hleft
    · rw [Category.assoc, A.restAll_comp_q_0, hLmap_q]

/-- `restEn : StrM_en ⟶ StrM_0` is a categorical fibration. -/
theorem categoricalFibrations_restEn [A.E.Quasicategory] [A.M.Quasicategory] :
    SSet.categoricalFibrations A.restEn := by
  have : InnerFibration A.q_all := innerFibration_of_isCocartesianFibration A.isCocartesianFibration_q_all
  have : A.StrM_all.Quasicategory := quasicategory_of_innerFibration A.q_all
  have := A.isClosedUnderIsomorphisms_enriched
  have hι : SSet.categoricalFibrations A.StrM_en.ι :=
    SSet.categoricalFibrations_of_quasicategoryIsofibrations
      (HigherToposTheory.quasicategoryIsofibrations_fullSubcategory_ι _)
  exact MorphismProperty.comp_mem _ _ _ hι A.categoricalFibrations_restAll

/-- Every edge in the image of `constStr0 G₀` is `q_0`-coCartesian. -/
theorem isCocartesianEdge_comp_constStr0 [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (e : (Δ[1] : SSet.{u}) ⟶ nerve DeltaOp.{u}) :
    IsCocartesianEdge A.q_0 (e ≫ A.constStr0 G₀ hG₀) := by
  have : A.M0.Quasicategory := A.quasicategory_M0
  have : InnerFibration A.p0 := innerFibration_of_isCocartesianFibration A.isCocartesianFibration_p0
  rw [A.isCocartesianEdge_q_0_iff]
  intro a _
  have htr : a ≫ A.str0Transpose (e ≫ A.constStr0 G₀ hG₀) = SSet.const G₀ := by
    have hc0 : A.str0Transpose (A.constStr0 G₀ hG₀) =
        pullback.map (nerveMap πPo0.{u}) (A.constStr0 G₀ hG₀ ≫ A.q_0)
          (nerveMap πPo0.{u}) (𝟙 (nerve DeltaOp.{u})) (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
          (by simp [constStr0_comp_q_0]) ≫ SSet.const G₀ :=
      A.str0Transpose_str0Lift _ _ _
    rw [A.str0Transpose_precomp e (A.constStr0 G₀ hG₀), hc0, ← Category.assoc, ← Category.assoc,
      SSet.comp_const]
  rw [htr]
  refine isCocartesianEdge_of_isEquivalenceEdge A.p0 ?_
  have hconst : (SSet.const G₀ : (Δ[1] : SSet.{u}) ⟶ A.M0) =
      SSet.yonedaEquiv.symm (SSet.Edge.id G₀).edge := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) G₀,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rfl
  rw [hconst]
  exact HigherToposTheory.isIso_homMk_of_edge_eq (SSet.Edge.id G₀) _
    (Equiv.apply_symm_apply _ _).symm (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)

/-- **HA Lemma 4.7.1.27(4)-(5)**: `q_G : EndOpG A G₀ ⟶ nerve DeltaOp` is a coCartesian fibration. -/
theorem isCocartesianFibration_q_G [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) :
    IsCocartesianFibration (A.q_G G₀ hG₀) := by
  have : InnerFibration A.q_0 := innerFibration_of_isCocartesianFibration A.isCocartesianFibration_q_0
  have : A.StrM_0.Quasicategory := quasicategory_of_innerFibration A.q_0
  have hqen := (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge A.q_en).1
    A.isCocartesianFibration_q_en
  have : InnerFibration A.q_en := hqen.1
  have : (A.StrM_en : SSet.{u}).Quasicategory := quasicategory_of_innerFibration A.q_en
  have hrestFib : SSet.categoricalFibrations A.restEn := A.categoricalFibrations_restEn
  have hrestIso : SSet.quasicategoryIsofibrations A.restEn :=
    (SSet.categoricalFibrations_iff_quasicategoryIsofibrations _).1 hrestFib
  have hrestInner : InnerFibration A.restEn := ((SSet.quasicategoryIsofibrations_iff _).1 hrestIso).1
  have hqG_inner : InnerFibration (A.q_G G₀ hG₀) :=
    (innerFibration_iff _).2 (MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback A.restEn (A.constStr0 G₀ hG₀)) (mem_innerFibrations A.restEn))
  refine (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge (A.q_G G₀ hG₀)).2
    ⟨hqG_inner, fun e₀ x hx ↦ ?_⟩
  let x_en : (Δ[0] : SSet.{u}) ⟶ (A.StrM_en : SSet.{u}) := x ≫ pullback.fst A.restEn (A.constStr0 G₀ hG₀)
  have hx_en : x_en ≫ A.q_en = stdSimplex.δ (1 : Fin 2) ≫ e₀ := by
    have hq0 : A.restEn ≫ A.q_0 = A.q_en := by rw [Category.assoc, A.restAll_comp_q_0]
    rw [← hq0, ← Category.assoc, Category.assoc x, pullback.condition, Category.assoc,
      Category.assoc, A.constStr0_comp_q_0, Category.comp_id]
    exact hx
  obtain ⟨e', he'0, he'p, he'Cocart, he'All⟩ := A.exists_isCocartesianLift_q_en e₀ x_en hx_en
  have hc1 : IsCocartesianEdge A.q_0 (e' ≫ A.restEn) := by
    rw [← Category.assoc]
    exact A.isCocartesianEdge_comp_restAll he'All
  have hc2 : IsCocartesianEdge A.q_0 (e₀ ≫ A.constStr0 G₀ hG₀) :=
    A.isCocartesianEdge_comp_constStr0 G₀ hG₀ e₀
  have hstart : stdSimplex.δ (1 : Fin 2) ≫ e' ≫ A.restEn =
      stdSimplex.δ (1 : Fin 2) ≫ e₀ ≫ A.constStr0 G₀ hG₀ := by
    rw [← Category.assoc, he'0, Category.assoc x, pullback.condition, ← Category.assoc,
      ← Category.assoc, hx]
  let baseTri : (Δ[2] : SSet.{u}) ⟶ nerve DeltaOp.{u} :=
    stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ e₀
  have hbase2 : stdSimplex.δ (2 : Fin 3) ≫ baseTri = (e' ≫ A.restEn) ≫ A.q_0 := by
    have hs : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 Δ[1] := by
      rw [← stdSimplex.map_id]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
        stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = stdSimplex.map (𝟙 ⦋1⦌)
      rw [← stdSimplex.map_comp]; congr 1; ext k; fin_cases k <;> rfl
    rw [← Category.assoc, hs, Category.id_comp, Category.assoc, Category.assoc, A.restAll_comp_q_0, he'p]
  have hbase1 : stdSimplex.δ (1 : Fin 3) ≫ baseTri = (e₀ ≫ A.constStr0 G₀ hG₀) ≫ A.q_0 := by
    have hs : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 Δ[1] := by
      rw [← stdSimplex.map_id]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
        stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = stdSimplex.map (𝟙 ⦋1⦌)
      rw [← stdSimplex.map_comp]; congr 1; ext k; fin_cases k <;> rfl
    rw [← Category.assoc, hs, Category.id_comp, Category.assoc, A.constStr0_comp_q_0, Category.comp_id]
  obtain ⟨σ, hσ2, hσ1, hσq⟩ := exists_triangle_of_isCocartesianEdge A.q_0 hc1 hstart baseTri
    hbase2 hbase1
  have hσ0Cocart : IsCocartesianEdge A.q_0 (stdSimplex.δ (0 : Fin 3) ≫ σ) :=
    (isCocartesianEdge_last_iff_long A.q_0 σ (hσ2.symm ▸ hc1)).2 (hσ1.symm ▸ hc2)
  have hσ0Deg : (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ A.q_0 =
      SSet.const (e₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    rw [Category.assoc, hσq]
    have h0s : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
        stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
        stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)
      rw [← stdSimplex.map_comp]; congr 1; ext k; fin_cases k <;> rfl
    rw [← Category.assoc, h0s, SSet.const_comp]
  have hσ0Eq : HigherToposTheory.IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
    have hinv : Nonempty (SSet.Edge.InvStruct (SSet.Edge.mk'
        (SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ A.q_0)))) := by
      refine ⟨(SSet.Edge.InvStruct.invStructId (e₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).ofEq ?_⟩
      rw [SSet.Edge.mk'_edge, hσ0Deg, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]; rfl
    have hinv' := HigherAlgebra.Quasicategory.nonempty_invStruct_of_isCocartesianEdge (p := A.q_0)
      (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ)))
      (by simpa [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] using hσ0Cocart)
      (by
        obtain ⟨inv⟩ := hinv
        refine ⟨inv.ofEq ?_⟩
        rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp])
    exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 hinv'
  obtain ⟨_, hliftEq⟩ :=
    (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges
      A.restEn).1 hrestIso
  obtain ⟨u, hu0, hup, huInv⟩ := hliftEq (stdSimplex.δ (0 : Fin 2) ≫ e') (stdSimplex.δ (0 : Fin 3) ≫ σ)
    (by
      rw [Category.assoc, ← hσ2, ← Category.assoc, ← Category.assoc]
      congr 1
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
        stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      congr 1; ext k; fin_cases k; rfl)
    ((HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 hσ0Eq)
  obtain ⟨τ, hτ2, hτ0, hτp⟩ := exists_triangle_of_innerFibration A.restEn hu0.symm σ hσ2 hup.symm
  let e_en : (Δ[1] : SSet.{u}) ⟶ (A.StrM_en : SSet.{u}) := stdSimplex.δ (1 : Fin 3) ≫ τ
  have he_en_rest : e_en ≫ A.restEn = e₀ ≫ A.constStr0 G₀ hG₀ := by
    rw [Category.assoc, hτp, hσ1]
  have he_en_cocart_qen : IsCocartesianEdge A.q_en e_en :=
    (isCocartesianEdge_last_iff_long A.q_en τ (hτ2.symm ▸ he'Cocart)).1
      (hτ0.symm ▸ isCocartesianEdge_of_isEquivalenceEdge A.q_en
        ((HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 huInv))
  have he_en_cocart_rest : IsCocartesianEdge A.restEn e_en := by
    refine isCocartesianEdge_of_comp A.restEn A.q_0 ?_ (he_en_rest ▸ hc2)
    have hq0 : A.restEn ≫ A.q_0 = A.q_en := by rw [Category.assoc, A.restAll_comp_q_0]
    exact hq0.symm ▸ he_en_cocart_qen
  let e_G : (Δ[1] : SSet.{u}) ⟶ A.EndOpG G₀ hG₀ := pullback.lift e_en e₀ he_en_rest
  refine ⟨e_G, ?_, pullback.lift_snd _ _ _, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ = x_en
      have hδ11 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
          stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
            stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
        rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
        congr 1; ext k; fin_cases k; rfl
      rw [← Category.assoc, hδ11, Category.assoc, hτ2, he'0]
    · rw [Category.assoc, pullback.lift_snd, hx]
  · exact HigherToposTheory.isCocartesianEdge_of_isPullback
      (IsPullback.of_hasPullback A.restEn (A.constStr0 G₀ hG₀)) e_G
      (by rw [pullback.lift_fst]; exact he_en_cocart_rest)

end SimplicialMonoidAction

end

end HigherAlgebra.BarrBeck
