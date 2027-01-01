module

public import HigherAlgebra.RelativeTensor.BarUniversalProperty.Defs
public import HigherAlgebra.Quasicategory.ColimitPreservingSubcategory
public import HigherAlgebra.Quasicategory.FiberEquivalences
public import HigherAlgebra.Quasicategory.FunctorSubcategories
public import HigherToposTheory.Chapter2.JoyalModelCategory
public import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
public import HigherToposTheory.Chapter6.ToposSectionProperties
public import HigherToposTheory.Chapter7.CoefficientSheafIntersection
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter5.CocartesianSectionPullback
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
-- `catInfinityEdgeFunctor` is not exposed; `import all` identifies it with `catInfinity.edgeEquiv`.
import all HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Functor category equivalence for the relative tensor product

Given a `BarComparisonDatum` satisfying `IsBarComparisonDatum`, this module proves Part B of
Higher Algebra, Lemma 4.8.4.3: for every quasicategory `E` admitting `𝒦`-indexed colimits,
precomposition along `μ : ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ ⟶ ℳ ⊗_𝒞 𝒩` restricts to a categorical equivalence
`Fun^𝒦(ℳ ⊗_𝒞 𝒩, E) ⟶ Fun^{Bar}(ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛, E)`.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.CartesianIntervalCorrespondence (isCocartesianEdge_iff_of_equivalence_over)
open HigherToposTheory.CocompletionInclusionAdjoint
open HigherToposTheory.CoefficientSheafIntersection (functorSwapHom swapTensor
  functorSwapHom_comp_functorSwapHom functorSwapHom_comp_functorSwapHom_assoc
  functorSwapIso_hom_evalAtVertex uncurry_uncurry_comp_functorSwapHom)
open HigherToposTheory.ColimitPreservingBifunctors (sliceRight)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι
  restrictFunctors_ι_assoc)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open HigherToposTheory.UniversalToposSheafMorphisms (IsEquivalenceEdge.comp_functor)
open LeanFormalizations.Quasicategories
  (innerFibrations_iff_op_innerFibrations
   isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
   quasicategory_simplicialJoin)
open Ch04S08S04I001Helpers Ch04S08S04I002Helpers Ch04S08S04I003Helpers Ch04S08S04I010Helpers
open scoped Simplicial

universe u

namespace HigherAlgebra.RelativeTensor.BarUniversalProperty

/-! ### Section 1: Factorization of `precompFun D.mu E` into `funBarTargetSubcomplex` -/

section Factorization

variable {𝒦 : ObjectProperty SSet.{u}}
  {C_tens M_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
  {q_M : M_tens ⟶ rmNerve.{u}} {π_M : pullback q_M inclAssocRM ⟶ C_tens}
  {hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM}
  {q_N : N_tens ⟶ lmNerve.{u}} {π_N : pullback q_N inclAssocLM ⟶ C_tens}
  {hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM}

/-- Target predicate on functors `ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ ⟶ E` in HA Lemma 4.8.4.3. -/
def IsBarTargetFunctor (𝒦 : ObjectProperty SSet.{u})
    (q_M : M_tens ⟶ rmNerve.{u}) (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (q_N : N_tens ⟶ lmNerve.{u}) (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) (E : SSet.{u})
    (F : barTotal q_M π_M hπ_M q_N π_N hπ_N ⟶ E) : Prop :=
  let q := barProj q_M π_M hπ_M q_N π_N hπ_N
  (∀ e : (Δ[1] : SSet.{u}) ⟶ barTotal q_M π_M hπ_M q_N π_N hπ_N,
    HigherToposTheory.IsCocartesianEdge q e → IsEquivalenceEdge (e ≫ F)) ∧
  (∀ (k : ℕ)
    (e_k : (∏ᶜ barFactors
      (strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj))
      (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))))
      (strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)) k) ⟶
      strictFiber q (deltaOpVertex k)),
    IsBarFiberDecomposition q_M π_M hπ_M q_N π_N hπ_N k e_k →
    PreservesColimitsSeparatelyInFactors 𝒦 (e_k ≫ pullback.fst _ _ ≫ F))

/-- `barProj` is a coCartesian fibration whenever a valid `BarComparisonDatum` exists. -/
theorem isCocartesianFibration_barProj_of_datum
    (D : BarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N)
    (hD : IsBarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N D) :
    IsCocartesianFibration (barProj q_M π_M hπ_M q_N π_N hπ_N) :=
  hD.1.2.1

/-- `D.q_cone` is a coCartesian fibration whenever `hD` holds. -/
theorem isCocartesianFibration_qCone_of_datum
    (D : BarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N)
    (hD : IsBarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N D) :
    IsCocartesianFibration D.q_cone :=
  hD.2.2.2.2.2.2.2.2.1.2.1

/-- Every coCartesian fibration is an inner fibration. -/
private theorem innerFibration_of_isCocartesianFibration {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) : InnerFibration p := by
  have : InnerFibration (opFunctor.map p) := hp.innerFibration
  exact (innerFibration_iff p).2
    ((innerFibrations_iff_op_innerFibrations p).2 (mem_innerFibrations (opFunctor.map p)))

/-- The simplicial right cone on a quasicategory is a quasicategory. -/
private theorem quasicategory_simplicialRightCone (K : SSet.{u}) [K.Quasicategory] :
    (simplicialRightCone K).Quasicategory := by
  have : (Δ[0] : SSet.{u}).Quasicategory :=
    (SSet.quasicategory_iff_of_isTerminal (𝟙 _) SSet.stdSimplex.isTerminalObj₀).2
      ⟨SSet.innerFibrations.of_isIso _⟩
  exact quasicategory_simplicialJoin K (Δ[0] : SSet.{u})

/-- Every `q`-coCartesian edge is carried by `D.mu` to an equivalence edge in `D.tensorObj.1`. -/
theorem isEquivalenceEdge_comp_mu
    (D : BarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N)
    (hD : IsBarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N D)
    (e : (Δ[1] : SSet.{u}) ⟶ barTotal q_M π_M hπ_M q_N π_N hπ_N)
    (he : HigherToposTheory.IsCocartesianEdge (barProj q_M π_M hπ_M q_N π_N hπ_N) e) :
    IsEquivalenceEdge (e ≫ D.mu) := by
  let X := barTotal q_M π_M hπ_M q_N π_N hπ_N
  let q := barProj q_M π_M hπ_M q_N π_N hπ_N
  have : D.X_cone.Quasicategory := D.qcat_X_cone
  have : D.tensorObj.1.Quasicategory := D.tensorObj.2
  have : (simplicialRightCone deltaOpNerve.{u}).Quasicategory :=
    quasicategory_simplicialRightCone deltaOpNerve.{u}
  have : ((𝟭 SSet.{u}).obj deltaOpNerve.{u}).Quasicategory :=
    inferInstanceAs (deltaOpNerve.{u}.Quasicategory)
  have : (opFunctor.obj deltaOpNerve.{u}).Quasicategory := quasicategory_op
  have : (opFunctor.obj ((𝟭 SSet.{u}).obj deltaOpNerve.{u})).Quasicategory := quasicategory_op
  have hq : IsCocartesianFibration q := isCocartesianFibration_barProj_of_datum D hD
  have hqc : IsCocartesianFibration D.q_cone := isCocartesianFibration_qCone_of_datum D hD
  have : InnerFibration q := innerFibration_of_isCocartesianFibration hq
  have : InnerFibration D.q_cone := innerFibration_of_isCocartesianFibration hqc
  have : X.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨-, -, -, -, -, -, -, -, -, heX_proj, heX_eq, heT_eq, -, hpush_0, hpush_1,
    hpush_coc, -⟩ := hD
  -- Base change of `D.q_cone` along `simplicialRightConeDiagram` is a coCartesian fibration.
  let pbX := pullback D.q_cone (simplicialRightConeDiagram.app deltaOpNerve.{u})
  let qpb := pullback.snd D.q_cone (simplicialRightConeDiagram.app deltaOpNerve.{u})
  have hqpb : IsCocartesianFibration qpb :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hqc
  have : InnerFibration qpb := innerFibration_of_isCocartesianFibration hqpb
  have : pbX.Quasicategory := quasicategory_of_innerFibration qpb
  -- `e ≫ D.e_X ≫ pullback.fst` is `D.q_cone`-coCartesian.
  have heX_cat : SSet.categoricalEquivalences D.e_X :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 heX_eq
  have he_pb : HigherToposTheory.IsCocartesianEdge qpb (e ≫ D.e_X) := by
    have hiff := isCocartesianEdge_iff_of_equivalence_over D.e_X qpb
      (IsCocartesianFibration.categoricalFibrations_of_arbitrary_base hqpb)
      (heX_proj.symm ▸ IsCocartesianFibration.categoricalFibrations_of_arbitrary_base hq) heX_cat e
    exact hiff.1 (heX_proj.symm ▸ he)
  have he_top : HigherToposTheory.IsCocartesianEdge D.q_cone
      (e ≫ D.e_X ≫ pullback.fst D.q_cone (simplicialRightConeDiagram.app deltaOpNerve.{u})) := by
    rw [← Category.assoc]
    exact (HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback
      hqc (IsPullback.of_hasPullback _ _) (e ≫ D.e_X)).1 he_pb
  -- Consider the square `H : Δ[1] ⊗ Δ[1] ⟶ D.X_cone` given by `(𝟙 Δ[1] ⊗ₘ e) ≫ D.pushforward`.
  let H : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ D.X_cone :=
    (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ e) ≫ D.pushforward
  let s0 : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
  let s1 : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  have hs0_d2 : stdSimplex.δ (2 : Fin 3) ≫ s0 =
      lift (SSet.const deltaOneVertex0) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd]
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
  have hs0_d0 : stdSimplex.δ (0 : Fin 3) ≫ s0 =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const deltaOneVertex1) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd]
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
  have hs0_d1 : stdSimplex.δ (1 : Fin 3) ≫ s0 =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd]
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
  have hs1_d2 : stdSimplex.δ (2 : Fin 3) ≫ s1 =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const deltaOneVertex0) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd]
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
  have hs1_d0 : stdSimplex.δ (0 : Fin 3) ≫ s1 =
      lift (SSet.const deltaOneVertex1) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd]
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
  have hs1_d1 : stdSimplex.δ (1 : Fin 3) ≫ s1 =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd]
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
  have h_s0_d2 : stdSimplex.δ (2 : Fin 3) ≫ (s0 ≫ H) =
      e ≫ D.e_X ≫ pullback.fst _ _ := by
    rw [← Category.assoc, hs0_d2]
    dsimp only [H]
    rw [← Category.assoc, ← hpush_0, ← Category.assoc]
    congr 1
  have h_s0_d0 : stdSimplex.δ (0 : Fin 3) ≫ (s0 ≫ H) =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (e.app (op ⦋0⦌) deltaOneVertex1)) ≫ D.pushforward := by
    rw [← Category.assoc, hs0_d0]
    dsimp only [H]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  have h_s1_d2 : stdSimplex.δ (2 : Fin 3) ≫ (s1 ≫ H) =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (e.app (op ⦋0⦌) deltaOneVertex0)) ≫ D.pushforward := by
    rw [← Category.assoc, hs1_d2]
    dsimp only [H]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  have h_s1_d0 : stdSimplex.δ (0 : Fin 3) ≫ (s1 ≫ H) =
      e ≫ D.mu ≫ D.e_T ≫ pullback.fst _ _ := by
    rw [← Category.assoc, hs1_d0]
    dsimp only [H]
    rw [← Category.assoc, ← hpush_1, ← Category.assoc]
    congr 1
  -- Diagonal `00 -> 11` is `D.q_cone`-coCartesian by composition on `s0 ≫ H`.
  have hdiag : HigherToposTheory.IsCocartesianEdge D.q_cone
      (stdSimplex.δ (1 : Fin 3) ≫ (s0 ≫ H)) := by
    rw [isCocartesianEdge_iff_shared]
    exact (isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first D.q_cone (s0 ≫ H)
      ((isCocartesianEdge_iff_shared _ _).1 (h_s0_d2.symm ▸ he_top))).1
      ((isCocartesianEdge_iff_shared _ _).1 (h_s0_d0.symm ▸ hpush_coc _))
  -- Bottom edge `e ≫ D.mu ≫ D.e_T ≫ pullback.fst` is `D.q_cone`-coCartesian by cancellation on `s1 ≫ H`.
  have hbot_coc : HigherToposTheory.IsCocartesianEdge D.q_cone
      (e ≫ D.mu ≫ D.e_T ≫ pullback.fst _ _) := by
    rw [← h_s1_d0, isCocartesianEdge_iff_shared]
    refine (isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first D.q_cone (s1 ≫ H)
      ((isCocartesianEdge_iff_shared _ _).1 (h_s1_d2.symm ▸ hpush_coc _))).2 ?_
    rw [← Category.assoc, hs1_d1, ← hs0_d1, Category.assoc]
    exact (isCocartesianEdge_iff_shared _ _).1 hdiag
  -- Its image under `D.q_cone` is constant at the cone vertex, so it is an equivalence edge in `D.X_cone`.
  let fT : (Δ[1] : SSet.{u}) ⟶ strictFiber D.q_cone (simplicialRightConeVertex deltaOpNerve.{u}) :=
    e ≫ D.mu ≫ D.e_T
  let fX : (Δ[1] : SSet.{u}) ⟶ D.X_cone := fT ≫ pullback.fst _ _
  have hfX_eq : fX = e ≫ D.mu ≫ D.e_T ≫ pullback.fst _ _ := by
    simp only [fX, fT, Category.assoc]
  have hfX_coc : HigherToposTheory.IsCocartesianEdge D.q_cone fX := hfX_eq ▸ hbot_coc
  have hfX_q : fX ≫ D.q_cone = SSet.const (simplicialRightConeVertex deltaOpNerve.{u}) := by
    dsimp only [fX]
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  have hfX_equiv : IsEquivalenceEdge fX := by
    let ed := Edge.mk' (SSet.yonedaEquiv fX)
    have hed : SSet.yonedaEquiv.symm ed.edge = fX := Equiv.symm_apply_apply _ fX
    have hq_inv : Nonempty (ed.map D.q_cone).InvStruct := by
      refine ⟨(Edge.InvStruct.invStructId (simplicialRightConeVertex deltaOpNerve.{u})).ofEq ?_⟩
      rw [Edge.id_edge, Edge.map_edge]
      have h1 : D.q_cone.app (op ⦋1⦌) ed.edge = SSet.yonedaEquiv (fX ≫ D.q_cone) :=
        (SSet.yonedaEquiv_comp fX D.q_cone).symm
      rw [h1, hfX_q]
      change (simplicialRightCone deltaOpNerve.{u}).map (SimplexCategory.σ (0 : Fin 1)).op
          (simplicialRightConeVertex deltaOpNerve.{u}) =
        (simplicialRightCone deltaOpNerve.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (simplicialRightConeVertex deltaOpNerve.{u})
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦
        (simplicialRightCone deltaOpNerve.{u}).map φ.op (simplicialRightConeVertex deltaOpNerve.{u}))
        (Subsingleton.elim _ _)
    have hcoc_ed : HigherToposTheory.IsCocartesianEdge D.q_cone (SSet.yonedaEquiv.symm ed.edge) := by
      rw [hed]; exact hfX_coc
    exact (isIso_homMk_iff_nonempty_invStruct ed).2
      (nonempty_invStruct_of_isCocartesianEdge (p := D.q_cone) ed hcoc_ed hq_inv)
  -- Pull back invertibility to the cone-point fiber `strictFiber D.q_cone (coneVertex)`.
  have : (strictFiber D.q_cone (simplicialRightConeVertex deltaOpNerve.{u})).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  have hfT_equiv : IsEquivalenceEdge fT := by
    let ed := Edge.mk' (SSet.yonedaEquiv fT)
    let p_fst : strictFiber D.q_cone (simplicialRightConeVertex deltaOpNerve.{u}) ⟶ D.X_cone :=
      pullback.fst D.q_cone
        (SSet.const (simplicialRightConeVertex deltaOpNerve.{u}) : (Δ[0] : SSet.{u}) ⟶ _)
    have hmap_iso : IsIso (HomotopyCategory.homMk (ed.map p_fst)) := by
      refine isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv fX)) (ed.map p_fst) ?_ hfX_equiv
      change SSet.yonedaEquiv fX = p_fst.app (op ⦋1⦌) (SSet.yonedaEquiv fT)
      exact SSet.yonedaEquiv_comp fT p_fst
    have := hmap_iso
    exact isIso_homMk_of_isPullback_point (IsPullback.of_hasPullback _ _) ed
  -- Reflect invertibility along the categorical equivalence `D.e_T`.
  let ed := Edge.mk' (SSet.yonedaEquiv (e ≫ D.mu))
  have hmap_iso : IsIso ((mapHomotopyCategory D.e_T).map (HomotopyCategory.homMk ed)) := by
    rw [mapHomotopyCategory_map_homMk]
    refine isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv fT)) (ed.map D.e_T) ?_ hfT_equiv
    change SSet.yonedaEquiv fT = D.e_T.app (op ⦋1⦌) (SSet.yonedaEquiv (e ≫ D.mu))
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
  obtain ⟨hff, hes⟩ := (SimplicialMap.isGeometricEquivalence_iff D.e_T).1 heT_eq
  obtain ⟨hff_ord⟩ := hff.ordinary
  have : (mapHomotopyCategory D.e_T).Full := hff_ord.full
  have : (mapHomotopyCategory D.e_T).Faithful := hff_ord.faithful
  have : (mapHomotopyCategory D.e_T).EssSurj := hes
  have : (mapHomotopyCategory D.e_T).IsEquivalence := {}
  exact isIso_of_reflects_iso (HomotopyCategory.homMk ed) (mapHomotopyCategory D.e_T)

/-- Every edge of `catInfinityColimit 𝒦` maps in `Cat_∞` to a `𝒦`-colimit-preserving functor. -/
theorem preservesColimitsIndexedBy_catInfinityEdgeFunctor_colimit
    (e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinityColimit.{u} 𝒦) :
    PreservesColimitsIndexedBy 𝒦
      (catInfinityEdgeFunctor (e ≫ catInfinityColimitToCatInfinity 𝒦)) := by
  let S := colimitPreservingSubcategory 𝒦
  let iso := catInfinityColimitIsoSubcategory 𝒦
  have hι : iso.hom ≫ S.ι = catInfinityColimitToCatInfinity 𝒦 :=
    catInfinityColimitIsoSubcategory_hom_ι 𝒦
  have hcomp : e ≫ catInfinityColimitToCatInfinity 𝒦 =
      (show (Δ[1] : SSet.{u + 1}) ⟶ (S : SSet.{u + 1}) from e ≫ iso.hom) ≫ S.ι := by
    rw [← hι]
    exact (Category.assoc e iso.hom S.ι).symm
  have hmem : SSet.yonedaEquiv (e ≫ catInfinityColimitToCatInfinity 𝒦) ∈ S.obj (op ⦋1⦌) := by
    rw [hcomp, SSet.yonedaEquiv_comp]
    exact ((show (Δ[1] : SSet.{u + 1}) ⟶ (S : SSet.{u + 1}) from e ≫ iso.hom).app (op ⦋1⦌)
      (SSet.yonedaEquiv (𝟙 _))).2
  have hsat := hmem.2 (𝟙 ⦋1⦌)
  have hmap : catInfinity.{u}.map (𝟙 (op ⦋1⦌)) (SSet.yonedaEquiv (e ≫ catInfinityColimitToCatInfinity 𝒦)) =
      SSet.yonedaEquiv (e ≫ catInfinityColimitToCatInfinity 𝒦) :=
    ConcreteCategory.congr_hom (catInfinity.{u}.map_id (op ⦋1⦌)) _
  rw [op_id, hmap, Equiv.symm_apply_apply] at hsat
  let e' : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} := e ≫ catInfinityColimitToCatInfinity 𝒦
  let f : CoherentNerveEdge (C := catInfinitySimplicial.{u})
      (catInfinityEdgeSource e') (catInfinityEdgeTarget e') :=
    ⟨e', rfl, rfl⟩
  exact (catInfinity.edgeSatisfies_iff f).1 hsat

private theorem preservesColimitsIndexedBy_eqToHom {A B : SSet.{u}} (h : A = B) :
    PreservesColimitsIndexedBy 𝒦 (eqToHom h) := by
  cases h
  exact PreservesColimitsIndexedBy.id 𝒦 A

/-- Auxiliary helper extracting separate colimit preservation from a factorization through
`funSepColimSubcomplex` directly on 0-simplices of `functorSSet`. -/
private theorem preservesColimitsSeparately_of_funSepColim_factor {I : Type u}
    {X : I → SSet.{u}} {A B E : SSet.{u}} (e : (∏ᶜ X) ⟶ A) (fθ : A ⟶ B)
    (φ : (funColimSubcomplex 𝒦 B E : SSet.{u}) ⟶ (funSepColimSubcomplex 𝒦 e E : SSet.{u}))
    (hφ_ι : φ ≫ (funSepColimSubcomplex 𝒦 e E).ι =
      (funColimSubcomplex 𝒦 B E).ι ≫ precompFun fθ E)
    {G : B ⟶ E} (hG : PreservesColimitsIndexedBy 𝒦 G) :
    PreservesColimitsSeparatelyInFactors 𝒦 (e ≫ fθ ≫ G) := by
  let g0_raw : (functorSSet B E) _⦋0⦌ := snd (Δ[0] : SSet.{u}) B ≫ G
  let g0 : (funColimSubcomplex 𝒦 B E : SSet.{u}) _⦋0⦌ :=
    ⟨g0_raw, fun v ↦ by
      have heval : evalFunctorVertex g0_raw v = G := by
        dsimp only [evalFunctorVertex, g0_raw]
        rw [← Category.assoc, lift_snd, Category.id_comp]
      rw [heval]
      exact hG⟩
  have hφg := (φ.app (op ⦋0⦌) g0).2 (𝟙 (Δ[0] : SSet.{u}))
  have hφg_val : (φ.app (op ⦋0⦌) g0).1 = (precompFun fθ E).app (op ⦋0⦌) g0_raw := by
    have h := ConcreteCategory.congr_hom (congr_app hφ_ι (op ⦋0⦌)) g0
    exact h
  have heval_pre : evalFunctorVertex ((precompFun fθ E).app (op ⦋0⦌) g0_raw) (𝟙 (Δ[0] : SSet.{u})) =
      fθ ≫ G := by
    change lift (stdSimplex.isTerminalObj₀.from A ≫ 𝟙 (Δ[0] : SSet.{u})) (𝟙 A) ≫
      (𝟙 (Δ[0] : SSet.{u}) ⊗ₘ fθ) ≫ snd (Δ[0] : SSet.{u}) B ≫ G = fθ ≫ G
    rw [← Category.assoc (𝟙 (Δ[0] : SSet.{u}) ⊗ₘ fθ), tensorHom_snd, Category.assoc,
      ← Category.assoc (lift _ _), lift_snd, Category.id_comp]
  rw [hφg_val, heval_pre] at hφg
  exact hφg

/-- Precomposition along `D.mu` carries any `𝒦`-colimit-preserving functor `D.tensorObj.1 ⟶ E`
into a functor satisfying `IsBarTargetFunctor`. -/
theorem isBarTargetFunctor_comp_mu
    (D : BarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N)
    (hD : IsBarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N D)
    {E : SSet.{u}} [E.Quasicategory] (hE : AdmitsColimitsIndexedBy 𝒦 E)
    {F : D.tensorObj.1 ⟶ E} (hF : PreservesColimitsIndexedBy 𝒦 F) :
    IsBarTargetFunctor 𝒦 q_M π_M hπ_M q_N π_N hπ_N E (D.mu ≫ F) := by
  have : D.tensorObj.1.Quasicategory := D.tensorObj.2
  refine ⟨fun e he ↦ ?_, fun k e_k he_k ↦ ?_⟩
  · rw [← Category.assoc]
    exact IsEquivalenceEdge.comp_functor (isEquivalenceEdge_comp_mu D hD e he) F
  · obtain ⟨hmid, htgt, hhom⟩ := hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k
    let legK : (Δ[1] : SSet.{u + 1}) ⟶ catInfinityColimit.{u} 𝒦 :=
      rightConeLegEdge (uliftDeltaOpVertex k) ≫ D.colimBarK
    let leg : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
      rightConeLegEdge (uliftDeltaOpVertex k) ≫ D.colimBarK ≫ catInfinityColimitToCatInfinity 𝒦
    have hleg_eq : legK ≫ catInfinityColimitToCatInfinity 𝒦 = leg := Category.assoc _ _ _
    have hleg : PreservesColimitsIndexedBy 𝒦 (catInfinityEdgeFunctor leg) :=
      hleg_eq ▸ preservesColimitsIndexedBy_catInfinityEdgeFunctor_colimit legK
    let θe : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
      homotopyVertexEdge D.theta (uliftDeltaOpVertex k)
    let G : (catInfinityEdgeTarget θe).1 ⟶ E :=
      eqToHom (congrArg (fun C : SmallQuasicategory.{u} ↦ C.1) hmid) ≫
        catInfinityEdgeFunctor leg ≫
        eqToHom (congrArg (fun C : SmallQuasicategory.{u} ↦ C.1) htgt) ≫ F
    have hG : PreservesColimitsIndexedBy 𝒦 G :=
      (preservesColimitsIndexedBy_eqToHom _).comp
        (hleg.comp ((preservesColimitsIndexedBy_eqToHom _).comp hF))
    obtain ⟨φ, hφ_ι, -⟩ := hD.2.2.2.2.1 k e_k he_k E hE
    have hφg := preservesColimitsSeparately_of_funSepColim_factor
      (e_k ≫ D.fiberEquiv k) (catInfinityEdgeFunctor θe) φ hφ_ι hG
    have hhom' : AreHomotopic
        ((e_k ≫ D.fiberEquiv k) ≫ catInfinityEdgeFunctor θe ≫ G)
        (e_k ≫ pullback.fst _ _ ≫ D.mu ≫ F) := by
      have h1 := (hhom.comp_left e_k).comp_right F
      simpa only [G, θe, leg, Category.assoc] using h1
    exact PreservesColimitsSeparatelyInFactors.of_areHomotopic hhom' hφg

/-- Canonical factorization `θ_E : Fun^𝒦(ℳ ⊗_𝒞 𝒩, E) ⟶ Fun^{Bar}(ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛, E)` of
`precompFun D.mu E`. -/
noncomputable def barTargetMap
    (D : BarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N)
    (hD : IsBarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N D)
    (E : SSet.{u}) [E.Quasicategory] (hE : AdmitsColimitsIndexedBy 𝒦 E) :
    (funColimSubcomplex 𝒦 D.tensorObj.1 E : SSet.{u}) ⟶
      (funBarTargetSubcomplex 𝒦 q_M π_M hπ_M q_N π_N hπ_N E : SSet.{u}) :=
  Subcomplex.lift ((funColimSubcomplex 𝒦 D.tensorObj.1 E).ι ≫ precompFun D.mu E)
    (by
      rintro n _ ⟨F, rfl⟩ v
      have hlift : lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫
          (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ D.mu) =
          D.mu ≫ lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, tensorHom_fst, Category.comp_id]
          rw [← Category.assoc]
          exact congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · simp
      have hev : evalFunctorVertex ((precompFun D.mu E).app n F.1) v =
          D.mu ≫ evalFunctorVertex F.1 v := by
        change lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫
          (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ D.mu) ≫ F.1 = _
        rw [← Category.assoc, hlift, Category.assoc]
      change (∀ e, _ → IsEquivalenceEdge (e ≫ evalFunctorVertex ((precompFun D.mu E).app n F.1) v)) ∧
        (∀ k e_k, _ → PreservesColimitsSeparatelyInFactors 𝒦
          (e_k ≫ pullback.fst _ _ ≫ evalFunctorVertex ((precompFun D.mu E).app n F.1) v))
      rw [hev]
      exact isBarTargetFunctor_comp_mu D hD hE (F.2 v))

theorem barTargetMap_ι
    (D : BarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N)
    (hD : IsBarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N D)
    (E : SSet.{u}) [E.Quasicategory] (hE : AdmitsColimitsIndexedBy 𝒦 E) :
    barTargetMap D hD E hE ≫ (funBarTargetSubcomplex 𝒦 q_M π_M hπ_M q_N π_N hπ_N E).ι =
      (funColimSubcomplex 𝒦 D.tensorObj.1 E).ι ≫ precompFun D.mu E :=
  Subcomplex.lift_ι _ _

/-- Generic isomorphism from a vertex-tested subcomplex of `functorSSet A E` to
`functorSubcategory A E P`. -/
noncomputable def functorSubcomplexIso {A E : SSet.{u}} {P : (A ⟶ E) → Prop}
    (S : (functorSSet A E).Subcomplex)
    (hS : ∀ (n : SimplexCategory) (F : (functorSSet A E).obj (op n)),
      F ∈ S.obj (op n) ↔ ∀ v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n, P (evalFunctorVertex F v)) :
    (S : SSet.{u}) ≅ (functorSubcategory A E P : SSet.{u}) where
  hom :=
    Subcomplex.lift (S.ι ≫ (functorSSetIsoIhom A E).hom)
      (by
        refine range_le_fullSubcategory_of_vertices _ _ fun F ↦ ?_
        have hF : P (evalFunctorVertex F.1 (𝟙 (Δ[0] : SSet.{u}))) :=
          (hS ⦋0⦌ F.1).1 F.2 (𝟙 (Δ[0] : SSet.{u}))
        rw [← functionSpaceVertexEquiv_symm_functorSSetIsoIhom F.1] at hF
        exact hF)
  inv :=
    Subcomplex.lift ((functorSubcategory A E P).ι ≫ (functorSSetIsoIhom A E).inv)
      (by
        rintro ⟨n⟩ _ ⟨F, rfl⟩
        refine (hS n _).2 fun v ↦ ?_
        let w : ⦋0⦌ ⟶ n := stdSimplex.objEquiv (SSet.yonedaEquiv v)
        have hv : v = stdSimplex.map w := by
          apply SSet.yonedaEquiv.injective
          exact (Equiv.apply_symm_apply _ _).symm
        have hF0 : P ((SSet.functionSpaceVertexEquiv A E).symm (((ihom A).obj E).map w.op F.1)) :=
          property_of_hom (𝟙 (functorSubcategory A E P : SSet.{u}))
            ((functorSubcategory A E P : SSet.{u}).map w.op F)
        have heval : evalFunctorVertex ((functorSSetIsoIhom A E).inv.app (op n) F.1) v =
            (SSet.functionSpaceVertexEquiv A E).symm (((ihom A).obj E).map w.op F.1) := by
          have h1 : (functorSSetIsoIhom A E).hom.app (op ⦋0⦌)
              ((functorSSet A E).map w.op ((functorSSetIsoIhom A E).inv.app (op n) F.1)) =
              ((ihom A).obj E).map w.op F.1 := by
            have hnat' := ConcreteCategory.congr_hom
              ((functorSSetIsoIhom A E).hom.naturality w.op)
              ((functorSSetIsoIhom A E).inv.app (op n) F.1)
            have hinv := ConcreteCategory.congr_hom
              (congr_app (functorSSetIsoIhom A E).inv_hom_id (op n)) F.1
            simpa [hinv] using hnat'
          rw [← h1, functionSpaceVertexEquiv_symm_functorSSetIsoIhom, hv]
          change lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.map w) (𝟙 A) ≫ _ =
            lift (stdSimplex.isTerminalObj₀.from A ≫ 𝟙 Δ[0]) (𝟙 A) ≫ (stdSimplex.map w ▷ A) ≫ _
          rw [← Category.assoc]
          congr 1
        change P (evalFunctorVertex ((functorSSetIsoIhom A E).inv.app (op n) F.1) v)
        rw [heval]
        exact hF0)
  hom_inv_id := by
    rw [← cancel_mono S.ι, Category.id_comp, Category.assoc, Subcomplex.lift_ι, ← Category.assoc,
      Subcomplex.lift_ι, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    rw [← cancel_mono (functorSubcategory A E P).ι, Category.id_comp, Category.assoc,
      Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

theorem functorSubcomplexIso_hom_ι {A E : SSet.{u}} {P : (A ⟶ E) → Prop}
    (S : (functorSSet A E).Subcomplex)
    (hS : ∀ (n : SimplexCategory) (F : (functorSSet A E).obj (op n)),
      F ∈ S.obj (op n) ↔ ∀ v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n, P (evalFunctorVertex F v)) :
    (functorSubcomplexIso S hS).hom ≫ (functorSubcategory A E P).ι =
      S.ι ≫ (functorSSetIsoIhom A E).hom := by
  dsimp only [functorSubcomplexIso]
  exact Subcomplex.lift_ι _ _

/-- Isomorphism `(funColimSubcomplex 𝒦 A E) ≅ functorSubcategory A E (PreservesColimitsIndexedBy 𝒦)`. -/
noncomputable def funColimToSubcategoryIso (𝒦 : ObjectProperty SSet.{u}) (A E : SSet.{u}) :
    (funColimSubcomplex 𝒦 A E : SSet.{u}) ≅
      (functorSubcategory A E (PreservesColimitsIndexedBy 𝒦) : SSet.{u}) :=
  functorSubcomplexIso (funColimSubcomplex 𝒦 A E) (fun _ _ ↦ Iff.rfl)

theorem funColimToSubcategoryIso_hom_ι (𝒦 : ObjectProperty SSet.{u}) (A E : SSet.{u}) :
    (funColimToSubcategoryIso 𝒦 A E).hom ≫
      (functorSubcategory A E (PreservesColimitsIndexedBy 𝒦)).ι =
      (funColimSubcomplex 𝒦 A E).ι ≫ (functorSSetIsoIhom A E).hom :=
  functorSubcomplexIso_hom_ι _ _

/-- Isomorphism `(funBarTargetSubcomplex ... E) ≅ functorSubcategory X E (IsBarTargetFunctor ... E)`. -/
noncomputable def funBarTargetSubcomplexIso (E : SSet.{u}) :
    (funBarTargetSubcomplex 𝒦 q_M π_M hπ_M q_N π_N hπ_N E : SSet.{u}) ≅
      (functorSubcategory (barTotal q_M π_M hπ_M q_N π_N hπ_N) E
        (IsBarTargetFunctor 𝒦 q_M π_M hπ_M q_N π_N hπ_N E) : SSet.{u}) :=
  functorSubcomplexIso (funBarTargetSubcomplex 𝒦 q_M π_M hπ_M q_N π_N hπ_N E) (fun _ _ ↦ Iff.rfl)

theorem funBarTargetSubcomplexIso_hom_ι (E : SSet.{u}) :
    (funBarTargetSubcomplexIso (𝒦 := 𝒦) (q_M := q_M) (π_M := π_M) (hπ_M := hπ_M)
      (q_N := q_N) (π_N := π_N) (hπ_N := hπ_N) E).hom ≫
      (functorSubcategory (barTotal q_M π_M hπ_M q_N π_N hπ_N) E
        (IsBarTargetFunctor 𝒦 q_M π_M hπ_M q_N π_N hπ_N E)).ι =
      (funBarTargetSubcomplex 𝒦 q_M π_M hπ_M q_N π_N hπ_N E).ι ≫ (functorSSetIsoIhom _ E).hom :=
  functorSubcomplexIso_hom_ι _ _

/-- The `ihom`-version of `barTargetMap` between `functorSubcategory` objects. -/
noncomputable def restrictBarTarget
    (D : BarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N)
    (hD : IsBarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N D)
    (E : SSet.{u}) [E.Quasicategory] (hE : AdmitsColimitsIndexedBy 𝒦 E) :
    (functorSubcategory D.tensorObj.1 E (PreservesColimitsIndexedBy 𝒦) : SSet.{u}) ⟶
      (functorSubcategory (barTotal q_M π_M hπ_M q_N π_N hπ_N) E
        (IsBarTargetFunctor 𝒦 q_M π_M hπ_M q_N π_N hπ_N E) : SSet.{u}) :=
  restrictFunctors D.mu fun _ hF ↦ isBarTargetFunctor_comp_mu D hD hE hF

/-- Arrow isomorphism identifying `barTargetMap` with `restrictBarTarget`. -/
noncomputable def barTargetMapArrowIso
    (D : BarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N)
    (hD : IsBarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N D)
    (E : SSet.{u}) [E.Quasicategory] (hE : AdmitsColimitsIndexedBy 𝒦 E) :
    Arrow.mk (barTargetMap D hD E hE) ≅ Arrow.mk (restrictBarTarget D hD E hE) :=
  Arrow.isoMk
    (funColimToSubcategoryIso 𝒦 D.tensorObj.1 E)
    (funBarTargetSubcomplexIso E)
    (by
      change (funColimToSubcategoryIso 𝒦 D.tensorObj.1 E).hom ≫ restrictBarTarget D hD E hE =
        barTargetMap D hD E hE ≫ (funBarTargetSubcomplexIso E).hom
      rw [← cancel_mono (functorSubcategory _ E _).ι, Category.assoc, Category.assoc]
      dsimp only [restrictBarTarget]
      rw [restrictFunctors_ι, funBarTargetSubcomplexIso_hom_ι,
        reassoc_of% (funColimToSubcategoryIso_hom_ι 𝒦 D.tensorObj.1 E),
        reassoc_of% (barTargetMap_ι D hD E hE), functorSSetIsoIhom_precompFun])

end Factorization

/-! ### Section 2: Reduction to core weak homotopy equivalences via `ihom K` -/

section CoreCotensorReduction

/-- Swapping `A` and `K` intertwines `(pre f).app ((ihom K).obj E)` with `(ihom K).map ((pre f).app E)`. -/
private theorem functorSwapHom_pre {A B : SSet.{u}} (f : A ⟶ B) (K E : SSet.{u}) :
    (pre f).app ((ihom K).obj E) ≫ functorSwapHom A K E =
      functorSwapHom B K E ≫ (ihom K).map ((pre f).app E) := by
  let Z := (ihom B).obj ((ihom K).obj E)
  have nat : swapTensor A K Z ≫ (K ◁ (f ▷ Z)) = (f ▷ (K ⊗ Z)) ≫ swapTensor B K Z := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [swapTensor]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [swapTensor]
  apply uncurry_injective
  apply uncurry_injective
  have h : uncurry ((pre f).app ((ihom K).obj E)) = f ▷ Z ≫ uncurry (𝟙 Z) := by
    rw [← uncurry_pre_app, Category.id_comp]
  rw [uncurry_uncurry_comp_functorSwapHom, h, uncurry_natural_left, uncurry_natural_right,
    uncurry_pre_app, ← Category.id_comp (functorSwapHom B K E),
    uncurry_uncurry_comp_functorSwapHom, ← Category.assoc, nat, Category.assoc]

/-- An edge in `(ihom K).obj E` is an equivalence iff its evaluation at every vertex of `K` is. -/
theorem isEquivalenceEdge_ihom_iff {K E : SSet.{u}} [E.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj E) :
    IsEquivalenceEdge e ↔ ∀ k : K _⦋0⦌, IsEquivalenceEdge (e ≫ evalAtVertex k E) := by
  rw [isEquivalenceEdge_iff_pointwise]
  refine forall_congr' fun k ↦ ?_
  change IsEquivalenceEdge (sliceRight (uncurry e) k) ↔ IsEquivalenceEdge (e ≫ evalAtVertex k E)
  rw [sliceRight, comp_evalAtVertex]

/-- A functor into `(ihom K).obj E` preserves `𝒦`-indexed colimits iff its composition with
`evalAtVertex k E` does for every vertex `k` of `K` (assuming `E` admits `𝒦`-colimits). -/
theorem preservesColimitsIndexedBy_ihom_iff {𝒦 : ObjectProperty SSet.{u}} {A K E : SSet.{u}}
    [E.Quasicategory] (hE : AdmitsColimitsIndexedBy 𝒦 E) (F : A ⟶ (ihom K).obj E) :
    PreservesColimitsIndexedBy 𝒦 F ↔
      ∀ k : K _⦋0⦌, PreservesColimitsIndexedBy 𝒦 (F ≫ evalAtVertex k E) := by
  constructor
  · intro hF k L hL q hq
    have hqF : IsColimitDiagram (q ≫ F) := hF hL q hq
    have hpt := (isColimitDiagram_functorSimplicialSet_iff (S := K) (D := E)
      (q ≫ F) (fun _ ↦ hE hL _)).1 hqF k
    exact (Category.assoc q F (evalAtVertex k E)).symm ▸ hpt
  · intro hF L hL q hq
    refine (isColimitDiagram_functorSimplicialSet_iff (S := K) (D := E)
      (q ≫ F) (fun _ ↦ hE hL _)).2 fun k ↦ ?_
    exact (Category.assoc q F (evalAtVertex k E)) ▸ hF k hL q hq

/-- A functor `F : X ⟶ (ihom K).obj E` satisfies `IsBarTargetFunctor` iff `F ≫ evalAtVertex k E`
does for every vertex `k` of `K` (assuming `E` admits `𝒦`-colimits). -/
theorem isBarTargetFunctor_ihom_iff {𝒦 : ObjectProperty SSet.{u}}
    {C_tens M_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    {q_M : M_tens ⟶ rmNerve.{u}} {π_M : pullback q_M inclAssocRM ⟶ C_tens}
    {hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM}
    {q_N : N_tens ⟶ lmNerve.{u}} {π_N : pullback q_N inclAssocLM ⟶ C_tens}
    {hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM}
    {K E : SSet.{u}} [E.Quasicategory] (hE : AdmitsColimitsIndexedBy 𝒦 E)
    (F : barTotal q_M π_M hπ_M q_N π_N hπ_N ⟶ (ihom K).obj E) :
    IsBarTargetFunctor 𝒦 q_M π_M hπ_M q_N π_N hπ_N ((ihom K).obj E) F ↔
      ∀ k : K _⦋0⦌,
        IsBarTargetFunctor 𝒦 q_M π_M hπ_M q_N π_N hπ_N E (F ≫ evalAtVertex k E) := by
  constructor
  · rintro ⟨h1, h2⟩ k
    refine ⟨fun e he ↦ ?_, fun n e_n he_n i₀ x ↦ ?_⟩
    · rw [← Category.assoc]
      exact (isEquivalenceEdge_ihom_iff (e ≫ F)).1 (h1 e he) k
    · have h := (preservesColimitsIndexedBy_ihom_iff hE
        (coordSliceSmall _ i₀ x ≫ e_n ≫ pullback.fst _ _ ≫ F)).1 (h2 n e_n he_n i₀ x) k
      simpa only [Category.assoc] using h
  · intro h
    refine ⟨fun e he ↦ ?_, fun n e_n he_n i₀ x ↦ ?_⟩
    · refine (isEquivalenceEdge_ihom_iff (e ≫ F)).2 fun k ↦ ?_
      rw [Category.assoc]
      exact (h k).1 e he
    · refine (preservesColimitsIndexedBy_ihom_iff hE _).2 fun k ↦ ?_
      simpa only [Category.assoc] using (h k).2 n e_n he_n i₀ x

/-- Helper: value of `uncurry G` at a pair of vertices `(k, t)`. -/
private theorem uncurry_app_zero' {K T Y : SSet.{u}} (G : T ⟶ (ihom K).obj Y) (k : K _⦋0⦌)
    (t : T _⦋0⦌) :
    (uncurry G).app (op ⦋0⦌) (k, t) = (G ≫ evalAtVertex k Y).app (op ⦋0⦌) t := by
  rw [comp_evalAtVertex]
  refine congrArg ((uncurry G).app (op ⦋0⦌)) (Prod.ext ?_ rfl)
  have hconst : (SSet.const k : T ⟶ K).app (op ⦋0⦌) t = k := by
    change K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op k = k
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from SimplexCategory.hom_zero_zero _]
    exact ConcreteCategory.congr_hom (K.map_id _) k
  exact hconst.symm

/-- Helper: action of `(ihom A).map f` on vertices of a map `G : T ⟶ (ihom A).obj Y`. -/
private theorem functionSpaceVertexEquiv_symm_comp_ihom_map {A T Y E : SSet.{u}}
    (G : T ⟶ (ihom A).obj Y) (f : Y ⟶ E) (t : T _⦋0⦌) :
    (functionSpaceVertexEquiv A E).symm ((G ≫ (ihom A).map f).app (op ⦋0⦌) t) =
      (functionSpaceVertexEquiv A Y).symm (G.app (op ⦋0⦌) t) ≫ f := by
  obtain ⟨g, hg⟩ := (functionSpaceVertexEquiv A Y).surjective (G.app (op ⦋0⦌) t)
  rw [← hg, Equiv.symm_apply_apply, Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_post, hg]
  rfl

/-- Helper: `functorSwapHom` followed by `evalAtVertex` equals `(ihom A).map (evalAtVertex k E)`. -/
theorem functorSwapHom_evalAtVertex' (A K E : SSet.{u}) (k : K _⦋0⦌) :
    functorSwapHom A K E ≫ evalAtVertex k _ = (ihom A).map (evalAtVertex k E) :=
  functorSwapIso_hom_evalAtVertex A K E k

/-- Isomorphism `functorSubcategory A ((ihom K).obj E) P_K ≅ (ihom K).obj (functorSubcategory A E P)`
whenever `P_K` is the pointwise condition for `P`. -/
noncomputable def functorSubcategorySwapIso {A K E : SSet.{u}}
    {P : (A ⟶ E) → Prop} {P_K : (A ⟶ (ihom K).obj E) → Prop}
    (hP : ∀ F : A ⟶ (ihom K).obj E, P_K F ↔ ∀ k : K _⦋0⦌, P (F ≫ evalAtVertex k E)) :
    (functorSubcategory A ((ihom K).obj E) P_K : SSet.{u}) ≅
      (ihom K).obj (functorSubcategory A E P : SSet.{u}) := by
  let i := (functorSubcategory A ((ihom K).obj E) P_K).ι
  let j := (functorSubcategory A E P).ι
  let G := i ≫ functorSwapHom A K E
  have hG (k : K _⦋0⦌) : G ≫ evalAtVertex k _ = i ≫ (ihom A).map (evalAtVertex k E) := by
    rw [Category.assoc, functorSwapHom_evalAtVertex']
  let L := liftFunctors (R := P) (uncurry G) fun ⟨k, t⟩ ↦ by
    rw [uncurry_app_zero', hG, functionSpaceVertexEquiv_symm_comp_ihom_map]
    exact (hP _).1 (property_of_hom (𝟙 _) t) k
  have hφ : curry L ≫ (ihom K).map j = G := by
    rw [← curry_natural_right, liftFunctors_ι, curry_uncurry]
  let M := (ihom K).map j ≫ functorSwapHom K A E
  let ψ := liftFunctors (R := P_K) M fun t ↦ (hP _).2 fun k ↦ by
    have hM : M ≫ (ihom A).map (evalAtVertex k E) = evalAtVertex k _ ≫ j := by
      rw [Category.assoc, ← functorSwapHom_evalAtVertex',
        functorSwapHom_comp_functorSwapHom_assoc, HigherToposTheory.ihom_map_comp_evalAtVertex]
    rw [← functionSpaceVertexEquiv_symm_comp_ihom_map, hM]
    exact property_of_hom (𝟙 _) ((evalAtVertex k _).app (op ⦋0⦌) t)
  refine ⟨curry L, ψ, ?_, ?_⟩
  · rw [← cancel_mono i, Category.assoc, liftFunctors_ι, Category.id_comp]
    dsimp only [M]
    rw [reassoc_of% hφ]
    dsimp only [G]
    rw [Category.assoc, functorSwapHom_comp_functorSwapHom, Category.comp_id]
  · rw [← cancel_mono ((ihom K).map j), Category.assoc, hφ, Category.id_comp]
    dsimp only [G]
    rw [liftFunctors_ι_assoc]
    dsimp only [M]
    rw [Category.assoc, functorSwapHom_comp_functorSwapHom, Category.comp_id]

theorem functorSubcategorySwapIso_hom_comp {A K E : SSet.{u}}
    {P : (A ⟶ E) → Prop} {P_K : (A ⟶ (ihom K).obj E) → Prop}
    (hP : ∀ F : A ⟶ (ihom K).obj E, P_K F ↔ ∀ k : K _⦋0⦌, P (F ≫ evalAtVertex k E)) :
    (functorSubcategorySwapIso hP).hom ≫ (ihom K).map (functorSubcategory A E P).ι =
      (functorSubcategory A ((ihom K).obj E) P_K).ι ≫ functorSwapHom A K E := by
  dsimp only [functorSubcategorySwapIso]
  rw [← curry_natural_right, liftFunctors_ι, curry_uncurry]

/-- Arrow isomorphism identifying `restrictBarTarget` for `(ihom K).obj E` with `(ihom K).map`
applied to `restrictBarTarget` for `E`. -/
noncomputable def restrictBarTargetSwapArrowIso
    {𝒦 : ObjectProperty SSet.{u}}
    {C_tens M_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    {q_M : M_tens ⟶ rmNerve.{u}} {π_M : pullback q_M inclAssocRM ⟶ C_tens}
    {hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM}
    {q_N : N_tens ⟶ lmNerve.{u}} {π_N : pullback q_N inclAssocLM ⟶ C_tens}
    {hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM}
    (D : BarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N)
    (hD : IsBarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N D)
    (K E : SSet.{u}) [E.Quasicategory] (hE : AdmitsColimitsIndexedBy 𝒦 E) :
    Arrow.mk (restrictBarTarget D hD ((ihom K).obj E) (admitsColimitsIndexedBy_ihom hE)) ≅
      Arrow.mk ((ihom K).map (restrictBarTarget D hD E hE)) :=
  Arrow.isoMk
    (functorSubcategorySwapIso (preservesColimitsIndexedBy_ihom_iff hE))
    (functorSubcategorySwapIso (isBarTargetFunctor_ihom_iff hE))
    (by
      change (functorSubcategorySwapIso (preservesColimitsIndexedBy_ihom_iff hE)).hom ≫
          (ihom K).map (restrictBarTarget D hD E hE) =
        restrictBarTarget D hD ((ihom K).obj E) (admitsColimitsIndexedBy_ihom hE) ≫
          (functorSubcategorySwapIso (isBarTargetFunctor_ihom_iff hE)).hom
      rw [← cancel_mono ((ihom K).map (functorSubcategory _ E _).ι), Category.assoc, Category.assoc,
        ← Functor.map_comp, restrictBarTarget, restrictFunctors_ι, Functor.map_comp,
        reassoc_of% (functorSubcategorySwapIso_hom_comp (preservesColimitsIndexedBy_ihom_iff hE)),
        functorSubcategorySwapIso_hom_comp (isBarTargetFunctor_ihom_iff hE)]
      dsimp only [restrictBarTarget]
      rw [restrictFunctors_ι_assoc, functorSwapHom_pre])

/-- Reduction of `IsCategoricalEquivalence (barTargetMap D hD E hE)` to proving that
`equivalenceCoreMap (restrictBarTarget D hD E hE)` is a weak homotopy equivalence for all
quasicategories `E` admitting `𝒦`-indexed colimits. -/
theorem isCategoricalEquivalence_barTargetMap_of_coreWeakEquivalence
    {𝒦 : ObjectProperty SSet.{u}}
    {C_tens M_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    {q_M : M_tens ⟶ rmNerve.{u}} {π_M : pullback q_M inclAssocRM ⟶ C_tens}
    {hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM}
    {q_N : N_tens ⟶ lmNerve.{u}} {π_N : pullback q_N inclAssocLM ⟶ C_tens}
    {hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM}
    (D : BarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N)
    (hD : IsBarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N D)
    (hcore : ∀ (E : SSet.{u}) [E.Quasicategory] (hE : AdmitsColimitsIndexedBy 𝒦 E),
      simplicialGeometricWeakEquivalences (equivalenceCoreMap (restrictBarTarget D hD E hE)))
    (E : SSet.{u}) [E.Quasicategory] (hE : AdmitsColimitsIndexedBy 𝒦 E) :
    IsCategoricalEquivalence (barTargetMap D hD E hE) := by
  have : ((functorSubcategory D.tensorObj.1 E (PreservesColimitsIndexedBy 𝒦)).toSSet).Quasicategory :=
    fullSubcategory_quasicategory _
  have : ((functorSubcategory (barTotal q_M π_M hπ_M q_N π_N hπ_N) E
      (IsBarTargetFunctor 𝒦 q_M π_M hπ_M q_N π_N hπ_N E)).toSSet).Quasicategory :=
    fullSubcategory_quasicategory _
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  refine (categoricalEquivalences.arrow_mk_iso_iff (barTargetMapArrowIso D hD E hE)).2 ?_
  have test (K : SSet.{u}) : simplicialGeometricWeakEquivalences
      (equivalenceCoreMap ((ihom K).map (restrictBarTarget D hD E hE))) :=
    (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
      (equivalenceCoreFunctor.mapArrow.mapIso
        (restrictBarTargetSwapArrowIso D hD K E hE))).1
      (hcore ((ihom K).obj E) (admitsColimitsIndexedBy_ihom hE))
  exact (HigherToposTheory.categoricalEquivalences_iff_coreCotensorTests
    (restrictBarTarget D hD E hE)).2 ⟨fun _ ↦ test _, fun _ ↦ test _⟩

end CoreCotensorReduction

end HigherAlgebra.RelativeTensor.BarUniversalProperty
