module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
public import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter4.RelativeColimits
public import HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Limits.ColimitConeTransformations
import HigherAlgebra.Limits.ColimitPreservation
import all HigherAlgebra.Limits.ColimitConeTransformations
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianHomotopies
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.DiagramExistenceTransport
import HigherToposTheory.Chapter4.FatJoin
import all HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy
import HigherToposTheory.Chapter4.RelativeColimitCocartesianConeEdges
import all HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RelativeColimitOverCone
import HigherToposTheory.Chapter5.CoherentHomotopyFibers
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import LeanFormalizations.Quasicategories.UndercategoryLeftFibration

/-!
# Relative colimit theory for coCartesian fibrations of ∞-operads

Characterization of `q`-colimit diagrams via fiberwise colimits, transport cylinders,
and coCartesian pushforwards to the apex fiber.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
  HigherToposTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open HigherAlgebra.FinitePointed (IsInert ρ isInert_ρ)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.RelativeColimitEdgeTransport
  (Transport endpointFiber endpointInclusion_fst
    isRelativeColimitDiagram_iff_isColimitDiagram_pushforward nonempty_transport parameterEndpoint)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

private theorem isIso_homMk_functorSimplicialSet_iff_pointwise {K C : SSet.{u}} [C.Quasicategory]
    {f g : ((ihom K).obj C) _⦋0⦌} (e : Edge f g) :
    IsIso (homMk e) ↔ ∀ k : K _⦋0⦌, IsIso (homMk (e.map (evalAtVertex k C))) := by
  rw [← HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff,
    HigherToposTheory.isEquivalenceEdge_iff_pointwise]
  refine forall_congr' fun k ↦ ?_
  rw [← HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
  have heq : lift (SSet.const k) (𝟙 Δ[1]) ≫ uncurry (SSet.yonedaEquiv.symm e.edge) =
      SSet.yonedaEquiv.symm (e.map (evalAtVertex k C)).edge := by
    rw [← HigherToposTheory.comp_evalAtVertex k (SSet.yonedaEquiv.symm e.edge),
      SSet.yonedaEquiv_symm_comp]; rfl
  rw [heq]

private theorem exists_compStruct_over {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]
    {x y z : X _⦋0⦌} (e : Edge x y) (f : Edge y z) {h' : Edge (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) z)}
    (τ' : Edge.CompStruct (e.map p) (f.map p) h') :
    ∃ (g : Edge x z), g.map p = h' ∧ Nonempty (Edge.CompStruct e f g) := by
  let H := horn₂₁.isPushout.{u}
  obtain ⟨d, hd₂, hd₀⟩ : ∃ d : (Λ[2, 1] : SSet.{u}) ⟶ X,
      horn₂₁.ι₀₁ ≫ d = SSet.yonedaEquiv.symm e.edge ∧
        horn₂₁.ι₁₂ ≫ d = SSet.yonedaEquiv.symm f.edge :=
    ⟨H.desc _ _ (by rw [e.δ_zero_yonedaEquiv_symm, f.δ_one_yonedaEquiv_symm]), H.inl_desc _ _ _,
      H.inr_desc _ _ _⟩
  have sq : CommSq d (horn 2 1).ι p (SSet.yonedaEquiv.symm τ'.simplex) := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, hd₂, ← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm,
        τ'.d₂, SSet.yonedaEquiv_symm_comp]; rfl
    · rw [← Category.assoc, hd₀, ← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm,
        τ'.d₀, SSet.yonedaEquiv_symm_comp]; rfl⟩
  have hlp : HasLiftingProperty (horn 2 (1 : Fin 3)).ι p :=
    mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions (by decide) (by decide))
  obtain ⟨⟨l⟩⟩ := hlp.sq_hasLift sq
  let t := SSet.yonedaEquiv l.l
  have h₂ : X.δ (2 : Fin 3) t = e.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc,
      l.fac_left]
    exact (congrArg SSet.yonedaEquiv hd₂).trans (Equiv.apply_symm_apply _ _)
  have h₀ : X.δ (0 : Fin 3) t = f.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc,
      l.fac_left]
    exact (congrArg SSet.yonedaEquiv hd₀).trans (Equiv.apply_symm_apply _ _)
  let g : Edge x z := Edge.mk (X.δ (1 : Fin 3) t)
    (by
      have h12 := congrFun (congrArg (fun m ↦ m.hom) (X.δ_comp_δ (n := 0) (i := 1) (j := 1) (by decide))) t
      dsimp at h12; rw [← h12, h₂, e.src_eq])
    (by
      have h01 := congrFun (congrArg (fun m ↦ m.hom) (X.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide))) t
      dsimp at h01; rw [h01, h₀, f.tgt_eq])
  refine ⟨g, ?_, ⟨Edge.CompStruct.mk t h₂ h₀ rfl⟩⟩
  apply Edge.ext
  have hpt : p.app (op ⦋2⦌) t = τ'.simplex :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv l.fac_right).trans (Equiv.apply_symm_apply _ _))
  have hnat := ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ (1 : Fin 3)).op) t
  exact hnat.trans ((congrArg (S.δ (1 : Fin 3)) hpt).trans τ'.d₁)

theorem isEquivalenceEdge_const {D : SSet.{u}} [D.Quasicategory] (X : D _⦋0⦌) :
    IsEquivalenceEdge (SSet.const X : (Δ[1] : SSet.{u}) ⟶ D) := by
  have hconst : (SSet.const X : (Δ[1] : SSet.{u}) ⟶ D) = SSet.yonedaEquiv.symm (Edge.id X).edge := by
    rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
  rw [hconst, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff, HomotopyCategory.homMk_id]
  infer_instance

private theorem uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv {A B : SSet.{u}} (g : A ⟶ B) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B g)) = fst A (Δ[0] : SSet.{u}) ≫ g := by
  have h1 : fst A (Δ[0] : SSet.{u}) ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) =
      𝟙 (A ⊗ (Δ[0] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h2 : lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
      uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B g)) = g := by
    change lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
      HigherToposTheory.functorSimplicialSetSimplexEquiv A B ⦋0⦌
        ((HigherToposTheory.functorSimplicialSetVertexEquiv A B).symm g) = g
    rw [← HigherToposTheory.functorSimplicialSetVertexEquiv_apply]
    exact Equiv.apply_symm_apply (HigherToposTheory.functorSimplicialSetVertexEquiv A B) g
  calc uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B g))
      = (fst A (Δ[0] : SSet.{u}) ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)) ≫
          uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B g)) := by
        rw [h1, Category.id_comp]
    _ = fst A (Δ[0] : SSet.{u}) ≫ g := by rw [Category.assoc, h2]


variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

abbrev Admits (K A : SSet.{u}) : Prop :=
  ∀ d : K ⟶ A, ∃ c : simplicialRightCone K ⟶ A,
    simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c

abbrev Preserves (K : SSet.{u}) {A B : SSet.{u}} (F : A ⟶ B) : Prop :=
  ∀ c : simplicialRightCone K ⟶ A, IsColimitDiagram c → IsColimitDiagram (c ≫ F)

/-- Every quasicategory admits `Δ[0]`-indexed colimits (via constant cones). -/
theorem admits_point {D : SSet.{u}} [D.Quasicategory] : Admits (Δ[0] : SSet.{u}) D := by
  intro d
  let v : D _⦋0⦌ := SSet.yonedaEquiv d
  have hwc : IsWeaklyContractible (Δ[0] : SSet.{u}) := by
    rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map]
    have : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [this]; infer_instance
  refine ⟨SSet.const v, ?_, isColimitDiagram_const_of_isWeaklyContractible hwc v⟩
  rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- A cone `Δ[0] ⋆ Δ[0] ⟶ D` in a quasicategory is a colimit diagram iff its corresponding edge is
an equivalence edge. -/
theorem isColimitDiagram_point_iff {D : SSet.{u}} [D.Quasicategory]
    (c : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ D) :
    IsColimitDiagram c ↔ IsEquivalenceEdge ((simplicialJoinStdIso 0 0).inv ≫ c) := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
  rw [← HigherToposTheory.isRelativeColimitDiagram_terminal_iff]
  conv_lhs => rw [show c = (simplicialJoinStdIso 0 0).hom ≫ (simplicialJoinStdIso 0 0).inv ≫ c by simp]
  rw [isRelativeColimitDiagram_iff_isCocartesianEdge]
  have hiff : ∀ e : (Δ[1] : SSet.{u}) ⟶ D,
      IsCocartesianEdge (terminal.from D) e ↔ IsEquivalenceEdge e := by
    intro e
    let f := Edge.mk' (SSet.yonedaEquiv e)
    have hf : SSet.yonedaEquiv.symm f.edge = e := Equiv.symm_apply_apply _ _
    rw [← hf, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
    constructor
    · intro hc
      refine (isIso_homMk_iff_nonempty_invStruct f).2
        (nonempty_invStruct_of_isCocartesianEdge f hc ?_)
      have : IsIso (homMk (f.map (terminal.from D))) :=
        (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1 (by
          have h : SSet.yonedaEquiv.symm (f.map (terminal.from D)).edge =
              SSet.yonedaEquiv.symm (Edge.id ((terminal.from D).app (op ⦋0⦌) (D.δ 1 (SSet.yonedaEquiv e)))).edge :=
            terminal.hom_ext _ _
          rw [h, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff, HomotopyCategory.homMk_id]
          infer_instance)
      exact (isIso_homMk_iff_nonempty_invStruct _).1 this
    · intro _; exact isCocartesianEdge_of_isIso_homMk (terminal.from D) f
  exact hiff _

/-- Every functor between quasicategories preserves `Δ[0]`-indexed colimits. -/
theorem preserves_point {D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory] (F : D ⟶ E) :
    Preserves (Δ[0] : SSet.{u}) F := by
  intro c hc
  let c' : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ D := c
  have hc' : IsEquivalenceEdge ((simplicialJoinStdIso 0 0).inv ≫ c') :=
    (isColimitDiagram_point_iff c').1 hc
  refine (isColimitDiagram_point_iff (c' ≫ F)).2 ?_
  rw [← Category.assoc]
  exact UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hc' F

/-- Every fiber `strictFiber q X` admits `K`-colimits once all unary fibers do. -/
theorem admitsFiberColimits {K : SSet.{u}} (hq : IsCocartesianFibration q)
    (hr : IsInfinityOperad r) (hqr : IsInfinityOperad (q ≫ r))
    (hAdm : ∀ X, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      Admits K (strictFiber q X)) (X : O _⦋0⦌) : Admits K (strictFiber q X) := by
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let := quasicategory_strictFiber (p := q)
  obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective (r.app (op ⦋0⦌) X)
  obtain ⟨Y, g, -, hg⟩ := hr.1.exists_isDirectSum hN
  choose F H hF using fun i ↦ exists_isEdgeTransport hq (g i)
  let : (∏ᶜ fun i ↦ strictFiber q (Y i)).Quasicategory :=
    quasicategory_pi_of_factors fun _ ↦ inferInstance
  have he := hr.categoricalEquivalences_lift hq hqr hg (fun i ↦ ⟨H i, hF i⟩)
  obtain ⟨G, hG1, hG2⟩ := (categoricalEquivalences_iff_exists_inverse _).1 he
  intro d
  exact exists_colimitDiagram_of_categoricalEquivalence
    ((categoricalEquivalences_iff_exists_inverse G).2 ⟨_, hG2, hG1⟩) d fun p ↦ by
      choose c hbase hcol using fun i ↦ hAdm (Y i) (hg.2 i).1.target (p ≫ Pi.π _ i)
      refine ⟨Pi.lift c, Pi.hom_ext _ _ fun i ↦ by rw [Category.assoc, Pi.lift_comp_π]; exact hbase i,
        (isColimitDiagram_pi_iff _).2 fun i ↦
          Eq.mpr (congrArg IsColimitDiagram (Pi.lift_comp_π c i)) (hcol i)⟩

omit [C.Quasicategory] in
/-- Convert an HTT `Transport` along an edge `e` into an `IsEdgeTransport` cylinder. -/
theorem transportCylinder (hq : IsCocartesianFibration q)
    {e : (Δ[1] : SSet.{u}) ⟶ O} {X Y : O _⦋0⦌} (a : Edge X Y)
    (ha : SSet.yonedaEquiv.symm a.edge = e)
    (h₁ : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const X)
    (h₀ : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const Y)
    (t : Transport q e (𝟙 (endpointFiber q e 1))) :
    ∃ H, IsEdgeTransport q a
      ((pullback.congrHom rfl h₁).inv ≫ t.diagram ≫ (pullback.congrHom rfl h₀).hom) H := by
  let s := pullback.congrHom (f₁ := q) rfl h₁
  let d := pullback.congrHom (f₁ := q) rfl h₀
  let E := endpointFiber q e 1
  let k := s.inv ▷ (Δ[1] : SSet.{u})
  let w := (β_ E (Δ[1] : SSet.{u})).hom
  let p := pullback.fst q e
  have hsrc : ι₀ ≫ k ≫ w = s.inv ≫ parameterEndpoint E 1 := by
    change ι₀ ≫ (s.inv ▷ _) ≫ (β_ E (Δ[1] : SSet.{u})).hom = _
    rw [SSet.ι₀_comp_assoc, ι₀_braiding_eq_leftCylinderEndpoint]
    simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, parameterEndpoint,
      stdSimplex.δ_one_eq_const]
    exact congrArg (lift _) (Category.comp_id s.inv).symm
  have htgt : ι₁ ≫ k ≫ w = s.inv ≫ parameterEndpoint E 0 := by
    change ι₁ ≫ (s.inv ▷ _) ≫ (β_ E (Δ[1] : SSet.{u})).hom = _
    rw [SSet.ι₁_comp_assoc, ι₁_braiding_eq_leftCylinderEndpoint]
    simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, parameterEndpoint,
      stdSimplex.δ_zero_eq_const]
    exact congrArg (lift _) (Category.comp_id s.inv).symm
  refine ⟨k ≫ w ≫ t.family ≫ p, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [reassoc_of% hsrc, reassoc_of% t.family_source]
    change s.inv ≫ _ ≫ pullback.fst q e = _
    rw [endpointInclusion_fst]; simp [s]
  · rw [reassoc_of% htgt, reassoc_of% t.family_target]
    change s.inv ≫ t.diagram ≫ _ ≫ pullback.fst q e =
      (s.inv ≫ t.diagram ≫ d.hom) ≫ pullback.fst q (SSet.const Y)
    rw [endpointInclusion_fst]; simp [d, Category.assoc]
  · have ht : t.family ≫ pullback.snd q e = fst _ _ := by
      simpa [Transport.family] using
        (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv
          (pullback.snd q e) (𝟙 _) E (t.val ≫ (RelativeColimitEdgeTransport.edgeSections q e).ι)).property
    rw [ha, Category.assoc, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc t.family,
      ht, ← Category.assoc w, CartesianMonoidalCategory.braiding_hom_fst, ← Category.assoc k,
      CartesianMonoidalCategory.whiskerRight_snd]
  · intro x
    have hh : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ k ≫ w =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (s.inv.app (op ⦋0⦌) x)) := by
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
        CartesianMonoidalCategory.lift_braiding_hom, SSet.const_comp]
    rw [reassoc_of% hh]
    let b := lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (s.inv.app (op ⦋0⦌) x)) ≫ t.family
    have hb := t.isCocartesianEdge_family (s.inv.app (op ⦋0⦌) x)
    let j := Edge.mk' (SSet.yonedaEquiv b)
    let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
    let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
    obtain ⟨y, a', ha', hco⟩ := exists_cocartesian_edge hq
      ((j.map (pullback.snd q e)).map e) (x := p.app (op ⦋0⦌) _) (by
        change (p ≫ q).app _ _ = (pullback.snd q e ≫ e).app _ _
        rw [pullback.condition])
    have hj : SSet.yonedaEquiv.symm j.edge = b := Equiv.symm_apply_apply _ _
    have hc := isCocartesianEdge_map_of_isPullback (IsPullback.of_hasPullback q e) j
      (hj.symm ▸ hb) a' hco ha'
    change IsCocartesianEdge q (b ≫ p)
    rwa [show SSet.yonedaEquiv.symm (j.map p).edge = b ≫ p by
      change SSet.yonedaEquiv.symm (p.app (op ⦋1⦌) j.edge) = _
      rw [← SSet.yonedaEquiv_symm_comp, hj]] at hc

omit [C.Quasicategory] in
/-- A fiber cone `K ⋆ Δ[0] ⟶ strictFiber q X` is a colimit diagram iff it is a `q`-colimit
diagram in `C`, whenever every edge transport preserves `K`-colimits. -/
theorem fiberColimit_iff_relative {K : SSet.{u}} (hq : IsCocartesianFibration q)
    (hPres : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H → Preserves K F)
    {X : O _⦋0⦌} (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber q X) :
    IsColimitDiagram c ↔ IsRelativeColimitDiagram q (c ≫ pullback.fst q (SSet.const X)) := by
  let ip : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let := quasicategory_strictFiber (p := q)
  have hloc : IsLocallyCocartesianFibration q := ⟨ip, fun e ↦
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback q e) hq⟩
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · apply (isRelativeColimitDiagram_iff_isColimitDiagram_pushforward hloc c).2
    intro e he t
    let a := Edge.mk (SSet.yonedaEquiv e) rfl rfl
    have hae : SSet.yonedaEquiv.symm a.edge = e := Equiv.symm_apply_apply _ _
    have hX : _ = X := SSet.yonedaEquiv.symm.injective
      (by rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hae, he, SSet.yonedaEquiv_symm_zero])
    rcases hX with rfl
    have hY : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (O.δ 0 (SSet.yonedaEquiv e)) := by
      rw [← hae, stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
    obtain ⟨H, hH⟩ := transportCylinder hq a hae he hY t
    have hc' := hPres hH c hc
    let d := pullback.congrHom (f₁ := q) rfl hY
    let s := pullback.congrHom (f₁ := q) rfl he
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    let : InnerFibration (pullback.snd q (stdSimplex.δ (0 : Fin 2) ≫ e)) :=
      (innerFibration_iff _).2 (innerFibrations.of_isPullback
        (IsPullback.of_hasPullback _ _) (mem_innerFibrations q))
    let : (endpointFiber q e 0).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
    have hd : categoricalEquivalences d.hom := categoricalEquivalences.of_isIso _
    apply (isColimitDiagram_comp_iff_of_categoricalEquivalences hd _).1
    change IsColimitDiagram ((c ≫ s.inv ≫ t.diagram) ≫ d.hom)
    rw [Category.assoc]; exact hc'
  · exact (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal
      stdSimplex.isTerminalObj₀ _ c).1
      (isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback q _) c hc)

omit [C.Quasicategory] in
/-- Existence of a relative `q`-colimit lifting a base cone of shape `K` whenever every fiber admits
`K`-colimits and every edge transport preserves `K`-colimits. -/
theorem exists_relativeColimit_of_shape {K : SSet.{u}} (hq : IsCocartesianFibration q)
    (hAdm : ∀ X : O _⦋0⦌, Admits K (strictFiber q X))
    (hPres : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H → Preserves K F)
    (a : K ⟶ C) (f : simplicialRightCone K ⟶ O)
    (w : a ≫ q = simplicialRightConeDiagram.app K ≫ f) :
    ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = a ∧ c ≫ q = f ∧ IsRelativeColimitDiagram q c := by
  let ip : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let := quasicategory_strictFiber (p := q)
  have hloc : IsLocallyCocartesianFibration q := ⟨ip, fun e ↦
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback q e) hq⟩
  refine exists_relativeColimitDiagram_over_cone hq (fun s d ↦ ?_) (fun e ↦ ?_) a f w
  · generalize hX : SSet.yonedaEquiv s = X
    have hs : s = SSet.const X := by
      rw [← hX, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    subst hs; exact hAdm X d
  · obtain ⟨t⟩ := nonempty_transport hloc e (𝟙 (endpointFiber q e 1))
    refine ⟨t, fun c hc ↦ ?_⟩
    let a' := Edge.mk (SSet.yonedaEquiv e) rfl rfl
    have hae : SSet.yonedaEquiv.symm a'.edge = e := Equiv.symm_apply_apply _ _
    have h₁ : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (O.δ 1 (SSet.yonedaEquiv e)) := by
      rw [← hae, stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
    have h₀ : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (O.δ 0 (SSet.yonedaEquiv e)) := by
      rw [← hae, stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
    obtain ⟨H, hH⟩ := transportCylinder hq a' hae h₁ h₀ t
    let s := pullback.congrHom (f₁ := q) rfl h₁
    let d := pullback.congrHom (f₁ := q) rfl h₀
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    have qEnd (i : Fin 2) : (endpointFiber q e i).Quasicategory := by
      let : InnerFibration (pullback.snd q (stdSimplex.δ i ≫ e)) :=
        (innerFibration_iff _).2 (innerFibrations.of_isPullback
          (IsPullback.of_hasPullback _ _) (mem_innerFibrations q))
      exact quasicategory_of_innerFibration (pullback.snd _ _)
    let : (endpointFiber q e 1).Quasicategory := qEnd 1
    let : (endpointFiber q e 0).Quasicategory := qEnd 0
    have hs : categoricalEquivalences s.hom := categoricalEquivalences.of_isIso _
    have hd : categoricalEquivalences d.hom := categoricalEquivalences.of_isIso _
    have hc1 : IsColimitDiagram (c ≫ s.hom) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences hs c).2 hc
    have hc2 := hPres hH (c ≫ s.hom) hc1
    apply (isColimitDiagram_comp_iff_of_categoricalEquivalences hd _).1
    change IsColimitDiagram ((c ≫ t.diagram) ≫ d.hom)
    rw [Category.assoc]
    change IsColimitDiagram ((c ≫ s.hom) ≫ s.inv ≫ t.diagram ≫ d.hom) at hc2
    rw [Category.assoc, Iso.hom_inv_id_assoc] at hc2
    exact hc2

/-- Canonical contraction `(K ⋆ Δ[0]) ⊗ Δ[1] ⟶ K ⋆ Δ[0]` sending `t = 0` to `𝟙` and `t = 1` to the
constant cone at the apex, fixing the apex edge constantly. -/
def rightConeContraction (K : SSet.{u}) :
    simplicialJoin K (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ simplicialJoin K (Δ[0] : SSet.{u}) :=
  let J := simplicialJoin K (Δ[0] : SSet.{u})
  let toProd : J ⊗ (Δ[1] : SSet.{u}) ⟶ (J ⊗ (Δ[0] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) :=
    lift (lift (fst J Δ[1]) (stdSimplex.isTerminalObj₀.from _)) (snd J Δ[1])
  let collapse : simplicialJoin J (Δ[0] : SSet.{u}) ⟶ J :=
    (simplicialJoinAssocIso K (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.isTerminalObj₀.from _)
  toProd ≫ HigherToposTheory.fatJoinCylinderComparison J (Δ[0] : SSet.{u}) ≫ collapse

theorem ι₀_rightConeContraction (K : SSet.{u}) :
    SSet.ι₀ ≫ rightConeContraction K = 𝟙 (simplicialJoin K (Δ[0] : SSet.{u})) := by
  let J := simplicialJoin K (Δ[0] : SSet.{u})
  have h1 : SSet.ι₀ ≫ lift (lift (fst J Δ[1]) (stdSimplex.isTerminalObj₀.from _)) (snd J Δ[1]) =
      lift (𝟙 J) (stdSimplex.isTerminalObj₀.from J) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [SSet.comp_const]
  rw [rightConeContraction, reassoc_of% h1,
    HigherToposTheory.ι₀_fatJoinCylinderComparison_assoc,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
    HigherToposTheory.inl_simplicialJoinAssocIso_hom_assoc,
    ← Functor.map_comp, prod_comp, Category.id_comp]
  have hpt : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      stdSimplex.isTerminalObj₀.from _ = 𝟙 (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hpt]
  exact simplicialJoinBifunctor.map_id (K, (Δ[0] : SSet.{u}))

theorem ι₁_rightConeContraction (K : SSet.{u}) :
    SSet.ι₁ ≫ rightConeContraction K =
      stdSimplex.isTerminalObj₀.from (simplicialJoin K (Δ[0] : SSet.{u})) ≫
        simplicialJoinInr K (Δ[0] : SSet.{u}) := by
  let J := simplicialJoin K (Δ[0] : SSet.{u})
  have h1 : SSet.ι₁ ≫ lift (lift (fst J Δ[1]) (stdSimplex.isTerminalObj₀.from _)) (snd J Δ[1]) =
      lift (𝟙 J) (stdSimplex.isTerminalObj₀.from J) ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [SSet.comp_const]
  rw [rightConeContraction, reassoc_of% h1,
    HigherToposTheory.ι₁_fatJoinCylinderComparison_assoc,
    CartesianMonoidalCategory.lift_snd_assoc,
    HigherToposTheory.inr_simplicialJoinAssocIso_hom_assoc,
    simplicialJoinInr_naturality]
  have hpt : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      stdSimplex.isTerminalObj₀.from _ = 𝟙 (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [reassoc_of% hpt]

theorem apex_rightConeContraction (K : SSet.{u}) :
    let v : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋0⦌ := simplicialRightConeVertex K
    lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ rightConeContraction K = SSet.const v := by
  intro v
  let J := simplicialJoin K (Δ[0] : SSet.{u})
  let inrJ : (Δ[0] : SSet.{u}) ⟶ J := simplicialJoinInr K (Δ[0] : SSet.{u})
  have hinr0 : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ J) = inrJ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]; rfl
  have hinr : (SSet.const v : (Δ[1] : SSet.{u}) ⟶ J) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ inrJ := by
    rw [← hinr0, SSet.comp_const]
  have hfactor : lift (SSet.const v : (Δ[1] : SSet.{u}) ⟶ J) (𝟙 (Δ[1] : SSet.{u})) ≫
      lift (lift (fst J Δ[1]) (stdSimplex.isTerminalObj₀.from (J ⊗ Δ[1]))) (snd J Δ[1]) =
      lift (lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) (𝟙 Δ[1]) ≫
        ((inrJ ▷ (Δ[0] : SSet.{u})) ▷ (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerRight_fst, hinr]
        rw [CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst_assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.lift_snd]
  rw [rightConeContraction, reassoc_of% hfactor]
  have hnat := HigherToposTheory.fatJoinCylinderComparison_naturality
    (simplicialJoinInr K (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))
  change _ ≫ ((simplicialJoinInr K (Δ[0] : SSet.{u}) ⊗ₘ 𝟙 _) ▷ _) ≫
      HigherToposTheory.fatJoinCylinderComparison J _ ≫ _ = _
  rw [reassoc_of% hnat]
  have hcol : simplicialJoinBifunctor.map (simplicialJoinInr K (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinAssocIso K (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.isTerminalObj₀.from _) =
      stdSimplex.isTerminalObj₀.from _ ≫ inrJ := by
    rw [HigherToposTheory.mapInr_simplicialJoinAssocIso_hom_assoc, simplicialJoinInr_naturality]
  rw [hcol, ← Category.assoc, ← Category.assoc]
  exact (congrArg (· ≫ inrJ) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans hinr.symm

omit [O.Quasicategory] [C.Quasicategory] in
/-- Pushing any cone `c : K ⋆ Δ[0] ⟶ C` into the apex fiber `strictFiber q (q(apex))` via a
`q`-coCartesian homotopy whose apex edge lies over the degenerate edge at `q(apex)`. -/
theorem exists_cocartesian_push_to_apex_fiber {K : SSet.{u}} (hq : IsCocartesianFibration q)
    (c : simplicialRightCone K ⟶ C) :
    let X : O _⦋0⦌ := (c ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K)
    ∃ (cFib : simplicialRightCone K ⟶ strictFiber q X)
      (H : SSet.Homotopy c (cFib ≫ pullback.fst q (SSet.const X))),
      H.h ≫ q = rightConeContraction K ≫ c ≫ q ∧
      (∀ x, IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge H x).edge)) ∧
      SSet.yonedaEquiv.symm (homEdge H (simplicialRightConeVertex K)).edge ≫ q = SSet.const X := by
  intro X
  let cJ : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C := c
  have h0 : cJ ≫ q = SSet.ι₀ ≫ rightConeContraction K ≫ cJ ≫ q := by
    rw [← Category.assoc, ι₀_rightConeContraction, Category.id_comp]
  obtain ⟨c', H, hHq, hHcoc⟩ := exists_homotopy_isCocartesianEdge hq cJ
    (rightConeContraction K ≫ cJ ≫ q) h0
  have hc'q : c' ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const X := by
    calc c' ≫ q = (SSet.ι₁ ≫ H.h) ≫ q := by rw [H.h₁]
      _ = (SSet.ι₁ ≫ rightConeContraction K) ≫ cJ ≫ q := by rw [Category.assoc, hHq, Category.assoc]
      _ = stdSimplex.isTerminalObj₀.from _ ≫ simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ cJ ≫ q := by
          rw [ι₁_rightConeContraction, Category.assoc]
      _ = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const X := by
          congr 1; apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
          rfl
  let cFib : simplicialRightCone K ⟶ strictFiber q X :=
    pullback.lift c' (stdSimplex.isTerminalObj₀.from _) hc'q
  have hcFib : cFib ≫ pullback.fst q (SSet.const X) = c' := pullback.lift_fst _ _ _
  let H' : SSet.Homotopy c (cFib ≫ pullback.fst q (SSet.const X)) :=
    { h := H.h
      h₀ := H.h₀
      h₁ := H.h₁.trans hcFib.symm
      rel := by ext _ ⟨x, _⟩; exact x.property.elim }
  refine ⟨cFib, H', hHq, hHcoc, ?_⟩
  rw [homEdge_yoneda, Category.assoc]
  let vJ : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋0⦌ := simplicialRightConeVertex K
  change lift (SSet.const vJ) (𝟙 Δ[1]) ≫ H.h ≫ q = SSet.const X
  rw [hHq, ← Category.assoc, apex_rightConeContraction]
  change SSet.const vJ ≫ cJ ≫ q = SSet.const X
  rw [SSet.const_comp]; rfl

/-- Characterization of relative colimits via the apex fiber pushforward. -/
theorem isRelativeColimitDiagram_iff_apex_fiber_colimit {K : SSet.{u}}
    (hq : IsCocartesianFibration q)
    (hPres : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H → Preserves K F)
    (c : simplicialRightCone K ⟶ C)
    {X : O _⦋0⦌} (cFib : simplicialRightCone K ⟶ strictFiber q X)
    (H : SSet.Homotopy c (cFib ≫ pullback.fst q (SSet.const X)))
    (hHcoc : ∀ x, IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge H x).edge))
    (hApex : SSet.yonedaEquiv.symm (homEdge H (simplicialRightConeVertex K)).edge ≫ q = SSet.const X) :
    IsRelativeColimitDiagram q c ↔ IsColimitDiagram cFib := by
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  rw [fiberColimit_iff_relative hq hPres cFib]
  let σ : (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K ⟶ C := (β_ _ _).hom ≫ H.h
  have hσ₀ : lift (stdSimplex.isTerminalObj₀.from (simplicialRightCone K) ≫ stdSimplex.δ (1 : Fin 2))
      (𝟙 (simplicialRightCone K)) ≫ σ = c := by
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
    dsimp only [σ]; rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
    exact H.h₀
  have hσ₁ : lift (stdSimplex.isTerminalObj₀.from (simplicialRightCone K) ≫ stdSimplex.δ (0 : Fin 2))
      (𝟙 (simplicialRightCone K)) ≫ σ = cFib ≫ pullback.fst q (SSet.const X) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    dsimp only [σ]; rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
    exact H.h₁
  have hσcoc : ∀ x, IsCocartesianEdge q (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ σ) := by
    intro x; dsimp only [σ]; rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
    simpa only [homEdge_yoneda] using hHcoc x
  have hinr : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ simplicialRightConePoint.app K =
      SSet.const (simplicialRightConeVertex K) := by
    have hinr0 : (SSet.const (simplicialRightConeVertex K) : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K) =
        simplicialRightConePoint.app K := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
    rw [← hinr0, SSet.comp_const]
  have hσapex : ∃ s, lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ simplicialJoinInr K (Δ[0] : SSet.{u})) ≫
      σ ≫ q = SSet.const s := by
    refine ⟨X, ?_⟩
    change lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ simplicialRightConePoint.app K) ≫
      σ ≫ q = SSet.const X
    rw [hinr]
    dsimp only [σ]
    rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom,
      ← homEdge_yoneda H (simplicialRightConeVertex K)]
    exact hApex
  have hiff : IsRelativeColimitDiagram q
        (lift (stdSimplex.isTerminalObj₀.from (simplicialRightCone K) ≫ stdSimplex.δ (1 : Fin 2))
          (𝟙 (simplicialRightCone K)) ≫ σ) ↔
      IsRelativeColimitDiagram q
        (lift (stdSimplex.isTerminalObj₀.from (simplicialRightCone K) ≫ stdSimplex.δ (0 : Fin 2))
          (𝟙 (simplicialRightCone K)) ≫ σ) :=
    HigherToposTheory.trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCocartesian_homotopy
      q σ hσcoc hσapex
  exact (iff_of_eq (congrArg (IsRelativeColimitDiagram q) hσ₀)).symm.trans
    (hiff.trans (iff_of_eq (congrArg (IsRelativeColimitDiagram q) hσ₁)))

/-- Yoneda lemma for colimit cones in a quasicategory: a morphism of cones `V : d₀ ⟶ d₁` whose base
components are equivalences is an equivalence on the apex iff `d₁` is a colimit (given `d₀` is). -/
theorem isColimitDiagram_iff_isIso_apex_of_homotopy {K D : SSet.{u}} [K.Quasicategory]
    [D.Quasicategory] {d₀ d₁ : simplicialRightCone K ⟶ D}
    (hd₀ : IsColimitDiagram d₀) (V : SSet.Homotopy d₀ d₁)
    (hBase : ∀ k : K _⦋0⦌, IsIso (homMk (homEdge V ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k)))) :
    IsColimitDiagram d₁ ↔ IsIso (homMk (homEdge V (simplicialRightConeVertex K))) := by
  let J := simplicialJoin K (Δ[0] : SSet.{u})
  let : J.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_simplicialJoin K Δ[0]
  let iK : K ⟶ J := simplicialJoinInl K (Δ[0] : SSet.{u})
  let d₀' : J ⟶ D := d₀
  let d₁' : J ⟶ D := d₁
  let V' : SSet.Homotopy d₀' d₁' := V
  let eV : Edge (functionSpaceVertexEquiv J D d₀') (functionSpaceVertexEquiv J D d₁') :=
    (functorSimplicialSetEdgeEquiv d₀' d₁').symm V'
  let φ : HomotopyCategory.mk (functionSpaceVertexEquiv J D d₀') ⟶
      HomotopyCategory.mk (functionSpaceVertexEquiv J D d₁') :=
    homMk eV
  have hBaseIso : IsIso ((mapHomotopyCategory ((pre iK).app D)).map φ) := by
    let eK := eV.map ((pre iK).app D)
    refine (isIso_homMk_functorSimplicialSet_iff_pointwise eK).2 fun k ↦ ?_
    rw [← HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
    have hEq : SSet.yonedaEquiv.symm (eK.map (evalAtVertex k D)).edge =
        SSet.yonedaEquiv.symm (homEdge V' (iK.app (op ⦋0⦌) k)).edge := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda]
      change (SSet.yonedaEquiv.symm (((pre iK).app D).app (op ⦋1⦌) eV.edge)) ≫ evalAtVertex k D = _
      rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, SliceClassification.pre_evaluation, comp_evalAtVertex]
      have hV : uncurry (SSet.yonedaEquiv.symm eV.edge) = V'.h := Equiv.apply_symm_apply _ _
      rw [hV]
    rw [hEq, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
    exact hBase k
  constructor
  · intro hd₁
    let apex : J _⦋0⦌ := LeanFormalizations.Quasicategories.rightConeApex K
    let ev := mapHomotopyCategory (evalAtVertex apex D)
    let vMap : ev.obj (HomotopyCategory.mk (functionSpaceVertexEquiv J D d₀')) ⟶
        ev.obj (HomotopyCategory.mk (functionSpaceVertexEquiv J D d₁')) := ev.map φ
    have hvEq : ∀ (z : D.HomotopyCategory),
        Function.Bijective (fun g : ev.obj (HomotopyCategory.mk (functionSpaceVertexEquiv J D d₁')) ⟶ z ↦
          vMap ≫ g) := by
      intro z
      have h0 := HigherAlgebra.Limits.bijective_mapHomotopyCategory_evalAtVertex_const
        (A := J) (LeanFormalizations.Quasicategories.isFinal_rightConeApex K) d₀' (HomotopyCategory.objEquiv z)
      have h1 := HigherAlgebra.Limits.bijective_mapHomotopyCategory_evalAtVertex_const
        (A := J) (LeanFormalizations.Quasicategories.isFinal_rightConeApex K) d₁' (HomotopyCategory.objEquiv z)
      have hp0 := HigherAlgebra.Limits.bijective_mapHomotopyCategory_pre_simplicialJoinInl
        (K := K) (c := d₀') hd₀ (SSet.const (HomotopyCategory.objEquiv z))
      have hp1 := HigherAlgebra.Limits.bijective_mapHomotopyCategory_pre_simplicialJoinInl
        (K := K) (c := d₁') hd₁ (SSet.const (HomotopyCategory.objEquiv z))
      have hφ_bij : Function.Bijective (fun f : HomotopyCategory.mk (functionSpaceVertexEquiv J D d₁') ⟶
          HomotopyCategory.mk (functionSpaceVertexEquiv J D (SSet.const (HomotopyCategory.objEquiv z))) ↦
          φ ≫ f) := by
        refine (Function.Bijective.of_comp_iff' hp0 _).1 ?_
        have hcomp_eq : (mapHomotopyCategory ((pre iK).app D)).map ∘
            (fun f : HomotopyCategory.mk (functionSpaceVertexEquiv J D d₁') ⟶
              HomotopyCategory.mk (functionSpaceVertexEquiv J D (SSet.const (HomotopyCategory.objEquiv z))) ↦
              φ ≫ f) =
            (fun g ↦ (mapHomotopyCategory ((pre iK).app D)).map φ ≫ g) ∘
            (mapHomotopyCategory ((pre iK).app D)).map := by
          funext f; exact (mapHomotopyCategory ((pre iK).app D)).map_comp φ f
        rw [hcomp_eq]
        convert (Equiv.bijective (Iso.homCongr (asIso ((mapHomotopyCategory
          ((pre iK).app D)).map φ)).symm (Iso.refl _))).comp hp1 using 1
        funext f
        simp only [Function.comp_apply, Iso.homCongr_apply, Iso.symm_inv, asIso_hom,
          Iso.refl_hom, Category.comp_id]
        rfl
      have hzt : ev.obj (HomotopyCategory.mk (functionSpaceVertexEquiv J D
          (SSet.const (HomotopyCategory.objEquiv z)))) = z := by
        change HomotopyCategory.mk ((evalAtVertex apex D).app (op ⦋0⦌)
          (functionSpaceVertexEquiv J D (SSet.const (HomotopyCategory.objEquiv z)))) = z
        have hconst : (evalAtVertex apex D).app (op ⦋0⦌)
            (functionSpaceVertexEquiv J D (SSet.const (HomotopyCategory.objEquiv z))) =
            HomotopyCategory.objEquiv z := by
          apply SSet.yonedaEquiv.symm.injective
          rw [← SSet.yonedaEquiv_symm_comp, comp_evalAtVertex,
            uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv, ← Category.assoc,
            CartesianMonoidalCategory.lift_fst, SSet.comp_const, SSet.yonedaEquiv_symm_zero]
        rw [hconst]; exact HomotopyCategory.objEquiv.symm_apply_apply z
      have h1' : Function.Bijective (fun f : HomotopyCategory.mk (functionSpaceVertexEquiv J D d₁') ⟶
          HomotopyCategory.mk (functionSpaceVertexEquiv J D (SSet.const (HomotopyCategory.objEquiv z))) ↦
          ev.map f ≫ eqToHom hzt) := by
        convert (Equiv.bijective (Iso.homCongr (Iso.refl _) (eqToIso hzt))).comp h1 using 1
        funext f
        simp only [Function.comp_apply, Iso.homCongr_apply, Iso.refl_inv, eqToIso.hom,
          Category.id_comp]
        rfl
      have h0' : Function.Bijective (fun f : HomotopyCategory.mk (functionSpaceVertexEquiv J D d₀') ⟶
          HomotopyCategory.mk (functionSpaceVertexEquiv J D (SSet.const (HomotopyCategory.objEquiv z))) ↦
          ev.map f ≫ eqToHom hzt) := by
        convert (Equiv.bijective (Iso.homCongr (Iso.refl _) (eqToIso hzt))).comp h0 using 1
        funext f
        simp only [Function.comp_apply, Iso.homCongr_apply, Iso.refl_inv, eqToIso.hom,
          Category.id_comp]
        rfl
      refine (Function.Bijective.of_comp_iff (fun g ↦ vMap ≫ g) h1').1 ?_
      have hcomm : (fun g ↦ vMap ≫ g) ∘ (fun f ↦ ev.map f ≫ eqToHom hzt) =
          (fun f ↦ ev.map f ≫ eqToHom hzt) ∘ (fun f ↦ φ ≫ f) := by
        funext f; dsimp only [Function.comp_apply, vMap]; rw [ev.map_comp, Category.assoc]
      rw [hcomm]
      exact h0'.comp hφ_bij
    obtain ⟨u, hu⟩ := (hvEq (ev.obj (HomotopyCategory.mk (functionSpaceVertexEquiv J D d₀')))).2 (𝟙 _)
    dsimp only at hu
    have huv : u ≫ vMap = 𝟙 _ := (hvEq _).1 (by
      change vMap ≫ (u ≫ vMap) = vMap ≫ 𝟙 _
      rw [← Category.assoc, hu, Category.id_comp, Category.comp_id])
    have hvIso : IsIso vMap := ⟨⟨u, hu, huv⟩⟩
    rw [← HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
    have hEq : SSet.yonedaEquiv.symm (eV.map (evalAtVertex apex D)).edge =
        SSet.yonedaEquiv.symm (homEdge V (simplicialRightConeVertex K)).edge := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, comp_evalAtVertex]
      have hV : uncurry (SSet.yonedaEquiv.symm eV.edge) = V'.h := Equiv.apply_symm_apply _ _
      have hapex_eq : apex = (simplicialRightConeVertex K : J _⦋0⦌) :=
        congrArg ((simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌))
          (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
      rw [hV, hapex_eq]; rfl
    rw [← hEq, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
    exact hvIso
  · intro hvIso
    have hAll : ∀ x : J _⦋0⦌, IsIso (homMk (homEdge V' x)) := by
      intro x
      rcases HigherToposTheory.simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u}) x with
        ⟨k, rfl⟩ | ⟨a, rfl⟩
      · exact hBase k
      · have hv : (simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌) a =
            simplicialRightConeVertex K := by
          apply SSet.yonedaEquiv.symm.injective
          rw [← SSet.yonedaEquiv_symm_comp,
            stdSimplex.isTerminalObj₀.hom_ext (SSet.yonedaEquiv.symm a) (𝟙 _), Category.id_comp]
          exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
        rw [hv]; exact hvIso
    have hφIso : IsIso φ :=
      (isIso_homMk_functorSimplicialSet_iff_pointwise eV).2 fun x ↦ by
        rw [← HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
        have hEq : SSet.yonedaEquiv.symm (eV.map (evalAtVertex x D)).edge =
            SSet.yonedaEquiv.symm (homEdge V' x).edge := by
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, comp_evalAtVertex]
          have hV : uncurry (SSet.yonedaEquiv.symm eV.edge) = V'.h := Equiv.apply_symm_apply _ _
          rw [hV]
        rw [hEq, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
        exact hAll x
    have hare : AreHomotopic d₀' d₁' :=
      (areHomotopic_iff_functionSpaceIsoClass_eq d₀' d₁').2
        (Quotient.sound ⟨@asIso _ _ _ _ φ hφIso⟩)
    exact (isColimitDiagram_iff_of_areHomotopic hare).1 hd₀

omit [O.Quasicategory] [C.Quasicategory] in
/-- Naturality square in `Ho(Fun(K ⋆ Δ[0], O))` relating two apex-fiber pushforwards and an edge
transport along the apex edge of a cone homotopy `B : c₀ ⟶ c₀'`. -/
theorem cone_pushforward_square_ho {K : SSet.{u}}
    {c₀ c₀' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C}
    (B : SSet.Homotopy c₀ c₀')
    {X₀ X₁ : O _⦋0⦌}
    (hX₀ : X₀ = (c₀ ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K))
    (hX₁ : X₁ = (c₀' ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K))
    {d₀ : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber q X₀}
    (H₀ : SSet.Homotopy c₀ (d₀ ≫ pullback.fst q (SSet.const X₀)))
    (hH0q : H₀.h ≫ q = rightConeContraction K ≫ c₀ ≫ q)
    {d₁ : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber q X₁}
    (H₁ : SSet.Homotopy c₀' (d₁ ≫ pullback.fst q (SSet.const X₁)))
    (hH1q : H₁.h ≫ q = rightConeContraction K ≫ c₀' ≫ q)
    {F : strictFiber q X₀ ⟶ strictFiber q X₁}
    {HF : strictFiber q X₀ ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    (hHFq : HF ≫ q = snd (strictFiber q X₀) (Δ[1] : SSet.{u}) ≫
      lift (SSet.const (simplicialRightConeVertex K : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋0⦌))
        (𝟙 (Δ[1] : SSet.{u})) ≫ B.h ≫ q)
    (HF_hom : SSet.Homotopy (d₀ ≫ pullback.fst q (SSet.const X₀))
      ((d₀ ≫ F) ≫ pullback.fst q (SSet.const X₁)))
    (hHF_hom : HF_hom.h = (d₀ ▷ (Δ[1] : SSet.{u})) ≫ HF) :
    let J := simplicialJoin K (Δ[0] : SSet.{u})
    let eH0 : Edge (functionSpaceVertexEquiv J C c₀)
        (functionSpaceVertexEquiv J C (d₀ ≫ pullback.fst q (SSet.const X₀))) :=
      (functorSimplicialSetEdgeEquiv c₀ (d₀ ≫ pullback.fst q (SSet.const X₀))).symm H₀
    let eF : Edge (functionSpaceVertexEquiv J C (d₀ ≫ pullback.fst q (SSet.const X₀)))
        (functionSpaceVertexEquiv J C ((d₀ ≫ F) ≫ pullback.fst q (SSet.const X₁))) :=
      (functorSimplicialSetEdgeEquiv _ _).symm HF_hom
    let eB : Edge (functionSpaceVertexEquiv J C c₀) (functionSpaceVertexEquiv J C c₀') :=
      (functorSimplicialSetEdgeEquiv c₀ c₀').symm B
    let eH1 : Edge (functionSpaceVertexEquiv J C c₀')
        (functionSpaceVertexEquiv J C (d₁ ≫ pullback.fst q (SSet.const X₁))) :=
      (functorSimplicialSetEdgeEquiv c₀' (d₁ ≫ pullback.fst q (SSet.const X₁))).symm H₁
    ∃ heq_tgt : ((ihom J).map q).app (op ⦋0⦌)
          (functionSpaceVertexEquiv J C ((d₀ ≫ F) ≫ pullback.fst q (SSet.const X₁))) =
        ((ihom J).map q).app (op ⦋0⦌)
          (functionSpaceVertexEquiv J C (d₁ ≫ pullback.fst q (SSet.const X₁))),
      let eF_O : Edge (((ihom J).map q).app (op ⦋0⦌)
            (functionSpaceVertexEquiv J C (d₀ ≫ pullback.fst q (SSet.const X₀))))
          (((ihom J).map q).app (op ⦋0⦌)
            (functionSpaceVertexEquiv J C (d₁ ≫ pullback.fst q (SSet.const X₁)))) :=
        Edge.mk (eF.map ((ihom J).map q)).edge (eF.map ((ihom J).map q)).src_eq
          ((eF.map ((ihom J).map q)).tgt_eq.trans heq_tgt)
      homMk (eH0.map ((ihom J).map q)) ≫ homMk eF_O =
        homMk (eB.map ((ihom J).map q)) ≫ homMk (eH1.map ((ihom J).map q)) := by
  intro J eH0 eF eB eH1
  have _ := hX₀; have _ := hX₁
  have heq_base : ((d₀ ≫ F) ≫ pullback.fst q (SSet.const X₁)) ≫ q =
      (d₁ ≫ pullback.fst q (SSet.const X₁)) ≫ q := by
    rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition,
      ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have heq_tgt : ((ihom J).map q).app (op ⦋0⦌)
        (functionSpaceVertexEquiv J C ((d₀ ≫ F) ≫ pullback.fst q (SSet.const X₁))) =
      ((ihom J).map q).app (op ⦋0⦌)
        (functionSpaceVertexEquiv J C (d₁ ≫ pullback.fst q (SSet.const X₁))) := by
    apply (functorSimplicialSetVertexEquiv J O).injective
    exact heq_base
  refine ⟨heq_tgt, ?_⟩
  intro eF_O
  let Q : (J ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ O :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ rightConeContraction K)
      (fst _ _ ≫ snd _ _) ≫ B.h ≫ q
  let t₁ : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
    lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩))
      (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩))
  let t₂ : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
    lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩))
      (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩))
  let T₁ : (Δ[2] : SSet.{u}) ⟶ (ihom J).obj O :=
    t₁ ≫ curry ((α_ J Δ[1] Δ[1]).inv ≫ Q)
  let T₂ : (Δ[2] : SSet.{u}) ⟶ (ihom J).obj O :=
    t₂ ≫ curry ((α_ J Δ[1] Δ[1]).inv ≫ Q)
  have hT1_d₂ : stdSimplex.δ (2 : Fin 3) ≫ T₁ =
      SSet.yonedaEquiv.symm (eH0.map ((ihom J).map q)).edge := by
    apply uncurry_injective
    rw [uncurry_natural_left, show uncurry T₁ = (J ◁ t₁) ≫ (α_ J Δ[1] Δ[1]).inv ≫ Q from by
      dsimp only [T₁]; rw [uncurry_natural_left, uncurry_curry]]
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    have hd2 : stdSimplex.δ (2 : Fin 3) ≫ t₁ =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
    have hcomp_e : uncurry (SSet.yonedaEquiv.symm (eH0.map ((ihom J).map q)).edge) = H₀.h ≫ q := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_right]; congr 1
      exact congrArg (fun H' ↦ H'.h)
        (Equiv.apply_symm_apply (functorSimplicialSetEdgeEquiv c₀ (d₀ ≫ pullback.fst q (SSet.const X₀))) H₀)
    rw [hcomp_e, hH0q, hd2]
    dsimp only [Q]
    have hassoc_fs : (α_ J (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).inv ≫
        fst (J ⊗ Δ[1]) Δ[1] ≫ snd J Δ[1] = snd J (Δ[1] ⊗ Δ[1]) ≫ fst Δ[1] Δ[1] :=
      (Iso.inv_comp_eq _).2 (by simp)
    have hl : (J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1])) ≫
        (α_ J Δ[1] Δ[1]).inv ≫
        lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ rightConeContraction K) (fst _ _ ≫ snd _ _) =
        rightConeContraction K ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · have h1 : (J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1])) ≫
            (α_ J Δ[1] Δ[1]).inv ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) = 𝟙 (J ⊗ Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        calc (J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1])) ≫
              (α_ J Δ[1] Δ[1]).inv ≫
              lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ rightConeContraction K) (fst _ _ ≫ snd _ _) ≫
              fst J Δ[1]
            = ((J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1])) ≫
                (α_ J Δ[1] Δ[1]).inv ≫ lift (fst _ _ ≫ fst _ _) (snd _ _)) ≫ rightConeContraction K := by
              simp only [Category.assoc, lift_fst]
          _ = rightConeContraction K := by rw [h1, Category.id_comp]
          _ = rightConeContraction K ≫ SSet.ι₀ ≫ fst J Δ[1] := by simp [J]
      · rw [Category.assoc, Category.assoc, lift_snd, hassoc_fs, ← Category.assoc,
          CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, lift_fst, SSet.comp_const]
        simp [J, SSet.ι₀, SSet.comp_const]
    calc (J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1])) ≫
          (α_ J Δ[1] Δ[1]).inv ≫
          lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ rightConeContraction K) (fst _ _ ≫ snd _ _) ≫
          B.h ≫ q
        = rightConeContraction K ≫ SSet.ι₀ ≫ B.h ≫ q := (reassoc_of% hl) (B.h ≫ q)
      _ = rightConeContraction K ≫ c₀ ≫ q := by rw [B.h₀_assoc]
  have hT1_d₀ : stdSimplex.δ (0 : Fin 3) ≫ T₁ = SSet.yonedaEquiv.symm eF_O.edge := by
    apply uncurry_injective
    rw [uncurry_natural_left, show uncurry T₁ = (J ◁ t₁) ≫ (α_ J Δ[1] Δ[1]).inv ≫ Q from by
      dsimp only [T₁]; rw [uncurry_natural_left, uncurry_curry]]
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    have hd0 : stdSimplex.δ (0 : Fin 3) ≫ t₁ =
        lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
    have hcomp_e : uncurry (SSet.yonedaEquiv.symm eF_O.edge) = (d₀ ▷ Δ[1]) ≫ HF ≫ q := by
      change uncurry (SSet.yonedaEquiv.symm (eF.map ((ihom J).map q)).edge) = _
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_right, ← Category.assoc]
      congr 1; exact (congrArg (fun H' ↦ H'.h)
        (Equiv.apply_symm_apply (functorSimplicialSetEdgeEquiv _ _) HF_hom)).trans hHF_hom
    let vJ : J _⦋0⦌ := simplicialRightConeVertex K
    rw [hcomp_e, hHFq, CartesianMonoidalCategory.whiskerRight_snd_assoc, hd0]
    dsimp only [Q]
    have hl : (J ◁ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫
        (α_ J Δ[1] Δ[1]).inv ≫
        lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ rightConeContraction K) (fst _ _ ≫ snd _ _) =
        snd J Δ[1] ≫ lift (SSet.const vJ) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · have h1 : (J ◁ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫
            (α_ J Δ[1] Δ[1]).inv ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
            fst J Δ[1] ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [J, SSet.comp_const]
        have hinr0 : (simplicialJoinInr K (Δ[0] : SSet.{u}) : (Δ[0] : SSet.{u}) ⟶ J) =
            SSet.const vJ := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
        calc (J ◁ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫
              (α_ J Δ[1] Δ[1]).inv ≫
              lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ rightConeContraction K) (fst _ _ ≫ snd _ _) ≫
              fst J Δ[1]
            = ((J ◁ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫
                (α_ J Δ[1] Δ[1]).inv ≫ lift (fst _ _ ≫ fst _ _) (snd _ _)) ≫ rightConeContraction K := by
              simp only [Category.assoc, lift_fst]
          _ = fst J Δ[1] ≫ SSet.ι₁ ≫ rightConeContraction K := by rw [h1, Category.assoc]
          _ = fst J Δ[1] ≫ stdSimplex.isTerminalObj₀.from J ≫ SSet.const vJ := by
              rw [ι₁_rightConeContraction, hinr0]
          _ = snd J Δ[1] ≫ lift (SSet.const vJ) (𝟙 Δ[1]) ≫ fst J Δ[1] := by
              simp [J, SSet.comp_const]
      · simp [J]
    exact (reassoc_of% hl) (B.h ≫ q)
  have hT2_d₂ : stdSimplex.δ (2 : Fin 3) ≫ T₂ =
      SSet.yonedaEquiv.symm (eB.map ((ihom J).map q)).edge := by
    apply uncurry_injective
    rw [uncurry_natural_left, show uncurry T₂ = (J ◁ t₂) ≫ (α_ J Δ[1] Δ[1]).inv ≫ Q from by
      dsimp only [T₂]; rw [uncurry_natural_left, uncurry_curry]]
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    have hd2 : stdSimplex.δ (2 : Fin 3) ≫ t₂ =
        lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
    have hcomp_e : uncurry (SSet.yonedaEquiv.symm (eB.map ((ihom J).map q)).edge) = B.h ≫ q := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_right]; congr 1
      exact congrArg (fun H' ↦ H'.h) (Equiv.apply_symm_apply (functorSimplicialSetEdgeEquiv c₀ c₀') B)
    rw [hcomp_e, hd2]
    dsimp only [Q]
    have hl : (J ◁ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
        (α_ J Δ[1] Δ[1]).inv ≫
        lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ rightConeContraction K) (fst _ _ ≫ snd _ _) =
        𝟙 (J ⊗ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · have h1 : (J ◁ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
            (α_ J Δ[1] Δ[1]).inv ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
            fst J Δ[1] ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [J, SSet.comp_const]
        calc (J ◁ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
              (α_ J Δ[1] Δ[1]).inv ≫
              lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ rightConeContraction K) (fst _ _ ≫ snd _ _) ≫
              fst J Δ[1]
            = ((J ◁ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
                (α_ J Δ[1] Δ[1]).inv ≫ lift (fst _ _ ≫ fst _ _) (snd _ _)) ≫ rightConeContraction K := by
              simp only [Category.assoc, lift_fst]
          _ = fst J Δ[1] ≫ SSet.ι₀ ≫ rightConeContraction K := by rw [h1, Category.assoc]
          _ = 𝟙 (J ⊗ Δ[1]) ≫ fst J Δ[1] := by rw [ι₀_rightConeContraction, Category.comp_id, Category.id_comp]
      · simp [J]
    exact (reassoc_of% hl) (B.h ≫ q)
  have hT2_d₀ : stdSimplex.δ (0 : Fin 3) ≫ T₂ =
      SSet.yonedaEquiv.symm (eH1.map ((ihom J).map q)).edge := by
    apply uncurry_injective
    rw [uncurry_natural_left, show uncurry T₂ = (J ◁ t₂) ≫ (α_ J Δ[1] Δ[1]).inv ≫ Q from by
      dsimp only [T₂]; rw [uncurry_natural_left, uncurry_curry]]
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    have hd0 : stdSimplex.δ (0 : Fin 3) ≫ t₂ =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
    have hcomp_e : uncurry (SSet.yonedaEquiv.symm (eH1.map ((ihom J).map q)).edge) = H₁.h ≫ q := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_right]; congr 1
      exact congrArg (fun H' ↦ H'.h)
        (Equiv.apply_symm_apply (functorSimplicialSetEdgeEquiv c₀' (d₁ ≫ pullback.fst q (SSet.const X₁))) H₁)
    rw [hcomp_e, hH1q, hd0]
    dsimp only [Q]
    have hassoc_fs : (α_ J (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).inv ≫
        fst (J ⊗ Δ[1]) Δ[1] ≫ snd J Δ[1] = snd J (Δ[1] ⊗ Δ[1]) ≫ fst Δ[1] Δ[1] :=
      (Iso.inv_comp_eq _).2 (by simp)
    have hl : (J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1])) ≫
        (α_ J Δ[1] Δ[1]).inv ≫
        lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ rightConeContraction K) (fst _ _ ≫ snd _ _) =
        rightConeContraction K ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · have h1 : (J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1])) ≫
            (α_ J Δ[1] Δ[1]).inv ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) = 𝟙 (J ⊗ Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        calc (J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1])) ≫
              (α_ J Δ[1] Δ[1]).inv ≫
              lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ rightConeContraction K) (fst _ _ ≫ snd _ _) ≫
              fst J Δ[1]
            = ((J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1])) ≫
                (α_ J Δ[1] Δ[1]).inv ≫ lift (fst _ _ ≫ fst _ _) (snd _ _)) ≫ rightConeContraction K := by
              simp only [Category.assoc, lift_fst]
          _ = rightConeContraction K := by rw [h1, Category.id_comp]
          _ = rightConeContraction K ≫ SSet.ι₁ ≫ fst J Δ[1] := by simp [J]
      · rw [Category.assoc, Category.assoc, lift_snd, hassoc_fs, ← Category.assoc,
          CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, lift_fst, SSet.comp_const]
        simp [J, SSet.ι₁, SSet.comp_const]
    calc (J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1])) ≫
          (α_ J Δ[1] Δ[1]).inv ≫
          lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ rightConeContraction K) (fst _ _ ≫ snd _ _) ≫
          B.h ≫ q
        = rightConeContraction K ≫ SSet.ι₁ ≫ B.h ≫ q := (reassoc_of% hl) (B.h ≫ q)
      _ = rightConeContraction K ≫ c₀' ≫ q := by rw [B.h₁_assoc]
  have hT_d₁ : stdSimplex.δ (1 : Fin 3) ≫ T₁ = stdSimplex.δ (1 : Fin 3) ≫ T₂ := by
    have ht_d1 : stdSimplex.δ (1 : Fin 3) ≫ t₁ = stdSimplex.δ (1 : Fin 3) ≫ t₂ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
    dsimp only [T₁, T₂]; rw [reassoc_of% ht_d1]
  have hT1_d₀' : ((ihom J).obj O).δ 0 (SSet.yonedaEquiv T₁) = eF_O.edge :=
    SSet.yonedaEquiv.symm.injective (by
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]; exact hT1_d₀)
  have hT1_d₂' : ((ihom J).obj O).δ 2 (SSet.yonedaEquiv T₁) = (eH0.map ((ihom J).map q)).edge :=
    SSet.yonedaEquiv.symm.injective (by
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]; exact hT1_d₂)
  have hT2_d₀' : ((ihom J).obj O).δ 0 (SSet.yonedaEquiv T₂) = (eH1.map ((ihom J).map q)).edge :=
    SSet.yonedaEquiv.symm.injective (by
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]; exact hT2_d₀)
  have hT2_d₂' : ((ihom J).obj O).δ 2 (SSet.yonedaEquiv T₂) = (eB.map ((ihom J).map q)).edge :=
    SSet.yonedaEquiv.symm.injective (by
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]; exact hT2_d₂)
  have hDiag_src : ((ihom J).obj O).δ 1 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ T₁)) =
      ((ihom J).map q).app (op ⦋0⦌) (functionSpaceVertexEquiv J C c₀) := by
    have h12 := congrFun (congrArg (fun m ↦ m.hom)
      (((ihom J).obj O).δ_comp_δ (n := 0) (i := 1) (j := 1) (by decide))) (SSet.yonedaEquiv T₁)
    dsimp at h12
    rw [stdSimplex.yonedaEquiv_δ_comp, ← h12, hT1_d₂']
    exact (eH0.map ((ihom J).map q)).src_eq
  have hDiag_tgt : ((ihom J).obj O).δ 0 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ T₁)) =
      ((ihom J).map q).app (op ⦋0⦌)
        (functionSpaceVertexEquiv J C (d₁ ≫ pullback.fst q (SSet.const X₁))) := by
    have h01 := congrFun (congrArg (fun m ↦ m.hom)
      (((ihom J).obj O).δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide))) (SSet.yonedaEquiv T₁)
    dsimp at h01
    rw [stdSimplex.yonedaEquiv_δ_comp, h01, hT1_d₀']
    exact eF_O.tgt_eq
  let dDiag : Edge (((ihom J).map q).app (op ⦋0⦌) (functionSpaceVertexEquiv J C c₀))
      (((ihom J).map q).app (op ⦋0⦌)
        (functionSpaceVertexEquiv J C (d₁ ≫ pullback.fst q (SSet.const X₁)))) :=
    Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ T₁)) hDiag_src hDiag_tgt
  have hσ1 : Edge.CompStruct (eH0.map ((ihom J).map q)) eF_O dDiag :=
    Edge.CompStruct.mk (SSet.yonedaEquiv T₁) hT1_d₂' hT1_d₀'
      (stdSimplex.yonedaEquiv_δ_comp _ _).symm
  have hσ2 : Edge.CompStruct (eB.map ((ihom J).map q)) (eH1.map ((ihom J).map q)) dDiag :=
    Edge.CompStruct.mk (SSet.yonedaEquiv T₂) hT2_d₂' hT2_d₀'
      ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hT_d₁.symm))
  rw [HomotopyCategory.homMk_comp_homMk hσ1, HomotopyCategory.homMk_comp_homMk hσ2]

/-- For `K` a quasicategory whose colimits are preserved by all edge transports of `q`, given a
cone homotopy `A : c₀ ⟶ c₁` with `q`-coCartesian base edges (`k ∈ K`) and `c₀` a `q`-colimit,
`c₁` is a `q`-colimit iff the apex edge of `A` is `q`-coCartesian. -/
theorem isRelativeColimitDiagram_iff_apex_cocartesian {K : SSet.{u}} [K.Quasicategory]
    (hq : IsCocartesianFibration q)
    (hPres : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H → Preserves K F)
    {c₀ c₁ : simplicialRightCone K ⟶ C}
    (hc₀ : IsRelativeColimitDiagram q c₀) (A : SSet.Homotopy c₀ c₁)
    (hBase : ∀ k : K _⦋0⦌,
      IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge A ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k)).edge)) :
    IsRelativeColimitDiagram q c₁ ↔
      IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge A (simplicialRightConeVertex K)).edge) := by
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let := quasicategory_strictFiber (p := q)
  obtain ⟨c₀', B, hBq, hBcoc⟩ := exists_homotopy_isCocartesianEdge hq c₀ (A.h ≫ q) (by
    rw [← Category.assoc, A.h₀])
  obtain ⟨V, hVq, hBV⟩ := exists_homotopy_over_of_isCocartesianEdge hq A B hBq.symm hBcoc
  have hc0'q : c₀' ≫ q = c₁ ≫ q := by
    calc c₀' ≫ q = (SSet.ι₁ ≫ B.h) ≫ q := by rw [B.h₁]
      _ = (SSet.ι₁ ≫ A.h) ≫ q := by rw [Category.assoc, hBq, Category.assoc]
      _ = c₁ ≫ q := by rw [A.h₁]
  have hc₀' : IsRelativeColimitDiagram q c₀' := by
    let X₀ := (c₀ ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K)
    let X₁ := (c₀' ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K)
    obtain ⟨d₀, H₀, hH0q, hH0coc, hH0ap⟩ := exists_cocartesian_push_to_apex_fiber hq c₀
    obtain ⟨d₁, H₁, hH1q, hH1coc, hH1ap⟩ := exists_cocartesian_push_to_apex_fiber hq c₀'
    have hd₀ : IsColimitDiagram d₀ :=
      (isRelativeColimitDiagram_iff_apex_fiber_colimit hq hPres c₀ d₀ H₀ hH0coc hH0ap).1 hc₀
    let a : Edge X₀ X₁ := (homEdge B (simplicialRightConeVertex K)).map q
    obtain ⟨F, HF, hF⟩ := exists_isEdgeTransport hq a
    have hd₀F : IsColimitDiagram (d₀ ≫ F) := hPres hF d₀ hd₀
    let J := simplicialJoin K (Δ[0] : SSet.{u})
    let c₀J : J ⟶ C := c₀
    let c₀'J : J ⟶ C := c₀'
    let d₀J : J ⟶ strictFiber q X₀ := d₀
    let d₁J : J ⟶ strictFiber q X₁ := d₁
    let BJ : SSet.Homotopy c₀J c₀'J := B
    let H₀J : SSet.Homotopy c₀J (d₀J ≫ pullback.fst q (SSet.const X₀)) := H₀
    let H₁J : SSet.Homotopy c₀'J (d₁J ≫ pullback.fst q (SSet.const X₁)) := H₁
    let HF_hom : SSet.Homotopy (d₀J ≫ pullback.fst q (SSet.const X₀))
        ((d₀J ≫ F) ≫ pullback.fst q (SSet.const X₁)) :=
      { h := (d₀J ▷ Δ[1]) ≫ HF
        h₀ := by rw [SSet.ι₀_comp_assoc, hF.1]; rfl
        h₁ := by rw [SSet.ι₁_comp_assoc, hF.2, Category.assoc]; rfl
        rel := by ext _ ⟨x, _⟩; exact x.property.elim }
    have hHFq : HF ≫ q = snd (strictFiber q X₀) (Δ[1] : SSet.{u}) ≫
        lift (SSet.const (simplicialRightConeVertex K : J _⦋0⦌)) (𝟙 (Δ[1] : SSet.{u})) ≫
        BJ.h ≫ q := by
      rw [hF.3]; congr 1
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda B (simplicialRightConeVertex K),
        Category.assoc]
    obtain ⟨heq_tgt, hSquareO⟩ := cone_pushforward_square_ho BJ rfl rfl H₀J hH0q H₁J hH1q hHFq HF_hom rfl
    let eH0 : Edge (functionSpaceVertexEquiv J C c₀J)
        (functionSpaceVertexEquiv J C (d₀J ≫ pullback.fst q (SSet.const X₀))) :=
      (functorSimplicialSetEdgeEquiv c₀J (d₀J ≫ pullback.fst q (SSet.const X₀))).symm H₀J
    let eF : Edge (functionSpaceVertexEquiv J C (d₀J ≫ pullback.fst q (SSet.const X₀)))
        (functionSpaceVertexEquiv J C ((d₀J ≫ F) ≫ pullback.fst q (SSet.const X₁))) :=
      (functorSimplicialSetEdgeEquiv _ _).symm HF_hom
    let eB : Edge (functionSpaceVertexEquiv J C c₀J) (functionSpaceVertexEquiv J C c₀'J) :=
      (functorSimplicialSetEdgeEquiv c₀J c₀'J).symm BJ
    let eH1 : Edge (functionSpaceVertexEquiv J C c₀'J)
        (functionSpaceVertexEquiv J C (d₁J ≫ pullback.fst q (SSet.const X₁))) :=
      (functorSimplicialSetEdgeEquiv c₀'J (d₁J ≫ pullback.fst q (SSet.const X₁))).symm H₁J
    let eF_O : Edge (((ihom J).map q).app (op ⦋0⦌)
          (functionSpaceVertexEquiv J C (d₀J ≫ pullback.fst q (SSet.const X₀))))
        (((ihom J).map q).app (op ⦋0⦌)
          (functionSpaceVertexEquiv J C (d₁J ≫ pullback.fst q (SSet.const X₁)))) :=
      Edge.mk (eF.map ((ihom J).map q)).edge (eF.map ((ihom J).map q)).src_eq
        ((eF.map ((ihom J).map q)).tgt_eq.trans heq_tgt)
    have hCoc_ihom : ∀ {a b : J ⟶ C} (H : SSet.Homotopy a b),
        (∀ x, IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge H x).edge)) →
        IsCocartesianEdge ((ihom J).map q)
          (SSet.yonedaEquiv.symm ((functorSimplicialSetEdgeEquiv a b).symm H).edge) := by
      intro a b H hH
      refine HigherToposTheory.AdjointFunctorCategories.isCocartesianEdge_ihom_of_pointwise hq _ fun x ↦ ?_
      refine (congrArg (IsCocartesianEdge q) ?_).mpr (hH x)
      exact (HigherToposTheory.comp_evalAtVertex x _).trans
        ((congrArg (lift (SSet.const x) (𝟙 _) ≫ ·) (Equiv.apply_symm_apply _ _)).trans
          (homEdge_yoneda H x).symm)
    have heH0c := hCoc_ihom H₀J hH0coc
    have heFc : IsCocartesianEdge ((ihom J).map q) (SSet.yonedaEquiv.symm eF.edge) := by
      refine hCoc_ihom HF_hom fun x ↦ ?_
      rw [homEdge_yoneda]
      have h1 : lift (SSet.const x) (𝟙 Δ[1]) ≫ (d₀J ▷ Δ[1]) ≫ HF =
          lift (SSet.const (d₀J.app (op ⦋0⦌) x)) (𝟙 Δ[1]) ≫ HF := by
        rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      rw [h1]; exact hF.4 _
    have heBc := hCoc_ihom BJ hBcoc
    have heH1c := hCoc_ihom H₁J hH1coc
    let : ((ihom J).obj C).Quasicategory := inferInstance
    let : ((ihom J).obj O).Quasicategory := inferInstance
    let : InnerFibration ((ihom J).map q) := inferInstance
    obtain ⟨g₁, ⟨τ₁⟩⟩ := exists_compStruct eH0 eF
    obtain ⟨g₂, ⟨τ₂⟩⟩ := exists_compStruct eB eH1
    have hg1c : IsCocartesianEdge ((ihom J).map q) (SSet.yonedaEquiv.symm g₁.edge) :=
      (isCocartesianEdge_iff_of_compStruct τ₁ heH0c).1 heFc
    have hg2c : IsCocartesianEdge ((ihom J).map q) (SSet.yonedaEquiv.symm g₂.edge) :=
      (isCocartesianEdge_iff_of_compStruct τ₂ heBc).1 heH1c
    let g₁_O : Edge (((ihom J).map q).app (op ⦋0⦌) (functionSpaceVertexEquiv J C c₀J))
        (((ihom J).map q).app (op ⦋0⦌)
          (functionSpaceVertexEquiv J C (d₁J ≫ pullback.fst q (SSet.const X₁)))) :=
      Edge.mk (g₁.map ((ihom J).map q)).edge (g₁.map ((ihom J).map q)).src_eq
        ((g₁.map ((ihom J).map q)).tgt_eq.trans heq_tgt)
    have hτ₁_O : Edge.CompStruct (eH0.map ((ihom J).map q)) eF_O g₁_O :=
      { simplex := (τ₁.map ((ihom J).map q)).simplex
        d₂ := (τ₁.map ((ihom J).map q)).d₂
        d₀ := (τ₁.map ((ihom J).map q)).d₀
        d₁ := (τ₁.map ((ihom J).map q)).d₁ }
    have hproj_eq : homMk g₁_O = homMk (g₂.map ((ihom J).map q)) := by
      rw [← HomotopyCategory.homMk_comp_homMk hτ₁_O,
        ← HomotopyCategory.homMk_comp_homMk (τ₂.map ((ihom J).map q))]
      exact hSquareO
    obtain ⟨hO⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      (show homMk g₁_O ≫ homMk (Edge.id _) = homMk (g₂.map ((ihom J).map q)) by
        rw [HomotopyCategory.homMk_id, Category.comp_id, hproj_eq])
    obtain ⟨w, hwO, ⟨τw⟩⟩ := exists_edge_of_compStruct hg1c g₂ hO rfl rfl
    have hwIso : IsIso (homMk w) := by
      have hwCoc : IsCocartesianEdge ((ihom J).map q) (SSet.yonedaEquiv.symm w.edge) :=
        (isCocartesianEdge_iff_of_compStruct τw hg1c).2 hg2c
      refine (isIso_homMk_iff_nonempty_invStruct w).2
        (nonempty_invStruct_of_isCocartesianEdge w hwCoc ?_)
      have : IsIso (homMk (w.map ((ihom J).map q))) :=
        (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1 (by
          rw [show SSet.yonedaEquiv.symm (w.map ((ihom J).map q)).edge =
            SSet.yonedaEquiv.symm (Edge.id _).edge from congrArg SSet.yonedaEquiv.symm hwO,
            HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff, HomotopyCategory.homMk_id]
          infer_instance)
      exact (isIso_homMk_iff_nonempty_invStruct _).1 this
    let W := (functorSimplicialSetEdgeEquiv _ _) w
    have hWq : W.h ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const X₁ := by
      have hW : uncurry (SSet.yonedaEquiv.symm w.edge) = W.h := rfl
      rw [← hW, ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp, hwO]
      have hid_edge : uncurry (SSet.yonedaEquiv.symm (Edge.id (((ihom J).map q).app (op ⦋0⦌)
          (functionSpaceVertexEquiv J C (d₁J ≫ pullback.fst q (SSet.const X₁))))).edge) =
          fst J Δ[1] ≫ (d₁J ≫ pullback.fst q (SSet.const X₁)) ≫ q := by
        rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, uncurry_natural_left]
        have h0 : uncurry (SSet.yonedaEquiv.symm (((ihom J).map q).app (op ⦋0⦌)
            (functionSpaceVertexEquiv J C (d₁J ≫ pullback.fst q (SSet.const X₁))))) =
            fst J Δ[0] ≫ (d₁J ≫ pullback.fst q (SSet.const X₁)) ≫ q := by
          rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right,
            uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv, Category.assoc]
        rw [h0, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
      rw [hid_edge, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
      congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let Wfib : SSet.Homotopy (d₀J ≫ F) d₁J :=
      { h := pullback.lift W.h (stdSimplex.isTerminalObj₀.from _) hWq
        h₀ := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst]; exact W.h₀
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        h₁ := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst]; exact W.h₁
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        rel := by ext _ ⟨x, _⟩; exact x.property.elim }
    have hWfib_iso : ∀ x : J _⦋0⦌, IsIso (homMk (homEdge Wfib x)) := by
      intro x
      have hw_x : IsIso (homMk (homEdge W x)) := by
        have h1 := (isIso_homMk_functorSimplicialSet_iff_pointwise w).1 hwIso x
        rw [← HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff] at h1 ⊢
        have heqEdge : SSet.yonedaEquiv.symm (w.map (evalAtVertex x C)).edge =
            SSet.yonedaEquiv.symm (homEdge W x).edge := by
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, comp_evalAtVertex]; rfl
        rwa [← heqEdge]
      have hmap : SSet.yonedaEquiv.symm ((homEdge Wfib x).map (pullback.fst q (SSet.const X₁))).edge =
          SSet.yonedaEquiv.symm (homEdge W x).edge := by
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, homEdge_yoneda, Category.assoc]
        change lift (SSet.const x) (𝟙 Δ[1]) ≫ pullback.lift W.h _ hWq ≫ pullback.fst _ _ = _
        rw [pullback.lift_fst]
      let : InnerFibration (pullback.snd q (SSet.const X₁ : (Δ[0] : SSet.{u}) ⟶ O)) :=
        (innerFibration_iff _).2 (innerFibrations.of_isPullback
          (IsPullback.of_hasPullback q (SSet.const X₁ : (Δ[0] : SSet.{u}) ⟶ O)) (mem_innerFibrations q))
      have hcoc : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge W x).edge) :=
        isCocartesianEdge_of_isIso_homMk q (homEdge W x)
      have hcoc' : IsCocartesianEdge (pullback.snd q (SSet.const X₁ : (Δ[0] : SSet.{u}) ⟶ O))
          (SSet.yonedaEquiv.symm (homEdge Wfib x).edge) :=
        isCocartesianEdge_of_isPullback
          (IsPullback.of_hasPullback q (SSet.const X₁ : (Δ[0] : SSet.{u}) ⟶ O)) _
          (by rw [SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, hmap]; exact hcoc)
      refine (isIso_homMk_iff_nonempty_invStruct _).2
        (nonempty_invStruct_of_isCocartesianEdge _ hcoc' ?_)
      have : IsIso (homMk ((homEdge Wfib x).map
          (pullback.snd q (SSet.const X₁ : (Δ[0] : SSet.{u}) ⟶ O)))) :=
        (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1 (by
          let v0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
          have h : SSet.yonedaEquiv.symm ((homEdge Wfib x).map
                (pullback.snd q (SSet.const X₁ : (Δ[0] : SSet.{u}) ⟶ O))).edge =
              SSet.yonedaEquiv.symm (Edge.id v0).edge :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [h, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff, HomotopyCategory.homMk_id]
          infer_instance)
      exact (isIso_homMk_iff_nonempty_invStruct _).1 this
    let eWfib : Edge (functionSpaceVertexEquiv J (strictFiber q X₁) (d₀J ≫ F))
        (functionSpaceVertexEquiv J (strictFiber q X₁) d₁J) :=
      (functorSimplicialSetEdgeEquiv (d₀J ≫ F) d₁J).symm Wfib
    have hWfib_fun : IsIso (homMk eWfib) :=
      (isIso_homMk_functorSimplicialSet_iff_pointwise eWfib).2 fun x ↦ by
        rw [← HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
        have heqEdge : SSet.yonedaEquiv.symm (eWfib.map (evalAtVertex x _)).edge =
            SSet.yonedaEquiv.symm (homEdge Wfib x).edge := by
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, comp_evalAtVertex]
          rw [show uncurry (SSet.yonedaEquiv.symm eWfib.edge) = Wfib.h from Equiv.apply_symm_apply _ _]
        rw [heqEdge, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]; exact hWfib_iso x
    have hd₁ : IsColimitDiagram d₁ :=
      (isColimitDiagram_iff_of_areHomotopic
        ((areHomotopic_iff_functionSpaceIsoClass_eq (d₀J ≫ F) d₁J).2
          (Quotient.sound ⟨@asIso _ _ _ _ (homMk eWfib) hWfib_fun⟩))).1 hd₀F
    exact (isRelativeColimitDiagram_iff_apex_fiber_colimit hq hPres c₀' d₁ H₁ hH1coc hH1ap).2 hd₁
  let X₁ := (c₁ ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K)
  have hBaseV : ∀ k : K _⦋0⦌,
      IsIso (homMk (homEdge V ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k))) := by
    intro k
    let x := (simplicialRightConeDiagram.app K).app (op ⦋0⦌) k
    have hcomp := hBV x
    obtain ⟨τ⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
    have hVc : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge V x).edge) :=
      (isCocartesianEdge_iff_of_compStruct τ (hBcoc x)).2 (hBase k)
    refine (isIso_homMk_iff_nonempty_invStruct _).2 (nonempty_invStruct_of_isCocartesianEdge _ hVc ?_)
    have hVq_x := app_homEdge_edge_of_comp_eq V hVq x
    have : IsIso (homMk ((homEdge V x).map q)) :=
      (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1 (by
        rw [show SSet.yonedaEquiv.symm ((homEdge V x).map q).edge =
          SSet.yonedaEquiv.symm (Edge.id ((c₁ ≫ q).app (op ⦋0⦌) x)).edge from
            congrArg SSet.yonedaEquiv.symm hVq_x,
          HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff, HomotopyCategory.homMk_id]
        infer_instance)
    exact (isIso_homMk_iff_nonempty_invStruct _).1 this
  have hApexIff : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge A (simplicialRightConeVertex K)).edge) ↔
      IsIso (homMk (homEdge V (simplicialRightConeVertex K))) := by
    let x := simplicialRightConeVertex K
    have hcomp := hBV x
    obtain ⟨τ⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
    constructor
    · intro hAc
      have hVc : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge V x).edge) :=
        (isCocartesianEdge_iff_of_compStruct τ (hBcoc x)).2 hAc
      refine (isIso_homMk_iff_nonempty_invStruct _).2 (nonempty_invStruct_of_isCocartesianEdge _ hVc ?_)
      have hVq_x := app_homEdge_edge_of_comp_eq V hVq x
      have : IsIso (homMk ((homEdge V x).map q)) :=
        (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1 (by
          rw [show SSet.yonedaEquiv.symm ((homEdge V x).map q).edge =
            SSet.yonedaEquiv.symm (Edge.id ((c₁ ≫ q).app (op ⦋0⦌) x)).edge from
              congrArg SSet.yonedaEquiv.symm hVq_x,
            HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff, HomotopyCategory.homMk_id]
          infer_instance)
      exact (isIso_homMk_iff_nonempty_invStruct _).1 this
    · intro hvIso
      have hVc : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge V x).edge) :=
        isCocartesianEdge_of_isIso_homMk q (homEdge V x)
      exact (isCocartesianEdge_iff_of_compStruct τ (hBcoc x)).1 hVc
  rw [hApexIff]
  obtain ⟨d₀', H₀', hH0'q, hH0'coc, hH0'ap⟩ := exists_cocartesian_push_to_apex_fiber hq c₀'
  obtain ⟨d₁, H₁, hH1q, hH1coc, hH1ap⟩ := exists_cocartesian_push_to_apex_fiber hq c₁
  have hXeq : (c₀' ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K) = X₁ :=
    congrArg (fun f : simplicialRightCone K ⟶ O ↦ f.app (op ⦋0⦌) (simplicialRightConeVertex K)) hc0'q
  let d₀'' : simplicialRightCone K ⟶ strictFiber q X₁ :=
    d₀' ≫ (pullback.congrHom rfl (congrArg SSet.const hXeq)).hom
  have hd0''_fst : d₀'' ≫ pullback.fst q (SSet.const X₁) = d₀' ≫ pullback.fst q (SSet.const _) := by
    simp [d₀'']
  let H₀'' : SSet.Homotopy c₀' (d₀'' ≫ pullback.fst q (SSet.const X₁)) :=
    { h := H₀'.h
      h₀ := H₀'.h₀
      h₁ := H₀'.h₁.trans hd0''_fst.symm
      rel := by ext _ ⟨x, _⟩; exact x.property.elim }
  have hd₀'' : IsColimitDiagram d₀'' := by
    have hd₀' := (isRelativeColimitDiagram_iff_apex_fiber_colimit hq hPres c₀' d₀' H₀' hH0'coc hH0'ap).1 hc₀'
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso _) d₀').2 hd₀'
  rw [isRelativeColimitDiagram_iff_apex_fiber_colimit hq hPres c₁ d₁ H₁ hH1coc hH1ap]
  let J := simplicialRightCone K
  let : ((ihom J).obj C).Quasicategory := inferInstance
  let : ((ihom J).obj O).Quasicategory := inferInstance
  let : InnerFibration ((ihom J).map q) := inferInstance
  let eV : Edge (functionSpaceVertexEquiv J C c₀') (functionSpaceVertexEquiv J C c₁) :=
    (functorSimplicialSetEdgeEquiv c₀' c₁).symm V
  let eH1 : Edge (functionSpaceVertexEquiv J C c₁)
      (functionSpaceVertexEquiv J C (d₁ ≫ pullback.fst q (SSet.const X₁))) :=
    (functorSimplicialSetEdgeEquiv c₁ (d₁ ≫ pullback.fst q (SSet.const X₁))).symm H₁
  let eH0' : Edge (functionSpaceVertexEquiv J C c₀')
      (functionSpaceVertexEquiv J C (d₀'' ≫ pullback.fst q (SSet.const X₁))) :=
    (functorSimplicialSetEdgeEquiv c₀' (d₀'' ≫ pullback.fst q (SSet.const X₁))).symm H₀''
  have heV_src : ((ihom J).map q).app (op ⦋0⦌) (functionSpaceVertexEquiv J C c₀') =
      ((ihom J).map q).app (op ⦋0⦌) (functionSpaceVertexEquiv J C c₁) := by
    apply (functorSimplicialSetVertexEquiv J O).injective
    exact hc0'q
  have heVq : (eV.map ((ihom J).map q)).edge =
      (Edge.id (((ihom J).map q).app (op ⦋0⦌) (functionSpaceVertexEquiv J C c₁))).edge := by
    apply (functorSimplicialSetSimplexEquiv J O ⦋1⦌).injective
    have h1 : functorSimplicialSetSimplexEquiv J O ⦋1⦌ (eV.map ((ihom J).map q)).edge = V.h ≫ q := by
      change uncurry (SSet.yonedaEquiv.symm (((ihom J).map q).app (op ⦋1⦌) eV.edge)) = _
      rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right]; congr 1
      exact Equiv.apply_symm_apply _ _
    have h2 : functorSimplicialSetSimplexEquiv J O ⦋1⦌
        (Edge.id (((ihom J).map q).app (op ⦋0⦌) (functionSpaceVertexEquiv J C c₁))).edge =
        fst J Δ[1] ≫ c₁ ≫ q := by
      change uncurry (SSet.yonedaEquiv.symm (((ihom J).obj O).σ 0 _)) = _
      rw [← stdSimplex.σ_comp_yonedaEquiv_symm, uncurry_natural_left]
      have h0 : uncurry (SSet.yonedaEquiv.symm (((ihom J).map q).app (op ⦋0⦌)
          (functionSpaceVertexEquiv J C c₁))) = fst J Δ[0] ≫ c₁ ≫ q := by
        rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right,
          uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv, Category.assoc]
      rw [h0, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
    rw [h1, h2, hVq]
  have heH_eq : (eH0'.map ((ihom J).map q)).edge = (eH1.map ((ihom J).map q)).edge := by
    apply (functorSimplicialSetSimplexEquiv J O ⦋1⦌).injective
    have h1 : functorSimplicialSetSimplexEquiv J O ⦋1⦌ (eH0'.map ((ihom J).map q)).edge =
        rightConeContraction K ≫ c₀' ≫ q := by
      change uncurry (SSet.yonedaEquiv.symm (((ihom J).map q).app (op ⦋1⦌) eH0'.edge)) = _
      rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right]
      have h' : uncurry (SSet.yonedaEquiv.symm eH0'.edge) = H₀'.h := Equiv.apply_symm_apply _ _
      rw [h']; exact hH0'q
    have h2 : functorSimplicialSetSimplexEquiv J O ⦋1⦌ (eH1.map ((ihom J).map q)).edge =
        rightConeContraction K ≫ c₁ ≫ q := by
      change uncurry (SSet.yonedaEquiv.symm (((ihom J).map q).app (op ⦋1⦌) eH1.edge)) = _
      rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right]
      have h' : uncurry (SSet.yonedaEquiv.symm eH1.edge) = H₁.h := Equiv.apply_symm_apply _ _
      rw [h']; exact hH1q
    rw [h1, h2]
    exact congrArg (rightConeContraction K ≫ ·) hc0'q
  let eH1_src : Edge (((ihom J).map q).app (op ⦋0⦌) (functionSpaceVertexEquiv J C c₀'))
      (((ihom J).map q).app (op ⦋0⦌)
        (functionSpaceVertexEquiv J C (d₁ ≫ pullback.fst q (SSet.const X₁)))) :=
    Edge.mk (eH1.map ((ihom J).map q)).edge
      ((eH1.map ((ihom J).map q)).src_eq.trans heV_src.symm) (eH1.map ((ihom J).map q)).tgt_eq
  let baseT : Edge.CompStruct (eV.map ((ihom J).map q)) (eH1.map ((ihom J).map q)) eH1_src :=
    { simplex := (Edge.CompStruct.idComp (eH1.map ((ihom J).map q))).simplex
      d₂ := (Edge.CompStruct.idComp (eH1.map ((ihom J).map q))).d₂.trans heVq.symm
      d₀ := (Edge.CompStruct.idComp (eH1.map ((ihom J).map q))).d₀
      d₁ := (Edge.CompStruct.idComp (eH1.map ((ihom J).map q))).d₁ }
  obtain ⟨eVH1, hVH1q, ⟨τVH1⟩⟩ := exists_compStruct_over ((ihom J).map q) eV eH1 baseT
  have heH0'c : IsCocartesianEdge ((ihom J).map q) (SSet.yonedaEquiv.symm eH0'.edge) := by
    refine HigherToposTheory.AdjointFunctorCategories.isCocartesianEdge_ihom_of_pointwise hq _ fun x ↦ ?_
    refine (congrArg (IsCocartesianEdge q) ?_).mpr (hH0'coc x)
    exact (HigherToposTheory.comp_evalAtVertex x _).trans
      ((congrArg (lift (SSet.const x) (𝟙 _) ≫ ·) (Equiv.apply_symm_apply _ _)).trans
        (homEdge_yoneda H₀' x).symm)
  obtain ⟨w, hwO, ⟨τw⟩⟩ := exists_edge_of_compStruct heH0'c eVH1
    (Edge.CompStruct.compId (eH1.map ((ihom J).map q))) heH_eq (congrArg Edge.edge hVH1q)
  let W := (functorSimplicialSetEdgeEquiv _ _) w
  have hWq : W.h ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const X₁ := by
    have hW : uncurry (SSet.yonedaEquiv.symm w.edge) = W.h := rfl
    rw [← hW, ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp, hwO]
    have hid_edge : uncurry (SSet.yonedaEquiv.symm (Edge.id (((ihom J).map q).app (op ⦋0⦌)
        (functionSpaceVertexEquiv J C (d₁ ≫ pullback.fst q (SSet.const X₁))))).edge) =
        fst J Δ[1] ≫ (d₁ ≫ pullback.fst q (SSet.const X₁)) ≫ q := by
      rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, uncurry_natural_left]
      have h0 : uncurry (SSet.yonedaEquiv.symm (((ihom J).map q).app (op ⦋0⦌)
          (functionSpaceVertexEquiv J C (d₁ ≫ pullback.fst q (SSet.const X₁))))) =
          fst J Δ[0] ≫ (d₁ ≫ pullback.fst q (SSet.const X₁)) ≫ q := by
        rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right,
          uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv, Category.assoc]
      rw [h0, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
    rw [hid_edge, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
    congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let Wfib : SSet.Homotopy d₀'' d₁ :=
    { h := pullback.lift W.h (stdSimplex.isTerminalObj₀.from _) hWq
      h₀ := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]; exact W.h₀
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      h₁ := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]; exact W.h₁
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rel := by ext _ ⟨x, _⟩; exact x.property.elim }
  have hfib_reflects : ∀ (x : J _⦋0⦌),
      IsIso (homMk (homEdge Wfib x)) ↔ IsIso (homMk (homEdge W x)) := by
    intro x
    have hmap : SSet.yonedaEquiv.symm ((homEdge Wfib x).map (pullback.fst q (SSet.const X₁))).edge =
        SSet.yonedaEquiv.symm (homEdge W x).edge := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, homEdge_yoneda, Category.assoc]
      change lift (SSet.const x) (𝟙 Δ[1]) ≫ pullback.lift W.h _ hWq ≫ pullback.fst _ _ = _
      rw [pullback.lift_fst]
    constructor
    · intro h
      have h' := (mapHomotopyCategory (pullback.fst q (SSet.const X₁))).map_isIso (homMk (homEdge Wfib x))
      rw [← HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
      exact hmap ▸ (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).2 h'
    · intro h
      let : InnerFibration (pullback.snd q (SSet.const X₁ : (Δ[0] : SSet.{u}) ⟶ O)) :=
        (innerFibration_iff _).2 (innerFibrations.of_isPullback
          (IsPullback.of_hasPullback q (SSet.const X₁ : (Δ[0] : SSet.{u}) ⟶ O)) (mem_innerFibrations q))
      have hcoc : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge W x).edge) :=
        isCocartesianEdge_of_isIso_homMk q (homEdge W x)
      have hcoc' : IsCocartesianEdge (pullback.snd q (SSet.const X₁ : (Δ[0] : SSet.{u}) ⟶ O))
          (SSet.yonedaEquiv.symm (homEdge Wfib x).edge) :=
        isCocartesianEdge_of_isPullback
          (IsPullback.of_hasPullback q (SSet.const X₁ : (Δ[0] : SSet.{u}) ⟶ O)) _
          (by rw [SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, hmap]; exact hcoc)
      refine (isIso_homMk_iff_nonempty_invStruct _).2
        (nonempty_invStruct_of_isCocartesianEdge _ hcoc' ?_)
      have : IsIso (homMk ((homEdge Wfib x).map
          (pullback.snd q (SSet.const X₁ : (Δ[0] : SSet.{u}) ⟶ O)))) :=
        (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1 (by
          let v0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
          have h' : SSet.yonedaEquiv.symm ((homEdge Wfib x).map
                (pullback.snd q (SSet.const X₁ : (Δ[0] : SSet.{u}) ⟶ O))).edge =
              SSet.yonedaEquiv.symm (Edge.id v0).edge :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [h', HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff, HomotopyCategory.homMk_id]
          infer_instance)
      exact (isIso_homMk_iff_nonempty_invStruct _).1 this
  have hcomp_x : ∀ x : J _⦋0⦌,
      homMk (homEdge H₀'' x) ≫ homMk (homEdge W x) =
        homMk (homEdge V x) ≫ homMk (homEdge H₁ x) := by
    intro x
    have hev (a b : J ⟶ C) (H : SSet.Homotopy a b) :
        ((show Edge (functionSpaceVertexEquiv J C a) (functionSpaceVertexEquiv J C b) from
          (functorSimplicialSetEdgeEquiv a b).symm H).map (evalAtVertex x C)).edge =
          (homEdge H x).edge := by
      let eH : Edge (functionSpaceVertexEquiv J C a) (functionSpaceVertexEquiv J C b) :=
        (functorSimplicialSetEdgeEquiv a b).symm H
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, comp_evalAtVertex]
      exact congrArg (lift (SSet.const x) (𝟙 _) ≫ ·)
        (congrArg (fun H' ↦ H'.h) (Equiv.apply_symm_apply (functorSimplicialSetEdgeEquiv a b) H))
    have hW_eq : (w.map (evalAtVertex x C)).edge = (homEdge W x).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, comp_evalAtVertex]; rfl
    have hτw_d₂ : C.δ 2 (τw.map (evalAtVertex x C)).simplex = (homEdge H₀'' x).edge :=
      (τw.map (evalAtVertex x C)).d₂.trans (hev _ _ H₀'')
    have hτw_d₀ : C.δ 0 (τw.map (evalAtVertex x C)).simplex = (homEdge W x).edge :=
      (τw.map (evalAtVertex x C)).d₀.trans hW_eq
    have hτVH1_d₂ : C.δ 2 (τVH1.map (evalAtVertex x C)).simplex = (homEdge V x).edge :=
      (τVH1.map (evalAtVertex x C)).d₂.trans (hev _ _ V)
    have hτVH1_d₀ : C.δ 0 (τVH1.map (evalAtVertex x C)).simplex = (homEdge H₁ x).edge :=
      (τVH1.map (evalAtVertex x C)).d₀.trans (hev _ _ H₁)
    have hg_src : C.δ 1 (eVH1.map (evalAtVertex x C)).edge = c₀'.app (op ⦋0⦌) x := by
      have h12 : C.δ 1 (C.δ 2 (τw.map (evalAtVertex x C)).simplex) =
          C.δ 1 (C.δ 1 (τw.map (evalAtVertex x C)).simplex) :=
        congrFun (congrArg (fun m ↦ m.hom)
          (C.δ_comp_δ (n := 0) (i := 1) (j := 1) (by decide))) (τw.map (evalAtVertex x C)).simplex
      rw [← (τw.map (evalAtVertex x C)).d₁, ← h12, hτw_d₂]; exact (homEdge H₀'' x).src_eq
    have hg_tgt : C.δ 0 (eVH1.map (evalAtVertex x C)).edge =
        (d₁ ≫ pullback.fst q (SSet.const X₁)).app (op ⦋0⦌) x := by
      have h01 : C.δ 0 (C.δ 1 (τw.map (evalAtVertex x C)).simplex) =
          C.δ 0 (C.δ 0 (τw.map (evalAtVertex x C)).simplex) :=
        congrFun (congrArg (fun m ↦ m.hom)
          (C.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide))) (τw.map (evalAtVertex x C)).simplex
      rw [← (τw.map (evalAtVertex x C)).d₁, h01, hτw_d₀]; exact (homEdge W x).tgt_eq
    let g_x : Edge (c₀'.app (op ⦋0⦌) x) ((d₁ ≫ pullback.fst q (SSet.const X₁)).app (op ⦋0⦌) x) :=
      Edge.mk (eVH1.map (evalAtVertex x C)).edge hg_src hg_tgt
    have hτw_x : Edge.CompStruct (homEdge H₀'' x) (homEdge W x) g_x :=
      Edge.CompStruct.mk (τw.map (evalAtVertex x C)).simplex hτw_d₂ hτw_d₀ (τw.map (evalAtVertex x C)).d₁
    have hτVH1_x : Edge.CompStruct (homEdge V x) (homEdge H₁ x) g_x :=
      Edge.CompStruct.mk (τVH1.map (evalAtVertex x C)).simplex hτVH1_d₂ hτVH1_d₀ (τVH1.map (evalAtVertex x C)).d₁
    exact (HomotopyCategory.homMk_comp_homMk hτw_x).trans (HomotopyCategory.homMk_comp_homMk hτVH1_x).symm
  have hWfib_base : ∀ k : K _⦋0⦌,
      IsIso (homMk (homEdge Wfib ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k))) := by
    intro k
    let x := (simplicialRightConeDiagram.app K).app (op ⦋0⦌) k
    rw [hfib_reflects x]
    have hV_iso : IsIso (homMk (homEdge V x)) := hBaseV k
    have hV_coc : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge V x).edge) :=
      isCocartesianEdge_of_isIso_homMk q (homEdge V x)
    obtain ⟨g, ⟨τ₁⟩⟩ := exists_compStruct (homEdge V x) (homEdge H₁ x)
    have hgc : IsCocartesianEdge q (SSet.yonedaEquiv.symm g.edge) :=
      (isCocartesianEdge_iff_of_compStruct τ₁ hV_coc).1 (hH1coc x)
    have hcomp_eq : homMk (homEdge H₀'' x) ≫ homMk (homEdge W x) = homMk g :=
      (hcomp_x x).trans (HomotopyCategory.homMk_comp_homMk τ₁)
    obtain ⟨τ₂⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp_eq
    have hH0''coc : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge H₀'' x).edge) := by
      rw [homEdge_yoneda]; change IsCocartesianEdge q (lift (SSet.const x) (𝟙 Δ[1]) ≫ H₀'.h)
      rw [← homEdge_yoneda H₀' x]; exact hH0'coc x
    have hWc : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge W x).edge) :=
      (isCocartesianEdge_iff_of_compStruct τ₂ hH0''coc).2 hgc
    refine (isIso_homMk_iff_nonempty_invStruct _).2 (nonempty_invStruct_of_isCocartesianEdge _ hWc ?_)
    have hWq_x : SSet.yonedaEquiv.symm ((homEdge W x).map q).edge = SSet.const X₁ := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc, hWq,
        ← Category.assoc,
        show lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ stdSimplex.isTerminalObj₀.from (J ⊗ Δ[1]) =
          stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) from stdSimplex.isTerminalObj₀.hom_ext _ _,
        SSet.comp_const]
    have : IsIso (homMk ((homEdge W x).map q)) :=
      (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1
        (hWq_x.symm ▸ isEquivalenceEdge_const X₁)
    exact (isIso_homMk_iff_nonempty_invStruct _).1 this
  have hWfib_apex : IsIso (homMk (homEdge Wfib (simplicialRightConeVertex K))) ↔
      IsIso (homMk (homEdge V (simplicialRightConeVertex K))) := by
    let x := simplicialRightConeVertex K
    rw [hfib_reflects x]
    have h0_iso : IsIso (homMk (homEdge H₀'' x)) := by
      have hcoc : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge H₀'' x).edge) := by
        rw [homEdge_yoneda]; change IsCocartesianEdge q (lift (SSet.const x) (𝟙 Δ[1]) ≫ H₀'.h)
        rw [← homEdge_yoneda H₀' x]; exact hH0'coc x
      have heqO : SSet.yonedaEquiv.symm ((homEdge H₀'' x).map q).edge =
          SSet.const ((c₀' ≫ q).app (op ⦋0⦌) x) := by
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda]
        change (lift (SSet.const x) (𝟙 Δ[1]) ≫ H₀'.h) ≫ q = _
        rw [← homEdge_yoneda H₀' x]; exact hH0'ap
      refine (isIso_homMk_iff_nonempty_invStruct _).2 (nonempty_invStruct_of_isCocartesianEdge _ hcoc ?_)
      have : IsIso (homMk ((homEdge H₀'' x).map q)) :=
        (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1
          (heqO.symm ▸ isEquivalenceEdge_const _)
      exact (isIso_homMk_iff_nonempty_invStruct _).1 this
    have h1_iso : IsIso (homMk (homEdge H₁ x)) := by
      have hcoc := hH1coc x
      have heqO : SSet.yonedaEquiv.symm ((homEdge H₁ x).map q).edge =
          SSet.const ((c₁ ≫ q).app (op ⦋0⦌) x) := by
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]; exact hH1ap
      refine (isIso_homMk_iff_nonempty_invStruct _).2 (nonempty_invStruct_of_isCocartesianEdge _ hcoc ?_)
      have : IsIso (homMk ((homEdge H₁ x).map q)) :=
        (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1
          (heqO.symm ▸ isEquivalenceEdge_const _)
      exact (isIso_homMk_iff_nonempty_invStruct _).1 this
    have hcx := hcomp_x x
    constructor
    · intro hW
      have := h0_iso; have := h1_iso; have := hW
      have : IsIso (homMk (homEdge V x) ≫ homMk (homEdge H₁ x)) := hcx ▸ inferInstance
      exact IsIso.of_isIso_comp_right (homMk (homEdge V x)) (homMk (homEdge H₁ x))
    · intro hV
      have := h0_iso; have := h1_iso; have := hV
      have : IsIso (homMk (homEdge H₀'' x) ≫ homMk (homEdge W x)) := hcx.symm ▸ inferInstance
      exact IsIso.of_isIso_comp_left (homMk (homEdge H₀'' x)) (homMk (homEdge W x))
  rw [← hWfib_apex]
  exact isColimitDiagram_iff_isIso_apex_of_homotopy hd₀'' Wfib hWfib_base


end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
