module

public import HigherAlgebra.Operad.OperadFibration
public import HigherAlgebra.Operad.SemiInert
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationHelpers
-- Identify `overMappingSpaceHomEquiv` with `sectionSpaceHomEquiv` to use parameter naturality.
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherAlgebra.Operad.FinalObjects
import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MapsOver
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# Semi-inert edge helpers and basic definitions for HA 3.4.1.3

This helper module sets up the `HASpec`-compatible definitions (`KO`, `OPointed`, `e₀`, `e₁`,
`ePointed`, `AlgKO`, `IsPushforward`, `FiberPreservesInert`) and basic semi-inert / inert edge
lemmas, including the factorization of inert edges in `KO`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge comp_evalAtVertex edgeSource
  evalAtVertex fullSubcategory nerveEdge overMappingSpace overMappingSpaceHomEquiv
  overMappingSpaceVertexEquiv)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open LeanFormalizations.Quasicategories (IsFinal functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Module.OperadicModuleTildeAlgebras

noncomputable section

theorem overMappingSpaceHomEquiv_val_eq_uncurry {S : SSet.{u}} {P X : SSet.{u}}
    (g : P ⟶ S) (p : X ⟶ S) {T : SSet.{u}}
    (k : T ⟶ overMappingSpace (Over.mk g) (Over.mk p)) :
    uncurry (k ≫ pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint g)) =
      (overMappingSpaceHomEquiv (Over.mk g) (Over.mk p) T k).val := by
  rfl

theorem overMappingSpaceHomEquiv_naturality {S : SSet.{u}} (X Y : Over S)
    {K L : SSet.{u}} (a : K ⟶ L) (f : L ⟶ overMappingSpace X Y) :
    (overMappingSpaceHomEquiv X Y K (a ≫ f)).val =
      (X.left ◁ a) ≫ (overMappingSpaceHomEquiv X Y L f).val := by
  change uncurry ((a ≫ f) ≫ pullback.fst _ _) = (X.left ◁ a) ≫ uncurry (f ≫ pullback.fst _ _)
  rw [Category.assoc, uncurry_natural_left]

theorem prop_of_mapsOver {S P X : SSet.{u}} {g : P ⟶ S} {p : X ⟶ S}
    {Q : (P ⟶ X) → Prop} (y : (mapsOverSubcomplex g p Q : SSet.{u}) _⦋0⦌) :
    Q (overMappingSpaceVertexEquiv (Over.mk g) (Over.mk p) y.1).left :=
  (HigherToposTheory.mem_fullSubcategory_obj_zero _ y.1).1 y.2

/-! ### Semi-inert edges and basic inertness helpers -/

/-- The `HASpec` predicate for semi-inert edges of an ∞-operad, expressed directly on edges
`Δ[1] ⟶ X`. -/
def SemiInertEdgeMap {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  (∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
    e ≫ p = nerveEdge f ∧ FinitePointed.atMostOnePreimage f) ∧
  ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 2 ≫ σ = e →
    IsInertEdge p (stdSimplex.δ 0 ≫ σ) →
    (∃ (M N : FinitePointed.{u}) (g : M ⟶ N),
      (stdSimplex.δ 1 ≫ σ) ≫ p = nerveEdge g ∧ FinitePointed.IsInert g) →
    IsInertEdge p (stdSimplex.δ 1 ≫ σ)

/-- Equivalence between `SemiInertEdgeMap` and `HigherAlgebra.Operad.IsSemiInertEdge`. -/
theorem semiInertEdgeMap_iff_isSemiInertEdge {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {x y : X _⦋0⦌} (e : Edge x y) :
    SemiInertEdgeMap p (SSet.yonedaEquiv.symm e.edge) ↔ IsSemiInertEdge p e := by
  constructor
  · rintro ⟨⟨M, N, f, hf, hsemi⟩, hcomp⟩
    have hf' : p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f :=
      (symm_edge_comp_eq_nerveEdge_iff e f).1 hf
    refine ⟨?_, ?_⟩
    · rw [hf']
      simpa using hsemi
    · intro z g h τ hg hh
      let σ : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm τ.simplex
      have h2 : stdSimplex.δ 2 ≫ σ = SSet.yonedaEquiv.symm e.edge := by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂]
      have h0 : stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm g.edge := by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀]
      have h1 : stdSimplex.δ 1 ≫ σ = SSet.yonedaEquiv.symm h.edge := by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₁]
      rw [← h1]
      refine hcomp σ h2 (h0.symm ▸ hg) ?_
      let arr := ComposableArrows.arrowEquiv (p.app (op ⦋1⦌) h.edge)
      refine ⟨arr.left, arr.right, arr.hom, ?_, hh⟩
      rw [h1, symm_edge_comp_eq_nerveEdge_iff]
      exact (ComposableArrows.arrowEquiv.symm_apply_apply _).symm
  · rintro ⟨hsemi, hcomp⟩
    refine ⟨?_, ?_⟩
    · let arr := ComposableArrows.arrowEquiv (p.app (op ⦋1⦌) e.edge)
      refine ⟨arr.left, arr.right, arr.hom, ?_, hsemi⟩
      rw [symm_edge_comp_eq_nerveEdge_iff]
      exact (ComposableArrows.arrowEquiv.symm_apply_apply _).symm
    · intro σ h2 h0 ⟨M, N, g, hg, hgi⟩
      let z : X _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ 0 ≫ stdSimplex.δ 0 ≫ σ)
      let gEdge : Edge y z := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ σ))
        (by
          have h12 : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :
              (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ 0 ≫ stdSimplex.δ 2 :=
            (stdSimplex.δ_comp_δ (i := 0) (j := 1) (by decide)).symm
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h12, Category.assoc, h2,
            e.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp])
      let hEdge : Edge x z := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ σ))
        (by
          have h11 : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :
              (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ 1 ≫ stdSimplex.δ 2 :=
            (stdSimplex.δ_comp_δ (i := 1) (j := 1) (by decide)).symm
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h11, Category.assoc, h2,
            e.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
        (by
          have h01 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :
              (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
            (stdSimplex.δ_comp_δ (i := 0) (j := 0) (by decide)).symm
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h01, Category.assoc])
      have hgEdge : SSet.yonedaEquiv.symm gEdge.edge = stdSimplex.δ 0 ≫ σ :=
        Equiv.symm_apply_apply _ _
      have hhEdge : SSet.yonedaEquiv.symm hEdge.edge = stdSimplex.δ 1 ≫ σ :=
        Equiv.symm_apply_apply _ _
      let τ : Edge.CompStruct e gEdge hEdge :=
        Edge.CompStruct.mk (SSet.yonedaEquiv σ)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, h2, Equiv.apply_symm_apply])
          (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
      rw [← hhEdge]
      refine hcomp gEdge hEdge τ (hgEdge.symm ▸ h0) ?_
      have hg' : p.app (op ⦋1⦌) hEdge.edge = ComposableArrows.mk₁ g :=
        (symm_edge_comp_eq_nerveEdge_iff hEdge g).1 (hhEdge.symm ▸ hg)
      rw [hg']
      simpa using hgi

/-- Every equivalence edge in an ∞-operad is inert. -/
theorem isInertEdge_of_isEquivalenceEdge {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {e : (Δ[1] : SSet.{u}) ⟶ X}
    (he : IsEquivalenceEdge e) : IsInertEdge p e := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  obtain ⟨e', rfl⟩ : ∃ d, SSet.yonedaEquiv.symm (Edge.mk' d).edge = e :=
    SSet.yonedaEquiv.symm.surjective e
  have hiso : IsIso (HomotopyCategory.homMk (Edge.mk' e')) :=
    (isEquivalenceEdge_edge_iff (Edge.mk' e')).1 he
  obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (Edge.mk' e')).1 hiso
  refine ⟨?_, isCocartesianEdge_of_isIso_homMk p (Edge.mk' e')⟩
  have hmem := mem_inertEdges_of_invStruct ((Edge.mk' e').map p) ⟨I.map p⟩
  obtain ⟨M, N, f, hf, hfi⟩ := hmem
  exact ⟨M, N, f, by simpa only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] using hf, hfi⟩

/-- Constant edge equals `yonedaEquiv.symm (Edge.id x).edge`. -/
theorem const_eq_yonedaEquiv_symm_edgeId {X : SSet.{u}} (x : X _⦋0⦌) :
    (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) = SSet.yonedaEquiv.symm (Edge.id x).edge := by
  rw [← SSet.comp_const (f := stdSimplex.σ (0 : Fin 1)), ← SSet.yonedaEquiv_symm_zero]
  exact stdSimplex.σ_comp_yonedaEquiv_symm x 0

/-- Every constant edge in a quasicategory is an equivalence edge. -/
theorem isEquivalenceEdge_const {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    IsEquivalenceEdge (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) := by
  rw [const_eq_yonedaEquiv_symm_edgeId, isEquivalenceEdge_edge_iff, HomotopyCategory.homMk_id]
  infer_instance

/-- Every constant edge in an ∞-operad is inert. -/
theorem isInertEdge_const {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (x : X _⦋0⦌) :
    IsInertEdge p (SSet.const x) :=
  isInertEdge_of_isEquivalenceEdge (isEquivalenceEdge_const x)

/-- Inert edges are closed under composition in a 2-simplex. -/
theorem isInertEdge_of_simplex {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (h2 : IsInertEdge p (stdSimplex.δ 2 ≫ σ))
    (h0 : IsInertEdge p (stdSimplex.δ 0 ≫ σ)) :
    IsInertEdge p (stdSimplex.δ 1 ≫ σ) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  let x := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ σ)
  let y := SSet.yonedaEquiv (stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ σ)
  let z := SSet.yonedaEquiv (stdSimplex.δ 0 ≫ stdSimplex.δ 0 ≫ σ)
  let e2 : Edge x y := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp]) (by rw [← stdSimplex.yonedaEquiv_δ_comp])
  let e0 : Edge y z := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ σ))
    (by
      have h : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :
          (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ 0 ≫ stdSimplex.δ 2 :=
        (stdSimplex.δ_comp_δ (i := 0) (j := 1) (by decide)).symm
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp])
  let e1 : Edge x z := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ σ))
    (by
      have h : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :
          (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ 1 ≫ stdSimplex.δ 2 :=
        (stdSimplex.δ_comp_δ (i := 1) (j := 1) (by decide)).symm
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc])
    (by
      have h : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :
          (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
        (stdSimplex.δ_comp_δ (i := 0) (j := 0) (by decide)).symm
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc])
  have he2 : SSet.yonedaEquiv.symm e2.edge = stdSimplex.δ 2 ≫ σ := Equiv.symm_apply_apply _ _
  have he0 : SSet.yonedaEquiv.symm e0.edge = stdSimplex.δ 0 ≫ σ := Equiv.symm_apply_apply _ _
  have he1 : SSet.yonedaEquiv.symm e1.edge = stdSimplex.δ 1 ≫ σ := Equiv.symm_apply_apply _ _
  let τ : Edge.CompStruct e2 e0 e1 := Edge.CompStruct.mk (SSet.yonedaEquiv σ)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
  obtain ⟨M, N, f, hf, hfe, hfc⟩ := isInertEdge_iff.1 (he2.symm ▸ h2)
  obtain ⟨N', K, g, hg, hge, hgc⟩ := isInertEdge_iff.1 (he0.symm ▸ h0)
  obtain rfl : N' = N := by
    have h := hge.source.symm.trans hfe.target
    exact congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0) h
  rw [← he1, isInertEdge_iff]
  refine ⟨M, K, f ≫ g, ?_, hfe.comp τ hge, (isCocartesianEdge_iff_of_compStruct τ hfc).1 hgc⟩
  intro k
  obtain ⟨y', hy', hy'u⟩ := hg k
  cases y' with
  | none => exact absurd (g.map_point.symm.trans hy') (Option.some_ne_none k).symm
  | some j =>
    obtain ⟨x', hx', hx'u⟩ := hf j
    refine ⟨x', ?_, ?_⟩
    · change g.toFun (f.toFun x') = some k
      rw [hx', hy']
    · intro x'' hx''
      change g.toFun (f.toFun x'') = some k at hx''
      exact hx'u x'' (hy'u (f.toFun x'') hx'')

/-- Every edge between objects over `⟨0⟩` in an ∞-operad is an equivalence, hence inert. -/
theorem isInertEdge_of_over_zero {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {e : (Δ[1] : SSet.{u}) ⟶ X}
    (h1 : p.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e)) =
      ComposableArrows.mk₀ (FinitePointed.obj 0))
    (h0 : p.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e)) =
      ComposableArrows.mk₀ (FinitePointed.obj 0)) :
    IsInertEdge p e := by
  refine isInertEdge_of_isEquivalenceEdge ?_
  obtain ⟨d, rfl⟩ : ∃ d, SSet.yonedaEquiv.symm (Edge.mk' d).edge = e :=
    SSet.yonedaEquiv.symm.surjective e
  rw [isEquivalenceEdge_edge_iff]
  have hf1 : IsFinal X (X.δ 1 d) := hp.2.1.isFinal_of_over_zero (by
    simpa [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_const] using h1)
  have hf0 : IsFinal X (X.δ 0 d) := hp.2.1.isFinal_of_over_zero (by
    simpa [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_const] using h0)
  obtain ⟨t1⟩ := ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal _).2 hf1).isTerminal_homotopyCategory
  obtain ⟨t0⟩ := ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal _).2 hf0).isTerminal_homotopyCategory
  have heq : HomotopyCategory.homMk (Edge.mk' d) = (t1.uniqueUpToIso t0).hom :=
    t0.hom_ext _ _
  rw [heq]
  infer_instance

/-! ### Basic subcomplexes and `KO` inert edge factorization -/

section BasicDefs

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

/-- Standard vertex `0` of `Δ[1]`. -/
abbrev v0 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- Standard vertex `1` of `Δ[1]`. -/
abbrev v1 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

/-- The arrow quasicategory `Fun(Δ¹, O)`. -/
abbrev Arr (O : SSet.{u}) : SSet.{u} := (ihom (Δ[1] : SSet.{u})).obj O

/-- The full subcomplex `KO ⊆ Fun(Δ¹, O)` spanned by semi-inert edges. -/
def KO (r : O ⟶ FinitePointed.nerve.{u}) : (Arr O).Subcomplex :=
  fullSubcategory (Arr O) fun v ↦
    SemiInertEdgeMap r ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv v))

/-- The full subcomplex `OPointed ⊆ Fun(Δ¹, O)` spanned by edges with source over `⟨0⟩`. -/
def OPointed (r : O ⟶ FinitePointed.nerve.{u}) : (Arr O).Subcomplex :=
  fullSubcategory (Arr O) fun v ↦
    r.app (op ⦋0⦌) (edgeSource ((functionSpaceVertexEquiv Δ[1] O).symm
      (HomotopyCategory.objEquiv v))) = ComposableArrows.mk₀ (FinitePointed.obj 0)

/-- Source evaluation `e₀ : KO ⟶ O`. -/
def e₀ (r : O ⟶ FinitePointed.nerve.{u}) : (KO r : SSet.{u}) ⟶ O :=
  (KO r).ι ≫ evalAtVertex v0 O

/-- Target evaluation `e₁ : KO ⟶ O`. -/
def e₁ (r : O ⟶ FinitePointed.nerve.{u}) : (KO r : SSet.{u}) ⟶ O :=
  (KO r).ι ≫ evalAtVertex v1 O

/-- Target evaluation `ePointed : OPointed ⟶ O`. -/
def ePointed (r : O ⟶ FinitePointed.nerve.{u}) : (OPointed r : SSet.{u}) ⟶ O :=
  (OPointed r).ι ≫ evalAtVertex v1 O

instance quasicategory_KO (r : O ⟶ FinitePointed.nerve.{u}) : (KO r : SSet.{u}).Quasicategory :=
  have : (Arr O).Quasicategory := HigherToposTheory.functorSimplicialSet_quasicategory _ _
  HigherToposTheory.fullSubcategory_quasicategory _

/-- An edge of `KO` is inert if its images under both `e₀` and `e₁` are inert in `O`. -/
def IsInertEdgeKO (r : O ⟶ FinitePointed.nerve.{u})
    (u : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u})) : Prop :=
  IsInertEdge r (u ≫ e₀ r) ∧ IsInertEdge r (u ≫ e₁ r)

/-- The full subcomplex of `Fun_{/O}(KO, C)` spanned by functors preserving inert edges of `KO`. -/
def AlgKO (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) :
    (overMappingSpace (Over.mk (e₁ r)) (Over.mk q)).Subcomplex :=
  mapsOverSubcomplex (e₁ r) q fun f ↦
    ∀ u : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}), IsInertEdgeKO r u → IsInertEdge (q ≫ r) (u ≫ f)

/-- The universal property of the pushforward `(a₀)_*(a₁^* C)`. -/
def IsPushforward (K : SSet.{u}) (a₀ a₁ : K ⟶ O) (q : C ⟶ O)
    (P : SSet.{u}) (π : P ⟶ O) (ev : pullback π a₀ ⟶ C)
    (hev : ev ≫ q = pullback.snd π a₀ ≫ a₁) : Prop :=
  ∀ (Y : SSet.{u}) (f : Y ⟶ O),
    Function.Bijective
      (fun g : { g : Y ⟶ P // g ≫ π = f } ↦
        (⟨pullback.map f a₀ π a₀ g.1 (𝟙 K) (𝟙 O) (by simpa using g.2.symm) (by simp) ≫ ev, by
            rw [Category.assoc, hev, ← Category.assoc, pullback.lift_snd,
              Category.comp_id]⟩ :
          { F : pullback f a₀ ⟶ C // F ≫ q = pullback.snd f a₀ ≫ a₁ }))

/-- The `ModTilde` vertex predicate `fiberPreservesInert`. -/
def FiberPreservesInert (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (K : SSet.{u}) (a₀ a₁ : K ⟶ O)
    (P : SSet.{u}) (π : P ⟶ O) (ev : pullback π a₀ ⟶ C) (v : P _⦋0⦌) : Prop :=
  let vx : (Δ[0] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm v
  let fibMap : pullback (vx ≫ π) a₀ ⟶ pullback π a₀ :=
    pullback.map (vx ≫ π) a₀ π a₀ vx (𝟙 K) (𝟙 O) (by simp) (by simp)
  ∀ e : (Δ[1] : SSet.{u}) ⟶ pullback (vx ≫ π) a₀,
    IsInertEdge r (e ≫ pullback.snd _ _ ≫ a₀) →
    IsInertEdge r (e ≫ pullback.snd _ _ ≫ a₁) →
    IsInertEdge (q ≫ r) (e ≫ fibMap ≫ ev)

/-- The canonical isomorphism `K ⊗ Y ≅ pullback (fst O Y) a₀` for any `a₀ : K ⟶ O`. -/
def prodPullbackIso (K : SSet.{u}) (a₀ : K ⟶ O) (Y : SSet.{u}) :
    K ⊗ Y ≅ pullback (fst O Y) a₀ where
  hom := pullback.lift (lift (fst K Y ≫ a₀) (snd K Y)) (fst K Y) (by simp)
  inv := lift (pullback.snd (fst O Y) a₀) (pullback.fst (fst O Y) a₀ ≫ snd O Y)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [pullback.condition]
    · simp

omit [O.Quasicategory] in
@[simp]
theorem prodPullbackIso_hom_snd (K : SSet.{u}) (a₀ : K ⟶ O) (Y : SSet.{u}) :
    (prodPullbackIso K a₀ Y).hom ≫ pullback.snd (fst O Y) a₀ = fst K Y :=
  pullback.lift_snd _ _ _

/-- Coordinatewise monotone function `Fin 2 → Fin 3 → Fin 2` for factoring a square in `KO`. -/
private def factorCoord (a : Fin 2) (b : Fin 3) : Fin 2 :=
  if a = 0 then (if b = 2 then 1 else 0) else (if b = 0 then 0 else 1)

private theorem factorCoord_mono {a₁ a₂ : Fin 2} {b₁ b₂ : Fin 3} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    factorCoord a₁ b₁ ≤ factorCoord a₂ b₂ := by
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp_all [factorCoord]

/-- The monotone map `Δ[1] ⊗ Δ[2] ⟶ Δ[1] ⊗ Δ[1]` factoring a square `σ : Δ[1] ⊗ Δ[1] ⟶ O`
into the upper triangle (constant on `v0`) followed by the lower triangle (constant on `v1`). -/
private def factorSquareMap : (Δ[1] : SSet.{u}) ⊗ Δ[2] ⟶ Δ[1] ⊗ Δ[1] where
  app d := TypeCat.ofHom fun p ↦
    (p.1, stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun i ↦
          factorCoord (stdSimplex.asOrderHom p.1 i) (stdSimplex.asOrderHom p.2 i),
        fun _ _ h ↦ factorCoord_mono ((stdSimplex.asOrderHom p.1).monotone h)
          ((stdSimplex.asOrderHom p.2).monotone h)⟩))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p
    apply Prod.ext
    · rfl
    · apply stdSimplex.ext; intro i; rfl

private theorem factorSquareMap_δ1 :
    ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ factorSquareMap = 𝟙 (Δ[1] ⊗ Δ[1]) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply Prod.ext
  · rfl
  · apply stdSimplex.ext; intro i
    change factorCoord (stdSimplex.asOrderHom x.1 i)
      ((1 : Fin 3).succAbove (stdSimplex.asOrderHom x.2 i)) = stdSimplex.asOrderHom x.2 i
    generalize stdSimplex.asOrderHom x.1 i = a
    generalize stdSimplex.asOrderHom x.2 i = b
    fin_cases a <;> fin_cases b <;> decide

private theorem factorSquareMap_δ2_v0 :
    lift (SSet.const v0) (stdSimplex.δ (2 : Fin 3)) ≫ factorSquareMap =
      lift (SSet.const v0) (SSet.const v0) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply Prod.ext
  · apply stdSimplex.ext; intro i; rfl
  · apply stdSimplex.ext; intro i
    change factorCoord 0 ((2 : Fin 3).succAbove (stdSimplex.asOrderHom x i)) = 0
    generalize stdSimplex.asOrderHom x i = b
    fin_cases b <;> decide

private theorem factorSquareMap_δ2_v1 :
    lift (SSet.const v1) (stdSimplex.δ (2 : Fin 3)) ≫ factorSquareMap =
      lift (SSet.const v1) (𝟙 Δ[1]) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply Prod.ext
  · apply stdSimplex.ext; intro i; rfl
  · apply stdSimplex.ext; intro i
    change factorCoord 1 ((2 : Fin 3).succAbove (stdSimplex.asOrderHom x i)) =
      stdSimplex.asOrderHom x i
    generalize stdSimplex.asOrderHom x i = b
    fin_cases b <;> decide

private theorem factorSquareMap_δ0_v0 :
    lift (SSet.const v0) (stdSimplex.δ (0 : Fin 3)) ≫ factorSquareMap =
      lift (SSet.const v0) (𝟙 Δ[1]) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply Prod.ext
  · apply stdSimplex.ext; intro i; rfl
  · apply stdSimplex.ext; intro i
    change factorCoord 0 ((0 : Fin 3).succAbove (stdSimplex.asOrderHom x i)) =
      stdSimplex.asOrderHom x i
    generalize stdSimplex.asOrderHom x i = b
    fin_cases b <;> decide

private theorem factorSquareMap_δ0_v1 :
    lift (SSet.const v1) (stdSimplex.δ (0 : Fin 3)) ≫ factorSquareMap =
      lift (SSet.const v1) (SSet.const v1) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply Prod.ext
  · apply stdSimplex.ext; intro i; rfl
  · apply stdSimplex.ext; intro i
    change factorCoord 1 ((0 : Fin 3).succAbove (stdSimplex.asOrderHom x i)) = 1
    generalize stdSimplex.asOrderHom x i = b
    fin_cases b <;> decide

private def lowerCoord1 (a : Fin 3) : Fin 2 := if a = 2 then 1 else 0
private def lowerCoord2 (a : Fin 3) : Fin 2 := if a = 0 then 0 else 1

private theorem lowerCoord1_mono : Monotone lowerCoord1 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [lowerCoord1]

private theorem lowerCoord2_mono : Monotone lowerCoord2 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [lowerCoord2]

/-- Lower triangle `(0,0) → (0,1) → (1,1)` inside `Δ[1] ⊗ Δ[1]`. -/
private def lowerSquareTriangle : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] where
  app d := TypeCat.ofHom fun x ↦
    (stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun i ↦ lowerCoord1 (stdSimplex.asOrderHom x i),
        fun _ _ h ↦ lowerCoord1_mono ((stdSimplex.asOrderHom x).monotone h)⟩),
     stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun i ↦ lowerCoord2 (stdSimplex.asOrderHom x i),
        fun _ _ h ↦ lowerCoord2_mono ((stdSimplex.asOrderHom x).monotone h)⟩))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro x
    apply Prod.ext <;> (apply stdSimplex.ext; intro i; rfl)

private theorem δ2_lowerSquareTriangle :
    stdSimplex.δ (2 : Fin 3) ≫ lowerSquareTriangle =
      lift (SSet.const v0) (𝟙 (Δ[1] : SSet.{u})) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply Prod.ext
  · apply stdSimplex.ext; intro i
    change (if (2 : Fin 3).succAbove (stdSimplex.asOrderHom x i) = 2 then (1 : Fin 2) else 0) = 0
    generalize stdSimplex.asOrderHom x i = a; fin_cases a <;> decide
  · apply stdSimplex.ext; intro i
    change (if (2 : Fin 3).succAbove (stdSimplex.asOrderHom x i) = 0 then (0 : Fin 2) else 1) =
      stdSimplex.asOrderHom x i
    generalize stdSimplex.asOrderHom x i = a; fin_cases a <;> decide

private theorem δ0_lowerSquareTriangle :
    stdSimplex.δ (0 : Fin 3) ≫ lowerSquareTriangle =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const v1) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply Prod.ext
  · apply stdSimplex.ext; intro i
    change (if (0 : Fin 3).succAbove (stdSimplex.asOrderHom x i) = 2 then (1 : Fin 2) else 0) =
      stdSimplex.asOrderHom x i
    generalize stdSimplex.asOrderHom x i = a; fin_cases a <;> decide
  · apply stdSimplex.ext; intro i
    change (if (0 : Fin 3).succAbove (stdSimplex.asOrderHom x i) = 0 then (0 : Fin 2) else 1) = 1
    generalize stdSimplex.asOrderHom x i = a; fin_cases a <;> decide

private theorem δ1_lowerSquareTriangle :
    stdSimplex.δ (1 : Fin 3) ≫ lowerSquareTriangle =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply Prod.ext
  · apply stdSimplex.ext; intro i
    change (if (1 : Fin 3).succAbove (stdSimplex.asOrderHom x i) = 2 then (1 : Fin 2) else 0) =
      stdSimplex.asOrderHom x i
    generalize stdSimplex.asOrderHom x i = a; fin_cases a <;> decide
  · apply stdSimplex.ext; intro i
    change (if (1 : Fin 3).succAbove (stdSimplex.asOrderHom x i) = 0 then (0 : Fin 2) else 1) =
      stdSimplex.asOrderHom x i
    generalize stdSimplex.asOrderHom x i = a; fin_cases a <;> decide

/-- Given an inert edge `u : Δ[1] ⟶ KO r`, construct the 2-simplex `τ : Δ[2] ⟶ KO r` factoring `u`
as a vertical edge over `e₀` (constant at source, `u ≫ e₁` at target) followed by an edge over
`u ≫ e₀` with constant target. -/
theorem exists_factor_inertEdgeKO (u : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hu : IsInertEdgeKO r u) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ (KO r : SSet.{u}),
      stdSimplex.δ 1 ≫ τ = u ∧
      stdSimplex.δ 2 ≫ τ ≫ e₀ r = SSet.const (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ u ≫ e₀ r)) ∧
      stdSimplex.δ 2 ≫ τ ≫ e₁ r = u ≫ e₁ r ∧
      stdSimplex.δ 0 ≫ τ ≫ e₀ r = u ≫ e₀ r ∧
      stdSimplex.δ 0 ≫ τ ≫ e₁ r = SSet.const (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ u ≫ e₁ r)) := by
  let τRaw : (Δ[2] : SSet.{u}) ⟶ Arr O := curry (factorSquareMap ≫ uncurry (u ≫ (KO r).ι))
  have hmem : Subcomplex.range τRaw ≤ KO r := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ τRaw fun v ↦ ?_
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have hev : (functionSpaceVertexEquiv Δ[1] O).symm
        (τRaw.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) =
        lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
          factorSquareMap ≫ uncurry (u ≫ (KO r).ι) := by
      rw [HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app]
      dsimp only [τRaw]
      rw [uncurry_curry]
    change SemiInertEdgeMap r
      ((functionSpaceVertexEquiv Δ[1] O).symm (τRaw.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)))
    rw [hev]
    fin_cases j
    · -- Vertex 0 is `u(0) ∈ KO`
      dsimp only
      have h0 : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3))) ≫
          factorSquareMap = lift (𝟙 Δ[1]) (SSet.const v0) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply Prod.ext; · rfl
        apply stdSimplex.ext; intro i
        change factorCoord (stdSimplex.asOrderHom x i) 0 = 0
        generalize stdSimplex.asOrderHom x i = a; fin_cases a <;> decide
      change SemiInertEdgeMap r
        ((lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3))) ≫
          factorSquareMap) ≫ uncurry (u ≫ (KO r).ι))
      rw [h0]
      have hu0 := (HigherToposTheory.mem_fullSubcategory_obj_zero _
        ((u ≫ (KO r).ι).app (op ⦋0⦌) v0)).1 (u.app (op ⦋0⦌) v0).2
      have heq : (functionSpaceVertexEquiv Δ[1] O).symm ((u ≫ (KO r).ι).app (op ⦋0⦌) v0) =
          lift (𝟙 Δ[1]) (SSet.const v0) ≫ uncurry (u ≫ (KO r).ι) :=
        HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app (u ≫ (KO r).ι) v0
      rwa [← heq]
    · -- Vertex 1 is the diagonal `d = β ∘ u₀`, semi-inert by `isSemiInertEdge_iff_of_compStruct`
      dsimp only
      let diag : (Δ[1] : SSet.{u}) ⟶ O :=
        lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) ≫
          factorSquareMap ≫ uncurry (u ≫ (KO r).ι)
      have hdiag : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) ≫
          factorSquareMap = lift (𝟙 Δ[1]) (𝟙 Δ[1]) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply Prod.ext; · rfl
        apply stdSimplex.ext; intro i
        change factorCoord (stdSimplex.asOrderHom x i) 1 = stdSimplex.asOrderHom x i
        generalize stdSimplex.asOrderHom x i = a; fin_cases a <;> decide
      let σ : (Δ[2] : SSet.{u}) ⟶ O := lowerSquareTriangle ≫ uncurry (u ≫ (KO r).ι)
      have hσ2 : stdSimplex.δ 2 ≫ σ = u ≫ e₀ r := by
        change (stdSimplex.δ 2 ≫ lowerSquareTriangle) ≫ uncurry (u ≫ (KO r).ι) =
          (u ≫ (KO r).ι) ≫ evalAtVertex v0 O
        rw [comp_evalAtVertex, δ2_lowerSquareTriangle]
      have hσ0 : stdSimplex.δ 0 ≫ σ =
          (functionSpaceVertexEquiv Δ[1] O).symm ((u ≫ (KO r).ι).app (op ⦋0⦌) v1) := by
        rw [HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app]
        change (stdSimplex.δ 0 ≫ lowerSquareTriangle) ≫ uncurry (u ≫ (KO r).ι) = _
        rw [δ0_lowerSquareTriangle]
      have hσ1 : stdSimplex.δ 1 ≫ σ = diag := by
        change (stdSimplex.δ 1 ≫ lowerSquareTriangle) ≫ uncurry (u ≫ (KO r).ι) = _
        dsimp only [diag]
        rw [← Category.assoc, hdiag, δ1_lowerSquareTriangle]
      let x0 := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ σ)
      let x1 := SSet.yonedaEquiv (stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ σ)
      let x2 := SSet.yonedaEquiv (stdSimplex.δ 0 ≫ stdSimplex.δ 0 ≫ σ)
      let e2' : Edge x0 x1 := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp]) (by rw [← stdSimplex.yonedaEquiv_δ_comp])
      let e0' : Edge x1 x2 := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ σ))
        (by
          have h : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :
              (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ 0 ≫ stdSimplex.δ 2 :=
            (stdSimplex.δ_comp_δ (i := 0) (j := 1) (by decide)).symm
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp])
      let e1' : Edge x0 x2 := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ σ))
        (by
          have h : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :
              (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ 1 ≫ stdSimplex.δ 2 :=
            (stdSimplex.δ_comp_δ (i := 1) (j := 1) (by decide)).symm
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc])
        (by
          have h : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :
              (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
            (stdSimplex.δ_comp_δ (i := 0) (j := 0) (by decide)).symm
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc])
      have he2' : SSet.yonedaEquiv.symm e2'.edge = u ≫ e₀ r :=
        (Equiv.symm_apply_apply _ _).trans hσ2
      have he0' : SSet.yonedaEquiv.symm e0'.edge =
          (functionSpaceVertexEquiv Δ[1] O).symm ((u ≫ (KO r).ι).app (op ⦋0⦌) v1) :=
        (Equiv.symm_apply_apply _ _).trans hσ0
      have he1' : SSet.yonedaEquiv.symm e1'.edge = diag :=
        (Equiv.symm_apply_apply _ _).trans hσ1
      let comp : Edge.CompStruct e2' e0' e1' := Edge.CompStruct.mk (SSet.yonedaEquiv σ)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
      have hu1 : SemiInertEdgeMap r (SSet.yonedaEquiv.symm e0'.edge) := by
        rw [he0']
        exact (HigherToposTheory.mem_fullSubcategory_obj_zero _
          ((u ≫ (KO r).ι).app (op ⦋0⦌) v1)).1 (u.app (op ⦋0⦌) v1).2
      change SemiInertEdgeMap r diag
      rw [← he1', semiInertEdgeMap_iff_isSemiInertEdge]
      exact (isSemiInertEdge_iff_of_compStruct comp (he2'.symm ▸ hu.1)).1
        ((semiInertEdgeMap_iff_isSemiInertEdge e0').1 hu1)
    · -- Vertex 2 is `u(1) ∈ KO`
      dsimp only
      have h2 : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3))) ≫
          factorSquareMap = lift (𝟙 Δ[1]) (SSet.const v1) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply Prod.ext; · rfl
        apply stdSimplex.ext; intro i
        change factorCoord (stdSimplex.asOrderHom x i) 2 = 1
        generalize stdSimplex.asOrderHom x i = a; fin_cases a <;> decide
      change SemiInertEdgeMap r
        ((lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3))) ≫
          factorSquareMap) ≫ uncurry (u ≫ (KO r).ι))
      rw [h2]
      have hu1 := (HigherToposTheory.mem_fullSubcategory_obj_zero _
        ((u ≫ (KO r).ι).app (op ⦋0⦌) v1)).1 (u.app (op ⦋0⦌) v1).2
      have heq : (functionSpaceVertexEquiv Δ[1] O).symm ((u ≫ (KO r).ι).app (op ⦋0⦌) v1) =
          lift (𝟙 Δ[1]) (SSet.const v1) ≫ uncurry (u ≫ (KO r).ι) :=
        HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app (u ≫ (KO r).ι) v1
      rwa [← heq]
  refine ⟨Subcomplex.lift τRaw hmem, ?_, ?_, ?_, ?_, ?_⟩
  · apply (cancel_mono (KO r).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    apply uncurry_injective
    dsimp only [τRaw]
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, factorSquareMap_δ1, Category.id_comp]
  · change (stdSimplex.δ 2 ≫ Subcomplex.lift τRaw hmem ≫ (KO r).ι) ≫ evalAtVertex v0 O = _
    rw [Subcomplex.lift_ι, comp_evalAtVertex, uncurry_natural_left, uncurry_curry,
      ← Category.assoc, ← Category.assoc]
    have hl : lift (SSet.const v0) (𝟙 Δ[1]) ≫ (Δ[1] ◁ stdSimplex.δ 2) =
        lift (SSet.const v0) (stdSimplex.δ (2 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hl, factorSquareMap_δ2_v0]
    have hconst : lift (SSet.const v0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (SSet.const v0) =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ 1 ≫ lift (SSet.const v0) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hconst, Category.assoc, Category.assoc]
    have he0 : stdSimplex.δ 1 ≫ lift (SSet.const v0) (𝟙 Δ[1]) ≫ uncurry (u ≫ (KO r).ι) =
        stdSimplex.δ 1 ≫ u ≫ e₀ r := by
      change _ = stdSimplex.δ 1 ≫ (u ≫ (KO r).ι) ≫ evalAtVertex v0 O
      rw [comp_evalAtVertex]
    rw [he0, ← SSet.yonedaEquiv.symm_apply_apply (stdSimplex.δ 1 ≫ u ≫ e₀ r),
      SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.yonedaEquiv_const]
  · change (stdSimplex.δ 2 ≫ Subcomplex.lift τRaw hmem ≫ (KO r).ι) ≫ evalAtVertex v1 O =
      (u ≫ (KO r).ι) ≫ evalAtVertex v1 O
    rw [Subcomplex.lift_ι, comp_evalAtVertex, comp_evalAtVertex,
      uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
    have hl : lift (SSet.const v1) (𝟙 Δ[1]) ≫ (Δ[1] ◁ stdSimplex.δ 2) =
        lift (SSet.const v1) (stdSimplex.δ (2 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hl, factorSquareMap_δ2_v1]
  · change (stdSimplex.δ 0 ≫ Subcomplex.lift τRaw hmem ≫ (KO r).ι) ≫ evalAtVertex v0 O =
      (u ≫ (KO r).ι) ≫ evalAtVertex v0 O
    rw [Subcomplex.lift_ι, comp_evalAtVertex, comp_evalAtVertex,
      uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
    have hl : lift (SSet.const v0) (𝟙 Δ[1]) ≫ (Δ[1] ◁ stdSimplex.δ 0) =
        lift (SSet.const v0) (stdSimplex.δ (0 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hl, factorSquareMap_δ0_v0]
  · change (stdSimplex.δ 0 ≫ Subcomplex.lift τRaw hmem ≫ (KO r).ι) ≫ evalAtVertex v1 O = _
    rw [Subcomplex.lift_ι, comp_evalAtVertex, uncurry_natural_left, uncurry_curry,
      ← Category.assoc, ← Category.assoc]
    have hl : lift (SSet.const v1) (𝟙 Δ[1]) ≫ (Δ[1] ◁ stdSimplex.δ 0) =
        lift (SSet.const v1) (stdSimplex.δ (0 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hl, factorSquareMap_δ0_v1]
    have hconst : lift (SSet.const v1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (SSet.const v1) =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ 0 ≫ lift (SSet.const v1) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hconst, Category.assoc, Category.assoc]
    have he1 : stdSimplex.δ 0 ≫ lift (SSet.const v1) (𝟙 Δ[1]) ≫ uncurry (u ≫ (KO r).ι) =
        stdSimplex.δ 0 ≫ u ≫ e₁ r := by
      change _ = stdSimplex.δ 0 ≫ (u ≫ (KO r).ι) ≫ evalAtVertex v1 O
      rw [comp_evalAtVertex]
    rw [he1, ← SSet.yonedaEquiv.symm_apply_apply (stdSimplex.δ 0 ≫ u ≫ e₁ r),
      SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.yonedaEquiv_const]

end BasicDefs

end

end HigherAlgebra.Module.OperadicModuleTildeAlgebras
