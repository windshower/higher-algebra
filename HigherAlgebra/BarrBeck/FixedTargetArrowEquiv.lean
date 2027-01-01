module

public import HigherAlgebra.BarrBeck.SimplicialMonoidAction
public import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherAlgebra.Quasicategory.MappingSpacePullback
import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.RelativeNerveCocartesian
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter6.CartesianSectionColimitComparison
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.RightFibrationEdgeInverses
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality

/-!
# Fixed-target arrow equivalence fibers and relative nerve arrows

This module establishes two technical ingredients used to analyze the fiber of the
endomorphism operad over `[1]`:
1. In any quasicategory `M`, the full subcomplex `fixedTargetArrowEq G` of
   `fixedTargetArrowFiber (SSet.const G)` spanned by equivalence edges into `G` has every
   vertex final, hence is a contractible Kan complex.
2. For any diagram `F : C ⥤ SSet`, morphism `u : a ⟶ b`, and `y₀ : (F.obj b) _⦋0⦌`, the
   simplicial set `RelNerveArrowTo F u y₀` of sections of `relativeNerveProjection F` over
   `nerveEdge u` ending at `y₀` is strictly isomorphic to
   `pullback (F.map u) (fixedTargetSource (SSet.const y₀))`.
-/

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge
  arrowEndpoint_eq_evalAtVertex categoricalEquivalences_overcategoryToFixedTargetArrowFiber
  fatOvercategoryFixedTargetIso fatOvercategoryFixedTargetIso_hom_source
  fixedTargetArrowFiber fixedTargetSource fullSubcategory ihom_map_comp_evalAtVertex
  isFinal_of_nonempty_iso isFinal_overcategoryVertex_id
  isRightFibration_fatOvercategoryProjection nerveEdge nerveVertex
  overcategoryToFixedTargetArrowFiber overcategoryVertex
  relativeNerve relativeNerveFiberInclusion relativeNerveProjection
  simplicialOvercategory)
open HigherToposTheory.ZeroToposDisjointCoproducts (isFinal_iff_of_categoricalEquivalences)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint curry_arrowEndpoint
   functionSpaceDiagramPoint isFinal_iff_rlp_monomorphisms_rightMappingSpace
   leftCylinderEndpoint rightMappingSpace rightMappingSpaceMap rightMappingSpace_kanComplex)
open scoped Simplicial

universe u

public section

namespace HigherAlgebra.BarrBeck

noncomputable section

/-! ### Contractible quasicategories whose objects are all final -/

/-- A quasicategory in which every vertex is final is a Kan complex. -/
theorem kanComplex_of_forall_isFinal {K : SSet.{u}} [K.Quasicategory]
    (h : ∀ x : K _⦋0⦌, IsFinal K x) : K.KanComplex := by
  refine (HigherToposTheory.kanComplex_iff_quasicategory_and_homotopyGroupoid K).2
    ⟨inferInstance, ⟨fun {X Y} f ↦ ?_⟩⟩
  induction X using SSet.HomotopyCategory.rec with
  | mk x =>
    induction Y using SSet.HomotopyCategory.rec with
    | mk y =>
      obtain ⟨tx⟩ := ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal x).2
        (h x)).isTerminal_homotopyCategory
      obtain ⟨ty⟩ := ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal y).2
        (h y)).isTerminal_homotopyCategory
      rw [ty.hom_ext f (tx.uniqueUpToIso ty).hom]
      infer_instance

/-- If every vertex of a quasicategory `K` is final, then any point `SSet.const x : Δ[0] ⟶ K`
is a categorical equivalence. -/
theorem categoricalEquivalences_const_of_forall_isFinal {K : SSet.{u}} [K.Quasicategory]
    (h : ∀ x : K _⦋0⦌, IsFinal K x) (x : K _⦋0⦌) :
    SSet.categoricalEquivalences (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) := by
  have : (Δ[0] : SSet.{u}).Quasicategory := inferInstance
  refine (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)).2 ⟨?_, ?_⟩
  · constructor
    intro Y
    induction Y using SSet.HomotopyCategory.rec with
    | mk y =>
      let z : K _⦋0⦌ := (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)
      obtain ⟨tz⟩ := ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal z).2
        (h z)).isTerminal_homotopyCategory
      obtain ⟨ty⟩ := ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal y).2
        (h y)).isTerminal_homotopyCategory
      exact ⟨HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0), ⟨tz.uniqueUpToIso ty⟩⟩
  · intro a b
    have := rightMappingSpace_kanComplex a b
    have := rightMappingSpace_kanComplex ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ K).app (op ⦋0⦌) a)
      ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ K).app (op ⦋0⦌) b)
    have hK0 : (MorphismProperty.monomorphisms SSet.{u}).rlp
        (terminal.from (rightMappingSpace a b)) := by
      obtain ⟨hT⟩ := HigherAlgebra.Quasicategory.nonempty_isTerminal_rightMappingSpace_point a b
      have : IsIso (terminal.from (rightMappingSpace a b)) :=
        isIso_of_isTerminal hT terminalIsTerminal _
      exact MorphismProperty.of_isIso _ _
    have hKx : (MorphismProperty.monomorphisms SSet.{u}).rlp
        (terminal.from (rightMappingSpace ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ K).app (op ⦋0⦌) a)
          ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ K).app (op ⦋0⦌) b))) :=
      (isFinal_iff_rlp_monomorphisms_rightMappingSpace _).1 (h _) _
    have : (⊤_ SSet.{u}).KanComplex := by
      have := LeanFormalizations.Quasicategories.kanComplex_standardPoint.{u}
      exact HigherToposTheory.CartesianSectionComparison.kanComplex_of_iso
        (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).symm
    have h1 := LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms
      (terminal.from (rightMappingSpace a b)) hK0
    have h2 := LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms
      (terminal.from (rightMappingSpace ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ K).app (op ⦋0⦌) a)
        ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ K).app (op ⦋0⦌) b))) hKx
    have h1' : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (terminal.from (rightMappingSpace a b))) :=
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h1
    have h2' : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (terminal.from (rightMappingSpace ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ K).app (op ⦋0⦌) a)
          ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ K).app (op ⦋0⦌) b)))) :=
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h2
    have hcomp : rightMappingSpaceMap (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) a b ≫
        terminal.from _ = terminal.from _ := terminal.hom_ext _ _
    have hmap := congrArg LeanFormalizations.Quasicategories.toKanHomotopyCategory.map hcomp
    rw [CategoryTheory.Functor.map_comp] at hmap
    have : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (rightMappingSpaceMap (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) a b)) :=
      (isIso_comp_right_iff _ _).1 (hmap.symm ▸ h1')
    exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      inferInstance

/-! ### Fixed-target arrow fibers and equivalence subcomplexes -/

/-- The underlying edge in `M` of a vertex of `fixedTargetArrowFiber (SSet.const G)`. -/
@[expose] def fixedTargetArrowEdge {M : SSet.{u}} (G : M _⦋0⦌)
    (v : (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ M :=
  (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) M).symm
    ((pullback.fst (arrowEndpoint M 1) (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)).app (op ⦋0⦌) v)

/-- Evaluation of `arrowEndpoint M i` on `functionSpaceVertexEquiv Δ[1] M e`. -/
theorem arrowEndpoint_app_functionSpaceVertexEquiv {M : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ M)
    (i : Fin 2) :
    (arrowEndpoint M i).app (op ⦋0⦌) (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) M e) =
      e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
  have h1 : (SSet.const (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) M e) :
        (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj M) ≫ arrowEndpoint M i =
      SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
    have hcur : (SSet.const (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) M e) :
        (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj M) = curry (fst Δ[1] Δ[0] ≫ e) := by
      apply uncurry_injective
      rw [uncurry_curry]
      simpa [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero] using
        LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint e Δ[0]
    rw [hcur, curry_arrowEndpoint i (fst Δ[1] Δ[0] ≫ e), ← Category.assoc]
    change (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[0] : SSet.{u})) ≫ fst Δ[1] Δ[0]) ≫ e = _
    rw [CartesianMonoidalCategory.lift_fst, SSet.const_comp]
  have h2 := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ M ↦ SSet.yonedaEquiv f) h1
  simpa [SSet.const_comp, SSet.yonedaEquiv_const] using h2

/-- Construct a vertex of `fixedTargetArrowFiber (SSet.const G)` from an edge `e : Δ[1] ⟶ M`
with target `G`. -/
def fixedTargetArrowVertex {M : SSet.{u}} {G : M _⦋0⦌} (e : (Δ[1] : SSet.{u}) ⟶ M)
    (he : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = G) :
    (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌ :=
  (pullback.lift (SSet.const (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) M e)) (𝟙 Δ[0]) (by
    rw [SSet.const_comp, Category.id_comp, arrowEndpoint_app_functionSpaceVertexEquiv, he])).app
      (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)

theorem fixedTargetArrowEdge_vertex {M : SSet.{u}} {G : M _⦋0⦌} (e : (Δ[1] : SSet.{u}) ⟶ M)
    (he : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = G) :
    fixedTargetArrowEdge G (fixedTargetArrowVertex e he) = e := by
  dsimp only [fixedTargetArrowEdge, fixedTargetArrowVertex]
  have hw : (SSet.const (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) M e) :
        (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj M) ≫ arrowEndpoint M 1 =
      𝟙 Δ[0] ≫ SSet.const G := by
    rw [SSet.const_comp, Category.id_comp, arrowEndpoint_app_functionSpaceVertexEquiv, he]
  have h1 := ConcreteCategory.congr_hom (congr_app
    (pullback.lift_fst (SSet.const (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) M e)) (𝟙 Δ[0]) hw)
    (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  have h2 : (pullback.fst (arrowEndpoint M 1) (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)).app (op ⦋0⦌)
      ((pullback.lift (SSet.const (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) M e)) (𝟙 Δ[0])
        hw).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      functionSpaceVertexEquiv (Δ[1] : SSet.{u}) M e :=
    h1.trans (by simp)
  rw [h2, Equiv.symm_apply_apply]

/-- The full subcomplex of `fixedTargetArrowFiber (SSet.const G)` spanned by equivalence edges
into `G`. -/
abbrev fixedTargetArrowEq {M : SSet.{u}} (G : M _⦋0⦌) :
    (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)).Subcomplex :=
  fullSubcategory (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M))
    fun x ↦ IsEquivalenceEdge (fixedTargetArrowEdge G (HomotopyCategory.objEquiv x))

theorem isRightFibration_fixedTargetSource {M : SSet.{u}} [M.Quasicategory] (G : M _⦋0⦌) :
    HigherToposTheory.IsRightFibration
      (fixedTargetSource (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)) := by
  let e := fatOvercategoryFixedTargetIso (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)
  have hrf := isRightFibration_fatOvercategoryProjection (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)
  have hw : e.inv ≫ HigherToposTheory.fatOvercategoryProjection (SSet.const G) =
      fixedTargetSource (SSet.const G) := by
    rw [← fatOvercategoryFixedTargetIso_hom_source (SSet.const G), Iso.inv_hom_id_assoc]
  rw [← hw]
  exact (HigherToposTheory.isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.comp_mem _ _
      (MorphismProperty.of_isIso _ _)
      ((HigherToposTheory.isRightFibration_iff_rightFibrations _).1 hrf))

theorem quasicategory_fixedTargetArrowFiber {M : SSet.{u}} [M.Quasicategory] (G : M _⦋0⦌) :
    (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)).Quasicategory := by
  have := HigherToposTheory.quasicategory_fatOvercategory (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)
  exact quasicategory_of_iso (fatOvercategoryFixedTargetIso (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)).symm

/-- The maximum map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` sending `(i, j)` to `i ⊔ j`. -/
def maxSquare : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app d := ↾fun p ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      { toFun := fun k ↦ (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) Δ[1]).app d p)).toOrderHom k ⊔
          (stdSimplex.objEquiv ((snd (Δ[1] : SSet.{u}) Δ[1]).app d p)).toOrderHom k
        monotone' := fun _ _ h ↦ sup_le_sup
          ((stdSimplex.objEquiv _).toOrderHom.monotone h)
          ((stdSimplex.objEquiv _).toOrderHom.monotone h) })
  naturality d₁ d₂ θ := by
    apply ConcreteCategory.hom_ext
    intro p
    apply stdSimplex.objEquiv.injective
    ext k : 3
    rfl

theorem fixedTargetArrowEdge_target {M : SSet.{u}} (G : M _⦋0⦌)
    (v : (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌) :
    (fixedTargetArrowEdge G v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = G := by
  have hv := ConcreteCategory.congr_hom
    (congr_app (pullback.condition (f := arrowEndpoint M 1)
      (g := (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M))) (op ⦋0⦌)) v
  have h1 : (arrowEndpoint M 1).app (op ⦋0⦌)
      ((pullback.fst (arrowEndpoint M 1) (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)).app (op ⦋0⦌) v) =
      G := by simpa using hv
  have h2 := arrowEndpoint_app_functionSpaceVertexEquiv (fixedTargetArrowEdge G v) 1
  dsimp only [fixedTargetArrowEdge] at h2
  rw [Equiv.apply_symm_apply] at h2
  exact h2.symm.trans h1

theorem fixedTargetArrowEdge_target_comp {M : SSet.{u}} (K : SSet.{u}) (G : M _⦋0⦌)
    (v : (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌) :
    (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : K ⟶ Δ[1]) ≫
      fixedTargetArrowEdge G v = SSet.const G := by
  rw [SSet.const_comp, fixedTargetArrowEdge_target]

/-- The identity arrow vertex `id_G` in `fixedTargetArrowFiber (SSet.const G)`. -/
def fixedTargetArrowId {M : SSet.{u}} (G : M _⦋0⦌) :
    (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌ :=
  fixedTargetArrowVertex (G := G) (SSet.const G : (Δ[1] : SSet.{u}) ⟶ M) (by simp)

/-- For any vertex `v` of `fixedTargetArrowFiber (SSet.const G)`, the `max` square defines an edge
from `v` to `fixedTargetArrowId G` whose `fixedTargetSource` image is `fixedTargetArrowEdge G v`. -/
def fixedTargetArrowToId {M : SSet.{u}} (G : M _⦋0⦌)
    (v : (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M) :=
  pullback.lift (curry (maxSquare ≫ fixedTargetArrowEdge G v))
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [curry_arrowEndpoint 1 (maxSquare ≫ fixedTargetArrowEdge G v), ← Category.assoc]
      have hmax : leftCylinderEndpoint (1 : Fin 2) (Δ[1] : SSet.{u}) ≫ maxSquare =
          SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
        apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro s
        apply stdSimplex.objEquiv.injective; ext k : 3
        exact top_sup_eq ((stdSimplex.objEquiv s).toOrderHom k)
      rw [hmax, fixedTargetArrowEdge_target_comp, SSet.comp_const])

private theorem maxSquare_app {d : SimplexCategory}
    (p : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj (op d)) (k : Fin (d.len + 1)) :
    (stdSimplex.objEquiv (maxSquare.app (op d) p)).toOrderHom k =
      (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) Δ[1]).app (op d) p)).toOrderHom k ⊔
      (stdSimplex.objEquiv ((snd (Δ[1] : SSet.{u}) Δ[1]).app (op d) p)).toOrderHom k :=
  congrArg (fun f : d ⟶ ⦋1⦌ ↦ f.toOrderHom k) (Equiv.apply_symm_apply stdSimplex.objEquiv _)

theorem fixedTargetArrowToId_src {M : SSet.{u}} (G : M _⦋0⦌)
    (v : (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ fixedTargetArrowToId G v = SSet.const v := by
  apply pullback.hom_ext
  · rw [Category.assoc, fixedTargetArrowToId, pullback.lift_fst, SSet.const_comp]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hmax : ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)) ≫ maxSquare = fst Δ[1] Δ[0] := by
      apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro p
      apply stdSimplex.objEquiv.injective; ext k : 3
      change (stdSimplex.objEquiv (maxSquare.app (op d) _)).toOrderHom k = _
      rw [maxSquare_app]
      have h1 : (fst (Δ[1] : SSet.{u}) Δ[1]).app (op d)
          (((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)).app (op d) p) =
          (fst (Δ[1] : SSet.{u}) Δ[0]).app (op d) p :=
        ConcreteCategory.congr_hom (congr_app (CartesianMonoidalCategory.whiskerLeft_fst
          (Δ[1] : SSet.{u}) (stdSimplex.δ (1 : Fin 2))) (op d)) p
      have h2 : (snd (Δ[1] : SSet.{u}) Δ[1]).app (op d)
          (((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)).app (op d) p) =
          (stdSimplex.δ (1 : Fin 2)).app (op d) ((snd (Δ[1] : SSet.{u}) Δ[0]).app (op d) p) :=
        ConcreteCategory.congr_hom (congr_app (CartesianMonoidalCategory.whiskerLeft_snd
          (Δ[1] : SSet.{u}) (stdSimplex.δ (1 : Fin 2))) (op d)) p
      erw [h1, h2]
      have h0 : (stdSimplex.objEquiv ((stdSimplex.δ (1 : Fin 2)).app (op d)
          ((snd (Δ[1] : SSet.{u}) Δ[0]).app (op d) p))).toOrderHom k = 0 := by
        change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
          ((stdSimplex.objEquiv ((snd (Δ[1] : SSet.{u}) Δ[0]).app (op d) p)).toOrderHom k) = 0
        have hk0 : (stdSimplex.objEquiv ((snd (Δ[1] : SSet.{u}) Δ[0]).app (op d) p)).toOrderHom k =
            (0 : Fin 1) := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.1
              ((stdSimplex.objEquiv ((snd (Δ[1] : SSet.{u}) Δ[0]).app (op d) p)).toOrderHom k).isLt))
        rw [hk0]; rfl
      rw [h0]
      exact sup_bot_eq _
    rw [← Category.assoc, hmax]
    dsimp only [fixedTargetArrowEdge]
    have hfv := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
      ((functionSpaceVertexEquiv Δ[1] M).symm
        ((pullback.fst (arrowEndpoint M 1) (SSet.const G)).app (op ⦋0⦌) v)) Δ[0]
    simpa [Equiv.apply_symm_apply, functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero] using hfv.symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem fixedTargetArrowToId_tgt {M : SSet.{u}} (G : M _⦋0⦌)
    (v : (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ fixedTargetArrowToId G v = SSet.const (fixedTargetArrowId G) := by
  apply pullback.hom_ext
  · rw [Category.assoc, fixedTargetArrowToId, pullback.lift_fst, SSet.const_comp]
    have hid : (pullback.fst (arrowEndpoint M 1) (SSet.const G)).app (op ⦋0⦌)
        (fixedTargetArrowId G) = functionSpaceVertexEquiv Δ[1] M (SSet.const G) := by
      have := fixedTargetArrowEdge_vertex (G := G) (SSet.const G : (Δ[1] : SSet.{u}) ⟶ M) (by simp)
      exact (Equiv.symm_apply_eq _).1 this
    rw [hid]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hmax : ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)) ≫ maxSquare =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro p
      apply stdSimplex.objEquiv.injective; ext k : 3
      change (stdSimplex.objEquiv (maxSquare.app (op d) _)).toOrderHom k = _
      rw [maxSquare_app]
      have h2 : (snd (Δ[1] : SSet.{u}) Δ[1]).app (op d)
          (((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)).app (op d) p) =
          (stdSimplex.δ (0 : Fin 2)).app (op d) ((snd (Δ[1] : SSet.{u}) Δ[0]).app (op d) p) :=
        ConcreteCategory.congr_hom (congr_app (CartesianMonoidalCategory.whiskerLeft_snd
          (Δ[1] : SSet.{u}) (stdSimplex.δ (0 : Fin 2))) (op d)) p
      erw [h2]
      have h1 : (stdSimplex.objEquiv ((stdSimplex.δ (0 : Fin 2)).app (op d)
          ((snd (Δ[1] : SSet.{u}) Δ[0]).app (op d) p))).toOrderHom k = 1 := by
        change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
          ((stdSimplex.objEquiv ((snd (Δ[1] : SSet.{u}) Δ[0]).app (op d) p)).toOrderHom k) = 1
        have hk0 : (stdSimplex.objEquiv ((snd (Δ[1] : SSet.{u}) Δ[0]).app (op d) p)).toOrderHom k =
            (0 : Fin 1) := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.1
              ((stdSimplex.objEquiv ((snd (Δ[1] : SSet.{u}) Δ[0]).app (op d) p)).toOrderHom k).isLt))
        rw [hk0]; rfl
      have hr : (stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app
          (op d) p)).toOrderHom k = 1 := rfl
      rw [h1, hr]
      exact sup_top_eq _
    rw [← Category.assoc, hmax, fixedTargetArrowEdge_target_comp]
    have hfv := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
      (SSet.const G : (Δ[1] : SSet.{u}) ⟶ M) Δ[0]
    simpa [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using hfv.symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem fixedTargetArrowToId_source {M : SSet.{u}} (G : M _⦋0⦌)
    (v : (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌) :
    fixedTargetArrowToId G v ≫ fixedTargetSource (SSet.const G) = fixedTargetArrowEdge G v := by
  change fixedTargetArrowToId G v ≫ pullback.fst (arrowEndpoint M 1) (SSet.const G) ≫
    arrowEndpoint M 0 = fixedTargetArrowEdge G v
  rw [← Category.assoc, fixedTargetArrowToId, pullback.lift_fst,
    curry_arrowEndpoint 0 (maxSquare ≫ fixedTargetArrowEdge G v), ← Category.assoc]
  have hmax : leftCylinderEndpoint (0 : Fin 2) (Δ[1] : SSet.{u}) ≫ maxSquare =
      𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro s
    apply stdSimplex.objEquiv.injective; ext k : 3
    exact bot_sup_eq ((stdSimplex.objEquiv s).toOrderHom k)
  rw [hmax, Category.id_comp]

/-- `fixedTargetArrowId G` is final in `fixedTargetArrowFiber (SSet.const G)`. -/
theorem isFinal_fixedTargetArrowId {M : SSet.{u}} [M.Quasicategory] (G : M _⦋0⦌) :
    IsFinal (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M))
      (fixedTargetArrowId G) := by
  have : (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)).Quasicategory :=
    HigherToposTheory.quasicategory_simplicialOvercategory _
  have : (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)).Quasicategory :=
    quasicategory_fixedTargetArrowFiber G
  have heq := categoricalEquivalences_overcategoryToFixedTargetArrowFiber
    (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)
  let v₀ := (overcategoryToFixedTargetArrowFiber (SSet.const G)).app (op ⦋0⦌)
    (overcategoryVertex (SSet.Edge.id G))
  have hv₀ : IsFinal (fixedTargetArrowFiber (SSet.const G)) v₀ :=
    (isFinal_iff_of_categoricalEquivalences heq _).1 (isFinal_overcategoryVertex_id G)
  obtain ⟨tv₀⟩ := ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal v₀).2
    hv₀).isTerminal_homotopyCategory
  let γ_edge : (fixedTargetArrowFiber (SSet.const G)).Edge v₀ (fixedTargetArrowId G) :=
    SSet.Edge.mk (SSet.yonedaEquiv (fixedTargetArrowToId G v₀))
      (by
        change (fixedTargetArrowFiber (SSet.const G)).δ (1 : Fin 2)
          (SSet.yonedaEquiv (fixedTargetArrowToId G v₀)) = v₀
        rw [← stdSimplex.yonedaEquiv_δ_comp, fixedTargetArrowToId_src, SSet.yonedaEquiv_const])
      (by
        change (fixedTargetArrowFiber (SSet.const G)).δ (0 : Fin 2)
          (SSet.yonedaEquiv (fixedTargetArrowToId G v₀)) = fixedTargetArrowId G
        rw [← stdSimplex.yonedaEquiv_δ_comp, fixedTargetArrowToId_tgt, SSet.yonedaEquiv_const])
  let β_hom : HomotopyCategory.mk (fixedTargetArrowId G) ⟶ HomotopyCategory.mk v₀ :=
    tv₀.from (HomotopyCategory.mk (fixedTargetArrowId G))
  obtain ⟨β_edge, hβ_edge⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom β_hom
  have hsrc_id : (fixedTargetSource (SSet.const G)).app (op ⦋0⦌) (fixedTargetArrowId G) = G := by
    have h1 := congrArg ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
        (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ ·)
      (fixedTargetArrowToId_source G (fixedTargetArrowId G))
    have hδ1 : stdSimplex.δ (1 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :=
      stdSimplex.δ_one_eq_const
    have hedge : fixedTargetArrowEdge G (fixedTargetArrowId G) = SSet.const G :=
      fixedTargetArrowEdge_vertex (G := G) (SSet.const G : (Δ[1] : SSet.{u}) ⟶ M) (by simp)
    rw [← Category.assoc, ← hδ1, fixedTargetArrowToId_src, SSet.const_comp, hedge,
      SSet.comp_const] at h1
    have h2 := congrArg SSet.yonedaEquiv h1
    simpa [SSet.yonedaEquiv_const] using h2
  let βMap : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj M :=
    SSet.yonedaEquiv.symm β_edge.edge ≫ pullback.fst (arrowEndpoint M 1) (SSet.const G)
  let sq : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ M := uncurry βMap
  let diag0 : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩))
      (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩))
  let diag1 : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩))
      (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩))
  have hdiag_eq : stdSimplex.δ (1 : Fin 3) ≫ diag0 ≫ sq =
      stdSimplex.δ (1 : Fin 3) ≫ diag1 ≫ sq := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1; apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, diag0, diag1, CartesianMonoidalCategory.lift_fst]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ _ =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; congr 1; ext k; fin_cases k <;> rfl
    · simp only [Category.assoc, diag0, diag1, CartesianMonoidalCategory.lift_snd]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ _ =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; congr 1; ext k; fin_cases k <;> rfl
  have h02 : stdSimplex.δ (2 : Fin 3) ≫ diag0 ≫ sq =
      SSet.yonedaEquiv.symm (β_edge.map (fixedTargetSource (SSet.const G))).edge := by
    have hfst : stdSimplex.δ (2 : Fin 3) ≫ diag0 = leftCylinderEndpoint (0 : Fin 2) Δ[1] := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, diag0, CartesianMonoidalCategory.lift_fst]
        apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro s
        apply stdSimplex.objEquiv.injective; ext k : 3
        change (![0, 0, 1] : Fin 3 → Fin 2) ((SimplexCategory.δ (2 : Fin 3)).toOrderHom
          ((stdSimplex.objEquiv s).toOrderHom k)) = 0
        generalize (stdSimplex.objEquiv s).toOrderHom k = x; fin_cases x <;> rfl
      · simp only [Category.assoc, diag0, CartesianMonoidalCategory.lift_snd]
        change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ _ =
          leftCylinderEndpoint (0 : Fin 2) Δ[1] ≫ snd Δ[1] Δ[1]
        have hsnd : leftCylinderEndpoint (0 : Fin 2) Δ[1] ≫ snd Δ[1] Δ[1] = stdSimplex.map (𝟙 ⦋1⦌) := by
          have hid : stdSimplex.map (𝟙 ⦋1⦌) = (𝟙 (Δ[1] : SSet.{u})) := stdSimplex.map_id ⦋1⦌
          rw [hid]; exact CartesianMonoidalCategory.lift_snd _ _
        rw [hsnd, ← stdSimplex.map_comp]; congr 1; ext k; fin_cases k <;> rfl
    rw [← Category.assoc, hfst]
    have hcur := curry_arrowEndpoint 0 sq
    rw [curry_uncurry] at hcur
    rw [← hcur, SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    rfl
  have h00 : stdSimplex.δ (0 : Fin 3) ≫ diag0 ≫ sq =
      SSet.yonedaEquiv.symm (γ_edge.map (fixedTargetSource (SSet.const G))).edge := by
    have hfst : stdSimplex.δ (0 : Fin 3) ≫ diag0 =
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, diag0, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerLeft_fst]
        rw [← stdSimplex.map_id]
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ _ = stdSimplex.map (𝟙 ⦋1⦌)
        rw [← stdSimplex.map_comp]; congr 1; ext k; fin_cases k <;> rfl
      · simp only [Category.assoc, diag0, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd]
        apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro s
        apply stdSimplex.objEquiv.injective; ext k : 3
        change (![0, 1, 1] : Fin 3 → Fin 2) ((SimplexCategory.δ (0 : Fin 3)).toOrderHom
          ((stdSimplex.objEquiv s).toOrderHom k)) = 1
        generalize (stdSimplex.objEquiv s).toOrderHom k = x; fin_cases x <;> rfl
    rw [← Category.assoc, hfst, Category.assoc]
    dsimp only [sq, βMap]
    rw [← uncurry_natural_left, ← Category.assoc]
    have htgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm β_edge.edge = SSet.const v₀ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact β_edge.tgt_eq
    rw [htgt, SSet.const_comp]
    have hfv := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
      (fixedTargetArrowEdge G v₀) Δ[0]
    have hL : lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        uncurry (SSet.const ((pullback.fst (arrowEndpoint M 1) (SSet.const G)).app (op ⦋0⦌) v₀)) =
        fixedTargetArrowEdge G v₀ := by
      have h1 : (SSet.const ((pullback.fst (arrowEndpoint M 1) (SSet.const G)).app (op ⦋0⦌) v₀) :
          (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj M) =
          functionSpaceDiagramPoint (fixedTargetArrowEdge G v₀) := by
        dsimp only [fixedTargetArrowEdge, functionSpaceDiagramPoint]
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_zero]
      rw [h1]
      simpa [CartesianMonoidalCategory.lift_fst] using
        congrArg (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ ·) hfv
    rw [hL, SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change fixedTargetArrowEdge G v₀ =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (fixedTargetArrowToId G v₀)) ≫
        fixedTargetSource (SSet.const G)
    rw [Equiv.symm_apply_apply, fixedTargetArrowToId_source]
  have h12 : stdSimplex.δ (2 : Fin 3) ≫ diag1 ≫ sq = SSet.const G := by
    have hfst : stdSimplex.δ (2 : Fin 3) ≫ diag1 =
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, diag1, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerLeft_fst]
        rw [← stdSimplex.map_id]
        change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ _ = stdSimplex.map (𝟙 ⦋1⦌)
        rw [← stdSimplex.map_comp]; congr 1; ext k; fin_cases k <;> rfl
      · simp only [Category.assoc, diag1, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd]
        apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro s
        apply stdSimplex.objEquiv.injective; ext k : 3
        change (![0, 0, 1] : Fin 3 → Fin 2) ((SimplexCategory.δ (2 : Fin 3)).toOrderHom
          ((stdSimplex.objEquiv s).toOrderHom k)) = 0
        generalize (stdSimplex.objEquiv s).toOrderHom k = x; fin_cases x <;> rfl
    rw [← Category.assoc, hfst, Category.assoc]
    dsimp only [sq, βMap]
    rw [← uncurry_natural_left, ← Category.assoc]
    have hsrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm β_edge.edge =
        SSet.const (fixedTargetArrowId G) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact β_edge.src_eq
    rw [hsrc, SSet.const_comp]
    have hid : (pullback.fst (arrowEndpoint M 1) (SSet.const G)).app (op ⦋0⦌)
        (fixedTargetArrowId G) = functionSpaceVertexEquiv Δ[1] M (SSet.const G) :=
      (Equiv.symm_apply_eq _).1 (fixedTargetArrowEdge_vertex (G := G) _ (by simp))
    rw [hid]
    have hfv := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
      (SSet.const G : (Δ[1] : SSet.{u}) ⟶ M) Δ[0]
    simpa [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero,
      CartesianMonoidalCategory.lift_fst, SSet.comp_const] using
      congrArg (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ ·) hfv
  have h10 : stdSimplex.δ (0 : Fin 3) ≫ diag1 ≫ sq = SSet.const G := by
    have hfst : stdSimplex.δ (0 : Fin 3) ≫ diag1 = leftCylinderEndpoint (1 : Fin 2) Δ[1] := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, diag1, CartesianMonoidalCategory.lift_fst]
        apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro s
        apply stdSimplex.objEquiv.injective; ext k : 3
        change (![0, 1, 1] : Fin 3 → Fin 2) ((SimplexCategory.δ (0 : Fin 3)).toOrderHom
          ((stdSimplex.objEquiv s).toOrderHom k)) = 1
        generalize (stdSimplex.objEquiv s).toOrderHom k = x; fin_cases x <;> rfl
      · simp only [Category.assoc, diag1, CartesianMonoidalCategory.lift_snd]
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ _ =
          leftCylinderEndpoint (1 : Fin 2) Δ[1] ≫ snd Δ[1] Δ[1]
        have hsnd : leftCylinderEndpoint (1 : Fin 2) Δ[1] ≫ snd Δ[1] Δ[1] = stdSimplex.map (𝟙 ⦋1⦌) := by
          have hid : stdSimplex.map (𝟙 ⦋1⦌) = (𝟙 (Δ[1] : SSet.{u})) := stdSimplex.map_id ⦋1⦌
          rw [hid]; exact CartesianMonoidalCategory.lift_snd _ _
        rw [hsnd, ← stdSimplex.map_comp]; congr 1; ext k; fin_cases k <;> rfl
    rw [← Category.assoc, hfst]
    have hcur := curry_arrowEndpoint 1 sq
    rw [curry_uncurry] at hcur
    rw [← hcur]
    dsimp only [βMap]
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  have hsq_eq : HomotopyCategory.homMk (β_edge.map (fixedTargetSource (SSet.const G))) ≫
      HomotopyCategory.homMk (γ_edge.map (fixedTargetSource (SSet.const G))) =
      𝟙 (HomotopyCategory.mk ((fixedTargetSource (SSet.const G)).app (op ⦋0⦌)
        (fixedTargetArrowId G))) := by
    let dEdge : M.Edge ((fixedTargetSource (SSet.const G)).app (op ⦋0⦌) (fixedTargetArrowId G)) G :=
      SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ diag0 ≫ sq))
        (by
          change M.δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ diag0 ≫ sq)) = _
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have hδ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ (1 : Fin 3) =
              stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
            change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 1) =
              stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 2)
            rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; congr 1; ext k; fin_cases k; rfl
          rw [hδ, Category.assoc, h02, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
          exact (β_edge.map (fixedTargetSource (SSet.const G))).src_eq)
        (by
          change M.δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ diag0 ≫ sq)) = G
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have hδ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ (1 : Fin 3) =
              stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
            change stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map (SimplexCategory.δ 1) =
              stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map (SimplexCategory.δ 0)
            rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
            exact congrArg stdSimplex.map (by ext k : 3; fin_cases k; rfl)
          rw [hδ, Category.assoc, h00, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
          exact (γ_edge.map (fixedTargetSource (SSet.const G))).tgt_eq.trans hsrc_id)
    have hconst_id : SSet.yonedaEquiv (SSet.const G : (Δ[1] : SSet.{u}) ⟶ M) = (SSet.Edge.id G).edge := by
      have := congrArg SSet.yonedaEquiv (SSet.comp_const (stdSimplex.σ (0 : Fin 1)) G)
      rw [stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const] at this
      exact this.symm
    have hc0 : SSet.Edge.CompStruct (β_edge.map (fixedTargetSource (SSet.const G)))
        ((γ_edge.map (fixedTargetSource (SSet.const G))).ofEq rfl hsrc_id) dEdge :=
      { simplex := SSet.yonedaEquiv (diag0 ≫ sq)
        d₂ := by
          change M.δ (2 : Fin 3) (SSet.yonedaEquiv (diag0 ≫ sq)) = _
          rw [← stdSimplex.yonedaEquiv_δ_comp, h02, Equiv.apply_symm_apply]; rfl
        d₀ := by
          change M.δ (0 : Fin 3) (SSet.yonedaEquiv (diag0 ≫ sq)) = _
          rw [← stdSimplex.yonedaEquiv_δ_comp, h00, Equiv.apply_symm_apply]; rfl
        d₁ := by
          change M.δ (1 : Fin 3) (SSet.yonedaEquiv (diag0 ≫ sq)) = _
          rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl }
    have hc1 : SSet.Edge.CompStruct ((SSet.Edge.id G).ofEq hsrc_id.symm rfl)
        (SSet.Edge.id G) dEdge :=
      { simplex := SSet.yonedaEquiv (diag1 ≫ sq)
        d₂ := by
          change M.δ (2 : Fin 3) (SSet.yonedaEquiv (diag1 ≫ sq)) = _
          rw [← stdSimplex.yonedaEquiv_δ_comp, h12]; exact hconst_id
        d₀ := by
          change M.δ (0 : Fin 3) (SSet.yonedaEquiv (diag1 ≫ sq)) = _
          rw [← stdSimplex.yonedaEquiv_δ_comp, h10]; exact hconst_id
        d₁ := by
          change M.δ (1 : Fin 3) (SSet.yonedaEquiv (diag1 ≫ sq)) = _
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← hdiag_eq]; rfl }
    have heq0 := SSet.HomotopyCategory.homMk_comp_homMk hc0
    have heq1 := SSet.HomotopyCategory.homMk_comp_homMk hc1
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id] at heq1
    have hcomp_eq : HomotopyCategory.homMk (β_edge.map (fixedTargetSource (SSet.const G))) ≫
        HomotopyCategory.homMk ((γ_edge.map (fixedTargetSource (SSet.const G))).ofEq rfl hsrc_id) =
        HomotopyCategory.homMk ((SSet.Edge.id G).ofEq hsrc_id.symm rfl) := heq0.trans heq1.symm
    have hofEq : ∀ {a b b' : M _⦋0⦌} (e : M.Edge a b) (hb : b = b'),
        HomotopyCategory.homMk (e.ofEq rfl hb) =
        HomotopyCategory.homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hb) := by
      intro _ _ _ e hb; subst hb; simp only [eqToHom_refl, Category.comp_id]; rfl
    have hofEqL : ∀ {a a' b : M _⦋0⦌} (e : M.Edge a b) (ha : a = a'),
        HomotopyCategory.homMk (e.ofEq ha rfl) =
        eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ HomotopyCategory.homMk e := by
      intro _ _ _ e ha; subst ha; simp only [eqToHom_refl, Category.id_comp]; rfl
    have hofEq1 := hofEq (γ_edge.map (fixedTargetSource (SSet.const G))) hsrc_id
    have hofEq2 := hofEqL (SSet.Edge.id G) hsrc_id.symm
    erw [hofEq1, hofEq2, SSet.HomotopyCategory.homMk_id, Category.comp_id, ← Category.assoc] at hcomp_eq
    exact (cancel_mono (eqToHom (congrArg HomotopyCategory.mk hsrc_id))).1
      (hcomp_eq.trans (Category.id_comp _).symm)
  obtain ⟨comp_edge, hcomp_edge⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (β_hom ≫ HomotopyCategory.homMk γ_edge)
  have hcomp_src_iso : IsIso (HomotopyCategory.homMk
      (comp_edge.map (fixedTargetSource (SSet.const G)))) := by
    have hmap : (SSet.mapHomotopyCategory (fixedTargetSource (SSet.const G))).map
        (HomotopyCategory.homMk comp_edge) =
        (SSet.mapHomotopyCategory (fixedTargetSource (SSet.const G))).map β_hom ≫
        (SSet.mapHomotopyCategory (fixedTargetSource (SSet.const G))).map
          (HomotopyCategory.homMk γ_edge) := by
      rw [hcomp_edge]; exact Functor.map_comp _ _ _
    rw [← hβ_edge] at hmap
    have h1 : HomotopyCategory.homMk (comp_edge.map (fixedTargetSource (SSet.const G))) =
        HomotopyCategory.homMk (β_edge.map (fixedTargetSource (SSet.const G))) ≫
          HomotopyCategory.homMk (γ_edge.map (fixedTargetSource (SSet.const G))) := hmap
    rw [h1, hsq_eq]
    exact IsIso.id _
  have hcomp_iso : IsIso (β_hom ≫ HomotopyCategory.homMk γ_edge) := by
    rw [← hcomp_edge]
    exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct comp_edge).2
      (LeanFormalizations.Quasicategories.rightFibrations_reflect_edgeInvStruct
        ((HigherToposTheory.isRightFibration_iff_rightFibrations _).1
          (isRightFibration_fixedTargetSource G))
        comp_edge ((HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 hcomp_src_iso))
  have hβ_iso : IsIso β_hom :=
    ⟨HomotopyCategory.homMk γ_edge ≫ inv (β_hom ≫ HomotopyCategory.homMk γ_edge),
      by rw [← Category.assoc, IsIso.hom_inv_id], tv₀.hom_ext _ _⟩
  exact isFinal_of_nonempty_iso hv₀ ⟨(asIso β_hom).symm⟩

/-- A vertex `v` of `fixedTargetArrowFiber (SSet.const G)` is final iff its underlying edge
is an equivalence edge in `M`. -/
theorem isFinal_fixedTargetArrowFiber_iff {M : SSet.{u}} [M.Quasicategory] (G : M _⦋0⦌)
    (v : (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌) :
    IsFinal (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)) v ↔
      IsEquivalenceEdge (fixedTargetArrowEdge G v) := by
  have : (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ M)).Quasicategory :=
    quasicategory_fixedTargetArrowFiber G
  have hid := isFinal_fixedTargetArrowId G
  let γ_edge : (fixedTargetArrowFiber (SSet.const G)).Edge v (fixedTargetArrowId G) :=
    SSet.Edge.mk (SSet.yonedaEquiv (fixedTargetArrowToId G v))
      (by
        change (fixedTargetArrowFiber (SSet.const G)).δ (1 : Fin 2)
          (SSet.yonedaEquiv (fixedTargetArrowToId G v)) = v
        rw [← stdSimplex.yonedaEquiv_δ_comp, fixedTargetArrowToId_src, SSet.yonedaEquiv_const])
      (by
        change (fixedTargetArrowFiber (SSet.const G)).δ (0 : Fin 2)
          (SSet.yonedaEquiv (fixedTargetArrowToId G v)) = fixedTargetArrowId G
        rw [← stdSimplex.yonedaEquiv_δ_comp, fixedTargetArrowToId_tgt, SSet.yonedaEquiv_const])
  have hγ_src : SSet.yonedaEquiv.symm (γ_edge.map (fixedTargetSource (SSet.const G))).edge =
      fixedTargetArrowEdge G v := by
    rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (fixedTargetArrowToId G v)) ≫
      fixedTargetSource (SSet.const G) = fixedTargetArrowEdge G v
    rw [Equiv.symm_apply_apply, fixedTargetArrowToId_source]
  constructor
  · intro hv
    obtain ⟨tv⟩ := ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal v).2
      hv).isTerminal_homotopyCategory
    obtain ⟨tid⟩ := ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal
      (fixedTargetArrowId G)).2 hid).isTerminal_homotopyCategory
    have hγ_iso : IsIso (HomotopyCategory.homMk γ_edge) := by
      rw [tid.hom_ext (HomotopyCategory.homMk γ_edge) (tv.uniqueUpToIso tid).hom]
      infer_instance
    have hsrc_iso : IsIso (HomotopyCategory.homMk (γ_edge.map (fixedTargetSource (SSet.const G)))) :=
      (SSet.mapHomotopyCategory (fixedTargetSource (SSet.const G))).map_isIso
        (HomotopyCategory.homMk γ_edge)
    exact HigherToposTheory.isIso_homMk_of_edge_eq (γ_edge.map (fixedTargetSource (SSet.const G))) _
      (by rw [← hγ_src, Equiv.apply_symm_apply]; rfl) hsrc_iso
  · intro heq
    have hsrc_iso : IsIso (HomotopyCategory.homMk (γ_edge.map (fixedTargetSource (SSet.const G)))) :=
      HigherToposTheory.isIso_homMk_of_edge_eq _ (γ_edge.map (fixedTargetSource (SSet.const G)))
        (by rw [← hγ_src, Equiv.apply_symm_apply]; rfl) heq
    have hγ_iso : IsIso (HomotopyCategory.homMk γ_edge) := by
      rw [HigherToposTheory.isIso_homMk_iff_nonempty_invStruct]
      exact LeanFormalizations.Quasicategories.rightFibrations_reflect_edgeInvStruct
        ((HigherToposTheory.isRightFibration_iff_rightFibrations _).1
          (isRightFibration_fixedTargetSource G))
        γ_edge ((HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 hsrc_iso)
    exact isFinal_of_nonempty_iso hid ⟨(asIso (HomotopyCategory.homMk γ_edge)).symm⟩

theorem quasicategory_fixedTargetArrowEq {M : SSet.{u}} [M.Quasicategory] (G : M _⦋0⦌) :
    (fixedTargetArrowEq G : SSet.{u}).Quasicategory := by
  have := quasicategory_fixedTargetArrowFiber G
  exact HigherToposTheory.fullSubcategory_quasicategory _

theorem isFinal_fixedTargetArrowEq {M : SSet.{u}} [M.Quasicategory] (G : M _⦋0⦌)
    (x : (fixedTargetArrowEq G : SSet.{u}) _⦋0⦌) :
    IsFinal (fixedTargetArrowEq G : SSet.{u}) x := by
  have := quasicategory_fixedTargetArrowFiber G
  refine isFinal_fullSubcategory_of_isFinal _ x ?_
  have hx : IsEquivalenceEdge (fixedTargetArrowEdge G x.1) :=
    (HigherToposTheory.mem_fullSubcategory_obj_zero _ x.1).1 x.2
  exact (isFinal_fixedTargetArrowFiber_iff G x.1).2 hx

theorem kanComplex_fixedTargetArrowEq {M : SSet.{u}} [M.Quasicategory] (G : M _⦋0⦌) :
    (fixedTargetArrowEq G : SSet.{u}).KanComplex := by
  have := quasicategory_fixedTargetArrowEq G
  exact kanComplex_of_forall_isFinal (isFinal_fixedTargetArrowEq G)

theorem categoricalEquivalences_const_fixedTargetArrowEq {M : SSet.{u}} [M.Quasicategory]
    (G : M _⦋0⦌) (x : (fixedTargetArrowEq G : SSet.{u}) _⦋0⦌) :
    SSet.categoricalEquivalences
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (fixedTargetArrowEq G : SSet.{u})) := by
  have := quasicategory_fixedTargetArrowEq G
  exact categoricalEquivalences_const_of_forall_isFinal (isFinal_fixedTargetArrowEq G) x

/-! ### Relative nerve sections over a single arrow with fixed target -/

/-- The simplicial set of sections of `relativeNerveProjection F` over a single morphism `u : a ⟶ b`
whose value at `1` is fixed to `y₀ ∈ F(b)`. -/
abbrev RelNerveArrowTo {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) {a b : C}
    (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) : SSet.{u} :=
  pullback
    (pullback.fst ((ihom (Δ[1] : SSet.{u})).map (relativeNerveProjection F))
      (functionSpaceDiagramPoint (nerveEdge u)) ≫ arrowEndpoint (relativeNerve F) 1)
    (SSet.const ((relativeNerveFiberInclusion F b).app (op ⦋0⦌) y₀) : (Δ[0] : SSet.{u}) ⟶ _)

/-- Given a simplex of `RelNerveArrowTo F u y₀`, extract its underlying simplex of `F.obj a`
(at vertex `0` of `Δ[1]`). -/
@[expose] def relNerveArrowToSrcMap {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) {a b : C}
    (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) : RelNerveArrowTo F u y₀ ⟶ F.obj a :=
  (HigherToposTheory.isPullback_relativeNerveFiber F a).lift
    (pullback.fst _ _ ≫ pullback.fst _ _ ≫ arrowEndpoint (relativeNerve F) 0)
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, Category.assoc]
      have hnat : arrowEndpoint (relativeNerve F) 0 ≫ relativeNerveProjection F =
          (ihom (Δ[1] : SSet.{u})).map (relativeNerveProjection F) ≫ arrowEndpoint (nerve C) 0 := by
        rw [arrowEndpoint_eq_evalAtVertex, arrowEndpoint_eq_evalAtVertex,
          ihom_map_comp_evalAtVertex]
      rw [hnat, ← Category.assoc (pullback.fst ((ihom Δ[1]).map _) _), pullback.condition,
        Category.assoc]
      have hpt : functionSpaceDiagramPoint (nerveEdge u) ≫ arrowEndpoint (nerve C) 0 =
          SSet.const (nerveVertex a) := by
        have h1 := arrowEndpoint_app_functionSpaceVertexEquiv (nerveEdge u) 0
        have h2 : (nerveEdge u).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = nerveVertex a :=
          ComposableArrows.ext₀ rfl
        rw [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.const_comp, h1, h2]
      rw [hpt, ← Category.assoc, SSet.comp_const]
      exact (SSet.comp_const _ _).symm)

private def relNerveArrowToUncurry {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) {a b : C}
    (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⊗ RelNerveArrowTo F u y₀ ⟶ relativeNerve F :=
  uncurry (pullback.fst _ _ ≫
    pullback.fst ((ihom (Δ[1] : SSet.{u})).map (relativeNerveProjection F))
      (functionSpaceDiagramPoint (nerveEdge u)))

private theorem curry_relNerveArrowToUncurry {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a b : C} (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    curry (relNerveArrowToUncurry F u y₀) =
      pullback.fst _ _ ≫
        pullback.fst ((ihom (Δ[1] : SSet.{u})).map (relativeNerveProjection F))
          (functionSpaceDiagramPoint (nerveEdge u)) :=
  curry_uncurry _

private theorem relNerveArrowToUncurry_over {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a b : C} (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    relNerveArrowToUncurry F u y₀ ≫ relativeNerveProjection F =
      fst (Δ[1] : SSet.{u}) (RelNerveArrowTo F u y₀) ≫ nerveEdge u := by
  dsimp only [relNerveArrowToUncurry]
  rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc]
  have hterm : (pullback.fst _ _ ≫ pullback.snd ((ihom (Δ[1] : SSet.{u})).map
      (relativeNerveProjection F)) (functionSpaceDiagramPoint (nerveEdge u))) =
      stdSimplex.isTerminalObj₀.from (RelNerveArrowTo F u y₀) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hterm]
  have h0 : stdSimplex.isTerminalObj₀.from (RelNerveArrowTo F u y₀) =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h0]
  exact LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint (nerveEdge u) _

private theorem relNerveArrowToUncurry_base {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a b : C} (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) (d : SimplexCategory)
    (sz : ((Δ[1] : SSet.{u}) ⊗ RelNerveArrowTo F u y₀).obj (op d)) :
    ((relNerveArrowToUncurry F u y₀).app (op d) sz).base =
      (nerve C).map (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) _).app (op d) sz)).op
        (ComposableArrows.mk₁ u) := by
  have h1 := ConcreteCategory.congr_hom (congr_app (relNerveArrowToUncurry_over F u y₀) (op d)) sz
  exact h1

private theorem simplex_last_eq {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) {n : ℕ}
    {τ₁ τ₂ : HigherToposTheory.RelativeNerve.Simplex F n} (hτ : τ₁ = τ₂) {c : C}
    (h₁ : τ₁.base.obj (Fin.last n) = c) (h₂ : τ₂.base.obj (Fin.last n) = c) :
    τ₁.value (Fin.last n) ≫ F.map (eqToHom h₁) =
      τ₂.value (Fin.last n) ≫ F.map (eqToHom h₂) := by
  subst hτ; rfl

private theorem prefixInclusion_refl (n : ℕ) :
    HigherToposTheory.RelativeNerve.prefixInclusion (le_refl n) = 𝟙 ⦋n⦌ := by
  ext k : 3; rfl

private def relNerveArrowToArrMapAux {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a b : C} (u : a ⟶ b) {K : SSet.{u}} (P_unc : (Δ[1] : SSet.{u}) ⊗ K ⟶ relativeNerve F)
    (hP : P_unc ≫ relativeNerveProjection F = fst (Δ[1] : SSet.{u}) K ≫ nerveEdge u) :
    K ⟶ (ihom (Δ[1] : SSet.{u})).obj (F.obj b) :=
  have hP_base : ∀ (d : SimplexCategory) (sz : ((Δ[1] : SSet.{u}) ⊗ K).obj (op d)),
      (P_unc.app (op d) sz).base =
        (nerve C).map (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) K).app (op d) sz)).op
          (ComposableArrows.mk₁ u) := fun d sz ↦ by
    have h1 := ConcreteCategory.congr_hom (congr_app hP (op d)) sz
    exact h1
  curry
    { app := fun ⟨d⟩ ↦ ↾fun sz ↦
        let σ := P_unc.app (op d) sz
        let morToB : σ.base.obj (Fin.last d.len) ⟶ b :=
          eqToHom (congrArg (fun c : ComposableArrows C d.len ↦ c.obj (Fin.last d.len))
            (hP_base d sz)) ≫
            (ComposableArrows.mk₁ u).map (homOfLE (Fin.le_last _))
        SSet.yonedaEquiv (σ.value (Fin.last d.len) ≫ F.map morToB)
      naturality := fun {d₁ d₂} θ ↦ by
        rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩; rcases θ with ⟨θ⟩
        apply ConcreteCategory.hom_ext; intro sz
        let σ₁ : HigherToposTheory.RelativeNerve.Simplex F d₁.len := P_unc.app (op d₁) sz
        let σ₂ : HigherToposTheory.RelativeNerve.Simplex F d₂.len :=
          P_unc.app (op d₂) (((Δ[1] : SSet.{u}) ⊗ K).map θ.op sz)
        have hσ₂ : σ₂ = σ₁.restrict θ := ConcreteCategory.congr_hom (P_unc.naturality θ.op) sz
        apply SSet.yonedaEquiv.symm.injective
        change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) =
          SSet.yonedaEquiv.symm ((F.obj b).map θ.op (SSet.yonedaEquiv _))
        rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply]
        have hval₂ := simplex_last_eq F hσ₂
          (congrArg (fun c : ComposableArrows C d₂.len ↦ c.obj (Fin.last d₂.len))
            (hP_base d₂ (((Δ[1] : SSet.{u}) ⊗ K).map θ.op sz)))
          (congrArg (fun c : ComposableArrows C d₁.len ↦ c.obj (θ.toOrderHom (Fin.last d₂.len)))
            (hP_base d₁ sz))
        change σ₂.value (Fin.last d₂.len) ≫
            F.map (eqToHom _ ≫ (ComposableArrows.mk₁ u).map (homOfLE _)) =
          stdSimplex.map θ ≫ σ₁.value (Fin.last d₁.len) ≫
            F.map (eqToHom _ ≫ (ComposableArrows.mk₁ u).map (homOfLE _))
        rw [Functor.map_comp, ← Category.assoc]
        erw [hval₂]
        change (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixRestriction θ
          (Fin.last d₂.len)) ≫ σ₁.value (θ.toOrderHom (Fin.last d₂.len))) ≫
          F.map (eqToHom _) ≫ F.map _ = _
        have hcomp := σ₁.compatible (Fin.le_last (θ.toOrderHom (Fin.last d₂.len)))
        have hpre : stdSimplex.map θ =
            stdSimplex.map (HigherToposTheory.RelativeNerve.prefixRestriction θ
              (Fin.last d₂.len)) ≫
            stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
              (Fin.le_last (θ.toOrderHom (Fin.last d₂.len)))) := by
          rw [← Functor.map_comp]; congr 1; ext k : 3; rfl
        rw [hpre]
        simp only [Category.assoc]
        rw [← Category.assoc (stdSimplex.map
          (HigherToposTheory.RelativeNerve.prefixInclusion _)), hcomp, Category.assoc,
          ← Functor.map_comp, ← Functor.map_comp]
        congr 2; congr 1
        have hb₁ : σ₁.base =
            (nerve C).map (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) K).app (op d₁) sz)).op
              (ComposableArrows.mk₁ u) := hP_base d₁ sz
        have hmor : ∀ (b₁ : ComposableArrows C d₁.len)
            (hb : b₁ = (nerve C).map (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) K).app (op d₁) sz)).op
              (ComposableArrows.mk₁ u)),
            eqToHom (congrArg (fun c : ComposableArrows C d₁.len ↦
                c.obj (θ.toOrderHom (Fin.last d₂.len))) hb) ≫
              (ComposableArrows.mk₁ u).map (homOfLE (Fin.le_last _)) =
            b₁.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last d₂.len)))) ≫
              eqToHom (congrArg (fun c : ComposableArrows C d₁.len ↦ c.obj (Fin.last d₁.len)) hb) ≫
              (ComposableArrows.mk₁ u).map (homOfLE (Fin.le_last _)) := by
          intro b₁ hb; subst hb
          erw [eqToHom_refl, Category.id_comp, Category.id_comp]
          exact (ComposableArrows.mk₁ u).map_comp
            (homOfLE ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) K).app (op d₁) sz)).toOrderHom.monotone
              (Fin.le_last (θ.toOrderHom (Fin.last d₂.len)))))
            (homOfLE (Fin.le_last _))
        exact hmor σ₁.base hb₁ }

private theorem relNerveArrowToArrMapAux_tgt {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a b : C} (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) {K : SSet.{u}}
    (P_unc : (Δ[1] : SSet.{u}) ⊗ K ⟶ relativeNerve F)
    (hP : P_unc ≫ relativeNerveProjection F = fst (Δ[1] : SSet.{u}) K ≫ nerveEdge u)
    (h1 : leftCylinderEndpoint (1 : Fin 2) K ≫ P_unc =
      SSet.const ((relativeNerveFiberInclusion F b).app (op ⦋0⦌) y₀)) :
    relNerveArrowToArrMapAux F u P_unc hP ≫ arrowEndpoint (F.obj b) 1 = SSet.const y₀ := by
  rw [relNerveArrowToArrMapAux, curry_arrowEndpoint 1]
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro z
  let sz := (leftCylinderEndpoint (1 : Fin 2) K).app (op d) z
  have h1' : leftCylinderEndpoint (1 : Fin 2) K ≫ P_unc =
      (SSet.const y₀ : K ⟶ F.obj b) ≫ relativeNerveFiberInclusion F b :=
    h1.trans (SSet.const_comp _ _).symm
  have hcond : P_unc.app (op d) sz =
      HigherToposTheory.RelativeNerve.constantBaseSimplex F b d
        ((F.obj b).map (SimplexCategory.const d ⦋0⦌ 0).op y₀) :=
    ConcreteCategory.congr_hom (congr_app h1' (op d)) z
  have hP_base : (P_unc.app (op d) sz).base =
      (nerve C).map (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) K).app (op d) sz)).op
        (ComposableArrows.mk₁ u) := by
    have h2 := ConcreteCategory.congr_hom (congr_app hP (op d)) sz
    exact h2
  have hstep := simplex_last_eq F hcond
    (congrArg (fun c : ComposableArrows C d.len ↦ c.obj (Fin.last d.len)) hP_base) rfl
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
  rw [Equiv.symm_apply_apply]
  have hmor : (ComposableArrows.mk₁ u).map (homOfLE (Fin.le_last
      ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) K).app (op d) sz)).toOrderHom
        (Fin.last d.len)))) = 𝟙 b := by
    change (ComposableArrows.mk₁ u).map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 b
    exact (ComposableArrows.mk₁ u).map_id (1 : Fin 2)
  erw [Functor.map_comp, ← Category.assoc, hstep, hmor, eqToHom_refl, F.map_id,
    Category.comp_id, Category.comp_id]
  change stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (le_refl d.len)) ≫ _ = _
  rw [prefixInclusion_refl]
  erw [stdSimplex.map_id, Category.id_comp]; rfl

private theorem relNerveArrowToArrMapAux_src {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a b : C} (u : a ⟶ b) {K : SSet.{u}}
    (P_unc : (Δ[1] : SSet.{u}) ⊗ K ⟶ relativeNerve F)
    (hP : P_unc ≫ relativeNerveProjection F = fst (Δ[1] : SSet.{u}) K ≫ nerveEdge u)
    (srcMap : K ⟶ F.obj a)
    (h0 : leftCylinderEndpoint (0 : Fin 2) K ≫ P_unc =
      srcMap ≫ relativeNerveFiberInclusion F a) :
    relNerveArrowToArrMapAux F u P_unc hP ≫ arrowEndpoint (F.obj b) 0 = srcMap ≫ F.map u := by
  rw [relNerveArrowToArrMapAux, curry_arrowEndpoint 0]
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro z
  let sz := (leftCylinderEndpoint (0 : Fin 2) K).app (op d) z
  have hcond : P_unc.app (op d) sz =
      HigherToposTheory.RelativeNerve.constantBaseSimplex F a d (srcMap.app (op d) z) :=
    ConcreteCategory.congr_hom (congr_app h0 (op d)) z
  have hP_base : (P_unc.app (op d) sz).base =
      (nerve C).map (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) K).app (op d) sz)).op
        (ComposableArrows.mk₁ u) := by
    have h2 := ConcreteCategory.congr_hom (congr_app hP (op d)) sz
    exact h2
  have hstep := simplex_last_eq F hcond
    (congrArg (fun c : ComposableArrows C d.len ↦ c.obj (Fin.last d.len)) hP_base) rfl
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
  rw [Equiv.symm_apply_apply]
  erw [Functor.map_comp, ← Category.assoc, hstep, eqToHom_refl, F.map_id, Category.comp_id]
  change (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (le_refl d.len)) ≫
    SSet.yonedaEquiv.symm (srcMap.app (op d) z)) ≫ F.map u = _
  rw [prefixInclusion_refl]
  erw [stdSimplex.map_id, Category.id_comp, SSet.yonedaEquiv_symm_comp]
  rfl

private theorem relNerveArrowToUncurry_left0 {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a b : C} (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    leftCylinderEndpoint (0 : Fin 2) (RelNerveArrowTo F u y₀) ≫ relNerveArrowToUncurry F u y₀ =
      relNerveArrowToSrcMap F u y₀ ≫ relativeNerveFiberInclusion F a := by
  have h1 := curry_arrowEndpoint 0 (relNerveArrowToUncurry F u y₀)
  rw [curry_relNerveArrowToUncurry] at h1
  rw [← h1, Category.assoc]
  exact ((HigherToposTheory.isPullback_relativeNerveFiber F a).lift_fst _ _ _).symm

private theorem relNerveArrowToUncurry_left1 {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a b : C} (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    leftCylinderEndpoint (1 : Fin 2) (RelNerveArrowTo F u y₀) ≫ relNerveArrowToUncurry F u y₀ =
      SSet.const ((relativeNerveFiberInclusion F b).app (op ⦋0⦌) y₀) := by
  have h1 := curry_arrowEndpoint 1 (relNerveArrowToUncurry F u y₀)
  rw [curry_relNerveArrowToUncurry] at h1
  rw [← h1, Category.assoc, pullback.condition, SSet.comp_const]

private def relNerveArrowToArrMap {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) {a b : C}
    (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    RelNerveArrowTo F u y₀ ⟶ (ihom (Δ[1] : SSet.{u})).obj (F.obj b) :=
  relNerveArrowToArrMapAux F u (relNerveArrowToUncurry F u y₀) (relNerveArrowToUncurry_over F u y₀)

private theorem relNerveArrowToArrMap_tgt {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a b : C} (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    relNerveArrowToArrMap F u y₀ ≫ arrowEndpoint (F.obj b) 1 = SSet.const y₀ :=
  relNerveArrowToArrMapAux_tgt F u y₀ (relNerveArrowToUncurry F u y₀)
    (relNerveArrowToUncurry_over F u y₀) (relNerveArrowToUncurry_left1 F u y₀)

private def relNerveArrowToHom {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) {a b : C}
    (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    RelNerveArrowTo F u y₀ ⟶
      pullback (F.map u) (fixedTargetSource (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ F.obj b)) :=
  pullback.lift (relNerveArrowToSrcMap F u y₀)
    (pullback.lift (relNerveArrowToArrMap F u y₀) (stdSimplex.isTerminalObj₀.from _)
      (by rw [relNerveArrowToArrMap_tgt, SSet.comp_const])) (by
      change relNerveArrowToSrcMap F u y₀ ≫ F.map u =
        pullback.lift (relNerveArrowToArrMap F u y₀) (stdSimplex.isTerminalObj₀.from _) _ ≫
          pullback.fst (arrowEndpoint (F.obj b) 1) (SSet.const y₀) ≫ arrowEndpoint (F.obj b) 0
      rw [← Category.assoc, pullback.lift_fst]
      exact (relNerveArrowToArrMapAux_src F u (relNerveArrowToUncurry F u y₀)
        (relNerveArrowToUncurry_over F u y₀) (relNerveArrowToSrcMap F u y₀)
        (relNerveArrowToUncurry_left0 F u y₀)).symm)

private theorem fin2_eq_one_of_ne_zero {x : Fin 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private theorem mk₁_map_eq_eqToHom_zero {C : Type u} [SmallCategory C] {a b : C} (u : a ⟶ b)
    {k₁ k₂ : Fin 2} (h₁ : k₁ = 0) (h₂ : k₂ = 0) (hle : k₁ ≤ k₂) :
    eqToHom (by rw [h₁]; rfl : a = (ComposableArrows.mk₁ u).obj k₁) ≫
      (ComposableArrows.mk₁ u).map (homOfLE hle) =
      eqToHom (by rw [h₂]; rfl : a = (ComposableArrows.mk₁ u).obj k₂) := by
  subst h₁; subst h₂
  erw [(ComposableArrows.mk₁ u).map_id 0, Category.comp_id]

private theorem mk₁_map_eq_eqToHom_one {C : Type u} [SmallCategory C] {a b : C} (u : a ⟶ b)
    {k₁ k₂ : Fin 2} (h₁ : k₁ = 1) (h₂ : k₂ = 1) (hle : k₁ ≤ k₂) :
    eqToHom (by rw [h₁]; rfl : b = (ComposableArrows.mk₁ u).obj k₁) ≫
      (ComposableArrows.mk₁ u).map (homOfLE hle) =
      eqToHom (by rw [h₂]; rfl : b = (ComposableArrows.mk₁ u).obj k₂) := by
  subst h₁; subst h₂
  erw [(ComposableArrows.mk₁ u).map_id 1, Category.comp_id]

private theorem mk₁_map_eq_u {C : Type u} [SmallCategory C] {a b : C} (u : a ⟶ b)
    {k₁ k₂ : Fin 2} (h₁ : k₁ = 0) (h₂ : k₂ = 1) (hle : k₁ ≤ k₂) :
    u ≫ eqToHom (by rw [h₂]; rfl : b = (ComposableArrows.mk₁ u).obj k₂) =
      eqToHom (by rw [h₁]; rfl : a = (ComposableArrows.mk₁ u).obj k₁) ≫
        (ComposableArrows.mk₁ u).map (homOfLE hle) := by
  subst h₁; subst h₂; simp [ComposableArrows.mk₁]

private def relNerveArrowToInvUncurryAux {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a b : C} (u : a ⟶ b) {P : SSet.{u}} (xMap : P ⟶ F.obj a)
    (hMap : (Δ[1] : SSet.{u}) ⊗ P ⟶ F.obj b)
    (hh0 : leftCylinderEndpoint (0 : Fin 2) P ≫ hMap = xMap ≫ F.map u) :
    (Δ[1] : SSet.{u}) ⊗ P ⟶ relativeNerve F where
  app := fun ⟨d⟩ ↦ ↾fun sp ↦
    let s := (fst (Δ[1] : SSet.{u}) P).app (op d) sp
    let p := (snd (Δ[1] : SSet.{u}) P).app (op d) sp
    let α : d ⟶ ⦋1⦌ := stdSimplex.objEquiv s
    { base := (nerve C).map α.op (ComposableArrows.mk₁ u)
      value := fun j ↦
        let inc := HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)
        if hα : α.toOrderHom j = 0 then
          stdSimplex.map inc ≫ SSet.yonedaEquiv.symm (xMap.app (op d) p) ≫
            F.map (eqToHom (by change a = (ComposableArrows.mk₁ u).obj (α.toOrderHom j); rw [hα]; rfl))
        else
          stdSimplex.map inc ≫ SSet.yonedaEquiv.symm (hMap.app (op d) sp) ≫
            F.map (eqToHom (by
              have h1 : α.toOrderHom j = 1 := fin2_eq_one_of_ne_zero hα
              change b = (ComposableArrows.mk₁ u).obj (α.toOrderHom j); rw [h1]; rfl))
      compatible := fun {i j} hij ↦ by
        have hle := α.toOrderHom.monotone hij
        by_cases hi : α.toOrderHom i = 0 <;> by_cases hj : α.toOrderHom j = 0
        · simp only [hi, hj, ↓reduceDIte]
          rw [← Category.assoc, ← Functor.map_comp,
            HigherToposTheory.RelativeNerve.prefixInclusion_comp]
          simp only [Category.assoc, ← Functor.map_comp]
          congr 3
          exact (mk₁_map_eq_eqToHom_zero u hi hj hle).symm
        · have hj1 : α.toOrderHom j = 1 := fin2_eq_one_of_ne_zero hj
          simp only [hi, hj, ↓reduceDIte]
          rw [← Category.assoc, ← Functor.map_comp,
            HigherToposTheory.RelativeNerve.prefixInclusion_comp]
          let inc := HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ i.isLt)
          have hrest : stdSimplex.map inc ≫ SSet.yonedaEquiv.symm (hMap.app (op d) sp) =
              stdSimplex.map inc ≫ SSet.yonedaEquiv.symm (xMap.app (op d) p) ≫ F.map u := by
            have hL : stdSimplex.map inc ≫ SSet.yonedaEquiv.symm (hMap.app (op d) sp) =
                SSet.yonedaEquiv.symm ((F.obj b).map inc.op (hMap.app (op d) sp)) :=
              SSet.yonedaEquiv_symm_naturality_left inc _
            have hR : stdSimplex.map inc ≫ SSet.yonedaEquiv.symm (xMap.app (op d) p) ≫ F.map u =
                SSet.yonedaEquiv.symm ((F.obj b).map inc.op ((F.map u).app (op d) (xMap.app (op d) p))) := by
              rw [← SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_comp]
            rw [hL, hR]; congr 1
            have hsp0 : ((Δ[1] : SSet.{u}) ⊗ P).map inc.op sp =
                (leftCylinderEndpoint (0 : Fin 2) P).app (op ⦋i.val⦌) (P.map inc.op p) := by
              apply Prod.ext
              · apply stdSimplex.objEquiv.injective; ext k : 3
                have hk : inc.toOrderHom k ≤ i := Fin.mk_le_mk.2 (Nat.le_of_lt_succ k.isLt)
                have hle0 := α.toOrderHom.monotone hk
                rw [hi] at hle0
                exact le_antisymm hle0 (Fin.zero_le _)
              · rfl
            have hnat := ConcreteCategory.congr_hom (hMap.naturality inc.op) sp
            erw [← hnat]
            change hMap.app (op ⦋i.val⦌) (((Δ[1] : SSet.{u}) ⊗ P).map inc.op sp) = _
            rw [hsp0]
            have hh0' := ConcreteCategory.congr_hom (congr_app hh0 (op ⦋i.val⦌)) (P.map inc.op p)
            exact hh0'.trans (ConcreteCategory.congr_hom ((xMap ≫ F.map u).naturality inc.op) p)
          rw [← Category.assoc (stdSimplex.map _)]
          change (stdSimplex.map inc ≫ SSet.yonedaEquiv.symm (hMap.app (op d) sp)) ≫ _ = _
          rw [hrest, Category.assoc, Category.assoc, Category.assoc]
          exact congrArg (fun m ↦ stdSimplex.map inc ≫ SSet.yonedaEquiv.symm (xMap.app (op d) p) ≫ m)
            ((F.map_comp _ _).symm.trans
              ((congrArg F.map (mk₁_map_eq_u u hi hj1 hle)).trans (F.map_comp _ _)))
        · exfalso
          have hi1 : α.toOrderHom i = 1 := fin2_eq_one_of_ne_zero hi
          rw [hi1, hj] at hle; exact absurd hle (by decide)
        · have hi1 : α.toOrderHom i = 1 := fin2_eq_one_of_ne_zero hi
          have hj1 : α.toOrderHom j = 1 := fin2_eq_one_of_ne_zero hj
          simp only [hi, hj, ↓reduceDIte]
          rw [← Category.assoc, ← Functor.map_comp,
            HigherToposTheory.RelativeNerve.prefixInclusion_comp]
          simp only [Category.assoc, ← Functor.map_comp]
          congr 3
          exact (mk₁_map_eq_eqToHom_one u hi1 hj1 hle).symm }
  naturality := fun {d₁ d₂} θ ↦ by
    rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩; rcases θ with ⟨θ⟩
    apply ConcreteCategory.hom_ext; intro sp
    refine HigherToposTheory.RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
    dsimp only [HigherToposTheory.RelativeNerve.Simplex.restrict]
    have hαeq : (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d₂)
          (((Δ[1] : SSet.{u}) ⊗ P).map θ.op sp))).toOrderHom j =
        (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d₁) sp)).toOrderHom
          (θ.toOrderHom j) := rfl
    by_cases h1 : (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d₁) sp)).toOrderHom
        (θ.toOrderHom j) = 0
    · have hL := dite_eq_left (h := inferInstance)
        (t := fun hα ↦ stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
          SSet.yonedaEquiv.symm (xMap.app (op d₂) ((snd (Δ[1] : SSet.{u}) P).app (op d₂) (((Δ[1] : SSet.{u}) ⊗ P).map θ.op sp))) ≫
          F.map (eqToHom (show a = (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d₂) (((Δ[1] : SSet.{u}) ⊗ P).map θ.op sp))).toOrderHom j) from by rw [hα]; rfl)))
        (e := fun hα ↦ stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
          SSet.yonedaEquiv.symm (hMap.app (op d₂) (((Δ[1] : SSet.{u}) ⊗ P).map θ.op sp)) ≫
          F.map (eqToHom (show b = (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d₂) (((Δ[1] : SSet.{u}) ⊗ P).map θ.op sp))).toOrderHom j) from by
            have h' := fin2_eq_one_of_ne_zero hα; rw [h']; rfl)))
        (hαeq.trans h1)
      have hR := dite_eq_left (h := inferInstance)
        (t := fun hα ↦ stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ (θ.toOrderHom j).isLt)) ≫
          SSet.yonedaEquiv.symm (xMap.app (op d₁) ((snd (Δ[1] : SSet.{u}) P).app (op d₁) sp)) ≫
          F.map (eqToHom (show a = (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d₁) sp)).toOrderHom (θ.toOrderHom j)) from by rw [hα]; rfl)))
        (e := fun hα ↦ stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ (θ.toOrderHom j).isLt)) ≫
          SSet.yonedaEquiv.symm (hMap.app (op d₁) sp) ≫
          F.map (eqToHom (show b = (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d₁) sp)).toOrderHom (θ.toOrderHom j)) from by
            have h' := fin2_eq_one_of_ne_zero hα; rw [h']; rfl)))
        h1
      refine hL.trans (Eq.trans ?_ (congrArg (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixRestriction θ j) ≫ ·) hR).symm)
      have hnat := ConcreteCategory.congr_hom (xMap.naturality θ.op)
        ((snd (Δ[1] : SSet.{u}) P).app (op d₁) sp)
      change _ ≫ SSet.yonedaEquiv.symm (xMap.app (op d₂) (P.map θ.op _)) ≫ _ = _
      erw [hnat]
      change _ ≫ SSet.yonedaEquiv.symm ((F.obj a).map θ.op (xMap.app (op d₁) _)) ≫ _ = _
      rw [← SSet.yonedaEquiv_symm_naturality_left, ← Category.assoc,
        ← Category.assoc (stdSimplex.map _), ← Functor.map_comp,
        ← Category.assoc (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixRestriction θ j)),
        ← Functor.map_comp, HigherToposTheory.RelativeNerve.prefixRestriction_comp_inclusion,
        Category.assoc]
      rfl
    · have h1' : ¬ (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d₂) (((Δ[1] : SSet.{u}) ⊗ P).map θ.op sp))).toOrderHom j = 0 :=
        fun hx ↦ h1 (hαeq.symm.trans hx)
      have hL := dite_eq_right (h := inferInstance)
        (t := fun hα ↦ stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
          SSet.yonedaEquiv.symm (xMap.app (op d₂) ((snd (Δ[1] : SSet.{u}) P).app (op d₂) (((Δ[1] : SSet.{u}) ⊗ P).map θ.op sp))) ≫
          F.map (eqToHom (show a = (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d₂) (((Δ[1] : SSet.{u}) ⊗ P).map θ.op sp))).toOrderHom j) from by rw [hα]; rfl)))
        (e := fun hα ↦ stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
          SSet.yonedaEquiv.symm (hMap.app (op d₂) (((Δ[1] : SSet.{u}) ⊗ P).map θ.op sp)) ≫
          F.map (eqToHom (show b = (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d₂) (((Δ[1] : SSet.{u}) ⊗ P).map θ.op sp))).toOrderHom j) from by
            have h' := fin2_eq_one_of_ne_zero hα; rw [h']; rfl)))
        h1'
      have hR := dite_eq_right (h := inferInstance)
        (t := fun hα ↦ stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ (θ.toOrderHom j).isLt)) ≫
          SSet.yonedaEquiv.symm (xMap.app (op d₁) ((snd (Δ[1] : SSet.{u}) P).app (op d₁) sp)) ≫
          F.map (eqToHom (show a = (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d₁) sp)).toOrderHom (θ.toOrderHom j)) from by rw [hα]; rfl)))
        (e := fun hα ↦ stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ (θ.toOrderHom j).isLt)) ≫
          SSet.yonedaEquiv.symm (hMap.app (op d₁) sp) ≫
          F.map (eqToHom (show b = (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d₁) sp)).toOrderHom (θ.toOrderHom j)) from by
            have h' := fin2_eq_one_of_ne_zero hα; rw [h']; rfl)))
        h1
      refine hL.trans (Eq.trans ?_ (congrArg (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixRestriction θ j) ≫ ·) hR).symm)
      have hnat := ConcreteCategory.congr_hom (hMap.naturality θ.op) sp
      change _ ≫ SSet.yonedaEquiv.symm (hMap.app (op d₂) (((Δ[1] : SSet.{u}) ⊗ P).map θ.op sp)) ≫ _ = _
      erw [hnat]
      change _ ≫ SSet.yonedaEquiv.symm ((F.obj b).map θ.op (hMap.app (op d₁) sp)) ≫ _ = _
      rw [← SSet.yonedaEquiv_symm_naturality_left, ← Category.assoc,
        ← Category.assoc (stdSimplex.map _), ← Functor.map_comp,
        ← Category.assoc (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixRestriction θ j)),
        ← Functor.map_comp, HigherToposTheory.RelativeNerve.prefixRestriction_comp_inclusion,
        Category.assoc]
      rfl

private theorem relNerveArrowToInvUncurryAux_value_zero {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) {a b : C} (u : a ⟶ b) {P : SSet.{u}} (xMap : P ⟶ F.obj a)
    (hMap : (Δ[1] : SSet.{u}) ⊗ P ⟶ F.obj b)
    (hh0 : leftCylinderEndpoint (0 : Fin 2) P ≫ hMap = xMap ≫ F.map u)
    (d : SimplexCategory) (sp : ((Δ[1] : SSet.{u}) ⊗ P).obj (op d)) (j : Fin (d.len + 1))
    (h0 : (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d) sp)).toOrderHom j = 0) :
    ((relNerveArrowToInvUncurryAux F u xMap hMap hh0).app (op d) sp).value j =
      stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
        SSet.yonedaEquiv.symm (xMap.app (op d) ((snd (Δ[1] : SSet.{u}) P).app (op d) sp)) ≫
        F.map (eqToHom (by
          change a = (ComposableArrows.mk₁ u).obj
            ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d) sp)).toOrderHom j)
          rw [h0]; rfl)) :=
  dite_eq_left h0

private theorem relNerveArrowToInvUncurryAux_value_one {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) {a b : C} (u : a ⟶ b) {P : SSet.{u}} (xMap : P ⟶ F.obj a)
    (hMap : (Δ[1] : SSet.{u}) ⊗ P ⟶ F.obj b)
    (hh0 : leftCylinderEndpoint (0 : Fin 2) P ≫ hMap = xMap ≫ F.map u)
    (d : SimplexCategory) (sp : ((Δ[1] : SSet.{u}) ⊗ P).obj (op d)) (j : Fin (d.len + 1))
    (h1 : (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d) sp)).toOrderHom j = 1) :
    ((relNerveArrowToInvUncurryAux F u xMap hMap hh0).app (op d) sp).value j =
      stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
        SSet.yonedaEquiv.symm (hMap.app (op d) sp) ≫
        F.map (eqToHom (by
          change b = (ComposableArrows.mk₁ u).obj
            ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d) sp)).toOrderHom j)
          rw [h1]; rfl)) :=
  dite_eq_right fun h ↦ absurd (h1.symm.trans h) (by decide)

private def relNerveArrowToInvUncurry {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) {a b : C}
    (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⊗
        pullback (F.map u) (fixedTargetSource (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ F.obj b)) ⟶
      relativeNerve F :=
  relNerveArrowToInvUncurryAux F u (pullback.fst _ _)
    (uncurry (pullback.snd _ _ ≫ pullback.fst (arrowEndpoint (F.obj b) 1) (SSet.const y₀))) (by
      have h1 := curry_arrowEndpoint 0
        (uncurry (pullback.snd (F.map u) (fixedTargetSource (SSet.const y₀)) ≫
          pullback.fst (arrowEndpoint (F.obj b) 1) (SSet.const y₀)))
      rw [curry_uncurry] at h1
      rw [← h1, Category.assoc]
      exact pullback.condition.symm)

private def relNerveArrowToInv {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) {a b : C}
    (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    pullback (F.map u) (fixedTargetSource (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ F.obj b)) ⟶
      RelNerveArrowTo F u y₀ :=
  let P := pullback (F.map u) (fixedTargetSource (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ F.obj b))
  let hMap : (Δ[1] : SSet.{u}) ⊗ P ⟶ F.obj b :=
    uncurry (pullback.snd _ _ ≫ pullback.fst (arrowEndpoint (F.obj b) 1) (SSet.const y₀))
  have hh1 : leftCylinderEndpoint (1 : Fin 2) P ≫ hMap = SSet.const y₀ := by
    have h1 := curry_arrowEndpoint 1 hMap
    rw [curry_uncurry] at h1
    rw [← h1, Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  have hinv_proj : curry (relNerveArrowToInvUncurry F u y₀) ≫
      (ihom (Δ[1] : SSet.{u})).map (relativeNerveProjection F) =
      stdSimplex.isTerminalObj₀.from P ≫ functionSpaceDiagramPoint (nerveEdge u) := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry]
    have hfv : uncurry (stdSimplex.isTerminalObj₀.from P ≫ functionSpaceDiagramPoint (nerveEdge u)) =
        fst (Δ[1] : SSet.{u}) P ≫ nerveEdge u := by
      have h0 : stdSimplex.isTerminalObj₀.from P =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [h0]
      exact LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint (nerveEdge u) P
    rw [hfv]
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro sp; rfl
  let invMid : P ⟶ pullback ((ihom (Δ[1] : SSet.{u})).map (relativeNerveProjection F))
      (functionSpaceDiagramPoint (nerveEdge u)) :=
    pullback.lift (curry (relNerveArrowToInvUncurry F u y₀))
      (stdSimplex.isTerminalObj₀.from P) hinv_proj
  have hinv_tgt : invMid ≫ pullback.fst _ _ ≫ arrowEndpoint (relativeNerve F) 1 =
      stdSimplex.isTerminalObj₀.from P ≫
        SSet.const ((relativeNerveFiberInclusion F b).app (op ⦋0⦌) y₀) := by
    rw [← Category.assoc, pullback.lift_fst, curry_arrowEndpoint 1, SSet.comp_const]
    have hconst_fib : (SSet.const ((relativeNerveFiberInclusion F b).app (op ⦋0⦌) y₀) :
        P ⟶ relativeNerve F) = (SSet.const y₀ : P ⟶ F.obj b) ≫ relativeNerveFiberInclusion F b := by
      rw [SSet.const_comp]
    rw [hconst_fib]
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro p
    refine HigherToposTheory.RelativeNerve.Simplex.ext_value ?_ fun j ↦ heq_of_eq ?_
    · refine ComposableArrows.ext (fun _ ↦ rfl) fun k hk ↦ ?_
      change (ComposableArrows.mk₁ u).map (homOfLE (le_refl (1 : Fin 2))) =
        eqToHom rfl ≫ 𝟙 b ≫ eqToHom rfl
      erw [(ComposableArrows.mk₁ u).map_id 1, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    · have h2 := ConcreteCategory.congr_hom (congr_app hh1 (op d)) p
      change ((relNerveArrowToInvUncurry F u y₀).app (op d)
          ((leftCylinderEndpoint (1 : Fin 2) P).app (op d) p)).value j = _
      dsimp only [relNerveArrowToInvUncurry]
      rw [relNerveArrowToInvUncurryAux_value_one F u _ _ _ d _ j rfl]
      erw [eqToHom_refl, F.map_id, Category.comp_id]
      exact congrArg (fun x ↦ stdSimplex.map _ ≫ SSet.yonedaEquiv.symm x) h2
  pullback.lift invMid (stdSimplex.isTerminalObj₀.from P) hinv_tgt

private theorem relNerveArrowTo_hom_inv_aux {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a b : C} (u : a ⟶ b) {R : SSet.{u}}
    (unc : (Δ[1] : SSet.{u}) ⊗ R ⟶ relativeNerve F)
    (src : R ⟶ F.obj a)
    (hunc_base : ∀ (d : SimplexCategory) (sz : ((Δ[1] : SSet.{u}) ⊗ R).obj (op d)),
      (unc.app (op d) sz).base =
        (nerve C).map (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) R).app (op d) sz)).op
          (ComposableArrows.mk₁ u))
    (hunc_left0 : leftCylinderEndpoint (0 : Fin 2) R ≫ unc =
      src ≫ relativeNerveFiberInclusion F a)
    (d : SimplexCategory) (sz : ((Δ[1] : SSet.{u}) ⊗ R).obj (op d)) (j : Fin (d.len + 1))
    (h0 : (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) R).app (op d) sz)).toOrderHom j = 0) :
    let σ := unc.app (op d) sz
    let z := (snd (Δ[1] : SSet.{u}) R).app (op d) sz
    have hbase_j : σ.base.obj j = a := by
      rw [hunc_base d sz]
      change (ComposableArrows.mk₁ u).obj
        ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) R).app (op d) sz)).toOrderHom j) = a
      rw [h0]; rfl
    stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
        SSet.yonedaEquiv.symm (src.app (op d) z) =
      σ.value j ≫ F.map (eqToHom hbase_j) := by
  intro σ z hbase_j
  let s := (fst (Δ[1] : SSet.{u}) R).app (op d) sz
  let inc := HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)
  have hsz0 : ((Δ[1] : SSet.{u}) ⊗ R).map inc.op sz =
      (leftCylinderEndpoint (0 : Fin 2) R).app (op ⦋j.val⦌) (R.map inc.op z) := by
    apply Prod.ext
    · apply stdSimplex.objEquiv.injective; ext k : 3
      have hk : inc.toOrderHom k ≤ j := Fin.mk_le_mk.2 (Nat.le_of_lt_succ k.isLt)
      have hle0 := (stdSimplex.objEquiv s).toOrderHom.monotone hk
      rw [h0] at hle0
      exact le_antisymm hle0 (Fin.zero_le _)
    · rfl
  have hnat : σ.restrict inc = unc.app (op ⦋j.val⦌) (((Δ[1] : SSet.{u}) ⊗ R).map inc.op sz) :=
    (ConcreteCategory.congr_hom (unc.naturality inc.op) sz).symm
  have hsrc_eq : unc.app (op ⦋j.val⦌)
      ((leftCylinderEndpoint (0 : Fin 2) R).app (op ⦋j.val⦌) (R.map inc.op z)) =
      HigherToposTheory.RelativeNerve.constantBaseSimplex F a ⦋j.val⦌
        (src.app (op ⦋j.val⦌) (R.map inc.op z)) :=
    ConcreteCategory.congr_hom (congr_app hunc_left0 (op ⦋j.val⦌)) (R.map inc.op z)
  have hsrc_nat : src.app (op ⦋j.val⦌) (R.map inc.op z) =
      (F.obj a).map inc.op (src.app (op d) z) :=
    ConcreteCategory.congr_hom (src.naturality inc.op) z
  have hrest_eq : σ.restrict inc = HigherToposTheory.RelativeNerve.constantBaseSimplex F a
      ⦋j.val⦌ ((F.obj a).map inc.op (src.app (op d) z)) :=
    hnat.trans ((congrArg (unc.app (op ⦋j.val⦌)) hsz0).trans
      (hsrc_eq.trans (congrArg (HigherToposTheory.RelativeNerve.constantBaseSimplex F a ⦋j.val⦌)
        hsrc_nat)))
  have hv := simplex_last_eq F hrest_eq (by
    change σ.base.obj (inc.toOrderHom (Fin.last j.val)) = a
    have hjj : inc.toOrderHom (Fin.last j.val) = j := Fin.ext rfl
    rw [hjj]; exact hbase_j) rfl
  rw [eqToHom_refl, F.map_id, Category.comp_id] at hv
  have hpr : HigherToposTheory.RelativeNerve.prefixRestriction inc (Fin.last j.val) =
      𝟙 ⦋j.val⦌ := by ext k : 3; rfl
  have hvR : (HigherToposTheory.RelativeNerve.constantBaseSimplex F a ⦋j.val⦌
      ((F.obj a).map inc.op (src.app (op d) z))).value (Fin.last j.val) =
      stdSimplex.map inc ≫ SSet.yonedaEquiv.symm (src.app (op d) z) := by
    change stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (le_refl j.val)) ≫ _ = _
    rw [prefixInclusion_refl]
    erw [stdSimplex.map_id, Category.id_comp]
    exact (SSet.yonedaEquiv_symm_naturality_left inc _).symm
  rw [hvR] at hv
  have hvL : (σ.restrict inc).value (Fin.last j.val) ≫
      F.map (eqToHom (show (σ.restrict inc).base.obj (Fin.last j.val) = a from by
        change σ.base.obj (inc.toOrderHom (Fin.last j.val)) = a
        have hjj : inc.toOrderHom (Fin.last j.val) = j := Fin.ext rfl
        rw [hjj]; exact hbase_j)) =
      σ.value j ≫ F.map (eqToHom hbase_j) := by
    dsimp only [HigherToposTheory.RelativeNerve.Simplex.restrict]
    rw [hpr]
    erw [stdSimplex.map_id, Category.id_comp]
    have hjj : inc.toOrderHom (Fin.last j.val) = j := Fin.ext rfl
    have aux : ∀ (j' : Fin (d.len + 1)) (hj : j' = j) (h' : σ.base.obj j' = a),
        HEq (σ.value j' ≫ F.map (eqToHom h')) (σ.value j ≫ F.map (eqToHom hbase_j)) := by
      rintro _ rfl _; exact HEq.rfl
    exact eq_of_heq (aux (inc.toOrderHom (Fin.last j.val)) hjj _)
  exact hv.symm.trans hvL

private theorem relNerveArrowTo_hom_inv {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) {a b : C}
    (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    relNerveArrowToHom F u y₀ ≫ relNerveArrowToInv F u y₀ = 𝟙 _ := by
  let P := pullback (F.map u) (fixedTargetSource (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ F.obj b))
  let xMap : P ⟶ F.obj a := pullback.fst _ _
  let hMap : (Δ[1] : SSet.{u}) ⊗ P ⟶ F.obj b :=
    uncurry (pullback.snd _ _ ≫ pullback.fst (arrowEndpoint (F.obj b) 1) (SSet.const y₀))
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [relNerveArrowToInv, Category.assoc, pullback.lift_fst, Category.id_comp]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro sz
      let s := (fst (Δ[1] : SSet.{u}) _).app (op d) sz
      let z := (snd (Δ[1] : SSet.{u}) _).app (op d) sz
      let σ := (relNerveArrowToUncurry F u y₀).app (op d) sz
      have hbase := relNerveArrowToUncurry_base F u y₀ d sz
      refine HigherToposTheory.RelativeNerve.Simplex.ext_value hbase.symm fun j ↦ ?_
      let sp := ((Δ[1] : SSet.{u}) ◁ relNerveArrowToHom F u y₀).app (op d) sz
      have hsp_fst : (fst (Δ[1] : SSet.{u}) P).app (op d) sp = s := rfl
      have hx : xMap.app (op d) ((snd (Δ[1] : SSet.{u}) P).app (op d) sp) =
          (relNerveArrowToSrcMap F u y₀).app (op d) z := by
        change (relNerveArrowToHom F u y₀ ≫ xMap).app (op d) z = _
        dsimp only [relNerveArrowToHom, xMap]; rw [pullback.lift_fst]
      have hh : hMap.app (op d) sp =
          (uncurry (relNerveArrowToArrMap F u y₀)).app (op d) sz := by
        have h1 : relNerveArrowToHom F u y₀ ≫
            pullback.snd (F.map u) (fixedTargetSource (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ F.obj b)) ≫
            pullback.fst (arrowEndpoint (F.obj b) 1) (SSet.const y₀) =
            relNerveArrowToArrMap F u y₀ := by
          dsimp only [relNerveArrowToHom]
          rw [← Category.assoc, pullback.lift_snd, pullback.lift_fst]
        change (((Δ[1] : SSet.{u}) ◁ relNerveArrowToHom F u y₀) ≫ hMap).app (op d) sz = _
        rw [← h1, uncurry_natural_left]
      have hcast : ∀ {c₁ c₂ : C} (he : c₁ = c₂) (f : (Δ[j.val] : SSet.{u}) ⟶ F.obj c₁)
          (g : (Δ[j.val] : SSet.{u}) ⟶ F.obj c₂),
          f ≫ F.map (eqToHom he) = g → HEq f g := by
        intro c₁ c₂ he f g hfg; subst he; simp at hfg; exact heq_of_eq hfg
      by_cases h0 : (stdSimplex.objEquiv s).toOrderHom j = 0
      · have h0' : (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d) sp)).toOrderHom j = 0 := h0
        have hbase_j : σ.base.obj j = a := by
          rw [hbase]
          change (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv s).toOrderHom j) = a
          rw [h0]; rfl
        let inc := HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)
        have hprefix : stdSimplex.map inc ≫ SSet.yonedaEquiv.symm
            ((relNerveArrowToSrcMap F u y₀).app (op d) z) =
            σ.value j ≫ F.map (eqToHom hbase_j) :=
          relNerveArrowTo_hom_inv_aux F u (relNerveArrowToUncurry F u y₀)
            (relNerveArrowToSrcMap F u y₀) (relNerveArrowToUncurry_base F u y₀)
            (relNerveArrowToUncurry_left0 F u y₀) d sz j h0
        have hgoal : (stdSimplex.map inc ≫ SSet.yonedaEquiv.symm
            (xMap.app (op d) ((snd (Δ[1] : SSet.{u}) P).app (op d) sp)) ≫
            F.map (eqToHom (by
              change a = (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d) sp)).toOrderHom j)
              rw [h0']; rfl))) =
            σ.value j ≫ F.map (eqToHom (congrArg (fun c : ComposableArrows C d.len ↦ c.obj j) hbase)) := by
          rw [hx, ← Category.assoc, hprefix, Category.assoc, ← Functor.map_comp, eqToHom_trans]
        refine (hcast (congrArg (fun c : ComposableArrows C d.len ↦ c.obj j) hbase)
          (σ.value j) _ ?_).symm
        change _ = ((relNerveArrowToInvUncurry F u y₀).app (op d) sp).value j
        exact hgoal.symm.trans (relNerveArrowToInvUncurryAux_value_zero F u xMap hMap _ d sp j h0').symm
      · have h1 : (stdSimplex.objEquiv s).toOrderHom j = 1 := fin2_eq_one_of_ne_zero h0
        have h1' : (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d) sp)).toOrderHom j = 1 := h1
        have hbase_j : σ.base.obj j = b := by
          rw [hbase]
          change (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv s).toOrderHom j) = b
          rw [h1]; rfl
        have hcomp := σ.compatible (Fin.le_last j)
        have hmor : σ.base.map (homOfLE (Fin.le_last j)) ≫
            eqToHom (congrArg (fun c : ComposableArrows C d.len ↦ c.obj (Fin.last d.len)) hbase) ≫
            (ComposableArrows.mk₁ u).map (homOfLE (Fin.le_last _)) = eqToHom hbase_j := by
          have h2 : (stdSimplex.objEquiv s).toOrderHom (Fin.last d.len) = 1 :=
            le_antisymm (Fin.le_last _)
              (h1 ▸ (stdSimplex.objEquiv s).toOrderHom.monotone (Fin.le_last j))
          revert hbase hbase_j; generalize σ.base = b'; intro hbase hbase_j
          subst hbase
          erw [eqToHom_refl, Category.id_comp]
          change (ComposableArrows.mk₁ u).map
              (homOfLE ((stdSimplex.objEquiv s).toOrderHom.monotone (Fin.le_last j))) ≫
            (ComposableArrows.mk₁ u).map (homOfLE (Fin.le_last _)) =
            eqToHom (show (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv s).toOrderHom j) = b from hbase_j)
          rw [← Functor.map_comp]
          have aux : ∀ (x : Fin 2) (hx : x = 1) (he : (ComposableArrows.mk₁ u).obj x = b)
              (hl : x ≤ 1), (ComposableArrows.mk₁ u).map (homOfLE hl) = eqToHom he := by
            rintro _ rfl _ _; exact (ComposableArrows.mk₁ u).map_id 1
          exact aux ((stdSimplex.objEquiv s).toOrderHom j) h1 _ (Fin.le_last _)
        let inc := HigherToposTheory.RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)
        have hhh : stdSimplex.map inc ≫ SSet.yonedaEquiv.symm (hMap.app (op d) sp) =
            σ.value j ≫ F.map (eqToHom hbase_j) := by
          rw [hh]
          dsimp only [relNerveArrowToArrMap, relNerveArrowToArrMapAux]
          rw [uncurry_curry]
          change stdSimplex.map inc ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
          rw [Equiv.symm_apply_apply, ← Category.assoc, hcomp, Category.assoc,
            ← Functor.map_comp, hmor]
        have hgoal : (stdSimplex.map inc ≫ SSet.yonedaEquiv.symm (hMap.app (op d) sp) ≫
            F.map (eqToHom (by
              change b = (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) P).app (op d) sp)).toOrderHom j)
              rw [h1']; rfl))) =
            σ.value j ≫ F.map (eqToHom (congrArg (fun c : ComposableArrows C d.len ↦ c.obj j) hbase)) := by
          rw [← Category.assoc, hhh, Category.assoc, ← Functor.map_comp, eqToHom_trans]
        refine (hcast (congrArg (fun c : ComposableArrows C d.len ↦ c.obj j) hbase)
          (σ.value j) _ ?_).symm
        change _ = ((relNerveArrowToInvUncurry F u y₀).app (op d) sp).value j
        exact hgoal.symm.trans (relNerveArrowToInvUncurryAux_value_one F u xMap hMap _ d sp j h1').symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem relNerveArrowTo_inv_hom {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) {a b : C}
    (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    relNerveArrowToInv F u y₀ ≫ relNerveArrowToHom F u y₀ = 𝟙 _ := by
  let P := pullback (F.map u) (fixedTargetSource (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ F.obj b))
  let xMap : P ⟶ F.obj a := pullback.fst _ _
  let hMap : (Δ[1] : SSet.{u}) ⊗ P ⟶ F.obj b :=
    uncurry (pullback.snd _ _ ≫ pullback.fst (arrowEndpoint (F.obj b) 1) (SSet.const y₀))
  have hh0 : leftCylinderEndpoint (0 : Fin 2) P ≫ hMap = xMap ≫ F.map u := by
    have h1 := curry_arrowEndpoint 0 hMap
    rw [curry_uncurry] at h1
    rw [← h1, Category.assoc]
    exact pullback.condition.symm
  have hinv_fst : relNerveArrowToInv F u y₀ ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      curry (relNerveArrowToInvUncurry F u y₀) := by
    dsimp only [relNerveArrowToInv]
    rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]
  apply pullback.hom_ext
  · rw [Category.assoc, relNerveArrowToHom, pullback.lift_fst, Category.id_comp]
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro p
    have h1 : HigherToposTheory.RelativeNerve.constantBaseSimplex F a d
        ((relNerveArrowToInv F u y₀ ≫ relNerveArrowToSrcMap F u y₀).app (op d) p) =
        (leftCylinderEndpoint (0 : Fin 2) P ≫ relNerveArrowToInvUncurry F u y₀).app (op d) p := by
      have hcur := curry_arrowEndpoint 0 (relNerveArrowToInvUncurry F u y₀)
      have h2 : relNerveArrowToInv F u y₀ ≫ relNerveArrowToSrcMap F u y₀ ≫
          relativeNerveFiberInclusion F a =
          curry (relNerveArrowToInvUncurry F u y₀) ≫ arrowEndpoint (relativeNerve F) 0 := by
        rw [← hinv_fst, Category.assoc, Category.assoc]
        congr 1
        exact (HigherToposTheory.isPullback_relativeNerveFiber F a).lift_fst _ _ _
      exact ConcreteCategory.congr_hom (congr_app (h2.trans hcur) (op d)) p
    have h2 := simplex_last_eq F h1 rfl rfl
    erw [eqToHom_refl, F.map_id, Category.comp_id, Category.comp_id] at h2
    apply SSet.yonedaEquiv.symm.injective
    have hL : (HigherToposTheory.RelativeNerve.constantBaseSimplex F a d
        ((relNerveArrowToInv F u y₀ ≫ relNerveArrowToSrcMap F u y₀).app (op d) p)).value
        (Fin.last d.len) =
        SSet.yonedaEquiv.symm ((relNerveArrowToInv F u y₀ ≫ relNerveArrowToSrcMap F u y₀).app (op d) p) := by
      change stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (le_refl d.len)) ≫ _ = _
      rw [prefixInclusion_refl]
      erw [stdSimplex.map_id, Category.id_comp]
    have hR : ((leftCylinderEndpoint (0 : Fin 2) P ≫ relNerveArrowToInvUncurry F u y₀).app (op d) p).value
        (Fin.last d.len) = SSet.yonedaEquiv.symm (xMap.app (op d) p) := by
      change ((relNerveArrowToInvUncurry F u y₀).app (op d)
        ((leftCylinderEndpoint (0 : Fin 2) P).app (op d) p)).value (Fin.last d.len) = _
      dsimp only [relNerveArrowToInvUncurry]
      rw [relNerveArrowToInvUncurryAux_value_zero F u _ _ _ d _ _ rfl, prefixInclusion_refl]
      erw [eqToHom_refl, F.map_id, Category.comp_id, stdSimplex.map_id, Category.id_comp]
      rfl
    exact hL.symm.trans (h2.trans hR)
  · rw [Category.assoc, relNerveArrowToHom, pullback.lift_snd, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left]
      dsimp only [relNerveArrowToArrMap, relNerveArrowToArrMapAux]
      rw [uncurry_curry]
      apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro sp
      let s := (fst (Δ[1] : SSet.{u}) P).app (op d) sp
      let p := (snd (Δ[1] : SSet.{u}) P).app (op d) sp
      have h2 : (((Δ[1] : SSet.{u}) ◁ relNerveArrowToInv F u y₀) ≫
          relNerveArrowToUncurry F u y₀).app (op d) sp =
          (relNerveArrowToInvUncurry F u y₀).app (op d) sp := by
        dsimp only [relNerveArrowToUncurry]
        rw [← uncurry_natural_left, hinv_fst, uncurry_curry]
      have hstep := simplex_last_eq F h2
        (congrArg (fun c : ComposableArrows C d.len ↦ c.obj (Fin.last d.len))
          (relNerveArrowToUncurry_base F u y₀ d (((Δ[1] : SSet.{u}) ◁ relNerveArrowToInv F u y₀).app
            (op d) sp))) rfl
      by_cases h0 : (stdSimplex.objEquiv s).toOrderHom (Fin.last d.len) = 0
      · have hsp0 : sp = (leftCylinderEndpoint (0 : Fin 2) P).app (op d) p := by
          apply Prod.ext
          · apply stdSimplex.objEquiv.injective; ext k : 3
            have hle := (stdSimplex.objEquiv s).toOrderHom.monotone (Fin.le_last k)
            rw [h0] at hle; exact le_antisymm hle (Fin.zero_le _)
          · rfl
        have hh0' := ConcreteCategory.congr_hom (congr_app hh0 (op d)) p
        have hL : SSet.yonedaEquiv (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
            (le_refl d.len)) ≫ SSet.yonedaEquiv.symm (xMap.app (op d) p) ≫
            F.map (eqToHom (show a = (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv s).toOrderHom
                (Fin.last d.len)) from by rw [h0]; rfl) ≫
              eqToHom rfl ≫ (ComposableArrows.mk₁ u).map (homOfLE (Fin.le_last _)))) =
            (F.map u).app (op d) (xMap.app (op d) p) := by
          rw [prefixInclusion_refl]
          erw [stdSimplex.map_id, Category.id_comp]
          have hmor : eqToHom (show a = (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv s).toOrderHom
                (Fin.last d.len)) from by rw [h0]; rfl) ≫
              eqToHom rfl ≫ (ComposableArrows.mk₁ u).map (homOfLE (Fin.le_last _)) = u := by
            generalize (stdSimplex.objEquiv s).toOrderHom (Fin.last d.len) = z0 at h0 ⊢
            subst h0; simp [ComposableArrows.mk₁]
          rw [hmor, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        change SSet.yonedaEquiv (_ ≫ F.map (_ ≫ (ComposableArrows.mk₁ u).map (homOfLE (Fin.le_last _)))) =
          hMap.app (op d) sp
        erw [Functor.map_comp, ← Category.assoc, hstep]
        dsimp only [relNerveArrowToInvUncurry]
        rw [relNerveArrowToInvUncurryAux_value_zero F u _ _ _ d sp _ h0]
        erw [Category.assoc, Category.assoc, ← Functor.map_comp, Category.assoc, ← Functor.map_comp]
        have hR : hMap.app (op d) sp = (F.map u).app (op d) (xMap.app (op d) p) := by
          rw [hsp0]; exact hh0'
        rw [hR]
        exact hL
      · have h1' : (stdSimplex.objEquiv s).toOrderHom (Fin.last d.len) = 1 :=
          fin2_eq_one_of_ne_zero h0
        have hL : SSet.yonedaEquiv (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
            (le_refl d.len)) ≫ SSet.yonedaEquiv.symm (hMap.app (op d) sp) ≫
            F.map (eqToHom (show b = (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv s).toOrderHom
                (Fin.last d.len)) from by rw [h1']; rfl) ≫
              eqToHom rfl ≫ (ComposableArrows.mk₁ u).map (homOfLE (Fin.le_last _)))) =
            hMap.app (op d) sp := by
          rw [prefixInclusion_refl]
          erw [stdSimplex.map_id, Category.id_comp]
          have hmor : eqToHom (show b = (ComposableArrows.mk₁ u).obj ((stdSimplex.objEquiv s).toOrderHom
                (Fin.last d.len)) from by rw [h1']; rfl) ≫
              eqToHom rfl ≫ (ComposableArrows.mk₁ u).map (homOfLE (Fin.le_last _)) = 𝟙 b := by
            generalize (stdSimplex.objEquiv s).toOrderHom (Fin.last d.len) = z1 at h1' ⊢
            subst h1'
            erw [eqToHom_refl, Category.id_comp, Category.id_comp]
            exact (ComposableArrows.mk₁ u).map_id 1
          rw [hmor, F.map_id, Category.comp_id, Equiv.apply_symm_apply]
        change SSet.yonedaEquiv (_ ≫ F.map (_ ≫ (ComposableArrows.mk₁ u).map (homOfLE (Fin.le_last _)))) =
          hMap.app (op d) sp
        erw [Functor.map_comp, ← Category.assoc, hstep]
        dsimp only [relNerveArrowToInvUncurry]
        rw [relNerveArrowToInvUncurryAux_value_one F u _ _ _ d sp _ h1']
        erw [Category.assoc, Category.assoc, ← Functor.map_comp, Category.assoc, ← Functor.map_comp]
        exact hL
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Strict isomorphism
`RelNerveArrowTo F u y₀ ≅ pullback (F.map u) (fixedTargetSource (SSet.const y₀))`. -/
def relNerveArrowToIso {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) {a b : C}
    (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    RelNerveArrowTo F u y₀ ≅
      pullback (F.map u) (fixedTargetSource (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ F.obj b)) where
  hom := relNerveArrowToHom F u y₀
  inv := relNerveArrowToInv F u y₀
  hom_inv_id := relNerveArrowTo_hom_inv F u y₀
  inv_hom_id := relNerveArrowTo_inv_hom F u y₀

theorem relNerveArrowToIso_hom_fst {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) {a b : C}
    (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    (relNerveArrowToIso F u y₀).hom ≫
      pullback.fst (F.map u) (fixedTargetSource (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ F.obj b)) =
      relNerveArrowToSrcMap F u y₀ :=
  pullback.lift_fst _ _ _

/-- The forgetful map `RelNerveArrowTo F u y₀ ⟶ (ihom Δ[1]).obj (relativeNerve F)`. -/
@[expose] def relNerveArrowToEdgeMap {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) {a b : C}
    (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌) :
    RelNerveArrowTo F u y₀ ⟶ (ihom (Δ[1] : SSet.{u})).obj (relativeNerve F) :=
  pullback.fst _ _ ≫
    pullback.fst ((ihom (Δ[1] : SSet.{u})).map (relativeNerveProjection F))
      (functionSpaceDiagramPoint (nerveEdge u))

/-- On a vertex `v` of `RelNerveArrowTo F u y₀`, the fixed-target arrow edge of
`(relNerveArrowToIso F u y₀).hom v` coincides with `edgeTargetValue` of the underlying edge
`e : Δ[1] ⟶ relativeNerve F` transported along `hobj1 : (SSet.yonedaEquiv e).base.obj 1 = b`. -/
theorem fixedTargetArrowEdge_relNerveArrowToIso_hom {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) {a b : C} (u : a ⟶ b) (y₀ : (F.obj b) _⦋0⦌)
    (v : (RelNerveArrowTo F u y₀) _⦋0⦌) :
    let e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F :=
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) (relativeNerve F)).symm
        ((relNerveArrowToEdgeMap F u y₀).app (op ⦋0⦌) v)
    ∀ hobj1 : (SSet.yonedaEquiv e).base.obj 1 = b,
      fixedTargetArrowEdge y₀
        (((relNerveArrowToIso F u y₀).hom ≫
          pullback.snd (F.map u) (fixedTargetSource (SSet.const y₀))).app (op ⦋0⦌) v) =
      HigherToposTheory.RelativeNerve.edgeTargetValue e ≫ F.map (eqToHom hobj1) := by
  intro e hobj1
  have hf : (relNerveArrowToIso F u y₀).hom ≫
      pullback.snd (F.map u) (fixedTargetSource (SSet.const y₀)) ≫
      pullback.fst (arrowEndpoint (F.obj b) 1) (SSet.const y₀) =
      relNerveArrowToArrMap F u y₀ := by
    dsimp only [relNerveArrowToIso, relNerveArrowToHom]
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_fst]
  have hf0 := ConcreteCategory.congr_hom (congr_app hf (op ⦋0⦌)) v
  apply SSet.yonedaEquiv.injective
  have hlhs : SSet.yonedaEquiv (fixedTargetArrowEdge y₀
      (((relNerveArrowToIso F u y₀).hom ≫
        pullback.snd (F.map u) (fixedTargetSource (SSet.const y₀))).app (op ⦋0⦌) v)) =
      (uncurry (SSet.const v ≫ relNerveArrowToArrMap F u y₀)).app (op ⦋1⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) := by
    dsimp only [fixedTargetArrowEdge]
    have h1 : (pullback.fst (arrowEndpoint (F.obj b) 1) (SSet.const y₀)).app (op ⦋0⦌)
        (((relNerveArrowToIso F u y₀).hom ≫
          pullback.snd (F.map u) (fixedTargetSource (SSet.const y₀))).app (op ⦋0⦌) v) =
        (relNerveArrowToArrMap F u y₀).app (op ⦋0⦌) v := hf0
    rw [h1]
    have h2 : SSet.const v ≫ relNerveArrowToArrMap F u y₀ =
        functionSpaceDiagramPoint
          ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) (F.obj b)).symm
            ((relNerveArrowToArrMap F u y₀).app (op ⦋0⦌) v)) := by
      rw [SSet.const_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply,
        SSet.yonedaEquiv_symm_zero]
    rw [h2]
    have hfv := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) (F.obj b)).symm
        ((relNerveArrowToArrMap F u y₀).app (op ⦋0⦌) v)) Δ[0]
    have hfv' : uncurry (functionSpaceDiagramPoint
        ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) (F.obj b)).symm
          ((relNerveArrowToArrMap F u y₀).app (op ⦋0⦌) v))) =
        fst (Δ[1] : SSet.{u}) Δ[0] ≫
          (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) (F.obj b)).symm
            ((relNerveArrowToArrMap F u y₀).app (op ⦋0⦌) v) := by
      simpa using hfv
    rw [hfv']
    rfl
  rw [hlhs, uncurry_natural_left]
  dsimp only [relNerveArrowToArrMap, relNerveArrowToArrMapAux]
  rw [uncurry_curry]
  let p1 : ((Δ[1] : SSet.{u}) ⊗ RelNerveArrowTo F u y₀).obj (op ⦋1⦌) :=
    ((Δ[1] : SSet.{u}) ◁ (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)).app (op ⦋1⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
  have hunc : (relNerveArrowToUncurry F u y₀).app (op ⦋1⦌) p1 = SSet.yonedaEquiv e := by
    have hcur : ((Δ[1] : SSet.{u}) ◁ (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)) ≫
        relNerveArrowToUncurry F u y₀ = fst (Δ[1] : SSet.{u}) Δ[0] ≫ e := by
      dsimp only [relNerveArrowToUncurry]
      rw [← uncurry_natural_left, SSet.const_comp]
      have hfv := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint e Δ[0]
      have hpt : SSet.const ((relNerveArrowToEdgeMap F u y₀).app (op ⦋0⦌) v) =
          functionSpaceDiagramPoint e := by
        dsimp only [e, functionSpaceDiagramPoint]
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_zero]
      change uncurry (SSet.const ((relNerveArrowToEdgeMap F u y₀).app (op ⦋0⦌) v)) = _
      rw [hpt]
      simpa using hfv
    exact congrArg (fun f : ((Δ[1] : SSet.{u}) ⊗ Δ[0]).obj (op ⦋1⦌) ⟶ (relativeNerve F).obj (op ⦋1⦌) ↦
      f (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))) (congr_app hcur (op ⦋1⦌))
  have hbase1 : (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) (RelNerveArrowTo F u y₀)).app
      (op ⦋1⦌) p1)).toOrderHom (Fin.last 1) = (1 : Fin 2) := by
    have hfst : (fst (Δ[1] : SSet.{u}) (RelNerveArrowTo F u y₀)).app (op ⦋1⦌) p1 =
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := rfl
    rw [hfst]; rfl
  have hmor : (ComposableArrows.mk₁ u).map (homOfLE (Fin.le_last
      ((stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) (RelNerveArrowTo F u y₀)).app
        (op ⦋1⦌) p1)).toOrderHom (Fin.last 1)))) =
      eqToHom (by rw [hbase1]; rfl) := by
    generalize (stdSimplex.objEquiv ((fst (Δ[1] : SSet.{u}) (RelNerveArrowTo F u y₀)).app
      (op ⦋1⦌) p1)).toOrderHom (Fin.last 1) = z at hbase1 ⊢
    subst hbase1
    exact (ComposableArrows.mk₁ u).map_id 1
  change SSet.yonedaEquiv (((relNerveArrowToUncurry F u y₀).app (op ⦋1⦌) p1).value (Fin.last 1) ≫
      F.map (eqToHom _ ≫ (ComposableArrows.mk₁ u).map (homOfLE (Fin.le_last _)))) =
    SSet.yonedaEquiv (HigherToposTheory.RelativeNerve.edgeTargetValue e ≫ F.map (eqToHom hobj1))
  congr 1
  erw [hmor, eqToHom_trans]
  exact simplex_last_eq F hunc _ hobj1

end

end HigherAlgebra.BarrBeck
