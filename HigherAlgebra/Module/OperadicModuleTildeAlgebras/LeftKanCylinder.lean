module

public import HigherAlgebra.AdjointableDiagrams.CartesianCylinder
public import HigherAlgebra.Module.OperadicModuleTildeAlgebras.PushforwardReduction
public import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
public import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherAlgebra.AdjointableDiagrams.CylinderMappingSpaces
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.RelativeLimitFinality
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.RelativeLeftKanExtensionAt
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne

/-!
# Cartesian cylinder and left Kan extension reduction for HA 3.4.1.3

This helper module builds the Cartesian cylinder `M = cylinder γO` over `Δ[1]`, identifies its
fibers `M₀ ≅ KO` and `M₁ ≅ O ⊗ Δ[1]`, defines the full subcomplex `XSub γO q` of `Fun_{/O}(M, C)`,
characterizes `q`-left Kan extensions along `M₀ ↪ M`, constructs the section `sectionM` and
restrictions `res₀`, `res₁` satisfying `sectionM ≫ res₀ = 𝟙` and `sectionM ≫ res₁ = thetaKO`,
and proves `trivialKanFibrations res₀` and `categoricalEquivalences sectionM`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherAlgebra.AdjointableDiagrams HigherAlgebra.Operad
open HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
open Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge fullSubcategory intervalMax
  overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv trivialKanFibrations)
open HigherToposTheory.CartesianIntervalCorrespondence (crossEdgeOver totalOver)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.PointwiseKanExtension (IsPointwiseRelativeLeftKanExtension
  IsRelativeColimitDiagram pointwiseExtensions pointwiseRestriction pointwiseRestriction_ι_assoc
  relativeLink trivialKanFibrations_pointwiseRestriction)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (IsFinal functionSpaceDiagramPoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Module.OperadicModuleTildeAlgebras

noncomputable section

section CartesianCylinderAndLeftKan

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
  (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))

/-- The Cartesian cylinder `M = cylinder γO` over `Δ[1]`. -/
abbrev M (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u})) : SSet.{u} :=
  CartesianCylinder.cylinder γO

/-- The Cartesian fibration `pM : M ⟶ Δ[1]`. -/
abbrev pM (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u})) : M γO ⟶ Δ[1] :=
  CartesianCylinder.projection γO

/-- The retraction `rM : M ⟶ KO r`. -/
abbrev rM (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u})) : M γO ⟶ (KO r : SSet.{u}) :=
  CartesianCylinder.toBase γO

/-- The structure map `πM_O : M ⟶ O` defined as `rM ≫ e₁`. -/
abbrev πM_O (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u})) : M γO ⟶ O :=
  rM γO ≫ e₁ r

/-- The object property selecting the fiber `M₀` over `0 ∈ Δ[1]`. -/
def P₀ (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u})) :
    ObjectProperty (M γO).HomotopyCategory :=
  fun x ↦ (pM γO).app (op ⦋0⦌) (HomotopyCategory.objEquiv x) = v0

/-- The object property selecting the fiber `M₁` over `1 ∈ Δ[1]`. -/
def P₁ (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u})) :
    ObjectProperty (M γO).HomotopyCategory :=
  fun x ↦ (pM γO).app (op ⦋0⦌) (HomotopyCategory.objEquiv x) = v1

theorem colored_const_v0_false {K : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (x : (HigherToposTheory.CartesianIntervalCorrespondence.colored
      (Over.mk (SSet.const v0 : K ⟶ Δ[1])) : SSet.{u}).obj d) : False := by
  have hmem : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := x.2 (by
    refine Finset.mem_image.2 ⟨0, Finset.mem_univ _, ?_⟩
    rfl)
  exact (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))) hmem

theorem colored_const_v1_mem {K : SSet.{u}} {d : SimplexCategoryᵒᵖ} (x : K.obj d) :
    x ∈ (HigherToposTheory.CartesianIntervalCorrespondence.colored
      (Over.mk (SSet.const v1 : K ⟶ Δ[1]))).obj d := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
  exact Finset.mem_singleton.2 rfl

/-- Inclusion of `M₀ ≅ KO` into `M` over `Δ[1]`, defined via `probeEquiv`. -/
def i₀MOver : Over.mk (SSet.const v0 : (KO r : SSet.{u}) ⟶ Δ[1]) ⟶ totalOver γO :=
  (HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv γO
    (Over.mk (SSet.const v0 : (KO r : SSet.{u}) ⟶ Δ[1]))).symm
    ⟨𝟙 (KO r : SSet.{u}),
      { app := fun _ ↦ TypeCat.ofHom fun x ↦ (colored_const_v0_false x).elim
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
          (colored_const_v0_false x).elim },
      by ext d x; exact (colored_const_v0_false x).elim⟩

/-- Inclusion of `M₀ ≅ KO` into `M`. -/
abbrev i₀M : (KO r : SSet.{u}) ⟶ M γO := (i₀MOver γO).left

omit [O.Quasicategory] in
theorem i₀M_proj : i₀M γO ≫ pM γO = SSet.const v0 := Over.w (i₀MOver γO)

omit [O.Quasicategory] in
theorem i₀M_rM : i₀M γO ≫ rM γO = 𝟙 (KO r : SSet.{u}) := by
  rw [← HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
  dsimp only [i₀MOver]
  rw [Equiv.apply_symm_apply]

/-- Inclusion of `M₁ ≅ O ⊗ Δ[1]` into `M` over `Δ[1]`, defined via `probeEquiv`. -/
def i₁MOver : Over.mk (SSet.const v1 : O ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1]) ⟶ totalOver γO :=
  (HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv γO
    (Over.mk (SSet.const v1 : O ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1]))).symm
    ⟨γO,
      (HigherToposTheory.CartesianIntervalCorrespondence.colored
        (Over.mk (SSet.const v1 : O ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1]))).ι,
      rfl⟩

/-- Inclusion of `M₁ ≅ O ⊗ Δ[1]` into `M`. -/
abbrev i₁M : O ⊗ (Δ[1] : SSet.{u}) ⟶ M γO := (i₁MOver γO).left

omit [O.Quasicategory] in
theorem i₁M_proj : i₁M γO ≫ pM γO = SSet.const v1 := Over.w (i₁MOver γO)

omit [O.Quasicategory] in
theorem i₁M_rM : i₁M γO ≫ rM γO = γO := by
  rw [← HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
  dsimp only [i₁MOver]
  rw [Equiv.apply_symm_apply]

omit [O.Quasicategory] in
theorem fullSubcategory_P₀_proj :
    (fullSubcategory (M γO) (P₀ γO)).ι ≫ pM γO = SSet.const v0 := by
  ext d x
  apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  let v := ((fullSubcategory (M γO) (P₀ γO) : SSet.{u}).map
    (SimplexCategory.const ⦋0⦌ d.unop i).op x)
  have hx : (pM γO).app (op ⦋0⦌) ((fullSubcategory (M γO) (P₀ γO)).ι.app (op ⦋0⦌) v) = v0 :=
    (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 v.2
  have hnat := ConcreteCategory.congr_hom (((fullSubcategory (M γO) (P₀ γO)).ι ≫ pM γO).naturality
    (SimplexCategory.const ⦋0⦌ d.unop i).op) x
  simp only [ConcreteCategory.comp_apply] at hnat
  have hnat' : stdSimplex.asOrderHom (((fullSubcategory (M γO) (P₀ γO)).ι ≫ pM γO).app d x) i =
      stdSimplex.asOrderHom (((fullSubcategory (M γO) (P₀ γO)).ι ≫ pM γO).app (op ⦋0⦌) v) 0 := by
    change stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ d.unop i).op
      (((fullSubcategory (M γO) (P₀ γO)).ι ≫ pM γO).app d x)) 0 = _
    rw [← hnat]
  exact hnat'.trans (congrArg (fun s ↦ stdSimplex.asOrderHom s 0) hx)

omit [O.Quasicategory] in
theorem fullSubcategory_P₁_proj :
    (fullSubcategory (M γO) (P₁ γO)).ι ≫ pM γO = SSet.const v1 := by
  ext d x
  apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  let v := ((fullSubcategory (M γO) (P₁ γO) : SSet.{u}).map
    (SimplexCategory.const ⦋0⦌ d.unop i).op x)
  have hx : (pM γO).app (op ⦋0⦌) ((fullSubcategory (M γO) (P₁ γO)).ι.app (op ⦋0⦌) v) = v1 :=
    (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 v.2
  have hnat := ConcreteCategory.congr_hom (((fullSubcategory (M γO) (P₁ γO)).ι ≫ pM γO).naturality
    (SimplexCategory.const ⦋0⦌ d.unop i).op) x
  simp only [ConcreteCategory.comp_apply] at hnat
  have hnat' : stdSimplex.asOrderHom (((fullSubcategory (M γO) (P₁ γO)).ι ≫ pM γO).app d x) i =
      stdSimplex.asOrderHom (((fullSubcategory (M γO) (P₁ γO)).ι ≫ pM γO).app (op ⦋0⦌) v) 0 := by
    change stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ d.unop i).op
      (((fullSubcategory (M γO) (P₁ γO)).ι ≫ pM γO).app d x)) 0 = _
    rw [← hnat]
  exact hnat'.trans (congrArg (fun s ↦ stdSimplex.asOrderHom s 0) hx)

/-- The full subcomplex `fullSubcategory (M γO) (P₀ γO)` is isomorphic to `KO r`. -/
def M₀Iso : (fullSubcategory (M γO) (P₀ γO) : SSet.{u}) ≅ (KO r : SSet.{u}) where
  hom := (fullSubcategory (M γO) (P₀ γO)).ι ≫ rM γO
  inv := Subcomplex.lift (i₀M γO) (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
    change ((i₀M γO ≫ pM γO).app (op ⦋0⦌) x) = v0
    rw [i₀M_proj]; rfl)
  hom_inv_id := by
    apply (cancel_mono (fullSubcategory (M γO) (P₀ γO)).ι).1
    rw [Category.id_comp, Category.assoc, Subcomplex.lift_ι]
    have h : (Over.homMk (((fullSubcategory (M γO) (P₀ γO)).ι ≫ rM γO) ≫ i₀M γO)
        (by dsimp only [Over.mk_hom]; rw [Category.assoc, i₀M_proj, SSet.comp_const]) :
        Over.mk (SSet.const v0) ⟶ totalOver γO) =
        Over.homMk (fullSubcategory (M γO) (P₀ γO)).ι
          (by dsimp only [Over.mk_hom]; exact fullSubcategory_P₀_proj γO) := by
      refine HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_ext γO ?_ ?_
      · rw [HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate,
          HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
        change (((fullSubcategory (M γO) (P₀ γO)).ι ≫ rM γO) ≫ i₀M γO) ≫ rM γO =
          (fullSubcategory (M γO) (P₀ γO)).ι ≫ rM γO
        rw [Category.assoc, i₀M_rM, Category.comp_id]
      · apply CartesianMonoidalCategory.hom_ext <;> (ext d x; exact (colored_const_v0_false x).elim)
    exact congrArg Over.Hom.left h
  inv_hom_id := by
    rw [← Category.assoc, Subcomplex.lift_ι, i₀M_rM]

/-- The full subcomplex `fullSubcategory (M γO) (P₁ γO)` is isomorphic to `O ⊗ Δ[1]`. -/
def M₁Iso : (fullSubcategory (M γO) (P₁ γO) : SSet.{u}) ≅ O ⊗ (Δ[1] : SSet.{u}) := by
  have hp : (fullSubcategory (M γO) (P₁ γO)).ι ≫ pM γO = SSet.const v1 :=
    fullSubcategory_P₁_proj γO
  let A : Over (Δ[1] : SSet.{u}) := Over.mk (SSet.const v1 :
    (fullSubcategory (M γO) (P₁ γO) : SSet.{u}) ⟶ Δ[1])
  let colIso (K : SSet.{u}) :
      K ≅ (HigherToposTheory.CartesianIntervalCorrespondence.colored
        (Over.mk (SSet.const v1 : K ⟶ Δ[1])) : SSet.{u}) :=
    { hom := Subcomplex.lift (𝟙 K) (fun d x _ ↦ colored_const_v1_mem x)
      inv := (HigherToposTheory.CartesianIntervalCorrespondence.colored
        (Over.mk (SSet.const v1 : K ⟶ Δ[1]))).ι
      hom_inv_id := Subcomplex.lift_ι _ _
      inv_hom_id := by
        apply (cancel_mono (HigherToposTheory.CartesianIntervalCorrespondence.colored _).ι).1
        rw [Category.id_comp, Category.assoc]
        have hl : Subcomplex.lift (𝟙 K) (fun d x _ ↦ colored_const_v1_mem x) ≫
            (HigherToposTheory.CartesianIntervalCorrespondence.colored _).ι = 𝟙 K :=
          Subcomplex.lift_ι _ _
        rw [hl, Category.comp_id] }
  let toM1 : (fullSubcategory (M γO) (P₁ γO) : SSet.{u}) ⟶ O ⊗ (Δ[1] : SSet.{u}) :=
    (colIso _).hom ≫
      (HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv γO A
        (Over.homMk (fullSubcategory (M γO) (P₁ γO)).ι hp)).label
  let fromM1 : O ⊗ (Δ[1] : SSet.{u}) ⟶ (fullSubcategory (M γO) (P₁ γO) : SSet.{u}) :=
    Subcomplex.lift (i₁M γO) (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      change ((i₁M γO ≫ pM γO).app (op ⦋0⦌) x) = v1
      rw [i₁M_proj]; rfl)
  have h1 : fromM1 ≫ toM1 = 𝟙 (O ⊗ (Δ[1] : SSet.{u})) := by
    let fOver : Over.mk (SSet.const v1 : O ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1]) ⟶ A :=
      Over.homMk fromM1 (by dsimp only [A, Over.mk_hom]; rw [SSet.comp_const])
    have hcomp : fOver ≫ Over.homMk (fullSubcategory (M γO) (P₁ γO)).ι hp = i₁MOver γO := by
      apply Over.OverMorphism.ext
      change fromM1 ≫ (fullSubcategory (M γO) (P₁ γO)).ι = i₁M γO
      exact Subcomplex.lift_ι _ _
    have hpre := HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_precomp_label γO
      fOver (Over.homMk (fullSubcategory (M γO) (P₁ γO)).ι hp)
    rw [hcomp] at hpre
    dsimp only [i₁MOver] at hpre
    rw [Equiv.apply_symm_apply] at hpre
    dsimp only [toM1]
    have hcomm : fromM1 ≫ (colIso _).hom =
        (colIso _).hom ≫ HigherToposTheory.CartesianIntervalCorrespondence.coloredMap fOver := by
      apply (cancel_mono (HigherToposTheory.CartesianIntervalCorrespondence.colored A).ι).1
      rw [Category.assoc, Category.assoc,
        HigherToposTheory.CartesianIntervalCorrespondence.coloredMap_ι, ← Category.assoc]
      have hA : (colIso (fullSubcategory (M γO) (P₁ γO) : SSet.{u})).hom ≫
          (HigherToposTheory.CartesianIntervalCorrespondence.colored A).ι = 𝟙 _ :=
        (colIso _).hom_inv_id
      have hO : (colIso (O ⊗ (Δ[1] : SSet.{u}))).hom ≫
          (HigherToposTheory.CartesianIntervalCorrespondence.colored _).ι = 𝟙 _ :=
        (colIso _).hom_inv_id
      rw [Category.assoc fromM1, hA, ← Category.assoc _ _ fOver.left, hO, Category.comp_id,
        Category.id_comp]; rfl
    rw [← Category.assoc, hcomm, Category.assoc, ← hpre]
    exact (colIso _).hom_inv_id
  have h2 : toM1 ≫ fromM1 = 𝟙 (fullSubcategory (M γO) (P₁ γO) : SSet.{u}) := by
    apply (cancel_mono (fullSubcategory (M γO) (P₁ γO)).ι).1
    rw [Category.id_comp, Category.assoc]
    dsimp only [fromM1]
    rw [Subcomplex.lift_ι]
    have h : (Over.homMk (toM1 ≫ i₁M γO)
        (by dsimp only [A, Over.mk_hom]; rw [Category.assoc, i₁M_proj, SSet.comp_const]) :
        A ⟶ totalOver γO) = Over.homMk (fullSubcategory (M γO) (P₁ γO)).ι hp := by
      refine HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_ext γO ?_ ?_
      · rw [HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate,
          HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
        change (toM1 ≫ i₁M γO) ≫ rM γO = (fullSubcategory (M γO) (P₁ γO)).ι ≫ rM γO
        rw [Category.assoc, i₁M_rM]
        dsimp only [toM1]
        rw [Category.assoc,
          ← (HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv γO A
            (Over.homMk (fullSubcategory (M γO) (P₁ γO)).ι hp)).comm,
          ← Category.assoc]
        have hA : (colIso (fullSubcategory (M γO) (P₁ γO) : SSet.{u})).hom ≫
            (HigherToposTheory.CartesianIntervalCorrespondence.colored A).ι = 𝟙 _ :=
          (colIso _).hom_inv_id
        rw [hA, Category.id_comp]
        exact HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate
          γO (Over.homMk (fullSubcategory (M γO) (P₁ γO)).ι hp : A ⟶ totalOver γO)
      · let tOver : A ⟶ Over.mk (SSet.const v1 : O ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1]) :=
          Over.homMk toM1 (by dsimp only [A, Over.mk_hom]; rw [SSet.comp_const])
        have hcomp : tOver ≫ i₁MOver γO =
            Over.homMk (toM1 ≫ i₁M γO)
              (by dsimp only [A, Over.mk_hom]; rw [Category.assoc, i₁M_proj, SSet.comp_const]) := rfl
        rw [← hcomp, HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_precomp_label]
        dsimp only [i₁MOver]
        rw [Equiv.apply_symm_apply,
          HigherToposTheory.CartesianIntervalCorrespondence.coloredMap_ι]
        change (colIso _).inv ≫ (colIso _).hom ≫ _ = _
        rw [(colIso _).inv_hom_id_assoc]
    exact congrArg Over.Hom.left h
  exact ⟨toM1, fromM1, h2, h1⟩

/-- The full subcomplex `X_sub` of `overMappingSpace (Over.mk (πM_O γO)) (Over.mk q)` consisting
of functors `F : M γO ⟶ C` over `O` which are `q`-left Kan extensions of `F|_{M₀}` and whose
restriction to `M₀ ≅ KO` lies in `AlgKO`. -/
def XSub (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u})) (q : C ⟶ O) :
    (overMappingSpace (Over.mk (πM_O γO)) (Over.mk q)).Subcomplex :=
  mapsOverSubcomplex (πM_O γO) q fun F ↦
    IsPointwiseRelativeLeftKanExtension (P₀ γO)
      ((fullSubcategory (M γO) (P₀ γO)).ι ≫ F) q (πM_O γO) F ∧
    ∀ u : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}), IsInertEdgeKO r u →
      IsInertEdge (q ≫ r) (u ≫ i₀M γO ≫ F)

/-- Helper: a `q`-coCartesian edge lying over a constant edge in `O` is an equivalence edge. -/
theorem isEquivalenceEdge_of_isCocartesianEdge_const [InnerFibration q]
    {e : (Δ[1] : SSet.{u}) ⟶ C} (he : IsCocartesianEdge q e) {x : O _⦋0⦌}
    (hx : e ≫ q = SSet.const x) : IsEquivalenceEdge e := by
  obtain ⟨d, rfl⟩ : ∃ d, SSet.yonedaEquiv.symm (Edge.mk' d).edge = e :=
    SSet.yonedaEquiv.symm.surjective e
  rw [isEquivalenceEdge_edge_iff, HigherToposTheory.isIso_homMk_iff_nonempty_invStruct]
  refine nonempty_invStruct_of_isCocartesianEdge (p := q) (Edge.mk' d) he ?_
  refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
  exact SSet.yonedaEquiv.symm.injective
    ((const_eq_yonedaEquiv_symm_edgeId x).symm.trans (hx.symm.trans (SSet.yonedaEquiv_symm_comp _ _)))

/-- Helper: any equivalence edge in `C` is `q`-coCartesian. -/
theorem isCocartesianEdge_of_isEquivalenceEdge [InnerFibration q]
    {e : (Δ[1] : SSet.{u}) ⟶ C} (he : IsEquivalenceEdge e) : IsCocartesianEdge q e := by
  obtain ⟨d, rfl⟩ : ∃ d, SSet.yonedaEquiv.symm (Edge.mk' d).edge = e :=
    SSet.yonedaEquiv.symm.surjective e
  have : IsIso (HomotopyCategory.homMk (Edge.mk' d)) := (isEquivalenceEdge_edge_iff _).1 he
  exact isCocartesianEdge_of_isIso_homMk q (Edge.mk' d)

omit [O.Quasicategory] in
/-- The canonical `pM`-Cartesian edge `(crossEdgeOver γO y).left` maps to the constant edge `γO y`
under `rM γO`. -/
theorem crossEdgeOver_base_eq (y : (O ⊗ (Δ[1] : SSet.{u})) _⦋0⦌) :
    (crossEdgeOver γO y).left ≫ rM γO = SSet.const (γO.app (op ⦋0⦌) y) := by
  have h := HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate
    γO (crossEdgeOver γO y)
  rw [HigherToposTheory.CartesianIntervalCorrespondence.crossEdgeOver_base] at h
  exact h.symm

omit [O.Quasicategory] in
theorem crossEdgeOver_source (y : (O ⊗ (Δ[1] : SSet.{u})) _⦋0⦌) :
    stdSimplex.δ 1 ≫ (crossEdgeOver γO y).left =
      SSet.const ((i₀M γO).app (op ⦋0⦌) (γO.app (op ⦋0⦌) y)) := by
  have hp1 : (stdSimplex.δ 1 ≫ (crossEdgeOver γO y).left) ≫ pM γO = SSet.const v0 := by
    rw [Category.assoc, Over.w (crossEdgeOver γO y)]
    dsimp only [Over.mk_hom]
    rw [Category.comp_id, stdSimplex.δ_one_eq_const]
  have hp2 : (SSet.const ((i₀M γO).app (op ⦋0⦌) (γO.app (op ⦋0⦌) y)) : (Δ[0] : SSet.{u}) ⟶ M γO) ≫
      pM γO = SSet.const v0 := by
    rw [← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_symm_comp, Category.assoc, i₀M_proj,
      SSet.comp_const]
  have h : (Over.homMk (stdSimplex.δ 1 ≫ (crossEdgeOver γO y).left) hp1 :
      Over.mk (SSet.const v0) ⟶ totalOver γO) =
      Over.homMk (SSet.const ((i₀M γO).app (op ⦋0⦌) (γO.app (op ⦋0⦌) y))) hp2 := by
    refine HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_ext γO ?_ ?_
    · rw [HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate,
        HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
      change (stdSimplex.δ 1 ≫ (crossEdgeOver γO y).left) ≫ rM γO =
        SSet.const ((i₀M γO).app (op ⦋0⦌) (γO.app (op ⦋0⦌) y)) ≫ rM γO
      rw [Category.assoc, crossEdgeOver_base_eq, SSet.comp_const, SSet.const_comp]
      have hy : (rM γO).app (op ⦋0⦌) ((i₀M γO).app (op ⦋0⦌) (γO.app (op ⦋0⦌) y)) =
          γO.app (op ⦋0⦌) y :=
        ConcreteCategory.congr_hom (congr_app (i₀M_rM γO) (op ⦋0⦌)) (γO.app (op ⦋0⦌) y)
      rw [hy]
    · apply CartesianMonoidalCategory.hom_ext <;> (ext d x; exact (colored_const_v0_false x).elim)
  exact congrArg Over.Hom.left h

omit [O.Quasicategory] in
theorem crossEdgeOver_target (y : (O ⊗ (Δ[1] : SSet.{u})) _⦋0⦌) :
    stdSimplex.δ 0 ≫ (crossEdgeOver γO y).left = SSet.const ((i₁M γO).app (op ⦋0⦌) y) := by
  let a : Over.mk (SSet.const v1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶ Over.mk (𝟙 (Δ[1] : SSet.{u})) :=
    Over.homMk (stdSimplex.δ 0) (by
      change stdSimplex.δ 0 ≫ 𝟙 (Δ[1] : SSet.{u}) = SSet.const v1
      rw [Category.comp_id, stdSimplex.δ_zero_eq_const])
  let b : Over.mk (SSet.const v1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶
      Over.mk (SSet.const v1 : O ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1]) :=
    Over.homMk (SSet.const y) (by dsimp only [Over.mk_hom]; rw [SSet.comp_const])
  have h : (a ≫ crossEdgeOver γO y : Over.mk (SSet.const v1) ⟶ totalOver γO) =
      b ≫ i₁MOver γO := by
    refine HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_ext γO ?_ ?_
    · rw [HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate,
        HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
      change (stdSimplex.δ 0 ≫ (crossEdgeOver γO y).left) ≫ rM γO =
        (SSet.const y ≫ i₁M γO) ≫ rM γO
      rw [Category.assoc, crossEdgeOver_base_eq, SSet.comp_const, Category.assoc, i₁M_rM,
        SSet.const_comp]
    · rw [HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_precomp_label,
        HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_precomp_label,
        HigherToposTheory.CartesianIntervalCorrespondence.crossEdgeOver_label]
      dsimp only [i₁MOver]
      rw [Equiv.apply_symm_apply, HigherToposTheory.CartesianIntervalCorrespondence.coloredMap_ι]
      apply CartesianMonoidalCategory.hom_ext <;> (ext d z; rfl)
  exact (congrArg Over.Hom.left h).trans (SSet.const_comp y (i₁M γO))

/-- For `y : (O ⊗ Δ[1]) _⦋0⦌`, the canonical `pM`-Cartesian edge `crossEdgeOver γO y` determines a
final vertex of `relativeLink (fullSubcategory (M γO) (P₀ γO)).ι (const (i₁M γO y))`. -/
theorem exists_final_relativeLinkP₀ (y : (O ⊗ (Δ[1] : SSet.{u})) _⦋0⦌) :
    let d : (Δ[0] : SSet.{u}) ⟶ M γO := SSet.yonedaEquiv.symm ((i₁M γO).app (op ⦋0⦌) y)
    ∃ z : (relativeLink (fullSubcategory (M γO) (P₀ γO)).ι d) _⦋0⦌,
      IsFinal (relativeLink (fullSubcategory (M γO) (P₀ γO)).ι d) z ∧
      (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
        HigherToposTheory.simplicialJoinBifunctor.map (SSet.const z ×ₘ 𝟙 Δ[0]) ≫
        HigherToposTheory.PointwiseKanExtension.linkEvaluation
          (fullSubcategory (M γO) (P₀ γO)).ι d = (crossEdgeOver γO y).left := by
  intro d
  have hd : d = SSet.const ((i₁M γO).app (op ⦋0⦌) y) := SSet.yonedaEquiv_symm_zero _
  have hdp : d ≫ pM γO = SSet.const v1 := by
    rw [hd, ← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_symm_comp, Category.assoc, i₁M_proj,
      SSet.comp_const]
  let e01 : (Δ[0] : SSet.{u}) ⟶ HigherToposTheory.simplicialOvercategory (d ≫ pM γO) :=
    (HigherToposTheory.simplicialOvercategoryHomEquiv (d ≫ pM γO) Δ[0]).symm
      ⟨(HigherToposTheory.simplicialJoinStdIso 0 0).hom, by
        rw [HigherToposTheory.simplicialJoinStdIso_inr]
        exact (congrArg stdSimplex.map (by decide)).trans
          (stdSimplex.δ_zero_eq_const.trans hdp.symm)⟩
  let L := relativeLink (fullSubcategory (M γO) (P₀ γO)).ι d
  let P := pullback (HigherToposTheory.simplicialOvercategoryPostcomp d (pM γO)) e01
  have hΔ1_ext {K : SSet.{u}} {a b : K ⟶ Δ[1]}
      (h : ∀ v : K _⦋0⦌, a.app (op ⦋0⦌) v = b.app (op ⦋0⦌) v) : a = b := by
    ext d x
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    have ha := ConcreteCategory.congr_hom (a.naturality (SimplexCategory.const ⦋0⦌ d.unop i).op) x
    have hb := ConcreteCategory.congr_hom (b.naturality (SimplexCategory.const ⦋0⦌ d.unop i).op) x
    simp only [ConcreteCategory.comp_apply] at ha hb
    have ha' : stdSimplex.asOrderHom (a.app d x) i =
        stdSimplex.asOrderHom (a.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) 0 := by
      change stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ d.unop i).op
        (a.app d x)) 0 = _
      rw [← ha]
    have hb' : stdSimplex.asOrderHom (b.app d x) i =
        stdSimplex.asOrderHom (b.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) 0 := by
      change stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ d.unop i).op
        (b.app d x)) 0 = _
      rw [← hb]
    exact ha'.trans ((congrArg (fun s ↦ stdSimplex.asOrderHom s 0) (h _)).trans hb'.symm)
  have he01_val {K : SSet.{u}} (k : K ⟶ HigherToposTheory.simplicialOvercategory d)
      (hk : k ≫ HigherToposTheory.simplicialOvercategoryProjection d ≫ pM γO = SSet.const v0) :
      k ≫ HigherToposTheory.simplicialOvercategoryPostcomp d (pM γO) =
        stdSimplex.isTerminalObj₀.from K ≫ e01 := by
    apply (HigherToposTheory.simplicialOvercategoryHomEquiv (d ≫ pM γO) K).injective
    apply Subtype.ext
    rw [HigherToposTheory.simplicialOvercategoryHomEquiv_postcomp,
      HigherToposTheory.simplicialOvercategoryHomEquiv_naturality]
    dsimp only [e01]
    rw [Equiv.apply_symm_apply]
    refine hΔ1_ext fun v ↦ ?_
    rcases HigherToposTheory.simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u}) v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have h1 := ConcreteCategory.congr_hom (congr_app
        (show HigherToposTheory.simplicialJoinInl K Δ[0] ≫
            (HigherToposTheory.simplicialOvercategoryHomEquiv d K k).val ≫ pM γO = SSet.const v0 by
          rw [← Category.assoc, ← HigherToposTheory.simplicialOvercategoryProjection_homEquiv,
            Category.assoc, hk])
        (op ⦋0⦌)) a
      have h2 := ConcreteCategory.congr_hom (congr_app
        (show HigherToposTheory.simplicialJoinInl K Δ[0] ≫
            HigherToposTheory.simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from K ×ₘ 𝟙 Δ[0]) ≫
            (HigherToposTheory.simplicialJoinStdIso 0 0).hom = SSet.const v0 by
          rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality,
            Category.assoc, HigherToposTheory.simplicialJoinStdIso_inl]
          exact (congrArg (stdSimplex.isTerminalObj₀.from K ≫ ·)
            ((congrArg stdSimplex.map (by decide)).trans stdSimplex.δ_one_eq_const)).trans
            (SSet.comp_const _ _))
        (op ⦋0⦌)) a
      exact h1.trans h2.symm
    · have h1 := ConcreteCategory.congr_hom (congr_app
        (show HigherToposTheory.simplicialJoinInr K Δ[0] ≫
            (HigherToposTheory.simplicialOvercategoryHomEquiv d K k).val ≫ pM γO = SSet.const v1 by
          rw [← Category.assoc, (HigherToposTheory.simplicialOvercategoryHomEquiv d K k).property, hdp])
        (op ⦋0⦌)) b
      have h2 := ConcreteCategory.congr_hom (congr_app
        (show HigherToposTheory.simplicialJoinInr K Δ[0] ≫
            HigherToposTheory.simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from K ×ₘ 𝟙 Δ[0]) ≫
            (HigherToposTheory.simplicialJoinStdIso 0 0).hom = SSet.const v1 by
          rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality,
            Category.id_comp, HigherToposTheory.simplicialJoinStdIso_inr]
          exact (congrArg stdSimplex.map (by decide)).trans stdSimplex.δ_zero_eq_const)
        (op ⦋0⦌)) b
      exact h1.trans h2.symm
  have hP_in_P0 : Subcomplex.range (pullback.fst (HigherToposTheory.simplicialOvercategoryPostcomp d (pM γO)) e01 ≫
      HigherToposTheory.simplicialOvercategoryProjection d) ≤ fullSubcategory (M γO) (P₀ γO) := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
    change ((pullback.fst _ _ ≫ HigherToposTheory.simplicialOvercategoryProjection d ≫ pM γO).app
      (op ⦋0⦌) x) = v0
    have hw := pullback.condition (f := HigherToposTheory.simplicialOvercategoryPostcomp d (pM γO))
      (g := e01)
    have hproj : HigherToposTheory.simplicialOvercategoryPostcomp d (pM γO) ≫
        HigherToposTheory.simplicialOvercategoryProjection (d ≫ pM γO) =
        HigherToposTheory.simplicialOvercategoryProjection d ≫ pM γO :=
      HigherToposTheory.simplicialOvercategoryPostcomp_projection d (pM γO)
    rw [← hproj, ← Category.assoc, hw, Category.assoc]
    have he01_p : e01 ≫ HigherToposTheory.simplicialOvercategoryProjection (d ≫ pM γO) =
        SSet.const v0 := by
      rw [HigherToposTheory.simplicialOvercategoryProjection_homEquiv]
      dsimp only [e01]
      rw [Equiv.apply_symm_apply, HigherToposTheory.simplicialJoinStdIso_inl]
      exact (congrArg stdSimplex.map (by decide)).trans stdSimplex.δ_one_eq_const
    rw [he01_p, SSet.comp_const]; rfl
  let eLP : L ≅ P :=
    { hom := pullback.lift (pullback.fst _ _) (stdSimplex.isTerminalObj₀.from L) (by
        refine he01_val (pullback.fst _ _) ?_
        rw [← Category.assoc, pullback.condition, Category.assoc, fullSubcategory_P₀_proj,
          SSet.comp_const])
      inv := pullback.lift (pullback.fst _ _) (Subcomplex.lift _ hP_in_P0) (by
        rw [Subcomplex.lift_ι])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply (cancel_mono (fullSubcategory (M γO) (P₀ γO)).ι).1
          simp [pullback.condition]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hptFinal : IsFinal (Δ[0] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0) :=
    fun n a _ ↦ ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨zP, _, hzP_edge, hzP_final⟩ := exists_final_overcategoryPullback_of_cartesianEdge
    (pM γO) d e01 (stdSimplex.obj₀Equiv.symm 0) hptFinal (crossEdgeOver γO y).left
    (by rw [crossEdgeOver_target, hd])
    (HigherToposTheory.CartesianIntervalCorrespondence.crossEdgeOver_isCartesian γO y)
    (by
      rw [Over.w (crossEdgeOver γO y)]
      have hev : (HigherToposTheory.simplicialOvercategoryVertexEquiv (d ≫ pM γO)
          (e01.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).val =
          (HigherToposTheory.simplicialJoinStdIso 0 0).hom := by
        have h1 : SSet.yonedaEquiv.symm (e01.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = e01 := by
          rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
          have hid : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [hid, Category.id_comp]
        rw [HigherToposTheory.simplicialOvercategoryVertexEquiv_apply_val, h1]
        dsimp only [e01]
        rw [Equiv.apply_symm_apply]
      dsimp only [Over.mk_hom]
      rw [hev, Iso.inv_hom_id])
  let z : L _⦋0⦌ := eLP.inv.app (op ⦋0⦌) zP
  refine ⟨z, IsFinal.map_iso hzP_final eLP.symm, ?_⟩
  have h1 : HigherToposTheory.simplicialJoinBifunctor.map (SSet.const z ×ₘ 𝟙 Δ[0]) ≫
      HigherToposTheory.PointwiseKanExtension.linkEvaluation
        (fullSubcategory (M γO) (P₀ γO)).ι d =
      (HigherToposTheory.simplicialOvercategoryVertexEquiv d
        ((pullback.fst (HigherToposTheory.simplicialOvercategoryPostcomp d (pM γO)) e01).app
          (op ⦋0⦌) zP)).val := by
    rw [HigherToposTheory.simplicialOvercategoryVertexEquiv_apply_val]
    have hfst : SSet.yonedaEquiv.symm
        ((pullback.fst (HigherToposTheory.simplicialOvercategoryPostcomp d (pM γO)) e01).app
          (op ⦋0⦌) zP) = SSet.const z ≫ pullback.fst _ _ := by
      rw [← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_symm_comp]
      dsimp only [z]
      rw [← SSet.yonedaEquiv_symm_comp]
      change SSet.yonedaEquiv.symm zP ≫ _ = SSet.yonedaEquiv.symm zP ≫ eLP.inv ≫ pullback.fst _ _
      simp [eLP]
    rw [hfst]
    exact HigherToposTheory.PointwiseKanExtension.linkEvaluation_on_probe
      (fullSubcategory (M γO) (P₀ γO)).ι d (SSet.const z)
  rw [h1]
  exact hzP_edge

instance quasicategory_M : (M γO).Quasicategory :=
  have : (O ⊗ (Δ[1] : SSet.{u})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd O (Δ[1] : SSet.{u}))
  CartesianCylinder.quasicategory_cylinder γO

/-- **Left Kan extension characterization on `M γO`**: A functor `F : M γO ⟶ C` over `πM_O γO` is
a pointwise `q`-left Kan extension of its restriction to `M₀` if and only if it sends every
canonical `pM`-Cartesian edge `crossEdgeOver γO y` to an equivalence edge in `C`. -/
theorem isPointwiseRelativeLeftKanExtension_P₀_iff [InnerFibration q]
    {F : M γO ⟶ C} (hF : F ≫ q = πM_O γO) :
    IsPointwiseRelativeLeftKanExtension (P₀ γO)
      ((fullSubcategory (M γO) (P₀ γO)).ι ≫ F) q (πM_O γO) F ↔
    ∀ y : (O ⊗ (Δ[1] : SSet.{u})) _⦋0⦌, IsEquivalenceEdge ((crossEdgeOver γO y).left ≫ F) := by
  have hMqc : (M γO).Quasicategory := inferInstance
  constructor
  · intro hKan y
    have hx : IsRelativeColimitDiagram q
        (HigherToposTheory.PointwiseKanExtension.inducedCommaCone (P₀ γO) F
          ((i₁M γO).app (op ⦋0⦌) y)) := hKan.pointwise ((i₁M γO).app (op ⦋0⦌) y)
    obtain ⟨z, hzFinal, hzEdge⟩ := exists_final_relativeLinkP₀ γO y
    have hzCof : HigherToposTheory.IsCofinal (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) :=
      HigherToposTheory.isCofinal_of_isRightAnodyne
        ((HigherToposTheory.isRightAnodyne_iff_rightAnodyneExtensions _).2
          hzFinal.rightAnodyneExtensions_point)
    have hx' := (HigherToposTheory.trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
      q hzCof (HigherToposTheory.PointwiseKanExtension.inducedCommaCone (P₀ γO) F
        ((i₁M γO).app (op ⦋0⦌) y))).1
      ((HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_relativeColimits q _).1 hx)
    have hcone : HigherToposTheory.simplicialJoinBifunctor.map (SSet.const z ×ₘ 𝟙 Δ[0]) ≫
        HigherToposTheory.PointwiseKanExtension.inducedCommaCone (P₀ γO) F
          ((i₁M γO).app (op ⦋0⦌) y) =
        (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫
          (crossEdgeOver γO y).left ≫ F := by
      rw [← hzEdge, ← Category.assoc, ← Category.assoc, Iso.hom_inv_id_assoc]
    change HigherToposTheory.IsRelativeColimitDiagram q
      (HigherToposTheory.simplicialJoinBifunctor.map (SSet.const z ×ₘ 𝟙 Δ[0]) ≫ _) at hx'
    rw [hcone, HigherToposTheory.isRelativeColimitDiagram_iff_isCocartesianEdge] at hx'
    refine isEquivalenceEdge_of_isCocartesianEdge_const hx'
      (x := (e₁ r).app (op ⦋0⦌) (γO.app (op ⦋0⦌) y)) ?_
    rw [Category.assoc, hF, ← Category.assoc, crossEdgeOver_base_eq, SSet.const_comp]
  · intro hEq
    refine ⟨rfl, hF, fun x ↦ ?_⟩
    obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective ((pM γO).app (op ⦋0⦌) x)
    fin_cases i
    · dsimp only at hi
      exact (HigherToposTheory.PointwiseKanExtension.isRelativeLeftKanExtensionAt_iff (P := P₀ γO)
        (p := q) (F := F) (x := x)).1
        (HigherToposTheory.PointwiseKanExtension.isRelativeLeftKanExtensionAt_of_mem
          (P := P₀ γO) (p := q) (F := F) (x := x)
          ((HigherToposTheory.mem_fullSubcategory_obj_zero _ x).2 hi.symm))
    · dsimp only at hi
      let x1 : (fullSubcategory (M γO) (P₁ γO) : SSet.{u}) _⦋0⦌ :=
        ⟨x, (HigherToposTheory.mem_fullSubcategory_obj_zero _ x).2 hi.symm⟩
      let y : (O ⊗ (Δ[1] : SSet.{u})) _⦋0⦌ := (M₁Iso γO).hom.app (op ⦋0⦌) x1
      have hxy : (i₁M γO).app (op ⦋0⦌) y = x := by
        have h := ConcreteCategory.congr_hom (congr_app ((M₁Iso γO).hom_inv_id) (op ⦋0⦌)) x1
        have h' := congrArg (fun t ↦ (fullSubcategory (M γO) (P₁ γO)).ι.app (op ⦋0⦌) t) h
        have hinv : (M₁Iso γO).inv ≫ (fullSubcategory (M γO) (P₁ γO)).ι = i₁M γO := by
          dsimp only [M₁Iso]; exact Subcomplex.lift_ι _ _
        calc (i₁M γO).app (op ⦋0⦌) y
            = ((M₁Iso γO).inv ≫ (fullSubcategory (M γO) (P₁ γO)).ι).app (op ⦋0⦌) y := by rw [hinv]
          _ = (fullSubcategory (M γO) (P₁ γO)).ι.app (op ⦋0⦌) (((M₁Iso γO).hom ≫ (M₁Iso γO).inv).app (op ⦋0⦌) x1) := rfl
          _ = x := h'
      rw [← hxy]
      obtain ⟨z, hzFinal, hzEdge⟩ := exists_final_relativeLinkP₀ γO y
      have hzCof : HigherToposTheory.IsCofinal (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) :=
        HigherToposTheory.isCofinal_of_isRightAnodyne
          ((HigherToposTheory.isRightAnodyne_iff_rightAnodyneExtensions _).2
            hzFinal.rightAnodyneExtensions_point)
      refine (HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_relativeColimits
        q _).2 ((HigherToposTheory.trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
        q hzCof _).2 ?_)
      have hcone : HigherToposTheory.simplicialJoinBifunctor.map (SSet.const z ×ₘ 𝟙 Δ[0]) ≫
          HigherToposTheory.PointwiseKanExtension.inducedCommaCone (P₀ γO) F
            ((i₁M γO).app (op ⦋0⦌) y) =
          (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫
            (crossEdgeOver γO y).left ≫ F := by
        rw [← hzEdge, ← Category.assoc, ← Category.assoc, Iso.hom_inv_id_assoc]
      change HigherToposTheory.IsRelativeColimitDiagram q
        (HigherToposTheory.simplicialJoinBifunctor.map (SSet.const z ×ₘ 𝟙 Δ[0]) ≫ _)
      rw [hcone, HigherToposTheory.isRelativeColimitDiagram_iff_isCocartesianEdge]
      exact isCocartesianEdge_of_isEquivalenceEdge (hEq y)

/-- Precomposition with `rM γO` defines a strict section `sectionM : AlgKO r q ⟶ XSub γO q` of
restriction along `i₀M γO`. -/
def sectionM [InnerFibration q] : (AlgKO r q : SSet.{u}) ⟶ (XSub γO q : SSet.{u}) :=
  let raw : (AlgKO r q : SSet.{u}) ⟶ overMappingSpace (Over.mk (πM_O γO)) (Over.mk q) :=
    (overMappingSpaceHomEquiv (Over.mk (πM_O γO)) (Over.mk q) _).symm
      ⟨(rM γO ▷ (AlgKO r q : SSet.{u})) ≫
        (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) _ (AlgKO r q).ι).val, by
        rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc]
        dsimp only [Over.mk_left, Over.mk_hom]
        rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]⟩
  Subcomplex.lift raw (HigherToposTheory.range_le_fullSubcategory_of_vertices _ raw fun v ↦ by
    let fv := (overMappingSpaceVertexEquiv (Over.mk (e₁ r)) (Over.mk q) v.1).left
    have hfv_w : fv ≫ q = e₁ r := by
      simpa using Over.w (overMappingSpaceVertexEquiv (Over.mk (e₁ r)) (Over.mk q) v.1)
    have hfv_inert : ∀ u, IsInertEdgeKO r u → IsInertEdge (q ≫ r) (u ≫ fv) :=
      prop_of_mapsOver v
    have hval : (overMappingSpaceVertexEquiv (Over.mk (πM_O γO)) (Over.mk q)
        (raw.app (op ⦋0⦌) v)).left = rM γO ≫ fv := by
      have hv1 : (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) Δ[0]
          (SSet.yonedaEquiv.symm v.1)).val = fst (KO r : SSet.{u}) Δ[0] ≫ fv := by
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (e₁ r)) (Over.mk q) (overMappingSpaceVertexEquiv _ _ v.1)
        rwa [Equiv.symm_apply_apply] at h
      have hv2 : (overMappingSpaceHomEquiv (Over.mk (πM_O γO)) (Over.mk q) Δ[0]
          (SSet.yonedaEquiv.symm (raw.app (op ⦋0⦌) v))).val =
          fst (M γO) Δ[0] ≫ (overMappingSpaceVertexEquiv _ _ (raw.app (op ⦋0⦌) v)).left := by
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (πM_O γO)) (Over.mk q) (overMappingSpaceVertexEquiv _ _ (raw.app (op ⦋0⦌) v))
        rwa [Equiv.symm_apply_apply] at h
      rw [← SSet.yonedaEquiv_symm_comp, overMappingSpaceHomEquiv_naturality] at hv2
      dsimp only [raw, Over.mk_left] at hv2
      rw [Equiv.apply_symm_apply, ← Category.assoc, MonoidalCategory.whisker_exchange,
        Category.assoc] at hv2
      change (rM γO ▷ Δ[0]) ≫ ((Over.mk (e₁ r)).left ◁ _) ≫ _ = _ at hv2
      rw [← overMappingSpaceHomEquiv_naturality, SSet.yonedaEquiv_symm_comp] at hv2
      change (rM γO ▷ Δ[0]) ≫ (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) Δ[0]
        (SSet.yonedaEquiv.symm v.1)).val = _ at hv2
      rw [hv1, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst] at hv2
      have hsec := congrArg (lift (𝟙 (M γO)) (stdSimplex.isTerminalObj₀.from _) ≫ ·) hv2
      simpa [← Category.assoc] using hsec.symm
    change IsPointwiseRelativeLeftKanExtension (P₀ γO)
        ((fullSubcategory (M γO) (P₀ γO)).ι ≫
          (overMappingSpaceVertexEquiv (Over.mk (πM_O γO)) (Over.mk q) (raw.app (op ⦋0⦌) v)).left)
        q (πM_O γO)
        (overMappingSpaceVertexEquiv (Over.mk (πM_O γO)) (Over.mk q) (raw.app (op ⦋0⦌) v)).left ∧
      ∀ u, IsInertEdgeKO r u → IsInertEdge (q ≫ r)
        (u ≫ i₀M γO ≫
          (overMappingSpaceVertexEquiv (Over.mk (πM_O γO)) (Over.mk q) (raw.app (op ⦋0⦌) v)).left)
    rw [hval]
    have : (Over.mk q).left.Quasicategory := ‹C.Quasicategory›
    refine ⟨(isPointwiseRelativeLeftKanExtension_P₀_iff γO (by rw [Category.assoc, hfv_w])).2
      fun y ↦ ?_, fun u hu ↦ ?_⟩
    · rw [← Category.assoc, crossEdgeOver_base_eq, SSet.const_comp]
      exact isEquivalenceEdge_const _
    · rw [← Category.assoc (i₀M γO), i₀M_rM, Category.id_comp]
      exact hfv_inert u hu)

/-- Restriction along `i₀M γO` defines `res₀ : XSub γO q ⟶ AlgKO r q`. -/
def res₀ : (XSub γO q : SSet.{u}) ⟶ (AlgKO r q : SSet.{u}) :=
  let raw : (XSub γO q : SSet.{u}) ⟶ overMappingSpace (Over.mk (e₁ r)) (Over.mk q) :=
    (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) _).symm
      ⟨(i₀M γO ▷ (XSub γO q : SSet.{u})) ≫
        (overMappingSpaceHomEquiv (Over.mk (πM_O γO)) (Over.mk q) _ (XSub γO q).ι).val, by
        rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc]
        dsimp only [Over.mk_left, Over.mk_hom]
        rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
        change fst _ _ ≫ i₀M γO ≫ rM γO ≫ e₁ r = fst _ _ ≫ e₁ r
        rw [← Category.assoc (i₀M γO), i₀M_rM, Category.id_comp]⟩
  Subcomplex.lift raw (HigherToposTheory.range_le_fullSubcategory_of_vertices _ raw fun v ↦ by
    let Fv := (overMappingSpaceVertexEquiv (Over.mk (πM_O γO)) (Over.mk q) v.1).left
    have hval : (overMappingSpaceVertexEquiv (Over.mk (e₁ r)) (Over.mk q)
        (raw.app (op ⦋0⦌) v)).left = i₀M γO ≫ Fv := by
      have hv1 : (overMappingSpaceHomEquiv (Over.mk (πM_O γO)) (Over.mk q) Δ[0]
          (SSet.yonedaEquiv.symm v.1)).val = fst (M γO) Δ[0] ≫ Fv := by
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (πM_O γO)) (Over.mk q) (overMappingSpaceVertexEquiv _ _ v.1)
        rwa [Equiv.symm_apply_apply] at h
      have hv2 : (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) Δ[0]
          (SSet.yonedaEquiv.symm (raw.app (op ⦋0⦌) v))).val =
          fst (KO r : SSet.{u}) Δ[0] ≫ (overMappingSpaceVertexEquiv _ _ (raw.app (op ⦋0⦌) v)).left := by
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (e₁ r)) (Over.mk q) (overMappingSpaceVertexEquiv _ _ (raw.app (op ⦋0⦌) v))
        rwa [Equiv.symm_apply_apply] at h
      rw [← SSet.yonedaEquiv_symm_comp, overMappingSpaceHomEquiv_naturality] at hv2
      dsimp only [raw, Over.mk_left] at hv2
      rw [Equiv.apply_symm_apply, ← Category.assoc, MonoidalCategory.whisker_exchange,
        Category.assoc] at hv2
      change (i₀M γO ▷ Δ[0]) ≫ ((Over.mk (πM_O γO)).left ◁ _) ≫ _ = _ at hv2
      rw [← overMappingSpaceHomEquiv_naturality, SSet.yonedaEquiv_symm_comp] at hv2
      change (i₀M γO ▷ Δ[0]) ≫ (overMappingSpaceHomEquiv (Over.mk (πM_O γO)) (Over.mk q) Δ[0]
        (SSet.yonedaEquiv.symm v.1)).val = _ at hv2
      rw [hv1, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst] at hv2
      have hsec := congrArg (lift (𝟙 (KO r : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫ ·) hv2
      simpa [← Category.assoc] using hsec.symm
    change ∀ u, IsInertEdgeKO r u → IsInertEdge (q ≫ r)
      (u ≫ (overMappingSpaceVertexEquiv _ _ (raw.app (op ⦋0⦌) v)).left)
    rw [hval]
    exact (prop_of_mapsOver v).2)

theorem sectionM_comp_res₀ [InnerFibration q] : sectionM γO ≫ res₀ γO = 𝟙 (AlgKO r q : SSet.{u}) := by
  apply (cancel_mono (AlgKO r q).ι).1
  rw [Category.id_comp, Category.assoc]
  have hres : res₀ γO ≫ (AlgKO r q).ι =
      (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) _).symm
        ⟨(i₀M γO ▷ (XSub γO q : SSet.{u})) ≫
          (overMappingSpaceHomEquiv (Over.mk (πM_O γO)) (Over.mk q) _ (XSub γO q).ι).val, by
          rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc]
          dsimp only [Over.mk_left, Over.mk_hom]
          rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
          change fst _ _ ≫ i₀M γO ≫ rM γO ≫ e₁ r = fst _ _ ≫ e₁ r
          rw [← Category.assoc (i₀M γO), i₀M_rM, Category.id_comp]⟩ := Subcomplex.lift_ι _ _
  rw [hres]
  apply (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) _).injective
  apply Subtype.ext
  rw [overMappingSpaceHomEquiv_naturality, Equiv.apply_symm_apply, ← Category.assoc,
    MonoidalCategory.whisker_exchange, Category.assoc]
  change (i₀M γO ▷ _) ≫ ((Over.mk (πM_O γO)).left ◁ _) ≫ _ = _
  rw [← overMappingSpaceHomEquiv_naturality]
  have hsec : sectionM γO ≫ (XSub γO q).ι =
      (overMappingSpaceHomEquiv (Over.mk (πM_O γO)) (Over.mk q) _).symm
        ⟨(rM γO ▷ (AlgKO r q : SSet.{u})) ≫
          (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) _ (AlgKO r q).ι).val, by
          rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc]
          dsimp only [Over.mk_left, Over.mk_hom]
          rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]⟩ := Subcomplex.lift_ι _ _
  rw [hsec, Equiv.apply_symm_apply, ← Category.assoc, ← comp_whiskerRight,
    i₀M_rM, id_whiskerRight, Category.id_comp]

/-- Restriction along `i₁M γO` defines `res₁ : XSub γO q ⟶ AlgM1 r q` (using the fact that every
`F ∈ XSub γO q` has `i₁M ≫ F` homotopic via `crossEdgeOver` equivalences to `γO ≫ i₀M ≫ F`). -/
def res₁ (hr : IsInfinityOperad r) [InnerFibration q]
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u})) :
    (XSub γO q : SSet.{u}) ⟶ (AlgM1 r q : SSet.{u}) :=
  let raw : (XSub γO q : SSet.{u}) ⟶
      overMappingSpace (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) :=
    (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) _).symm
      ⟨(i₁M γO ▷ (XSub γO q : SSet.{u})) ≫
        (overMappingSpaceHomEquiv (Over.mk (πM_O γO)) (Over.mk q) _ (XSub γO q).ι).val, by
        rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc]
        dsimp only [Over.mk_left, Over.mk_hom]
        rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
        change fst _ _ ≫ i₁M γO ≫ rM γO ≫ e₁ r = fst _ _ ≫ fst O Δ[1]
        rw [← Category.assoc (i₁M γO), i₁M_rM, hγ₁]⟩
  Subcomplex.lift raw (HigherToposTheory.range_le_fullSubcategory_of_vertices _ raw fun v ↦ by
    let Fv := (overMappingSpaceVertexEquiv (Over.mk (πM_O γO)) (Over.mk q) v.1).left
    have hFv_w : Fv ≫ q = πM_O γO := by
      simpa using Over.w (overMappingSpaceVertexEquiv (Over.mk (πM_O γO)) (Over.mk q) v.1)
    have hFv := prop_of_mapsOver v
    have hval : (overMappingSpaceVertexEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q)
        (raw.app (op ⦋0⦌) v)).left = i₁M γO ≫ Fv := by
      have hv1 : (overMappingSpaceHomEquiv (Over.mk (πM_O γO)) (Over.mk q) Δ[0]
          (SSet.yonedaEquiv.symm v.1)).val = fst (M γO) Δ[0] ≫ Fv := by
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (πM_O γO)) (Over.mk q) (overMappingSpaceVertexEquiv _ _ v.1)
        rwa [Equiv.symm_apply_apply] at h
      have hv2 : (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) Δ[0]
          (SSet.yonedaEquiv.symm (raw.app (op ⦋0⦌) v))).val =
          fst (O ⊗ Δ[1]) Δ[0] ≫ (overMappingSpaceVertexEquiv _ _ (raw.app (op ⦋0⦌) v)).left := by
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q)
          (overMappingSpaceVertexEquiv _ _ (raw.app (op ⦋0⦌) v))
        rwa [Equiv.symm_apply_apply] at h
      rw [← SSet.yonedaEquiv_symm_comp, overMappingSpaceHomEquiv_naturality] at hv2
      dsimp only [raw, Over.mk_left] at hv2
      rw [Equiv.apply_symm_apply, ← Category.assoc, MonoidalCategory.whisker_exchange,
        Category.assoc] at hv2
      change (i₁M γO ▷ Δ[0]) ≫ ((Over.mk (πM_O γO)).left ◁ _) ≫ _ = _ at hv2
      rw [← overMappingSpaceHomEquiv_naturality, SSet.yonedaEquiv_symm_comp] at hv2
      change (i₁M γO ▷ Δ[0]) ≫ (overMappingSpaceHomEquiv (Over.mk (πM_O γO)) (Over.mk q) Δ[0]
        (SSet.yonedaEquiv.symm v.1)).val = _ at hv2
      rw [hv1, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst] at hv2
      have hsec := congrArg (lift (𝟙 (O ⊗ Δ[1])) (stdSimplex.isTerminalObj₀.from _) ≫ ·) hv2
      simpa [← Category.assoc] using hsec.symm
    change IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const v0) ≫
        (overMappingSpaceVertexEquiv _ _ (raw.app (op ⦋0⦌) v)).left) ∧
      IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const v1) ≫
        (overMappingSpaceVertexEquiv _ _ (raw.app (op ⦋0⦌) v)).left)
    rw [hval]
    have : (Over.mk q).left.Quasicategory := ‹C.Quasicategory›
    have hEq := (isPointwiseRelativeLeftKanExtension_P₀_iff γO hFv_w).1 hFv.1
    -- Construct the natural equivalence homotopy `H : (O ⊗ Δ[1]) ⊗ Δ[1] ⟶ M γO` from
    -- `γO ≫ i₀M γO` to `i₁M γO` whose fiber at `y` is `crossEdgeOver γO y`.
    let HOver : Over.mk (snd (O ⊗ (Δ[1] : SSet.{u})) (Δ[1] : SSet.{u})) ⟶ totalOver γO :=
      (HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv γO
        (Over.mk (snd (O ⊗ (Δ[1] : SSet.{u})) (Δ[1] : SSet.{u})))).symm
        ⟨fst (O ⊗ (Δ[1] : SSet.{u})) Δ[1] ≫ γO,
          (HigherToposTheory.CartesianIntervalCorrespondence.colored _).ι ≫
            fst (O ⊗ (Δ[1] : SSet.{u})) Δ[1],
          by simp [Category.assoc]⟩
    have hH0 : (lift (𝟙 (O ⊗ (Δ[1] : SSet.{u}))) (SSet.const v0)) ≫ HOver.left =
        γO ≫ i₀M γO := by
      have h : (Over.homMk (lift (𝟙 (O ⊗ (Δ[1] : SSet.{u}))) (SSet.const v0) ≫ HOver.left)
          (by
            dsimp only [Over.mk_hom]
            rw [Category.assoc, Over.w HOver]
            dsimp only [Over.mk_hom]
            simp) :
          Over.mk (SSet.const v0) ⟶ totalOver γO) =
          Over.homMk (γO ≫ i₀M γO)
            (by dsimp only [Over.mk_hom]; rw [Category.assoc, i₀M_proj, SSet.comp_const]) := by
        refine HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_ext γO ?_ ?_
        · rw [HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate,
            HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
          change (lift (𝟙 _) (SSet.const v0) ≫ HOver.left) ≫ rM γO = (γO ≫ i₀M γO) ≫ rM γO
          have hHr : HOver.left ≫ rM γO = fst (O ⊗ (Δ[1] : SSet.{u})) Δ[1] ≫ γO := by
            rw [← HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
            dsimp only [HOver]; rw [Equiv.apply_symm_apply]
          rw [Category.assoc, hHr, Category.assoc, i₀M_rM, Category.comp_id,
            CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
        · apply CartesianMonoidalCategory.hom_ext <;> (ext d x; exact (colored_const_v0_false x).elim)
      exact congrArg Over.Hom.left h
    have hH1 : (lift (𝟙 (O ⊗ (Δ[1] : SSet.{u}))) (SSet.const v1)) ≫ HOver.left = i₁M γO := by
      have h : (Over.homMk (lift (𝟙 (O ⊗ (Δ[1] : SSet.{u}))) (SSet.const v1) ≫ HOver.left)
          (by
            dsimp only [Over.mk_hom]
            rw [Category.assoc, Over.w HOver]
            dsimp only [Over.mk_hom]
            simp) :
          Over.mk (SSet.const v1) ⟶ totalOver γO) = i₁MOver γO := by
        refine HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_ext γO ?_ ?_
        · rw [HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate,
            HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
          change (lift (𝟙 _) (SSet.const v1) ≫ HOver.left) ≫ rM γO = i₁M γO ≫ rM γO
          have hHr : HOver.left ≫ rM γO = fst (O ⊗ (Δ[1] : SSet.{u})) Δ[1] ≫ γO := by
            rw [← HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
            dsimp only [HOver]; rw [Equiv.apply_symm_apply]
          rw [Category.assoc, hHr, i₁M_rM, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
        · let aOver : Over.mk (SSet.const v1 : O ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1]) ⟶
              Over.mk (snd (O ⊗ (Δ[1] : SSet.{u})) (Δ[1] : SSet.{u})) :=
            Over.homMk (lift (𝟙 _) (SSet.const v1)) (by dsimp only [Over.mk_hom]; simp)
          have hcomp : aOver ≫ HOver = Over.homMk
              (lift (𝟙 (O ⊗ (Δ[1] : SSet.{u}))) (SSet.const v1) ≫ HOver.left)
              (by
                dsimp only [Over.mk_hom]
                rw [Category.assoc, Over.w HOver]
                dsimp only [Over.mk_hom]
                simp) := rfl
          rw [← hcomp, HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_precomp_label]
          dsimp only [HOver, i₁MOver]
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
            HigherToposTheory.CartesianIntervalCorrespondence.coloredMap_ι_assoc]
          change (HigherToposTheory.CartesianIntervalCorrespondence.colored _).ι ≫
            lift (𝟙 _) (SSet.const v1) ≫ fst _ _ = _
          rw [CartesianMonoidalCategory.lift_fst, Category.comp_id]
      exact congrArg Over.Hom.left h
    have hHy (y : (O ⊗ (Δ[1] : SSet.{u})) _⦋0⦌) :
        lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})) ≫ HOver.left = (crossEdgeOver γO y).left := by
      have h : (Over.homMk (lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})) ≫ HOver.left)
          (by
            dsimp only [Over.mk_hom]
            rw [Category.assoc, Over.w HOver]
            dsimp only [Over.mk_hom]
            simp) :
          Over.mk (𝟙 (Δ[1] : SSet.{u})) ⟶ totalOver γO) = crossEdgeOver γO y := by
        refine HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_ext γO ?_ ?_
        · rw [HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate,
            HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
          change (lift (SSet.const y) (𝟙 _) ≫ HOver.left) ≫ rM γO = (crossEdgeOver γO y).left ≫ rM γO
          have hHr : HOver.left ≫ rM γO = fst (O ⊗ (Δ[1] : SSet.{u})) Δ[1] ≫ γO := by
            rw [← HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
            dsimp only [HOver]; rw [Equiv.apply_symm_apply]
          rw [Category.assoc, hHr, crossEdgeOver_base_eq, CartesianMonoidalCategory.lift_fst_assoc,
            SSet.const_comp]
        · let yOver : Over.mk (𝟙 (Δ[1] : SSet.{u})) ⟶
              Over.mk (snd (O ⊗ (Δ[1] : SSet.{u})) (Δ[1] : SSet.{u})) :=
            Over.homMk (lift (SSet.const y) (𝟙 _)) (by dsimp only [Over.mk_hom]; simp)
          have hcomp : yOver ≫ HOver = Over.homMk
              (lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})) ≫ HOver.left)
              (by
                dsimp only [Over.mk_hom]
                rw [Category.assoc, Over.w HOver]
                dsimp only [Over.mk_hom]
                simp) := rfl
          rw [← hcomp, HigherToposTheory.CartesianIntervalCorrespondence.probeEquiv_precomp_label,
            HigherToposTheory.CartesianIntervalCorrespondence.crossEdgeOver_label]
          dsimp only [HOver]
          rw [Equiv.apply_symm_apply,
            HigherToposTheory.CartesianIntervalCorrespondence.coloredMap_ι_assoc]
          change (HigherToposTheory.CartesianIntervalCorrespondence.colored _).ι ≫
            lift (SSet.const y) (𝟙 _) ≫ fst _ _ = _
          rw [CartesianMonoidalCategory.lift_fst, SSet.comp_const]
      exact congrArg Over.Hom.left h
    have hH_inert (t : (Δ[1] : SSet.{u}) _⦋0⦌) (ht : ∀ e, IsInertEdge r e →
        IsInertEdge (q ≫ r) (e ≫ lift (𝟙 O) (SSet.const t) ≫ γO ≫ i₀M γO ≫ Fv)) :
        IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const t) ≫ i₁M γO ≫ Fv) := by
      refine ⟨?_, fun e he ↦ ?_⟩
      · rw [Category.assoc, Category.assoc, ← Category.assoc Fv, hFv_w]
        dsimp only [πM_O]
        rw [Category.assoc (rM γO), ← Category.assoc (i₁M γO), i₁M_rM, ← Category.assoc γO, hγ₁,
          CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
      · let H_t : SSet.Homotopy (lift (𝟙 O) (SSet.const t) ≫ γO ≫ i₀M γO ≫ Fv)
            (lift (𝟙 O) (SSet.const t) ≫ i₁M γO ≫ Fv) :=
          { h := (lift (𝟙 O) (SSet.const t) ▷ Δ[1]) ≫ HOver.left ≫ Fv
            h₀ := by
              have hι : SSet.ι₀ ≫ (lift (𝟙 O) (SSet.const t) ▷ (Δ[1] : SSet.{u})) =
                  lift (𝟙 O) (SSet.const t) ≫ lift (𝟙 _) (SSet.const v0) := by
                apply CartesianMonoidalCategory.hom_ext
                · simp [SSet.ι₀]
                · simp [SSet.ι₀, v0]
              rw [← Category.assoc, hι, Category.assoc, ← Category.assoc _ HOver.left, hH0,
                Category.assoc]
              rfl
            h₁ := by
              have hι : SSet.ι₁ ≫ (lift (𝟙 O) (SSet.const t) ▷ (Δ[1] : SSet.{u})) =
                  lift (𝟙 O) (SSet.const t) ≫ lift (𝟙 _) (SSet.const v1) := by
                apply CartesianMonoidalCategory.hom_ext
                · simp [SSet.ι₁]
                · simp [SSet.ι₁, v1]
              rw [← Category.assoc, hι, Category.assoc, ← Category.assoc _ HOver.left, hH1]
              rfl
            rel := by
              ext d x
              exact x.1.2.elim }
        have : InnerFibration (q ≫ r) :=
          (HigherToposTheory.innerFibration_nerve_iff_quasicategory (q ≫ r)).2 ‹_›
        have hcomp : IsCocartesianEdge (q ≫ r) (e ≫ lift (𝟙 O) (SSet.const t) ≫ i₁M γO ≫ Fv) :=
          (isCocartesianEdge_comp_iff_of_homotopy (q := q ≫ r) H_t (fun x ↦ by
            rw [← isEquivalenceEdge_edge_iff]
            let xt : (O ⊗ (Δ[1] : SSet.{u})) _⦋0⦌ := (x, t)
            have hed : SSet.yonedaEquiv.symm (HigherToposTheory.SliceClassification.homEdge H_t x).edge =
                (crossEdgeOver γO xt).left ≫ Fv := by
              rw [HigherToposTheory.SliceClassification.homEdge_yoneda]
              dsimp only [H_t]
              rw [← Category.assoc, ← Category.assoc]
              have hxt : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫
                  (lift (𝟙 O) (SSet.const t) ▷ Δ[1]) = lift (SSet.const xt) (𝟙 Δ[1]) := by
                apply CartesianMonoidalCategory.hom_ext
                · apply CartesianMonoidalCategory.hom_ext <;> (ext d z; rfl)
                · simp
              rw [hxt, hHy xt]
            rw [hed]
            exact hEq xt) e).1 (ht e he).2
        refine ⟨?_, hcomp⟩
        have hbase : (e ≫ lift (𝟙 O) (SSet.const t) ≫ i₁M γO ≫ Fv) ≫ q ≫ r = e ≫ r := by
          rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc Fv, hFv_w]
          dsimp only [πM_O]
          rw [Category.assoc (rM γO), ← Category.assoc (i₁M γO), i₁M_rM, ← Category.assoc γO, hγ₁,
            CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
        rw [hbase]
        exact he.1
    refine ⟨hH_inert v0 fun e he ↦ ?_, hH_inert v1 fun e he ↦ ?_⟩
    · rw [← Category.assoc, ← Category.assoc]
      exact hFv.2 _ (isInertEdgeKO_comp_γO_endpoints hr sSec hsSec γO hγO hγ₁ e he).1
    · rw [← Category.assoc, ← Category.assoc]
      exact hFv.2 _ (isInertEdgeKO_comp_γO_endpoints hr sSec hsSec γO hγO hγ₁ e he).2)

theorem sectionM_comp_res₁ (hr : IsInfinityOperad r) [InnerFibration q]
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u})) :
    sectionM γO (q := q) ≫ res₁ γO hr sSec hsSec hγO hγ₁ = thetaKO hr sSec hsSec γO hγO hγ₁ := by
  apply (cancel_mono (AlgM1 r q).ι).1
  rw [Category.assoc]
  have hres1 : res₁ γO hr sSec hsSec hγO hγ₁ ≫ (AlgM1 r q).ι =
      (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) _).symm
        ⟨(i₁M γO ▷ (XSub γO q : SSet.{u})) ≫
          (overMappingSpaceHomEquiv (Over.mk (πM_O γO)) (Over.mk q) _ (XSub γO q).ι).val, by
          rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc]
          dsimp only [Over.mk_left, Over.mk_hom]
          rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
          change fst _ _ ≫ i₁M γO ≫ rM γO ≫ e₁ r = fst _ _ ≫ fst O Δ[1]
          rw [← Category.assoc (i₁M γO), i₁M_rM, hγ₁]⟩ := Subcomplex.lift_ι _ _
  have hth : thetaKO hr sSec hsSec γO hγO hγ₁ ≫ (AlgM1 r q).ι =
      (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) _).symm
        ⟨(γO ▷ (AlgKO r q : SSet.{u})) ≫
          (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) _ (AlgKO r q).ι).val, by
          rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc,
            CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
          exact congrArg (fst _ _ ≫ ·) hγ₁⟩ := Subcomplex.lift_ι _ _
  rw [hres1, hth]
  apply (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) _).injective
  apply Subtype.ext
  rw [overMappingSpaceHomEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc]
  change (i₁M γO ▷ _) ≫ ((Over.mk (πM_O γO)).left ◁ _) ≫ _ = _
  rw [← overMappingSpaceHomEquiv_naturality]
  have hsec : sectionM γO (q := q) ≫ (XSub γO q).ι =
      (overMappingSpaceHomEquiv (Over.mk (πM_O γO)) (Over.mk q) _).symm
        ⟨(rM γO ▷ (AlgKO r q : SSet.{u})) ≫
          (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) _ (AlgKO r q).ι).val, by
          rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc]
          dsimp only [Over.mk_left, Over.mk_hom]
          rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]⟩ := Subcomplex.lift_ι _ _
  rw [hsec, Equiv.apply_symm_apply, ← Category.assoc, ← comp_whiskerRight, i₁M_rM]

/-- Restriction `res₀ : XSub γO q ⟶ AlgKO r q` is a trivial Kan fibration, hence `sectionM γO`
is a categorical equivalence. -/
theorem trivialKanFibrations_res₀ (hq : IsCategoricalFibration q) :
    trivialKanFibrations (res₀ γO (q := q)) := by
  have hqfib : categoricalFibrations q :=
    (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq
  have : InnerFibration q := hq.innerFibration
  have hpt := trivialKanFibrations_pointwiseRestriction (P₀ γO) q (πM_O γO) hqfib
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hpt ⊢
  let jP0 := (fullSubcategory (M γO) (P₀ γO)).ι
  let eM0 : overMappingSpace (Over.mk (jP0 ≫ πM_O γO)) (Over.mk q) ≅
      overMappingSpace (Over.mk (e₁ r)) (Over.mk q) :=
    { hom := (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) _).symm
        ⟨((M₀Iso γO).inv ▷ _) ≫
          (overMappingSpaceHomEquiv (Over.mk (jP0 ≫ πM_O γO)) (Over.mk q) _ (𝟙 _)).val, by
          rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc]
          dsimp only [Over.mk_left, Over.mk_hom]
          rw [CartesianMonoidalCategory.whiskerRight_fst_assoc]
          congr 1
          dsimp only [M₀Iso, jP0]
          rw [← Category.assoc (Subcomplex.lift _ _), ← Category.assoc (Subcomplex.lift _ _),
            Subcomplex.lift_ι, i₀M_rM, Category.id_comp]⟩
      inv := (overMappingSpaceHomEquiv (Over.mk (jP0 ≫ πM_O γO)) (Over.mk q) _).symm
        ⟨((M₀Iso γO).hom ▷ _) ≫
          (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) _ (𝟙 _)).val, by
          rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc]
          dsimp only [Over.mk_left, Over.mk_hom]
          rw [CartesianMonoidalCategory.whiskerRight_fst_assoc]
          dsimp only [M₀Iso, jP0]⟩
      hom_inv_id := by
        apply (overMappingSpaceHomEquiv (Over.mk (jP0 ≫ πM_O γO)) (Over.mk q) _).injective
        apply Subtype.ext
        rw [overMappingSpaceHomEquiv_naturality, Equiv.apply_symm_apply]
        dsimp only
        rw [← Category.assoc ((Over.mk (jP0 ≫ πM_O γO)).left ◁ _),
          MonoidalCategory.whisker_exchange, Category.assoc]
        change ((M₀Iso γO).hom ▷ _) ≫ ((Over.mk (e₁ r)).left ◁ _) ≫ _ = _
        rw [← overMappingSpaceHomEquiv_naturality,
          Category.comp_id, Equiv.apply_symm_apply]
        dsimp only
        rw [← Category.assoc ((M₀Iso γO).hom ▷ _), ← comp_whiskerRight,
          (M₀Iso γO).hom_inv_id, id_whiskerRight, Category.id_comp]
      inv_hom_id := by
        apply (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) _).injective
        apply Subtype.ext
        rw [overMappingSpaceHomEquiv_naturality, Equiv.apply_symm_apply]
        dsimp only
        rw [← Category.assoc ((Over.mk (e₁ r)).left ◁ _),
          MonoidalCategory.whisker_exchange, Category.assoc]
        change ((M₀Iso γO).inv ▷ _) ≫ ((Over.mk (jP0 ≫ πM_O γO)).left ◁ _) ≫ _ = _
        rw [← overMappingSpaceHomEquiv_naturality,
          Category.comp_id, Equiv.apply_symm_apply]
        dsimp only
        rw [← Category.assoc ((M₀Iso γO).inv ▷ _), ← comp_whiskerRight,
          (M₀Iso γO).inv_hom_id, id_whiskerRight, Category.id_comp] }
  have hX_le : XSub γO q ≤ pointwiseExtensions (P₀ γO) q (πM_O γO) := by
    have hrng : Subcomplex.range (XSub γO q).ι ≤ pointwiseExtensions (P₀ γO) q (πM_O γO) := by
      refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ (XSub γO q).ι fun v ↦ ?_
      rw [← HigherToposTheory.mem_fullSubcategory_obj_zero
        (P := HigherToposTheory.PointwiseKanExtension.pointwiseExtensionObjects (P₀ γO) q (πM_O γO)),
        HigherToposTheory.PointwiseKanExtension.mem_pointwiseExtensions_vertex]
      have hv := (prop_of_mapsOver v).1
      have hEq : (HigherToposTheory.PointwiseKanExtension.strictSectionVertexEquiv q (πM_O γO) v.1).val =
          (overMappingSpaceVertexEquiv (Over.mk (πM_O γO)) (Over.mk q) v.1).left := by
        have h2 := HigherToposTheory.PointwiseKanExtension.strictSectionVertex_projection q (πM_O γO) v.1
        have h3 := functionSpaceVertexEquiv_symm_mapsOverInclusion
          (a := πM_O γO) (p := q) (Q := fun _ ↦ True)
          ⟨v.1, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 trivial⟩
        exact (Equiv.symm_apply_eq _).2 h2.symm |>.symm.trans h3
      change IsPointwiseRelativeLeftKanExtension (P₀ γO)
        ((fullSubcategory (M γO) (P₀ γO)).ι ≫
          (HigherToposTheory.PointwiseKanExtension.strictSectionVertexEquiv q (πM_O γO) v.1).val)
        q (πM_O γO)
        (HigherToposTheory.PointwiseKanExtension.strictSectionVertexEquiv q (πM_O γO) v.1).val
      rwa [hEq]
    intro d x hx
    exact hrng d ⟨⟨x, hx⟩, rfl⟩
  have hA_le : Subcomplex.range ((AlgKO r q).ι ≫ eM0.inv) ≤
      HigherToposTheory.PointwiseKanExtension.commaColimitDiagrams (P₀ γO) q (πM_O γO) := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
    rw [← HigherToposTheory.mem_fullSubcategory_obj_zero
      (P := HigherToposTheory.PointwiseKanExtension.commaColimitObjects (P₀ γO) q (πM_O γO)),
      HigherToposTheory.PointwiseKanExtension.mem_commaColimitDiagrams_vertex]
    let f0 := (HigherToposTheory.PointwiseKanExtension.strictSectionVertexEquiv q (jP0 ≫ πM_O γO)
      (((AlgKO r q).ι ≫ eM0.inv).app (op ⦋0⦌) v)).val
    have hf0_w : f0 ≫ q = jP0 ≫ πM_O γO :=
      (HigherToposTheory.PointwiseKanExtension.strictSectionVertexEquiv q (jP0 ≫ πM_O γO)
        (((AlgKO r q).ι ≫ eM0.inv).app (op ⦋0⦌) v)).property
    let F : M γO ⟶ C := rM γO ≫ (M₀Iso γO).inv ≫ f0
    have hF_w : F ≫ q = πM_O γO := by
      dsimp only [F]
      rw [Category.assoc, Category.assoc, hf0_w, ← Category.assoc, ← Category.assoc]
      have h1 : (M₀Iso γO).inv ≫ jP0 = i₀M γO := by
        dsimp only [M₀Iso, jP0]; exact Subcomplex.lift_ι _ _
      dsimp only [πM_O]
      rw [Category.assoc (rM γO), h1, Category.assoc (rM γO), ← Category.assoc (i₀M γO), i₀M_rM,
        Category.id_comp]
    have hF_res : jP0 ≫ F = f0 := by
      dsimp only [F]
      change (M₀Iso γO).hom ≫ (M₀Iso γO).inv ≫ f0 = f0
      rw [(M₀Iso γO).hom_inv_id_assoc]
    have hKan : IsPointwiseRelativeLeftKanExtension (P₀ γO) f0 q (πM_O γO) F := by
      rw [← hF_res]
      refine (isPointwiseRelativeLeftKanExtension_P₀_iff γO hF_w).2 fun y ↦ ?_
      dsimp only [F]
      rw [← Category.assoc, ← Category.assoc, crossEdgeOver_base_eq, SSet.const_comp, SSet.const_comp]
      exact isEquivalenceEdge_const _
    exact hKan.hasRelativeCommaColimits
  have hmono_fst : Mono (pullback.fst ((ihom (fullSubcategory (M γO) (P₀ γO) : SSet.{u})).map q)
      (functionSpaceDiagramPoint (jP0 ≫ πM_O γO))) :=
    ⟨fun _ _ h ↦ pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  intro A B i hi
  have := hpt i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let a' : A ⟶ (pointwiseExtensions (P₀ γO) q (πM_O γO) : SSet.{u}) :=
    a ≫ Subcomplex.homOfLE hX_le
  have hb'_range : Subcomplex.range (b ≫ (AlgKO r q).ι ≫ eM0.inv) ≤
      HigherToposTheory.PointwiseKanExtension.commaColimitDiagrams (P₀ γO) q (πM_O γO) := by
    intro d y ⟨x, hx⟩
    exact hA_le d ⟨b.app d x, hx⟩
  let b' : B ⟶ (HigherToposTheory.PointwiseKanExtension.commaColimitDiagrams (P₀ γO) q (πM_O γO) :
      SSet.{u}) := Subcomplex.lift (b ≫ (AlgKO r q).ι ≫ eM0.inv) hb'_range
  have hb'_ι : b' ≫ (HigherToposTheory.PointwiseKanExtension.commaColimitDiagrams (P₀ γO) q (πM_O γO)).ι =
      b ≫ (AlgKO r q).ι ≫ eM0.inv := Subcomplex.lift_ι _ _
  have hcomm_res : Subcomplex.homOfLE hX_le ≫ pointwiseRestriction (P₀ γO) q (πM_O γO) ≫
      (HigherToposTheory.PointwiseKanExtension.commaColimitDiagrams (P₀ γO) q (πM_O γO)).ι =
      res₀ γO ≫ (AlgKO r q).ι ≫ eM0.inv := by
    apply (cancel_mono (pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint _))).1
    rw [Category.assoc, Category.assoc, pointwiseRestriction_ι_assoc, Subcomplex.homOfLE_ι_assoc]
    have hside : (res₀ γO ≫ (AlgKO r q).ι ≫ eM0.inv) ≫
        pullback.fst ((ihom (fullSubcategory (M γO) (P₀ γO) : SSet.{u})).map q)
          (functionSpaceDiagramPoint (jP0 ≫ πM_O γO)) =
        (XSub γO q).ι ≫ pullback.fst ((ihom (M γO)).map q) (functionSpaceDiagramPoint (πM_O γO)) ≫
          (pre jP0).app C := by
      apply uncurry_injective
      rw [overMappingSpaceHomEquiv_val_eq_uncurry (jP0 ≫ πM_O γO) q
        (res₀ γO ≫ (AlgKO r q).ι ≫ eM0.inv), ← Category.assoc (res₀ γO)]
      rw [overMappingSpaceHomEquiv_naturality]
      dsimp only [eM0, Over.mk_left]
      rw [Equiv.apply_symm_apply, ← Category.assoc, MonoidalCategory.whisker_exchange,
        Category.assoc]
      change ((M₀Iso γO).hom ▷ _) ≫ ((Over.mk (e₁ r)).left ◁ _) ≫ _ = _
      rw [← overMappingSpaceHomEquiv_naturality, Category.comp_id]
      have hres : res₀ γO ≫ (AlgKO r q).ι =
          (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) _).symm
            ⟨(i₀M γO ▷ (XSub γO q : SSet.{u})) ≫
              (overMappingSpaceHomEquiv (Over.mk (πM_O γO)) (Over.mk q) _ (XSub γO q).ι).val, by
              rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc]
              dsimp only [Over.mk_left, Over.mk_hom]
              rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
              change fst _ _ ≫ i₀M γO ≫ rM γO ≫ e₁ r = fst _ _ ≫ e₁ r
              rw [← Category.assoc (i₀M γO), i₀M_rM, Category.id_comp]⟩ := Subcomplex.lift_ι _ _
      rw [hres, Equiv.apply_symm_apply, ← Category.assoc, ← comp_whiskerRight]
      have hcomp : (M₀Iso γO).hom ≫ i₀M γO = jP0 := by
        have := congrArg (· ≫ jP0) (M₀Iso γO).hom_inv_id
        dsimp only [M₀Iso] at this
        rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp] at this
        exact this
      rw [hcomp, ← overMappingSpaceHomEquiv_val_eq_uncurry, uncurry_natural_left,
        uncurry_natural_left, uncurry_pre_app, ← Category.assoc,
        ← MonoidalCategory.whisker_exchange, Category.assoc]
    have hsecRes : LeanFormalizations.Quasicategories.sectionSpaceRestriction jP0 q (πM_O γO) ≫
        pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (jP0 ≫ πM_O γO)) =
        pullback.fst ((ihom (M γO)).map q) (functionSpaceDiagramPoint (πM_O γO)) ≫
          (pre jP0).app C := pullback.lift_fst _ _ _
    exact (congrArg ((XSub γO q).ι ≫ ·) hsecRes).trans hside.symm
  have sq' : CommSq a' i (pointwiseRestriction (P₀ γO) q (πM_O γO)) b' := ⟨by
    apply (cancel_mono
      (HigherToposTheory.PointwiseKanExtension.commaColimitDiagrams (P₀ γO) q (πM_O γO)).ι).1
    dsimp only [a']
    rw [Category.assoc, Category.assoc, Category.assoc i, hb'_ι,
      hcomm_res, ← Category.assoc a, sq.w, Category.assoc i]⟩
  obtain ⟨hl'⟩ := (HasLiftingProperty.sq_hasLift sq').exists_lift
  let l_raw : B ⟶ overMappingSpace (Over.mk (πM_O γO)) (Over.mk q) :=
    hl'.l ≫ (pointwiseExtensions (P₀ γO) q (πM_O γO)).ι
  have hl_range : Subcomplex.range l_raw ≤ XSub γO q := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ l_raw fun v ↦ ?_
    have hkan : IsPointwiseRelativeLeftKanExtension (P₀ γO)
        (jP0 ≫ (overMappingSpaceVertexEquiv (Over.mk (πM_O γO)) (Over.mk q)
          (l_raw.app (op ⦋0⦌) v)).left) q (πM_O γO)
        (overMappingSpaceVertexEquiv (Over.mk (πM_O γO)) (Over.mk q)
          (l_raw.app (op ⦋0⦌) v)).left := by
      have hm := (HigherToposTheory.PointwiseKanExtension.mem_pointwiseExtensions_vertex
        (P := P₀ γO) (p := q) (G := πM_O γO) (l_raw.app (op ⦋0⦌) v)).1 (hl'.l.app (op ⦋0⦌) v).2
      have hEq : (HigherToposTheory.PointwiseKanExtension.strictSectionVertexEquiv q (πM_O γO)
          (l_raw.app (op ⦋0⦌) v)).val =
          (overMappingSpaceVertexEquiv (Over.mk (πM_O γO)) (Over.mk q)
            (l_raw.app (op ⦋0⦌) v)).left := by
        have h2 := HigherToposTheory.PointwiseKanExtension.strictSectionVertex_projection q (πM_O γO)
          (l_raw.app (op ⦋0⦌) v)
        have h3 := functionSpaceVertexEquiv_symm_mapsOverInclusion
          (a := πM_O γO) (p := q) (Q := fun _ ↦ True)
          ⟨l_raw.app (op ⦋0⦌) v, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 trivial⟩
        exact (Equiv.symm_apply_eq _).2 h2.symm |>.symm.trans h3
      simpa only [hEq] using hm
    refine ⟨hkan, ?_⟩
    have hfac : hl'.l ≫ pointwiseRestriction (P₀ γO) q (πM_O γO) ≫
        (HigherToposTheory.PointwiseKanExtension.commaColimitDiagrams (P₀ γO) q (πM_O γO)).ι =
        b ≫ (AlgKO r q).ι ≫ eM0.inv := by
      calc hl'.l ≫ pointwiseRestriction (P₀ γO) q (πM_O γO) ≫
            (HigherToposTheory.PointwiseKanExtension.commaColimitDiagrams (P₀ γO) q (πM_O γO)).ι
          = (hl'.l ≫ pointwiseRestriction (P₀ γO) q (πM_O γO)) ≫ _ := (Category.assoc _ _ _).symm
        _ = b' ≫ _ := by rw [hl'.fac_right]
        _ = b ≫ (AlgKO r q).ι ≫ eM0.inv := Subcomplex.lift_ι _ _
    have hres_eq : i₀M γO ≫ (overMappingSpaceVertexEquiv (Over.mk (πM_O γO)) (Over.mk q)
        (l_raw.app (op ⦋0⦌) v)).left =
        (overMappingSpaceVertexEquiv (Over.mk (e₁ r)) (Over.mk q)
          ((b ≫ (AlgKO r q).ι).app (op ⦋0⦌) v)).left := by
      have h1 := congrArg (· ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint _)) hfac
      rw [Category.assoc, Category.assoc (pointwiseRestriction (P₀ γO) q (πM_O γO)),
        pointwiseRestriction_ι_assoc] at h1
      have h2 := congrArg uncurry h1
      have hsecRes : LeanFormalizations.Quasicategories.sectionSpaceRestriction jP0 q (πM_O γO) ≫
          pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (jP0 ≫ πM_O γO)) =
          pullback.fst ((ihom (M γO)).map q) (functionSpaceDiagramPoint (πM_O γO)) ≫
            (pre jP0).app C := pullback.lift_fst _ _ _
      rw [hsecRes, ← Category.assoc hl'.l, ← Category.assoc (hl'.l ≫ _)] at h2
      change uncurry ((l_raw ≫ pullback.fst ((ihom (M γO)).map q)
          (functionSpaceDiagramPoint (πM_O γO))) ≫ (pre jP0).app C) = _ at h2
      rw [uncurry_pre_app,
        overMappingSpaceHomEquiv_val_eq_uncurry (πM_O γO) q l_raw,
        overMappingSpaceHomEquiv_val_eq_uncurry (jP0 ≫ πM_O γO) q
          (b ≫ (AlgKO r q).ι ≫ eM0.inv), ← Category.assoc b,
        overMappingSpaceHomEquiv_naturality (Over.mk (jP0 ≫ πM_O γO)) (Over.mk q)
          (b ≫ (AlgKO r q).ι) eM0.inv] at h2
      dsimp only [eM0, Over.mk_left] at h2
      rw [Equiv.apply_symm_apply] at h2
      dsimp only at h2
      rw [← Category.assoc ((fullSubcategory (M γO) (P₀ γO) : SSet.{u}) ◁ _),
        MonoidalCategory.whisker_exchange, Category.assoc] at h2
      change _ = ((M₀Iso γO).hom ▷ _) ≫ ((Over.mk (e₁ r)).left ◁ _) ≫ _ at h2
      rw [← overMappingSpaceHomEquiv_naturality, Category.comp_id] at h2
      have hpt' := congrArg ((((KO r : SSet.{u}) ◁ SSet.yonedaEquiv.symm v) ≫
          ((M₀Iso γO).inv ▷ B)) ≫ ·) h2
      have hcomp : (M₀Iso γO).inv ≫ jP0 = i₀M γO := by
        dsimp only [M₀Iso, jP0]; exact Subcomplex.lift_ι _ _
      have hvL : (M γO ◁ SSet.yonedaEquiv.symm v) ≫
          (overMappingSpaceHomEquiv (Over.mk (πM_O γO)) (Over.mk q) B l_raw).val =
          fst (M γO) Δ[0] ≫ (overMappingSpaceVertexEquiv _ _ (l_raw.app (op ⦋0⦌) v)).left := by
        change ((Over.mk (πM_O γO)).left ◁ _) ≫ _ = _
        rw [← overMappingSpaceHomEquiv_naturality, SSet.yonedaEquiv_symm_comp]
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (πM_O γO)) (Over.mk q) (overMappingSpaceVertexEquiv _ _ (l_raw.app (op ⦋0⦌) v))
        rwa [Equiv.symm_apply_apply] at h
      have hvR : ((KO r : SSet.{u}) ◁ SSet.yonedaEquiv.symm v) ≫
          (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) B (b ≫ (AlgKO r q).ι)).val =
          fst (KO r : SSet.{u}) Δ[0] ≫ (overMappingSpaceVertexEquiv _ _
            ((b ≫ (AlgKO r q).ι).app (op ⦋0⦌) v)).left := by
        change ((Over.mk (e₁ r)).left ◁ _) ≫ _ = _
        rw [← overMappingSpaceHomEquiv_naturality, SSet.yonedaEquiv_symm_comp]
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (e₁ r)) (Over.mk q)
          (overMappingSpaceVertexEquiv _ _ ((b ≫ (AlgKO r q).ι).app (op ⦋0⦌) v))
        rwa [Equiv.symm_apply_apply] at h
      rw [Category.assoc ((KO r : SSet.{u}) ◁ _), Category.assoc ((KO r : SSet.{u}) ◁ _),
        ← Category.assoc ((M₀Iso γO).inv ▷ B), ← comp_whiskerRight, hcomp,
        ← Category.assoc ((M₀Iso γO).inv ▷ B), ← comp_whiskerRight, (M₀Iso γO).inv_hom_id,
        id_whiskerRight, Category.id_comp, ← Category.assoc ((KO r : SSet.{u}) ◁ _),
        MonoidalCategory.whisker_exchange, Category.assoc, hvL, hvR,
        CartesianMonoidalCategory.whiskerRight_fst_assoc] at hpt'
      have hsec := congrArg (lift (𝟙 (KO r : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫ ·) hpt'
      simpa [← Category.assoc] using hsec
    change ∀ u, IsInertEdgeKO r u → IsInertEdge (q ≫ r)
      (u ≫ i₀M γO ≫ (overMappingSpaceVertexEquiv _ _ (l_raw.app (op ⦋0⦌) v)).left)
    rw [hres_eq]
    exact prop_of_mapsOver (b.app (op ⦋0⦌) v)
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift l_raw hl_range, ?_, ?_⟩
  · apply (cancel_mono (XSub γO q).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    dsimp only [l_raw]
    rw [← Category.assoc, hl'.fac_left]
    dsimp only [a']
    rw [Category.assoc, Subcomplex.homOfLE_ι]
  · apply (cancel_mono (AlgKO r q).ι).1
    have : IsIso eM0.inv := Iso.isIso_inv eM0
    apply (cancel_mono eM0.inv).1
    rw [Category.assoc, Category.assoc, ← hcomm_res]
    have hle : Subcomplex.lift l_raw hl_range ≫ Subcomplex.homOfLE hX_le = hl'.l := by
      apply (cancel_mono (pointwiseExtensions (P₀ γO) q (πM_O γO)).ι).1
      rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι]
    calc Subcomplex.lift l_raw hl_range ≫
          Subcomplex.homOfLE hX_le ≫
            pointwiseRestriction (P₀ γO) q (πM_O γO) ≫
              (HigherToposTheory.PointwiseKanExtension.commaColimitDiagrams (P₀ γO) q (πM_O γO)).ι
        = (Subcomplex.lift l_raw hl_range ≫ Subcomplex.homOfLE hX_le) ≫
            pointwiseRestriction (P₀ γO) q (πM_O γO) ≫ _ := (Category.assoc _ _ _).symm
      _ = hl'.l ≫ pointwiseRestriction (P₀ γO) q (πM_O γO) ≫ _ := by rw [hle]
      _ = (hl'.l ≫ pointwiseRestriction (P₀ γO) q (πM_O γO)) ≫ _ := (Category.assoc _ _ _).symm
      _ = b' ≫ _ := by rw [hl'.fac_right]
      _ = (b ≫ (AlgKO r q).ι) ≫ eM0.inv := by rw [hb'_ι, Category.assoc]

theorem categoricalEquivalences_sectionM [InnerFibration q] (hq : IsCategoricalFibration q) :
    categoricalEquivalences (sectionM γO (q := q)) := by
  have hres := SSet.categoricalEquivalence_of_rlp_monomorphisms
    (HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms.le _ (trivialKanFibrations_res₀ γO hq))
  refine categoricalEquivalences.of_postcomp _ _ hres ?_
  rw [sectionM_comp_res₀]
  exact MorphismProperty.of_isIso categoricalEquivalences _

end CartesianCylinderAndLeftKan

end

end HigherAlgebra.Module.OperadicModuleTildeAlgebras
