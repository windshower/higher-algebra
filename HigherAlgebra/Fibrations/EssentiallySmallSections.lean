module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter5.EssentiallySmallInfinityCategories
public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import HigherAlgebra.Fibrations.LimitClosedSections
import HigherAlgebra.Fibrations.LocallyCocartesianEdges
import HigherAlgebra.Fibrations.SectionEvaluation
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherAlgebra.Quasicategory.MapsOverPrecomposition
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits

/-!
# Sections over an essentially small base

Let `p : X ⟶ S` be a coCartesian fibration of quasicategories and let `E` be a set of edges of `S`
that is stable under all functors `S ⟶ S` equivalent to the identity. We consider the sections of
`p` that send the edges in `E` to coCartesian edges.

Restriction along a categorical equivalence `j : D ⟶ S` identifies these sections with the maps
`D ⟶ X` over `S` that send the edges of `D` over `E` to coCartesian edges
(`exists_categoricalEquivalences_cocartesianOnEdges`). So the theorem on sections over a small
base extends to an essentially small base: if the fibers of `p` and its transports belong to a
limit closed subcategory, then so do the sections (`limitClosed_cocartesianOnEdges`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Quasicategory
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration
  IsEssentiallySmallQuasicategory IsLocallyCocartesianEdge LimitClosedCatSubcategory
  edgeCocartesianSections overMappingSpace overMappingSpaceVertexEquiv sectionSpaceRestrictTo)
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
  (isLocallyCocartesianFibration_of_isCocartesianFibration)
open HigherToposTheory.CompactlyGeneratedLocalization
  (categoricalEquivalences_fullSubcategory_of_iff)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Fibrations

variable {X S D : SSet.{v}} {p : X ⟶ S}

/-- Let `j : D ⟶ S` be a categorical equivalence. Restriction along `j` induces a categorical
equivalence from the sections of `p` that send the edges in `E` to coCartesian edges to the maps
over `S` that send the edges over `E` to coCartesian edges. -/
theorem exists_categoricalEquivalences_cocartesianOnEdges [S.Quasicategory] [D.Quasicategory]
    (hp : IsCocartesianFibration p) {j : D ⟶ S} (hj : categoricalEquivalences j)
    {E : Set ((Δ[1] : SSet.{v}) ⟶ S)}
    (hE : ∀ F : S ⟶ S, AreHomotopic F (𝟙 S) → ∀ e ∈ E, e ≫ F ∈ E) :
    ∃ θ : (mapsOverSubcomplex (𝟙 S) p fun F ↦ ∀ e ∈ E, IsCocartesianEdge p (e ≫ F) : SSet.{v}) ⟶
        (mapsOverSubcomplex j p fun F ↦ ∀ e : (Δ[1] : SSet.{v}) ⟶ D, e ≫ j ∈ E →
          IsCocartesianEdge p (e ≫ F) : SSet.{v}), categoricalEquivalences θ ∧
        θ ≫ (mapsOverSubcomplex j p _).ι =
          (mapsOverSubcomplex (𝟙 S) p _).ι ≫ sectionSpaceRestrictTo p j (Category.comp_id j) := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have : (Over.mk p).left.Quasicategory := ‹X.Quasicategory›
  have q₁ : (overMappingSpace (Over.mk (𝟙 S)) (Over.mk p)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  have q₂ : (overMappingSpace (Over.mk j) (Over.mk p)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  let R : overMappingSpace (Over.mk (𝟙 S)) (Over.mk p) ⟶ overMappingSpace (Over.mk j) (Over.mk p) :=
    sectionSpaceRestrictTo p j (Category.comp_id j)
  have hR : R ≫ pullback.fst ((ihom D).map p) (functionSpaceDiagramPoint j) =
      pullback.fst ((ihom S).map p) (functionSpaceDiagramPoint (𝟙 S)) ≫ (pre j).app X :=
    HigherToposTheory.sectionSpaceRestrictTo_fst p j (Category.comp_id j)
  have hx (x : (overMappingSpace (Over.mk (𝟙 S)) (Over.mk p)) _⦋0⦌) :
      (overMappingSpaceVertexEquiv (Over.mk j) (Over.mk p) (R.app (op ⦋0⦌) x)).left =
        j ≫ (overMappingSpaceVertexEquiv (Over.mk (𝟙 S)) (Over.mk p) x).left := by
    rw [overMappingSpaceVertexEquiv_left, overMappingSpaceVertexEquiv_left, Equiv.symm_apply_eq,
      ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌)) x
  obtain ⟨k, -, hkj⟩ := (categoricalEquivalences_iff_exists_inverse j).1 hj
  have hkj : AreHomotopic (k ≫ j) (𝟙 S) :=
    (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hkj
  refine ⟨_, categoricalEquivalences_fullSubcategory_of_iff _ _ R
    (isCategoricalEquivalence_sectionSpaceRestrictTo hp.categoricalFibrations (Category.comp_id j)
      (.of_categoricalEquivalences _ hj)).categoricalEquivalences (fun x ↦ ?_) ?_,
    Subcomplex.lift_ι _ _⟩
  · -- An edge `e` in `E` is equivalent to the image of the edge `e ≫ k` of `D`.
    let F : S ⟶ X := (overMappingSpaceVertexEquiv (Over.mk (𝟙 S)) (Over.mk p) x).left
    change (∀ e ∈ E, IsCocartesianEdge p (e ≫ F)) ↔ ∀ e : (Δ[1] : SSet.{v}) ⟶ D, e ≫ j ∈ E →
      IsCocartesianEdge p (e ≫ (overMappingSpaceVertexEquiv _ _ (R.app (op ⦋0⦌) x)).left)
    rw [hx]
    refine ⟨fun h e he ↦ by simpa only [Category.assoc] using h _ he, fun h e he ↦ ?_⟩
    obtain ⟨H, hH⟩ := (hkj.comp_right F).exists_homotopy
    have h' := h (e ≫ k) (by simpa only [Category.assoc] using hE _ hkj e he)
    have := (isCocartesianEdge_comp_iff_of_homotopy (q := p) H hH e).1
      (by simpa only [Category.assoc] using h')
    rwa [Category.id_comp] at this
  · rintro F G ⟨i⟩
    obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso i
    exact forall₂_congr fun e _ ↦ isCocartesianEdge_comp_iff_of_homotopy (q := p) H hH e

/-- The maps over `S` from `D` to `X` that send the edges in `E` to coCartesian edges are the
sections of the base change of `p` to `D` with this property. -/
private theorem exists_iso_edgeCocartesianSections (hp : IsCocartesianFibration p) (j : D ⟶ S)
    (E : Set ((Δ[1] : SSet.{v}) ⟶ D)) :
    Nonempty ((edgeCocartesianSections (pullback.snd p j) E : SSet.{v}) ≅
      (mapsOverSubcomplex j p fun F ↦ ∀ e ∈ E, IsCocartesianEdge p (e ≫ F) : SSet.{v})) := by
  have sq := IsPullback.of_hasPullback p j
  have ht := HigherToposTheory.isCocartesianFibration_of_isPullback sq hp
  obtain ⟨i, -⟩ := exists_mapsOverSubcomplex_iso_of_isPullback sq (Category.id_comp j)
    (Q := fun F ↦ ∀ e ∈ E, IsLocallyCocartesianEdge (pullback.snd p j) (e ≫ F))
    (Q' := fun F ↦ ∀ e ∈ E, IsCocartesianEdge p (e ≫ F)) fun F _ ↦ forall₂_congr fun e _ ↦ by
      rw [HigherToposTheory.isLocallyCocartesianEdge_iff_of_isPullback sq, Category.assoc]
      exact ⟨isCocartesianEdge_of_isLocallyCocartesianEdge hp,
        fun h ↦ h.isLocallyCocartesianEdge⟩
  have hE : edgeCocartesianSections (pullback.snd p j) E =
      mapsOverSubcomplex (𝟙 D) (pullback.snd p j) fun F ↦
        ∀ e ∈ E, IsLocallyCocartesianEdge (pullback.snd p j) (e ≫ F) := by
    refine congrArg (HigherToposTheory.fullSubcategory _) (funext fun x ↦ propext ?_)
    refine forall₂_congr fun e _ ↦ (isCocartesianEdge_sectionEdge_iff _ _ _).trans ?_
    rw [overMappingSpaceVertexEquiv_left, sectionOfVertex_eq]
  rw [hE]
  exact ⟨i⟩

/-- Let `p` be a coCartesian fibration over an essentially small quasicategory. Suppose that the
strict fibers of `p` and the transports between them belong to a limit closed subcategory `C`. Then
`C` contains the sections that send the edges in `E` to coCartesian edges, for every set `E` of
edges that is stable under the functors equivalent to the identity. -/
theorem limitClosed_cocartesianOnEdges (C : LimitClosedCatSubcategory.{u, v}) [S.Quasicategory]
    (hS : IsEssentiallySmallQuasicategory.{u} S) (hp : IsCocartesianFibration p)
    (hC : ∀ s, C.Obj (strictFiber p s))
    (hC' : ∀ {s t : S _⦋0⦌} (f : Edge s t) {F H}, IsEdgeTransport p f F H → C.Mor F)
    {E : Set ((Δ[1] : SSet.{v}) ⟶ S)}
    (hE : ∀ F : S ⟶ S, AreHomotopic F (𝟙 S) → ∀ e ∈ E, e ≫ F ∈ E) :
    C.Obj (mapsOverSubcomplex (𝟙 S) p fun F ↦ ∀ e ∈ E, IsCocartesianEdge p (e ≫ F)) := by
  obtain ⟨D, hD, _, j, hj⟩ := hS
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have sq := IsPullback.of_hasPullback p j
  have ht := HigherToposTheory.isCocartesianFibration_of_isPullback sq hp
  have h₁ := (limitClosed_edgeCocartesianSections C (fun n ↦ hD n) ht.categoricalFibrations
    (isLocallyCocartesianFibration_of_isCocartesianFibration ht)
    (fun s ↦ by
      obtain ⟨i, -⟩ := exists_fiber_iso_of_isPullback sq (x := s) rfl
      exact C.obj_of_iso i.symm (hC _))
    (fun {s t} f Φ K h₀ h₁ hK hK' ↦ by
      obtain ⟨i, hi⟩ := exists_fiber_iso_of_isPullback sq (x := s) rfl
      obtain ⟨i', hi'⟩ := exists_fiber_iso_of_isPullback sq (x := t) rfl
      have hi₀ := (Iso.inv_comp_eq _).2 hi.symm
      have h : IsEdgeTransport p (f.map j) (i.inv ≫ Φ ≫ i'.hom)
          (i.inv ▷ _ ≫ K ≫ pullback.fst _ _) := by
        refine ⟨?_, ?_, ?_, fun x ↦ ?_⟩
        · rw [ι₀_comp_assoc, reassoc_of% h₀, hi₀]
        · rw [ι₁_comp_assoc, reassoc_of% h₁, Category.assoc, Category.assoc, hi']
        · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hK,
            whiskerRight_snd_assoc, SSet.yonedaEquiv_symm_comp]
          rfl
        · rw [lift_whiskerRight_assoc, SSet.const_comp, ← Category.assoc]
          exact isCocartesianEdge_of_isLocallyCocartesianEdge hp
            ((HigherToposTheory.isLocallyCocartesianEdge_iff_of_isPullback sq _).1 (hK' _))
      have h' := C.mor_comp (C.mor_comp (C.mor_of_iso i (C.obj_of_iso i.symm (hC _))) (hC' _ h))
        (C.mor_of_iso i'.symm (hC _))
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.symm_hom, Iso.hom_inv_id,
        Category.comp_id] using h')
    {e | e ≫ j ∈ E}).1
  obtain ⟨i⟩ := exists_iso_edgeCocartesianSections hp j {e | e ≫ j ∈ E}
  obtain ⟨θ, hθ, -⟩ := exists_categoricalEquivalences_cocartesianOnEdges hp hj hE
  have := quasicategory_mapsOverSubcomplex (𝟙 S) p fun F ↦ ∀ e ∈ E, IsCocartesianEdge p (e ≫ F)
  exact C.obj_of_categoricalEquivalence_source θ (C.obj_of_iso i h₁) hθ

end HigherAlgebra.Fibrations
