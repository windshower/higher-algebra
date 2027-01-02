module

public import HigherAlgebra.Fibrations.EssentiallySmallSections
public import HigherAlgebra.Operad.RelativeAlgebras
public import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter5.AccessibleSectionsUnconditional
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Relative algebras over an essentially small ∞-operad

Let `p : X ⟶ O` be a coCartesian fibration of ∞-operads, where `O` is essentially small. Relative
algebras are the sections of `p` that send inert edges to coCartesian edges. The set of inert edges
is stable under the functors `O ⟶ O` equivalent to the identity. So every limit closed subcategory
that contains the fibers of `p` and the transports between them contains the relative algebras
(`limitClosed_relativeAlgebraSubcomplex`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory MonoidalCategory Opposite SSet
open HigherAlgebra.Fibrations (limitClosed_cocartesianOnEdges)
open HigherToposTheory (AreHomotopic IsAccessibleQuasicategory IsCocartesianFibration
  IsEssentiallySmallQuasicategory LimitClosedCatSubcategory accessibleCatSubcategoryUnconditional
  isIndAccessible_iff overMappingSpaceVertexEquiv)
open HigherToposTheory.AccessibleFunctorsDefinition (IsAccessibleFunctor
  isAccessible_iff_isIndAccessible)
open HigherAlgebra.Module.OperadicModuleTildeAlgebras (isInertEdge_of_isEquivalenceEdge
  isInertEdge_of_simplex)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SliceClassification (homEdge homEdge_naturality)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Operad

variable {X O : SSet.{v}} [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{v}} {p : X ⟶ O}

private theorem isInertEdge_of_compStruct {x y z : O _⦋0⦌} {a : Edge x y} {b : Edge y z}
    {c : Edge x z} (τ : Edge.CompStruct a b c)
    (ha : IsInertEdge r (SSet.yonedaEquiv.symm a.edge))
    (hb : IsInertEdge r (SSet.yonedaEquiv.symm b.edge)) :
    IsInertEdge r (SSet.yonedaEquiv.symm c.edge) := by
  rw [← τ.δ_one_yonedaEquiv_symm]
  exact isInertEdge_of_simplex _ (τ.δ_two_yonedaEquiv_symm.symm ▸ ha)
    (τ.δ_zero_yonedaEquiv_symm.symm ▸ hb)

/-- A functor equivalent to the identity preserves inert edges. -/
theorem IsInertEdge.comp_of_areHomotopic {e : (Δ[1] : SSet.{v}) ⟶ O} (he : IsInertEdge r e)
    {F : O ⟶ O} (hF : AreHomotopic F (𝟙 O)) : IsInertEdge r (e ≫ F) := by
  obtain ⟨H, hH⟩ := hF.symm.exists_homotopy
  obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  rw [SSet.yonedaEquiv_symm_comp]
  let d := Edge.mk' e
  have hx : IsIso (homMk (homEdge H (O.δ 1 e))) := hH _
  have hy : IsIso (homMk (homEdge H (O.δ 0 e))) := hH _
  obtain ⟨a, ha⟩ : ∃ a : Edge (F.app (op ⦋0⦌) (O.δ 1 e)) ((𝟙 O : O ⟶ O).app (op ⦋0⦌) (O.δ 1 e)),
      homMk a = inv (homMk (homEdge H (O.δ 1 e))) :=
    exists_edge_of_homotopyCategory_hom (inv (homMk (homEdge H (O.δ 1 e))))
  have ha' : IsIso (homMk a) := ha.symm ▸ IsIso.inv_isIso
  obtain ⟨b, ⟨τ⟩⟩ := exists_compStruct a (d.map (𝟙 O))
  obtain ⟨σ⟩ : Nonempty (Edge.CompStruct b (homEdge H _) (d.map F)) := by
    rw [nonempty_compStruct_iff, ← homMk_comp_homMk τ, Category.assoc, homEdge_naturality, ha,
      IsIso.inv_hom_id_assoc]
  exact isInertEdge_of_compStruct (c := d.map F) σ
    (isInertEdge_of_compStruct τ
      (isInertEdge_of_isEquivalenceEdge ((isEquivalenceEdge_edge_iff a).2 ha')) he)
    (isInertEdge_of_isEquivalenceEdge ((isEquivalenceEdge_edge_iff _).2 hy))

/-- Relative algebras are the sections that send inert edges to coCartesian edges. -/
theorem HasInertLifts.relativeAlgebraSubcomplex_eq_mapsOverSubcomplex [X.Quasicategory]
    (hr : HasInertLifts r) (hp : IsCocartesianFibration p) :
    relativeAlgebraSubcomplex r (𝟙 O) p = mapsOverSubcomplex (𝟙 O) p fun F ↦
      ∀ e ∈ {e | IsInertEdge r e}, HigherToposTheory.IsCocartesianEdge p (e ≫ F) := by
  unfold relativeAlgebraSubcomplex mapsOverSubcomplex
  congr 1
  funext x
  refine propext ?_
  let F := overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk p) (HomotopyCategory.objEquiv x)
  have hF : F.left ≫ p = 𝟙 O := Over.w F
  have hF' : F.left ≫ p ≫ r = 𝟙 O ≫ r := by rw [← Category.assoc, hF]
  refine (and_iff_right hF').trans (forall₂_congr fun e he ↦ ?_)
  rw [hr.isInertEdge_comp_iff hp, Category.assoc, hF, Category.comp_id, and_iff_right]
  exact (congrArg (IsInertEdge · e) (Category.id_comp r)).mp he

/-- Let `p` be a coCartesian fibration over an essentially small ∞-operad. If a limit closed
subcategory `C` contains the strict fibers of `p` and the transports between them, then it contains
the relative algebras. -/
theorem HasInertLifts.limitClosed_relativeAlgebraSubcomplex [X.Quasicategory]
    (C : LimitClosedCatSubcategory.{u, v}) (hr : HasInertLifts r)
    (hO : IsEssentiallySmallQuasicategory.{u} O) (hp : IsCocartesianFibration p)
    (hC : ∀ s, C.Obj (strictFiber p s))
    (hC' : ∀ {s t : O _⦋0⦌} (f : Edge s t) {F H}, IsEdgeTransport p f F H → C.Mor F) :
    C.Obj (relativeAlgebraSubcomplex r (𝟙 O) p) := by
  rw [hr.relativeAlgebraSubcomplex_eq_mapsOverSubcomplex hp]
  exact limitClosed_cocartesianOnEdges C hO hp hC hC' fun _ hF _ he ↦
    IsInertEdge.comp_of_areHomotopic he hF

/-- Let `p` be a coCartesian fibration over an essentially small ∞-operad. If the strict fibers of
`p` are accessible and the transports between them are accessible functors, then the relative
algebras form an accessible ∞-category. -/
theorem HasInertLifts.isAccessibleQuasicategory_relativeAlgebraSubcomplex {X O : SSet.{u + 1}}
    [O.Quasicategory] [X.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u + 1}} {p : X ⟶ O}
    (hr : HasInertLifts r) (hO : IsEssentiallySmallQuasicategory.{u} O)
    (hp : IsCocartesianFibration p)
    (hC : ∀ s, IsAccessibleQuasicategory.{u, u + 1} (strictFiber p s))
    (hC' : ∀ {s t : O _⦋0⦌} (f : Edge s t) {F H}, IsEdgeTransport p f F H →
      IsAccessibleFunctor.{u} F) :
    IsAccessibleQuasicategory.{u, u + 1} (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u + 1}) := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have (s : O _⦋0⦌) : (strictFiber p s).Quasicategory := quasicategory_strictFiber s
  have : (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u + 1}).Quasicategory :=
    quasicategory_mapsOverSubcomplex _ p _
  exact isIndAccessible_iff.1 (isAccessible_iff_isIndAccessible.1
    (hr.limitClosed_relativeAlgebraSubcomplex accessibleCatSubcategoryUnconditional.{u} hO hp
      (fun s ↦ isAccessible_iff_isIndAccessible.2 (isIndAccessible_iff.2 (hC s))) hC'))

end HigherAlgebra.Operad
