module

public import HigherAlgebra.Operad.NaturalPreoperad
public import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Operad.AlgebraCore
import HigherAlgebra.Operad.Product
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# A test for weak equivalences to an ∞-operad

Let `r : O ⟶ N(Fin∗)` and `Z` be ∞-operads, and let `T` be their fiber product. Maps of ∞-operads
from `O` to `Z` are the sections of `T` over `O` that preserve inert edges. Let `i : A ⟶ O` be a map
of marked simplicial sets over `N(Fin∗)`. If the restriction of these sections to `A` is a trivial
Kan fibration to all sections over `A`, then `i` induces a weak homotopy equivalence of mapping
spaces into `Z` (`IsMarkedOperad.simplicialGeometricWeakEquivalences_precomp_of_sections`).
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory Limits MonoidalClosed SSet
open HigherToposTheory (MarkedSSet overMappingSpace simplicialGeometricWeakEquivalences
  trivialKanFibrations)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- Restriction of maps along `i` as a composite of the restriction `R` along `J` for the fiber
product `T` and of the comparison maps `e` and `c` between maps to `T` and maps to `X`. -/
private theorem restriction_comp {A F O T X B C D E : SSet.{u}} {e : B ⟶ C} {R : C ⟶ D} {c : D ⟶ E}
    {b : B ⟶ (ihom O).obj X} {g : C ⟶ (ihom O).obj T} {f₁ : D ⟶ (ihom F).obj T}
    {f₂ : E ⟶ (ihom F).obj X} {k : T ⟶ X} {J : F ⟶ O} {φ : A ⟶ F} {i : A ⟶ O}
    (he : e ≫ g ≫ (ihom O).map k = b) (hR : R ≫ f₁ = g ≫ (pre J).app T)
    (hc : c ≫ f₂ = f₁ ≫ (ihom F).map k) (hφ : φ ≫ J = i) :
    (e ≫ R ≫ c) ≫ f₂ ≫ (pre φ).app X = b ≫ (pre i).app X := by
  subst hφ
  rw [Category.assoc, Category.assoc, reassoc_of% hc, reassoc_of% hR, ← he, pre_map,
    NatTrans.comp_app]
  simp only [Category.assoc]
  rw [(pre J).naturality_assoc]

/-- Let `O` and `Z` be ∞-operads with fiber product `T`, and let `J : F ⟶ O` be a map. Suppose that
restriction along `J` is a trivial Kan fibration from the sections of `T` over `O` that preserve
inert edges to the maps from `F` to `T` over `O`. Then every map of marked simplicial sets over
`N(Fin∗)` to `O` with underlying map `J`, up to an isomorphism `φ`, induces a weak homotopy
equivalence of mapping spaces into `Z`. -/
theorem IsMarkedOperad.simplicialGeometricWeakEquivalences_precomp_of_sections {F O : SSet.{u}}
    [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} (h : IsInfinityOperad r)
    {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) (J : F ⟶ O)
    (H : ∀ _ : (pullback Z.obj.hom.hom r).Quasicategory,
      IsInfinityOperad (pullback.snd Z.obj.hom.hom r ≫ r) →
      IsOperadFibration (pullback.snd Z.obj.hom.hom r ≫ r) r (pullback.snd Z.obj.hom.hom r) →
      ∃ R : (relativeAlgebraSubcomplex r (𝟙 O) (pullback.snd Z.obj.hom.hom r) : SSet.{u}) ⟶
          overMappingSpace (Over.mk J) (Over.mk (pullback.snd Z.obj.hom.hom r)),
        R ≫ pullback.fst ((ihom F).map (pullback.snd Z.obj.hom.hom r))
            (functionSpaceDiagramPoint J) =
          mapsOverInclusion (𝟙 O) (pullback.snd Z.obj.hom.hom r) _ ≫ (pre J).app _ ∧
          trivialKanFibrations R)
    {A : MarkedOver inertEdges.{u}} (i : A ⟶ naturalPreoperad r) (φ : A.obj.left.obj ≅ F)
    (hφ : φ.hom ≫ J = i.hom.left.hom) : simplicialGeometricWeakEquivalences (precomp i Z) := by
  obtain ⟨_, hZ₁, hZ₂⟩ := id hZ
  have : InnerFibration Z.obj.hom.hom :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  have sq := IsPullback.of_hasPullback Z.obj.hom.hom r
  obtain ⟨hT, h₁, h₂, h₃⟩ := hZ₁.of_isPullback_nerve sq h
  obtain ⟨e, he⟩ := exists_algebraSubcomplex_iso_of_isPullback_nerve sq h₃
  obtain ⟨R, hR, hR'⟩ := H hT h₁ h₂
  obtain ⟨c, hc⟩ := exists_overMappingSpace_iso_of_isPullback sq (a := J) rfl
  have := mono_overMappingSpace_fst_pre (a := J ≫ r) (p := Z.obj.hom.hom) φ
  have : (overMappingSpace (Over.mk (J ≫ r)) (Over.mk Z.obj.hom.hom)).Quasicategory :=
    inferInstance
  refine hZ.simplicialGeometricWeakEquivalences_precomp i (Q := IsOperadMap r Z.obj.hom.hom)
    (D := overMappingSpace (Over.mk (J ≫ r)) (Over.mk Z.obj.hom.hom)) (fun G hG ↦ ?_)
    (pullback.fst ((ihom F).map Z.obj.hom.hom) (functionSpaceDiagramPoint (J ≫ r)) ≫
      (pre φ.hom).app Z.obj.left.obj) (fun {K} g ↦ ?_) (E := e.hom ≫ R ≫ c.hom)
    (restriction_comp he hR hc hφ) ?_
  · rw [marked_naturalPreoperad, hZ₂]
    exact and_iff_right hG
  · refine (exists_comp_overMappingSpace_fst_pre_iff φ g).trans (Eq.congr_right (congrArg _ ?_))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) hφ).trans
      (congrArg MarkedSSet.Hom.hom (Over.w i.hom)))
  · rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hR' ⊢
    exact (MorphismProperty.cancel_left_of_respectsIso _ e.hom _).2
      ((MorphismProperty.cancel_right_of_respectsIso _ R c.hom).2 hR')

end HigherAlgebra.Operad
