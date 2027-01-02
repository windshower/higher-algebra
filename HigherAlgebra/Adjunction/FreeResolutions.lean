module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
import HigherAlgebra.Adjunction.FreeDiagramLifts
import HigherAlgebra.Adjunction.UniversalArrowCancellation
import HigherAlgebra.Adjunction.UniversalArrowColimits
import HigherAlgebra.Adjunction.UniversalEquivalences
import HigherAlgebra.Limits.JointReflection
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.SheafStalks
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Lifting free resolutions along a comparison functor

Let `U : D ⟶ B` be a functor over `C`: there are `G : D ⟶ C` and `G' : B ⟶ C` with `G` equivalent
to `U ≫ G'`. Suppose that `G` and `G'` have left adjoints `F` and `F'`, and that `G'` reflects
equivalences. Suppose also that `U` sends free objects to free objects in the following sense: the
arrows `F'(c) ⟶ U(F(c))` induced by the units of the two adjunctions are equivalences.

We fix a monomorphism `i : K ⟶ L` and call a diagram of shape `K` split over `C` if its image in
`C` extends along `i`. A free resolution of an object `b` of `B` is a colimit diagram with cone
point `b` whose base is split over `C` and has free terms, and whose image under `G'` is again a
colimit diagram. Suppose also that every diagram in `D` which is split over `C` has a colimit that
`G` preserves. If `b` has a free resolution, then `D` contains a diagram of free objects which is
split over `C`, and `b` is equivalent to the image of its colimit under `U`
(`exists_lift_of_free_resolution`).

If moreover every object of `B` has a free resolution, then `U` has a fully faithful left adjoint,
and `U` is an equivalence if and only if `G` detects equivalences
(`exists_fullyFaithfulLeftAdjoint_of_free_resolutions`).
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherAlgebra.Localization (isEquivalenceEdge_yonedaEquiv_symm_comp_iff)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsFullyFaithful)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Adjunction

variable {C D B K L : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [B.Quasicategory]
  {F : C ⟶ D} {F' : C ⟶ B} {G : D ⟶ C} {G' : B ⟶ C} {U : D ⟶ B}

/-- Let `G` be homotopic to `U` followed by `G'`. Suppose that `U` has invertible universal arrows
`F' c ⟶ U (F c)`, that `G'` reflects equivalences, and that every diagram in `D` which is split over
`C` has a colimit preserved by `G`.
Let `p` be a colimit diagram in `B`, preserved by `G'`, whose base is split over `C` and has terms
in the essential image of `F'`. Then there is a colimit diagram `q` in `D` whose base is split over
`C` and has terms `F c`, and the cone point of `p` has an invertible universal arrow to the image
of the cone point of `q`. -/
public theorem exists_lift_of_free_resolution (i : K ⟶ L) [Mono i]
    (hu : ∀ c : C _⦋0⦌, ∃ α : Edge (F'.app (op ⦋0⦌) c) (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) c)),
      IsUniversalArrow U _ _ α ∧ IsIso (homMk α))
    (ht : AreHomotopic G (U ≫ G'))
    (hG' : ∀ f : (Δ[1] : SSet.{u}) ⟶ B, IsEquivalenceEdge (f ≫ G') → IsEquivalenceEdge f)
    (hG : ∀ V : K ⟶ D, (∃ W : L ⟶ C, i ≫ W = V ≫ G) →
      ∃ q : simplicialRightCone K ⟶ D, colimitConeDiagram q = V ∧ IsColimitDiagram q ∧
        IsColimitDiagram (q ≫ G))
    {p : simplicialRightCone K ⟶ B} (hp : IsColimitDiagram p) (hpG : IsColimitDiagram (p ≫ G'))
    (hs : ∃ W : L ⟶ C, i ≫ W = colimitConeDiagram p ≫ G')
    (hf : ∀ k, essentialImageProperty F' (mk ((colimitConeDiagram p).app (op ⦋0⦌) k))) :
    ∃ q : simplicialRightCone K ⟶ D, IsColimitDiagram q ∧
      (∃ W : L ⟶ C, i ≫ W = colimitConeDiagram q ≫ G) ∧
      (∀ k, (colimitConeDiagram q).app (op ⦋0⦌) k ∈ Set.range (F.app (op ⦋0⦌))) ∧
      ∃ α : Edge (colimitConeApex p) (U.app (op ⦋0⦌) (colimitConeApex q)),
        IsUniversalArrow U _ _ α ∧ IsIso (homMk α) := by
  obtain ⟨W, hW⟩ := hs
  obtain ⟨V, hV, hb, W', hW', _⟩ :=
    exists_lift_of_free_diagram hu ht i (colimitConeDiagram p) hf W hW
  obtain ⟨q, rfl, hq, hqG⟩ := hG V ⟨W', hW'⟩
  -- Move `p` to a colimit diagram `p'` over the base of `q ≫ U`, and compare the two over `C`.
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  obtain ⟨p', hp', h⟩ := Quasicategories.exists_areHomotopic_extension
    (simplicialRightConeDiagram.app K) p hb.symm
  have hqU : IsColimitDiagram (q ≫ U) := by
    refine Limits.isColimitDiagram_of_jointlyReflectsEquivalences (I := Unit) (fun _ ↦ G')
      (fun f hf ↦ hG' f (hf ())) (l := p') ?_ ((isColimitDiagram_iff_of_areHomotopic h).1 hp)
      (fun _ ↦ (isColimitDiagram_iff_of_areHomotopic (h.comp_right G')).1 hpG) fun _ ↦ ?_
    · exact (Category.assoc _ _ _).symm.trans hp'.symm
    · exact (isColimitDiagram_iff_of_areHomotopic (ht.comp_left q)).1 hqG
  refine ⟨q, hq, ⟨W', hW'⟩, hV, exists_universalArrow_of_colimit hq hqU (fun k ↦ ?_) hp hb⟩
  obtain ⟨c, hc⟩ := hV k
  rw [← hc]
  exact ⟨_, hu c⟩

/-- Let `U : D ⟶ B` be a functor over `C` up to the natural equivalence `θ : G ≃ U ≫ G'`, where
`G` and `G'` have left adjoints `F` and `F'` with units `η` and `η'`. Suppose that every diagram in
`D` which is split over `C` has a colimit preserved by `G`, and that `G'` reflects equivalences.
Suppose also that `G'` inverts the arrows `F' c ⟶ U (F c)` induced by the units.

If every object of `B` is the cone point of a colimit diagram, preserved by `G'`, whose base is
split over `C` and has terms in the essential image of `F'`, then `U` has a fully faithful left
adjoint. Moreover, `U` is then an equivalence if and only if `G` detects equivalences. -/
public theorem exists_fullyFaithfulLeftAdjoint_of_free_resolutions (i : K ⟶ L) [Mono i]
    (θ : SSet.Homotopy G (U ≫ G'))
    (hθ : ∀ z, IsIso (homMk (Edge.ofSimplicialObjectHomotopy θ.toSimplicialObjectHomotopy z)))
    {η : AdjunctionUnitTransformation F G} {η' : AdjunctionUnitTransformation F' G'}
    (hη : η.IsUnit) (hη' : η'.IsUnit)
    (hG : ∀ V : K ⟶ D, (∃ W : L ⟶ C, i ≫ W = V ≫ G) →
      ∃ q : simplicialRightCone K ⟶ D, colimitConeDiagram q = V ∧ IsColimitDiagram q ∧
        IsColimitDiagram (q ≫ G))
    (hG' : ∀ f : (Δ[1] : SSet.{u}) ⟶ B, IsEquivalenceEdge (f ≫ G') → IsEquivalenceEdge f)
    (hα : ∀ c, ∃ α : Edge (F'.app (op ⦋0⦌) c) (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) c)),
      homMk (η'.component c) ≫ homMk (α.map G') =
        homMk (η.component c) ≫ homMk (Edge.ofSimplicialObjectHomotopy
          θ.toSimplicialObjectHomotopy (F.app (op ⦋0⦌) c)) ∧ IsIso (homMk (α.map G')))
    (hr : ∀ b : B _⦋0⦌, ∃ p : simplicialRightCone K ⟶ B,
      IsColimitDiagram p ∧ IsColimitDiagram (p ≫ G') ∧ colimitConeApex p = b ∧
      (∃ W : L ⟶ C, i ≫ W = colimitConeDiagram p ≫ G') ∧
      ∀ k, essentialImageProperty F' (mk ((colimitConeDiagram p).app (op ⦋0⦌) k))) :
    (∃ T : B ⟶ D, IsQuasicategoryLeftAdjoint T U ∧ IsFullyFaithful T) ∧
      (IsCategoricalEquivalence U ↔
        ∀ f : (Δ[1] : SSet.{u}) ⟶ D, IsEquivalenceEdge f ↔ IsEquivalenceEdge (f ≫ G)) := by
  have ht : AreHomotopic G (U ≫ G') := areHomotopic_of_forall_isIso θ hθ
  have hT : ∃ T : B ⟶ D, IsQuasicategoryLeftAdjoint T U ∧ IsFullyFaithful T := by
    refine exists_fullyFaithfulLeftAdjoint_of_universalEquivalences fun b ↦ ?_
    obtain ⟨p, hp, hpG, rfl, hs, hf⟩ := hr b
    obtain ⟨q, _, _, _, hq⟩ := exists_lift_of_free_resolution i (fun c ↦ by
      obtain ⟨α, h, hi⟩ := hα c
      exact ⟨α, isUniversalArrow_of_units θ hθ hη hη' c α h, (isEquivalenceEdge_edge_iff α).1
        (hG' _ ((isEquivalenceEdge_yonedaEquiv_symm_comp_iff α G').2 hi))⟩)
      ht hG' hG hp hpG hs hf
    exact ⟨_, hq⟩
  refine ⟨hT, ?_⟩
  obtain ⟨T, hT, ff⟩ := hT
  rw [isCategoricalEquivalence_iff_of_fullyFaithfulLeftAdjoint hT ff]
  refine forall_congr' fun f ↦ iff_congr Iff.rfl ?_
  rw [isEquivalenceEdge_iff_of_areHomotopic (ht.comp_left f), ← Category.assoc]
  exact ⟨fun h ↦ UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor h G', hG' _⟩

end HigherAlgebra.Adjunction
