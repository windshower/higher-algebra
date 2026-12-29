module

public import HigherAlgebra.Quasicategories.CoherentIdempotents
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter4.IntervalIdempotentObstruction
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.PresentableFullSubcategories

/-!
# Idempotents of the homotopy category that are not coherent

The library HigherToposTheory constructs a loop in the quasicategory of spaces that is idempotent in
the homotopy category but is not the restriction of a diagram `Idem ⟶ C`. The space is the
classifying space of a group of homeomorphisms of the unit interval. The full subcategory of spaces
on this object has a small model. It gives such an example in every universe.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open HigherToposTheory.IntervalIdempotentObstruction
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

/-- The quasicategory of spaces has a loop that is idempotent in the homotopy category and is not
coherently idempotent. -/
theorem exists_not_isCoherentIdempotent_spaces :
    ∃ (x : spaces.{0} _⦋0⦌) (e : Edge x x),
      homMk e ≫ homMk e = homMk e ∧ ¬ IsCoherentIdempotent e := by
  refine ⟨intervalSpaceVertex, intervalSpaceLoop, intervalSpaceLoop_idempotent, ?_⟩
  rintro ⟨F, hF⟩
  exact intervalSpaceEdge_no_extension ⟨F, (SSet.yonedaEquiv_symm_comp _ F).trans
    (congrArg SSet.yonedaEquiv.symm hF)⟩

/-- Let `F` be a fully faithful functor, and let `e` be an idempotent loop at an object of the
essential image of `F`. If `e` is not coherent, then the source of `F` has such a loop. -/
private theorem exists_loop_of_fullyFaithful {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : SimplicialMap.IsFullyFaithful F) {x : D _⦋0⦌} {e : Edge x x}
    (he : homMk e ≫ homMk e = homMk e) (hn : ¬ IsCoherentIdempotent e)
    (hx : (SSet.mapHomotopyCategory F).essImage (mk x)) :
    ∃ (y : C _⦋0⦌) (e' : Edge y y), homMk e' ≫ homMk e' = homMk e' ∧
      ¬ IsCoherentIdempotent e' := by
  let J := SSet.mapHomotopyCategory F
  obtain ⟨y, ⟨a⟩⟩ : ∃ y : C _⦋0⦌, Nonempty (J.obj (mk y) ≅ mk x) := by
    obtain ⟨y, h⟩ := hx
    induction y using SSet.HomotopyCategory.rec with | _ y
    exact ⟨y, h⟩
  obtain ⟨ff⟩ := hF.ordinary
  obtain ⟨e', he'⟩ : ∃ e' : Edge y y, homMk e' = ff.preimage (a.hom ≫ homMk e ≫ a.inv) :=
    exists_edge_of_homotopyCategory_hom (x := mk y) (y := mk y) _
  have hJ : J.map (homMk e') = a.hom ≫ homMk e ≫ a.inv :=
    (congrArg J.map he').trans (ff.map_preimage _)
  refine ⟨y, e', ff.map_injective ?_, fun h => hn ((h.map F).of_iso a ?_)⟩
  · change J.map _ = J.map _
    rw [J.map_comp, hJ]
    simp [reassoc_of% he]
  · change J.map (homMk e') ≫ a.hom = _
    rw [hJ, Category.assoc, Category.assoc, a.inv_hom_id]
    exact congrArg (a.hom ≫ ·) (Category.comp_id _)

/-- In every universe there is a quasicategory with a loop that is idempotent in the homotopy
category and is not coherently idempotent. -/
theorem exists_not_isCoherentIdempotent :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (x : C _⦋0⦌) (e : Edge x x),
      homMk e ≫ homMk e = homMk e ∧ ¬ IsCoherentIdempotent e := by
  obtain ⟨x, e, he, hn⟩ := exists_not_isCoherentIdempotent_spaces
  obtain ⟨B, _, hB, g, hg, h⟩ :=
    IsLocallySmallQuasicategory.exists_isFullyFaithful_essentialImageProperty
      isLocallySmallQuasicategory_spaces.{0} {x}
  obtain ⟨y, f, hf, hn⟩ := exists_loop_of_fullyFaithful hg he hn ((h x).2 ⟨x, rfl, ⟨Iso.refl _⟩⟩)
  obtain ⟨D, _, k, hk⟩ := isEssentiallySmallQuasicategory_iff_exists_smallModel.{0, 1}.1
    (⟨B, hB, inferInstance, 𝟙 B, SSet.categoricalEquivalences.id_mem B⟩ :
      IsEssentiallySmallQuasicategory.{0} B)
  have : (SSet.uliftFunctor.{1, 0}.obj D).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  obtain ⟨hk₁, hk₂⟩ := (SimplicialMap.isGeometricEquivalence_iff k).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences k).2 hk)
  obtain ⟨⟨z⟩, f', hf', hn⟩ := exists_loop_of_fullyFaithful hk₁ hf hn (hk₂.mem_essImage _)
  let f₀ : Edge z z := edgeULiftDown f'
  exact ⟨SSet.uliftFunctor.{u, 0}.obj D,
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance, ULift.up z,
    idempotentEdgeULift.{0, u} f₀,
    homMk_comp_self_ulift_iff.2 ((homMk_comp_self_ulift_iff.{0, 1} (e := f₀)).1 hf'),
    fun h => hn ((isCoherentIdempotent_ulift_iff.{0, 1} (e := f₀)).2
      (isCoherentIdempotent_ulift_iff.1 h))⟩

end HigherAlgebra.Quasicategories
