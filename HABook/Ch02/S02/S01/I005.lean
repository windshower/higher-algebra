module

public import HASpec.Ch02.S02.S01.I005
import HigherAlgebra.Operad.AlgebraColocalization
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.MonoidalFunctorImage
import HigherAlgebra.Operad.PointedSetsWithSubset
import HigherAlgebra.Operad.TensorFunctorStability
import HigherAlgebra.Quasicategory.MapsOverColocalization
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory Opposite SSet
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Remark 2.2.1.5. -/
theorem colocalizationAlgebras : HASpec.colocalizationAlgebras.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro O X _ _ r p hr ⟨hp, hq⟩ P hP hs D fiberD hR L α hL hαp hα
    have hD := isRepleteClass_fiberClass (p := p ≫ r) P
    have h := isStableUnderOperations_iff_exists hr hp hq hD
    simp only [isTensorFunctor_iff] at h
    replace h := h.2 hs
    have hα' (x : X _⦋0⦌) : IsColocalizing (directSums (p ≫ r) (fiberClass P))
        (HigherToposTheory.SliceClassification.homEdge α x) := fun z hz ↦
      (hα x).2 z ((HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 hz)
    obtain ⟨qA, i, f, ε, hi, hi', hff, hf, hε, hadj, hc⟩ :=
      (h.hasFiberColocalizations hp hr.1 hD hR).exists_isQuasicategoryLeftAdjoint_algebras
        (s := r) (a := 𝟙 O) hp hr hq hD hL α hα' hαp
    refine ⟨qA, i, f, ε, hi, hi', hff, hf, hε, hadj, hc, fun T hT ↦ ?_⟩
    have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
    have qT := quasicategory_strictFiber (p := p) T
    obtain ⟨θ, hθ⟩ := exists_comp_fst_eq_mapsOverEvaluation (a := 𝟙 O) (p := p)
      (Q := IsOperadMap r (p ≫ r)) (v := T) (T := T) rfl
    obtain ⟨θ', hθ', H⟩ := h.exists_edge_evaluation hp hr.1 hD hi hα' hε hT hθ
    refine ⟨qT, θ, θ', hθ, hθ', fun R hR ↦ ⟨?_, fun δ hδ A ↦ ?_⟩⟩
    · obtain ⟨δ, hδ⟩ := exists_homotopy_isColocalizing hR
      exact ⟨δ, fun c ↦ ⟨(R.app _ c).property, fun z hz ↦
        hδ c z ((HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 hz)⟩⟩
    · obtain ⟨k, hk, hk'⟩ := H A (R.app (op ⦋0⦌) (θ.app (op ⦋0⦌) A))
        (HigherToposTheory.SliceClassification.homEdge δ (θ.app (op ⦋0⦌) A)) fun z hz ↦
          (hδ _).2 z ((HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 hz)
      exact ⟨k, (hk' k).2 rfl, hk, fun k' h ↦ (hk' k').1 h⟩
  · intro O X Y _ _ _ r p q hr ⟨hp, hpr⟩ ⟨hq, hqr⟩ F h ⟨_, hF, hF'⟩ _
    have hs {D : X _⦋0⦌ → Prop} (hD : IsRepleteClass (p ≫ r) D) :=
      isStableUnderOperations_iff_exists hr hp hpr hD
    simp only [isTensorFunctor_iff] at hs
    exact (hs (isRepleteClass_fiberClass _)).1
      (isStableUnderOperations_essImage hp hpr hq hqr F h hF hF')
  · let p := nerveMap.{u, u} FinitePointed.WithSubset.forget
    have hp : IsInfinityOperad (p ≫ 𝟙 _) :=
      (Category.comp_id p).symm ▸ isInfinityOperad_nerveMap_withSubset
    have hq : IsInfinityOperad (𝟙 FinitePointed.nerve.{u} ≫ 𝟙 _) :=
      (Category.comp_id (𝟙 FinitePointed.nerve.{u})).symm ▸ isInfinityOperad_id
    have hp' : HigherToposTheory.IsCocartesianFibration p :=
      isCocartesianFibration_nerveMap_withSubset
    refine ⟨FinitePointed.nerve, nerve FinitePointed.WithSubset, FinitePointed.nerve,
      inferInstance, inferInstance, inferInstance, 𝟙 _, p, 𝟙 _, isInfinityOperad_id, ⟨hp', hp⟩,
      ⟨?_, hq⟩, nerveMap FinitePointed.WithSubset.full, rfl, ?_,
      HigherToposTheory.isFullyFaithful_nerveMap_iff.2 ⟨inferInstance, inferInstance⟩,
      fun hs ↦ not_isStableUnderOperations_essImage_withSubset_full rfl ?_⟩
    · exact (HigherToposTheory.isCocartesianFibration_iff_shared _).2
        (LeanFormalizations.Quasicategories.cocartesianFibrations_of_leftFibrations _
          (MorphismProperty.id_mem _ _))
    · have h : IsOperadMap (𝟙 _ ≫ 𝟙 _) (p ≫ 𝟙 _) (nerveMap FinitePointed.WithSubset.full) := by
        rw [Category.comp_id, Category.comp_id]
        exact isOperadMap_nerveMap_withSubset_full
      exact h
    · have h {D : (nerve FinitePointed.WithSubset.{u}) _⦋0⦌ → Prop}
          (hD : IsRepleteClass (p ≫ 𝟙 _) D) :=
        isStableUnderOperations_iff_exists isInfinityOperad_id hp' hp hD
      simp only [isTensorFunctor_iff] at h
      exact (h (isRepleteClass_fiberClass _)).2 hs

end HABook
