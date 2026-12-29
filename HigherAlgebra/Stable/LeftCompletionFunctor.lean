module

public import HigherAlgebra.Stable.Towers
import HigherAlgebra.Quasicategories.LocalizationFamilies
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# The functor to the left completion

Let `C` be a stable quasicategory with a t-structure `(P, Q)`. A canonical functor `θ` from `C` to
the left completion sends `x` to the tower of its truncations `τ≤-n x`. We define such functors by a
natural transformation from `x` to `θ x n` whose components are localizations, show that they exist
and that any two of them are equivalent, and define when a t-structure is left complete.

The localizations `x ⟶ τ≤-n x` are natural in `n` and `x`, and this gives a functor from `C` to the
diagrams indexed by the integers. Its values are towers, because they are the pointwise truncations
of constant diagrams. For the uniqueness, a transformation with values in `C` whose components are
localizations is itself a localization in a functor quasicategory, so its target is determined by
its source.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda
  areHomotopic_of_comp_fullSubcategory_ι)
open HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

section Definitions

variable {C : SSet.{u}}

/-- A functor `θ` from `C` to the left completion for the class `Q` is canonical if there is a
natural transformation `x ⟶ θ x n` whose components are localizations with respect to `Q[-n]`. If
`Q` is the class `C≤0` of a t-structure, then `θ x` is the tower of the truncations `τ≤-n x`. -/
@[expose] def IsLeftCompletionFunctor (Q : ObjectProperty C.HomotopyCategory)
    (θ : C ⟶ leftCompletion Q) : Prop :=
  ∃ η : SSet.Homotopy (snd intNerve C) (uncurry (θ ≫ (leftCompletion Q).ι)),
    ∀ (n : ℤ) (x : C _⦋0⦌), IsLocalizationMorphism (shift Q (-n))
      (lift (SSet.const (intVertex n, x)) (𝟙 Δ[1]) ≫ η.h)

/-- The quasicategory `C` is left complete with respect to the class `Q` if a canonical functor to
the left completion is a categorical equivalence. -/
@[expose] def IsLeftComplete (Q : ObjectProperty C.HomotopyCategory) : Prop :=
  ∃ θ : C ⟶ leftCompletion Q, IsLeftCompletionFunctor Q θ ∧ SSet.categoricalEquivalences θ

end Definitions

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

omit [C.Quasicategory] in
/-- A natural transformation gives an edge of the functor quasicategory. -/
private theorem exists_edge_functionSpace {K : SSet.{u}} (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    {f g : K ⟶ C} (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g) :
    ∃ e : Edge (SSet.functionSpaceVertexEquiv K C f) (SSet.functionSpaceVertexEquiv K C g),
      ∀ k : K _⦋0⦌, SSet.yonedaEquiv.symm (e.map (evalAtVertex k C)).edge =
        lift (SSet.const k) (𝟙 _) ≫ H := by
  obtain ⟨e, he⟩ := exists_edge_yonedaEquiv_symm (curry H)
    (a := SSet.functionSpaceVertexEquiv _ C f) (b := SSet.functionSpaceVertexEquiv _ C g)
    (by
      rw [← Equiv.symm_apply_eq, LocalEquivalences.functionSpaceVertexEquiv_symm_app, uncurry_curry]
      exact h₀)
    (by
      rw [← Equiv.symm_apply_eq, LocalEquivalences.functionSpaceVertexEquiv_symm_app, uncurry_curry]
      exact h₁)
  exact ⟨e, fun k ↦ by rw [yonedaEquiv_symm_edge_map, he, comp_evalAtVertex, uncurry_curry]⟩

/-- Let `f`, `g` and `g'` be functors from `ℤ × K` to `C`. Let `f ⟶ g` and `f ⟶ g'` be natural
transformations whose components at `(n, x)` are localizations with respect to `C≤-n`. Then `g` and
`g'` are equivalent. -/
theorem IsTStructure.areHomotopic_of_isLocalizationMorphism (hC : IsStable C) (h : IsTStructure P Q)
    {K : SSet.{u}} [K.Quasicategory] {f g g' : intNerve.{u} ⊗ K ⟶ C} (η : SSet.Homotopy f g)
    (η' : SSet.Homotopy f g')
    (hη : ∀ (n : ℤ) (x : K _⦋0⦌), IsLocalizationMorphism (shift Q (-n))
      (lift (SSet.const (intVertex n, x)) (𝟙 Δ[1]) ≫ η.h))
    (hη' : ∀ (n : ℤ) (x : K _⦋0⦌), IsLocalizationMorphism (shift Q (-n))
      (lift (SSet.const (intVertex n, x)) (𝟙 Δ[1]) ≫ η'.h)) : AreHomotopic g g' := by
  let B (k : (intNerve.{u} ⊗ K : SSet.{u}) _⦋0⦌) := shift Q (-level k.1)
  have : (intNerve.{u} ⊗ K).Quasicategory := by
    have : (intNerve.{u}).Quasicategory := inferInstance
    exact SSet.quasicategory_of_innerFibration (snd intNerve.{u} K)
  have key {g : intNerve.{u} ⊗ K ⟶ C} (η : SSet.Homotopy f g)
      (hη : ∀ (n : ℤ) (x : K _⦋0⦌), IsLocalizationMorphism (shift Q (-n))
        (lift (SSet.const (intVertex n, x)) (𝟙 Δ[1]) ≫ η.h)) :
      ∃ e : Edge (SSet.functionSpaceVertexEquiv _ C f) (SSet.functionSpaceVertexEquiv _ C g),
        IsLocalizationMorphism (pointwiseProperty B) (SSet.yonedaEquiv.symm e.edge) := by
    obtain ⟨e, he⟩ := exists_edge_functionSpace η.h η.h₀ η.h₁
    refine ⟨e, isLocalizationMorphism_pointwiseProperty hC
      (A := fun k : (intNerve.{u} ⊗ K : SSet.{u}) _⦋0⦌ ↦ shift P (-level k.1 + 1)) (B := B)
      (fun k ↦ h.isTruncationPair_add_one hC _)
      (fun e ↦ h.shift_right_mono hC (neg_le_neg (level_le (e.map (fst _ _))))) e fun k ↦ ?_⟩
    have := hη (level k.1) k.2
    rw [intVertex_level] at this
    exact (congrArg (IsLocalizationMorphism _) (he k)).mpr this
  have : ((ihom (intNerve.{u} ⊗ K)).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨e, he⟩ := key η hη
  obtain ⟨e', he'⟩ := key η' hη'
  obtain ⟨m, hm, -⟩ := he.exists_isIso_comp he'
  exact ⟨@asIso _ _ _ _ (homMk m) hm⟩

/-- Any two canonical functors to the left completion are equivalent. -/
theorem IsLeftCompletionFunctor.areHomotopic (hC : IsStable C) (h : IsTStructure P Q)
    {θ θ' : C ⟶ leftCompletion Q} (hθ : IsLeftCompletionFunctor Q θ)
    (hθ' : IsLeftCompletionFunctor Q θ') : AreHomotopic θ θ' := by
  obtain ⟨η, hη⟩ := hθ
  obtain ⟨η', hη'⟩ := hθ'
  refine areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
  have := h.areHomotopic_of_isLocalizationMorphism hC η η' hη hη'
  rwa [← areHomotopic_curry_iff, curry_uncurry, curry_uncurry] at this

/-- There is a canonical functor from a stable quasicategory with a t-structure to its left
completion. -/
theorem IsTStructure.exists_isLeftCompletionFunctor (hC : IsStable C) (h : IsTStructure P Q) :
    ∃ θ : C ⟶ leftCompletion Q, IsLeftCompletionFunctor Q θ := by
  obtain ⟨L, η, hη⟩ := exists_homotopy_isLocalizationMorphism (K := intNerve.{u})
    (B := fun k ↦ shift Q (-level k))
    (fun k ↦ (h.isTruncationPair_add_one hC _).isClosedUnderIsomorphisms_right)
    (fun e ↦ h.shift_right_mono hC (neg_le_neg (level_le e)))
    fun k ↦ (h.isTruncationPair_add_one hC _).isReflectiveSubcategory hC
  replace hη (k : intNerve.{u} _⦋0⦌) (x : C _⦋0⦌) : IsLocalizationMorphism (shift Q (-level k))
      (lift (SSet.const (k, x)) (𝟙 (Δ[1] : SSet.{u})) ≫ η.h) := by
    have := hη k x
    rwa [homEdge_yoneda η (k, x)] at this
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hE := hC.functorCategory intNerve.{u}
  have key (x : C _⦋0⦌) : (curry L).app (op ⦋0⦌) x ∈ (leftCompletion Q).obj (op ⦋0⦌) := by
    obtain ⟨F, hF⟩ := (SSet.functionSpaceVertexEquiv intNerve C).surjective
      ((curry L).app (op ⦋0⦌) x)
    have hF' : F = lift (𝟙 _) (SSet.const x) ≫ L := by
      rw [← Equiv.eq_symm_apply, LocalEquivalences.functionSpaceVertexEquiv_symm_app,
        uncurry_curry] at hF
      exact hF
    obtain ⟨e, he⟩ := exists_edge_functionSpace
      ((lift (𝟙 _) (SSet.const x) ▷ (Δ[1] : SSet.{u})) ≫ η.h) (f := SSet.const x) (g := F)
      ((congrArg (lift (𝟙 _) (SSet.const x) ≫ ·) η.h₀).trans
        (CartesianMonoidalCategory.lift_snd _ _))
      ((congrArg (lift (𝟙 _) (SSet.const x) ≫ ·) η.h₁).trans hF'.symm)
    have hl (k : intNerve _⦋0⦌) : IsLocalizationMorphism (shift Q (0 - level k))
        (SSet.yonedaEquiv.symm (e.map (evalAtVertex k C)).edge) := by
      have hx : (lift (𝟙 _) (SSet.const x)).app (op ⦋0⦌) k = (k, x) :=
        Prod.ext rfl (const_app_zero_vertex x k)
      rw [he, zero_sub, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
        SSet.const_comp, hx]
      exact hη k x
    obtain ⟨a, f, hf⟩ := hE.exists_hasFiberSequence_left e
    rw [← hF]
    refine h.mem_leftCompletion_of_hasFiberSequence hC hf ?_ (h.cofiberShift_const hC 2 x)
      fun k ↦ (hl k).prop_target
    exact pointwiseProperty_of_isLocalizationMorphism hC
      (B := fun k ↦ shift Q (0 - level k)) (fun k ↦ by
        have := h.isTruncationPair_add_one hC (0 - level k)
        rwa [show (0 - level k + 1 : ℤ) = 1 - level k by ring] at this) hf hl
  let θ : C ⟶ leftCompletion Q := SSet.Subcomplex.lift (curry L)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ (mem_fullSubcategory_obj_zero _ _).1 (key x))
  have hθ : uncurry (θ ≫ (leftCompletion Q).ι) = L :=
    (congrArg uncurry (SSet.Subcomplex.lift_ι _ _)).trans (uncurry_curry L)
  refine ⟨θ, ⟨η.h, η.h₀, η.h₁.trans hθ.symm, η.rel⟩, fun n x ↦ ?_⟩
  exact hη (intVertex n) x

/-- A stable quasicategory with a t-structure is left complete exactly when a given canonical
functor to the left completion is a categorical equivalence. This does not depend on the functor. -/
theorem IsLeftCompletionFunctor.isLeftComplete_iff (hC : IsStable C) (h : IsTStructure P Q)
    {θ : C ⟶ leftCompletion Q} (hθ : IsLeftCompletionFunctor Q θ) :
    IsLeftComplete Q ↔ SSet.categoricalEquivalences θ := by
  have : (leftCompletion Q : SSet.{u}).Quasicategory := by
    have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
    exact fullSubcategory_quasicategory _
  exact ⟨fun ⟨θ', hθ', e⟩ ↦ categoricalEquivalences_of_areHomotopic (hθ'.areHomotopic hC h hθ) e,
    fun e ↦ ⟨θ, hθ, e⟩⟩

end HigherAlgebra.Stable
