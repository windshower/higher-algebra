module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherToposTheory.Chapter5.LocalObjectLimits

/-!
# Families of maps over a base

A family of maps from `P` to `X` with parameters in `T` is a map `h : P × T ⟶ X`. This file says in
terms of `h` when the family lies over a map `a : P ⟶ S`, and when all its members have a given
property.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (overMappingSpace)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint
  uncurry_functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {P X S T : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S}

/-- A family of maps lies over `a` if and only if its transpose lies over the vertex `a`. -/
theorem curry_comp_ihom_map_eq_iff (h : P ⊗ T ⟶ X) :
    curry h ≫ (ihom P).map p = stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a ↔
      h ≫ p = fst _ _ ≫ a := by
  rw [← uncurry_injective.eq_iff, uncurry_natural_right, uncurry_curry,
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from T)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)), uncurry_functionSpaceDiagramPoint]

/-- A family of maps gives a map to the simplicial set of maps over `a` if and only if it lies over
`a`. -/
theorem exists_comp_overMappingSpace_fst_iff (h : P ⊗ T ⟶ X) :
    (∃ g : T ⟶ overMappingSpace (Over.mk a) (Over.mk p),
      g ≫ pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a) = curry h) ↔
        h ≫ p = fst _ _ ≫ a := by
  rw [← curry_comp_ihom_map_eq_iff]
  refine ⟨?_, fun h ↦ ⟨pullback.lift _ _ h, pullback.lift_fst _ _ _⟩⟩
  rintro ⟨g, hg⟩
  rw [← hg, Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The simplicial set of maps over `a` is contained in the simplicial set of all maps. -/
theorem mono_overMappingSpace_fst (a : P ⟶ S) (p : X ⟶ S) :
    Mono (pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a)) :=
  ⟨fun _ _ h ↦ pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- Let `φ` be an isomorphism from `A` to the source of `a`. The simplicial set of maps over `a` is
contained in the simplicial set of all maps from `A`. -/
theorem mono_overMappingSpace_fst_pre {A : SSet.{u}} (φ : A ≅ P) :
    Mono (pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a) ≫ (pre φ.hom).app X) :=
  have : IsIso ((pre φ.hom).app X) := inferInstanceAs (IsIso ((internalHom.map φ.hom.op).app X))
  have := mono_overMappingSpace_fst a p
  mono_comp _ _

/-- Let `φ` be an isomorphism from `A` to the source of `a`. A family of maps from `A` comes from a
map to the simplicial set of maps over `a` if and only if it lies over `φ.hom ≫ a`. -/
theorem exists_comp_overMappingSpace_fst_pre_iff {A : SSet.{u}} (φ : A ≅ P) (h : A ⊗ T ⟶ X) :
    (∃ g : T ⟶ overMappingSpace (Over.mk a) (Over.mk p),
      g ≫ pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a) ≫ (pre φ.hom).app X =
        curry h) ↔ h ≫ p = fst _ _ ≫ φ.hom ≫ a := by
  have hh : φ.hom ▷ T ≫ φ.inv ▷ T ≫ h = h := by
    rw [← comp_whiskerRight_assoc, φ.hom_inv_id, id_whiskerRight, Category.id_comp]
  have : IsIso ((pre φ.hom).app X) := inferInstanceAs (IsIso ((internalHom.map φ.hom.op).app X))
  have key (g : T ⟶ overMappingSpace (Over.mk a) (Over.mk p)) :
      g ≫ pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a) ≫ (pre φ.hom).app X =
        curry h ↔ g ≫ pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a) =
          curry (φ.inv ▷ T ≫ h) := by
    rw [← cancel_mono ((pre φ.hom).app X), Category.assoc]
    refine Eq.congr_right (uncurry_injective ?_)
    rw [uncurry_curry, uncurry_pre_app, uncurry_curry, hh]
  rw [exists_congr key, exists_comp_overMappingSpace_fst_iff, ← cancel_epi (φ.hom ▷ T),
    Category.assoc, reassoc_of% hh, whiskerRight_fst_assoc]

/-- A family of maps gives a map to `mapsOverSubcomplex a p Q` if and only if it lies over `a` and
its members have the property `Q`. -/
theorem exists_comp_mapsOverInclusion_iff {Q : (P ⟶ X) → Prop} (h : P ⊗ T ⟶ X) :
    (∃ g : T ⟶ (mapsOverSubcomplex a p Q : SSet.{u}), g ≫ mapsOverInclusion a p Q = curry h) ↔
      h ≫ p = fst _ _ ≫ a ∧ ∀ t : T _⦋0⦌, Q (lift (𝟙 P) (SSet.const t) ≫ h) := by
  have key (t : T _⦋0⦌) : (functionSpaceVertexEquiv P X).symm ((curry h).app (op ⦋0⦌) t) =
      lift (𝟙 P) (SSet.const t) ≫ h := by
    rw [HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app, uncurry_curry]
  rw [← curry_comp_ihom_map_eq_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨?_, fun t ↦ ?_⟩
    · rw [← hg, Category.assoc, mapsOverInclusion_comp_map, ← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [← key, ← hg]
      exact prop_of_mapsOverSubcomplex (g.app _ t)
  · exact fun ⟨h₁, h₂⟩ ↦ exists_comp_mapsOverInclusion _ h₁ fun t ↦ (congrArg Q (key t)).mpr (h₂ t)

end HigherAlgebra.Quasicategory
