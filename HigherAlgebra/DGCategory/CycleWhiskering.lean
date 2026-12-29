module

public import HigherAlgebra.DGCategory.SimplicialCategory
public import HigherAlgebra.DoldKan.NormalizedFamiliesFunctor
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic

/-!
# Cycles as morphisms of the simplicial category

Let `D` be a differential graded category. A cycle `u` of degree `0` in `D.Map X Y` gives a
morphism `D.cycleHom u` in the category underlying the simplicial category of `D`. Composition with
`u` is a chain map of the complexes of morphisms on both sides. We prove that composition with
`D.cycleHom u` on mapping spaces is the image of this chain map under the functor
`normalizedFamiliesFunctor`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite
open HigherAlgebra.DoldKan
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory

variable {k : Type u} [CommRing k] {C : Type w} (D : DGCategory.{w, v} k C) {X Y Z : C}

/-- Composition with a cycle of degree `0` on the right. -/
def cyclePrecomp {u : (D.Map X Y).X 0} (hu : (D.Map X Y).d 0 (-1) u = 0) (Z : C) :
    D.Map Y Z ⟶ D.Map X Z where
  f p := ModuleCat.ofHom ((D.comp (add_zero p)).flip u)
  comm' p q hpq := by
    obtain rfl : q = p - 1 := by simp at hpq; lia
    refine ModuleCat.hom_ext (LinearMap.ext fun x => (D.leibniz (add_zero p) x u).trans ?_)
    have hu' : (D.Map X Y).d 0 (0 - 1) u = 0 := hu
    rw [hu', map_zero, smul_zero, add_zero]
    rfl

/-- Composition with a cycle of degree `0` on the left. -/
def cyclePostcomp (X : C) {u : (D.Map Y Z).X 0} (hu : (D.Map Y Z).d 0 (-1) u = 0) :
    D.Map X Y ⟶ D.Map X Z where
  f p := ModuleCat.ofHom (D.comp (zero_add p) u)
  comm' p q hpq := by
    obtain rfl : q = p - 1 := by simp at hpq; lia
    refine ModuleCat.hom_ext (LinearMap.ext fun x => (D.leibniz (zero_add p) u x).trans ?_)
    have hu' : (D.Map Y Z).d 0 (0 - 1) u = 0 := hu
    rw [hu', map_zero, LinearMap.zero_apply, zero_add, Int.negOnePow_zero, one_smul]
    rfl

/-- The category underlying the simplicial category of `D`. -/
abbrev CycleCategory : Type w :=
  letI := D.simplicialCategory
  ForgetEnrichment SSet.{v} C

/-- The object of the underlying category that belongs to an object of `D`. -/
abbrev cycleObj (X : C) : D.CycleCategory := X

/-- The morphism of the underlying category that belongs to a cycle of degree `0`. -/
noncomputable def cycleHom {u : (D.Map X Y).X 0} (hu : (D.Map X Y).d 0 (-1) u = 0) :
    D.cycleObj X ⟶ D.cycleObj Y :=
  (eHomEquiv SSet.{v}).symm (normalizedFamiliesUnit u hu)

/-- The point of the mapping space that belongs to `D.cycleHom hu`. -/
theorem eHomEquiv_cycleHom {u : (D.Map X Y).X 0} (hu : (D.Map X Y).d 0 (-1) u = 0) :
    eHomEquiv SSet.{v} (D.cycleHom hu) = normalizedFamiliesUnit u hu :=
  Equiv.apply_symm_apply _ _

/-- Composition with `D.cycleHom hu` on the right comes from a chain map. -/
theorem eHomWhiskerRight_cycleHom {u : (D.Map X Y).X 0} (hu : (D.Map X Y).d 0 (-1) u = 0)
    (Z : C) : eHomWhiskerRight SSet.{v} (D.cycleHom hu) (D.cycleObj Z) =
      (normalizedFamiliesFunctor k).map (D.cyclePrecomp hu Z) := by
  rw [eHomWhiskerRight, eHomEquiv_cycleHom]
  exact normalizedFamilies_hom_ext fun n x => funext₂ fun m α =>
    SimplexFamily.prod_unit_apply (D.compPairing X Y Z) x.1 u m α

/-- Composition with `D.cycleHom hu` on the left comes from a chain map. -/
theorem eHomWhiskerLeft_cycleHom (X : C) {u : (D.Map Y Z).X 0}
    (hu : (D.Map Y Z).d 0 (-1) u = 0) :
    eHomWhiskerLeft SSet.{v} (D.cycleObj X) (D.cycleHom hu) =
      (normalizedFamiliesFunctor k).map (D.cyclePostcomp X hu) := by
  rw [eHomWhiskerLeft, eHomEquiv_cycleHom]
  exact normalizedFamilies_hom_ext fun n x => funext₂ fun m α =>
    SimplexFamily.unit_prod_apply (D.compPairing X Y Z) u x.1 m α

/-- The morphism of the identity cycle is the identity. -/
theorem cycleHom_one (X : C) : D.cycleHom (D.d_one X) = 𝟙 (D.cycleObj X) := by
  apply (eHomEquiv SSet.{v}).injective
  rw [eHomEquiv_cycleHom, eHomEquiv_id]
  rfl

/-- The morphism of a composite of cycles is the composite of the morphisms. -/
theorem cycleHom_comp {f : (D.Map X Y).X 0} (hf : (D.Map X Y).d 0 (-1) f = 0)
    {g : (D.Map Y Z).X 0} (hg : (D.Map Y Z).d 0 (-1) g = 0)
    (h : (D.Map X Z).d 0 (-1) (D.comp (add_zero 0) g f) = 0) :
    D.cycleHom h = D.cycleHom hf ≫ D.cycleHom hg := by
  apply (eHomEquiv SSet.{v}).injective
  rw [eHomEquiv_comp, eHomEquiv_cycleHom, eHomEquiv_cycleHom, eHomEquiv_cycleHom]
  refine normalizedFamilies_hom_ext fun n x => funext₂ fun m α => Eq.symm ?_
  refine (SimplexFamily.prod_unit_apply (D.compPairing X Y Z) (SimplexFamily.unit n g) f m
    α).trans ?_
  cases m with
  | zero => rfl
  | succ m => exact LinearMap.congr_fun (map_zero (D.comp (add_zero _))) f

end HigherAlgebra.DGCategory
