module

public import HigherAlgebra.MarkedSimplicialSet.MappingSpaceInclusion
public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Operad.NaturalPreoperad
public import HigherAlgebra.Quasicategory.SliceMappingInclusion
public import HigherAlgebra.CategoryTheory.FullyFaithfulEnrichedFunctor
import HigherAlgebra.Operad.BifibrantPreoperads

/-!
# Simplicial categories of ∞-operads and marked simplicial sets

Let `C` be a simplicial category whose objects are ∞-operads `p P` and whose mapping spaces are the
largest Kan complexes in the ∞-categories of maps of ∞-operads. Suppose that the inclusions of the
mapping spaces of `C` in the mapping spaces of the slice over `N(Fin∗)` are compatible with
identities and composition. These properties determine the simplicial category `C`, but they do not
say how its mapping spaces are constructed.

We show that the marked simplicial sets of the ∞-operads give a fully faithful simplicial functor
from `C` to the marked simplicial sets over `N(Fin∗)` (`naturalPreoperadFunctor`). So constructions
in the model category of ∞-preoperads can be used for each such `C`. We also compute the map of
simplicial sets that underlies a morphism of `C`
(`overMappingSpaceVertexEquiv_preimageFunctor_map`).
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherToposTheory (overMappingSpaceVertexEquiv sliceSimplicialSectionIso)
open MonoidalCategory Opposite SSet
open scoped Simplicial SimplicialUnstraightening

universe u v

namespace HigherAlgebra.Operad

noncomputable section

section

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})
  {q : Y ⟶ FinitePointed.nerve.{u}} (hq : IsInfinityOperad q)

/-- The mapping space of the marked simplicial sets of `p` and `q` is the largest Kan complex in the
∞-category of maps of ∞-operads from `p` to `q`. -/
def homNaturalPreoperadIso : (naturalPreoperad p ⟶[SSet.{u}] naturalPreoperad q) ≅
    (equivalenceCore (algebraSubcomplex p q) : SSet.{u}) :=
  (exists_hom_naturalPreoperad_iso p hq).choose

/-- The isomorphism `homNaturalPreoperadIso` is compatible with the inclusions into the simplicial
set of all maps. -/
theorem homNaturalPreoperadIso_inv_comp_homInclusion :
    (homNaturalPreoperadIso p hq).inv ≫ homInclusion (naturalPreoperad p) (naturalPreoperad q) =
      (equivalenceCore (algebraSubcomplex p q)).ι ≫ (algebraSubcomplex p q).ι ≫
        (sliceSimplicialSectionIso (Over.mk p) (Over.mk q)).hom ≫
          sliceHomInclusion (Over.mk p) (Over.mk q) := by
  refine (Iso.inv_comp_eq _).2 ((exists_hom_naturalPreoperad_iso p hq).choose_spec.symm.trans ?_)
  rw [sliceSimplicialSectionIso_hom_comp_sliceHomInclusion]
  rfl

end

variable {C : Type v} [EnrichedCategory SSet.{u} C] {X : C → SSet.{u}} [∀ P, (X P).Quasicategory]
  {p : ∀ P, X P ⟶ FinitePointed.nerve.{u}} (hp : ∀ P, IsInfinityOperad (p P))
  (e : ∀ P Q : C, (P ⟶[SSet.{u}] Q) ≅ (equivalenceCore (algebraSubcomplex (p P) (p Q)) : SSet.{u}))

/-- The map from the mapping space of `P` and `Q` in `C` to the mapping space of the slice over
`N(Fin∗)`. -/
abbrev homSlice (P Q : C) : (P ⟶[SSet.{u}] Q) ⟶ (Over.mk (p P) ⟶[SSet.{u}] Over.mk (p Q)) :=
  (e P Q).hom ≫ (equivalenceCore (algebraSubcomplex (p P) (p Q))).ι ≫
    (algebraSubcomplex (p P) (p Q)).ι ≫ (sliceSimplicialSectionIso _ _).hom

private theorem map_comp_homInclusion (P Q : C) :
    ((e P Q).hom ≫ (homNaturalPreoperadIso (p P) (hp Q)).inv) ≫ homInclusion _ _ =
      homSlice e P Q ≫ sliceHomInclusion _ _ := by
  rw [Category.assoc, homNaturalPreoperadIso_inv_comp_homInclusion]
  rfl

private theorem comp_sliceHomInclusion {S K L M : SSet.{u}} {A B C : Over S} {c : K ⊗ L ⟶ M}
    {f : K ⟶ (A ⟶[SSet.{u}] B)} {g : L ⟶ (B ⟶[SSet.{u}] C)} {h : M ⟶ (A ⟶[SSet.{u}] C)}
    (w : c ≫ h = (f ⊗ₘ g) ≫ eComp SSet.{u} A B C) : c ≫ h ≫ sliceHomInclusion A C =
      ((f ≫ sliceHomInclusion A B) ⊗ₘ (g ≫ sliceHomInclusion B C)) ≫
        MonoidalClosed.comp A.left B.left C.left := by
  rw [← Category.assoc, w, Category.assoc, eComp_comp_sliceHomInclusion,
    tensorHom_comp_tensorHom_assoc]

private theorem tensor_comp_homInclusion {K L : SSet.{u}} {A B C : MarkedOver inertEdges.{u}}
    (f : K ⟶ (A ⟶[SSet.{u}] B)) (g : L ⟶ (B ⟶[SSet.{u}] C)) :
    ((f ⊗ₘ g) ≫ eComp SSet.{u} A B C) ≫ homInclusion A C =
      ((f ≫ homInclusion A B) ⊗ₘ (g ≫ homInclusion B C)) ≫ MonoidalClosed.comp _ _ _ := by
  rw [Category.assoc, eComp_comp_homInclusion, tensorHom_comp_tensorHom_assoc]

/-- The simplicial functor that sends an ∞-operad to its marked simplicial set, for a simplicial
category `C` whose mapping spaces are the spaces of maps of ∞-operads. -/
@[expose] def naturalPreoperadFunctor
    (hid : ∀ P : C, eId SSet.{u} P ≫ homSlice e P P = eId SSet.{u} (Over.mk (p P)))
    (hcomp : ∀ P Q R : C, eComp SSet.{u} P Q R ≫ homSlice e P R =
      (homSlice e P Q ⊗ₘ homSlice e Q R) ≫ eComp SSet.{u} (Over.mk (p P)) (Over.mk (p Q))
        (Over.mk (p R))) : EnrichedFunctor SSet.{u} C (MarkedOver inertEdges.{u}) where
  obj P := naturalPreoperad (p P)
  map P Q := (e P Q).hom ≫ (homNaturalPreoperadIso (p P) (hp Q)).inv
  map_id P := by
    have h : eId SSet.{u} P ≫ homSlice e P P ≫ sliceHomInclusion _ _ = MonoidalClosed.id (X P) := by
      rw [← Category.assoc, hid]
      exact eId_comp_sliceHomInclusion _
    apply (cancel_mono (homInclusion (naturalPreoperad (p P)) (naturalPreoperad (p P)))).1
    have h₁ := congrArg (eId SSet.{u} P ≫ ·) (map_comp_homInclusion hp e P P)
    have h₂ := eId_comp_homInclusion (naturalPreoperad (p P))
    exact (Category.assoc _ _ _).trans (h₁.trans (h.trans h₂.symm))
  map_comp P Q R := by
    apply (cancel_mono (homInclusion (naturalPreoperad (p P)) (naturalPreoperad (p R)))).1
    let m (f : (P ⟶[SSet.{u}] Q) ⟶ (ihom (X P)).obj (X Q))
        (g : (Q ⟶[SSet.{u}] R) ⟶ (ihom (X Q)).obj (X R)) :
        (P ⟶[SSet.{u}] Q) ⊗ (Q ⟶[SSet.{u}] R) ⟶ (ihom (X P)).obj (X R) :=
      (f ⊗ₘ g) ≫ MonoidalClosed.comp (X P) (X Q) (X R)
    have h₁ := congrArg₂ m (map_comp_homInclusion hp e P Q) (map_comp_homInclusion hp e Q R)
    have h₂ := comp_sliceHomInclusion (hcomp P Q R)
    have h₃ := congrArg (eComp SSet.{u} P Q R ≫ ·) (map_comp_homInclusion hp e P R)
    exact (Category.assoc _ _ _).trans
      (h₃.trans (h₂.trans (h₁.symm.trans (tensor_comp_homInclusion _ _).symm)))

/-- The functor `naturalPreoperadFunctor` is fully faithful. -/
instance (hid) (hcomp) (P Q : C) : IsIso ((naturalPreoperadFunctor hp e hid hcomp).map P Q) :=
  inferInstanceAs (IsIso ((e P Q).hom ≫ (homNaturalPreoperadIso (p P) (hp Q)).inv))

/-- Let `f` be a map between the marked simplicial sets of `P` and `Q`. The corresponding point of
the mapping space of `P` and `Q` in `C` is the map of ∞-operads that underlies `f`. -/
theorem overMappingSpaceVertexEquiv_preimageFunctor_map (hid) (hcomp) {P Q : C}
    (f : naturalPreoperad (p P) ⟶ naturalPreoperad (p Q)) :
    (overMappingSpaceVertexEquiv (Over.mk (p P)) (Over.mk (p Q))
      (((e P Q).hom ≫ (equivalenceCore (algebraSubcomplex (p P) (p Q))).ι ≫
        (algebraSubcomplex (p P) (p Q)).ι).app (op ⦋0⦌)
          ((ForgetEnrichment.homTo SSet.{u} ((preimageFunctor
            (naturalPreoperadFunctor hp e hid hcomp)).map (X := P) (Y := Q)
              (InducedCategory.homMk f))).app (op ⦋0⦌) PUnit.unit))).left = f.hom.left.hom := by
  let t : 𝟙_ SSet.{u} ⟶ (P ⟶[SSet.{u}] Q) := ForgetEnrichment.homTo SSet.{u} ((preimageFunctor
    (naturalPreoperadFunctor hp e hid hcomp)).map (X := P) (Y := Q) (InducedCategory.homMk f))
  have h₁ : t ≫ (e P Q).hom ≫ (homNaturalPreoperadIso (p P) (hp Q)).inv = eHomEquiv SSet.{u} f :=
    homTo_preimageFunctor_map (naturalPreoperadFunctor hp e hid hcomp) f
  refine overMappingSpaceVertexEquiv_left_of_comp_fst (t ≫ (e P Q).hom ≫
    (equivalenceCore (algebraSubcomplex (p P) (p Q))).ι ≫ (algebraSubcomplex (p P) (p Q)).ι) ?_
  have h₂ := congrArg (t ≫ ·) (map_comp_homInclusion hp e P Q)
  have h₃ := congrArg (· ≫ homInclusion _ _) h₁
  have h₄ := eHomEquiv_comp_homInclusion f
  rw [← sliceSimplicialSectionIso_hom_comp_sliceHomInclusion]
  refine Eq.trans ?_ (h₂.symm.trans ((Category.assoc _ _ _).symm.trans (h₃.trans h₄)))
  simp only [homSlice, Category.assoc]
  rfl

end

end HigherAlgebra.Operad
