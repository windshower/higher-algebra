module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCancellation

/-!
# Diagrams in an enriched category through a fully faithful functor

Let `C` be an enriched category and let `M` be an ordinary category with a compatible enrichment.
Let `G` be an enriched functor from `C` to `M` that is an isomorphism on all hom objects. Then the
morphisms of `M` between the objects `G.obj x` are the morphisms of the underlying category of `C`.
This gives the functor `preimageFunctor G`. Precomposition with a morphism of `M` corresponds to
precomposition with its preimage (`map_comp_eHomWhiskerRight`).
-/

public section

open CategoryTheory HigherToposTheory.EnrichedModel MonoidalCategory

universe w v u₁ v₂ u₂

namespace HigherAlgebra

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] {C : Type u₁} [EnrichedCategory V C]
  {M : Type u₂} [Category.{v₂} M] [EnrichedOrdinaryCategory V M] (G : EnrichedFunctor V C M)
  [∀ x y, IsIso (G.map x y)]

/-- The morphisms of `M` between objects in the image of a fully faithful enriched functor `G`, as
morphisms of the underlying category of the source of `G`. This is the inverse of `G` on morphisms
from `HigherToposTheory.EnrichedModel.underlyingFullyFaithful`. There the morphisms of the target
are those of `ForgetEnrichment V M`, and here they are the morphisms of the ordinary category
`M`. -/
@[expose, simps obj]
noncomputable def preimageFunctor : InducedCategory M G.obj ⥤ ForgetEnrichment V C :=
  let h := underlyingFullyFaithful G inferInstance
  { obj x := ForgetEnrichment.of V (show C from x)
    map f := h.preimage ((ForgetEnrichment.equivInverse V M).map f.hom)
    map_id _ := h.map_injective ((h.map_preimage _).trans
      (((ForgetEnrichment.equivInverse V M).map_id _).trans (G.forget.map_id _).symm))
    map_comp f g := h.map_injective ((h.map_preimage _).trans
      (((ForgetEnrichment.equivInverse V M).map_comp f.hom g.hom).trans
        ((congrArg₂ (· ≫ ·) (h.map_preimage _) (h.map_preimage _)).symm.trans
          (G.forget.map_comp _ _).symm))) }

/-- The point of the hom object given by the preimage of `f` is sent to the point of `f`. -/
theorem homTo_preimageFunctor_map {x y : C} (f : G.obj x ⟶ G.obj y) :
    ForgetEnrichment.homTo V ((preimageFunctor G).map (InducedCategory.homMk f)) ≫ G.map x y =
      eHomEquiv V f :=
  congrArg (ForgetEnrichment.homTo V) ((underlyingFullyFaithful G inferInstance).map_preimage _)

/-- A fully faithful enriched functor is compatible with precomposition. -/
theorem map_comp_eHomWhiskerRight {x y : C} (f : G.obj x ⟶ G.obj y) (z : C) :
    G.map y z ≫ eHomWhiskerRight V f (G.obj z) =
      eHomWhiskerRight V ((preimageFunctor G).map (InducedCategory.homMk f))
        (ForgetEnrichment.of V z) ≫ G.map x z := by
  have key (p : 𝟙_ V ⟶ (x ⟶[V] y)) (hp : p ≫ G.map x y = eHomEquiv V f) :
      G.map y z ≫ (λ_ _).inv ≫ eHomEquiv V f ▷ _ ≫ eComp V (G.obj x) (G.obj y) (G.obj z) =
        ((λ_ _).inv ≫ p ▷ _ ≫ eComp V x y z) ≫ G.map x z := by
    rw [← hp, Category.assoc, Category.assoc, G.map_comp, whiskerRight_comp_tensorHom_assoc,
      tensorHom_def', Category.assoc, leftUnitor_inv_naturality_assoc]
  exact key _ (homTo_preimageFunctor_map G f)

end HigherAlgebra
