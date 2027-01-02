module

public import HigherAlgebra.SimplicialCategory.NerveCoconeColimits
public import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import HigherAlgebra.ModelCategory.LiftedFibrationTowers

/-!
# Sequential colimits in the nerve of a simplicial category

Let `C` be a simplicial category whose mapping spaces are Kan complexes, and let `s` be a cocone
over a sequence `F 0 ⟶ F 1 ⟶ ⋯` in `C`. Suppose that the restriction maps
`Map(F (n + 1), y) ⟶ Map(F n, y)` are Kan fibrations and that the mapping space from the point of
`s` to `y` is weakly equivalent to the strict limit of the mapping spaces `Map(F n, y)`. Then `s`
gives a colimit diagram in the simplicial nerve of `C`
(`isColimitDiagram_of_fibration_eHomWhiskerRight`).

The mapping spaces of `C` live in a smaller universe than the objects, as for the simplicial
category of small ∞-operads. So the nerve is the nerve of the simplicial category in which the
mapping spaces are lifted.
-/

public section

open CategoryTheory HomotopicalAlgebra HigherToposTheory Limits
open HigherToposTheory.SplitUniverseQuillen (ordinaryEquiv)
open LeanFormalizations.Quasicategories

attribute [local instance] kanQuillenModelCategory

universe u

namespace HigherAlgebra.SimplicialCategory

variable {C : Type (u + 1)} [EnrichedCategory SSet.{u} C]
  {F : ULift.{u + 1} ℕ ⥤ ForgetEnrichment SSet.{u} C}

/-- Let `s` be a cocone over a sequence in a simplicial category with Kan mapping spaces. Suppose
that for each object `y` the mapping spaces to `y` form a tower of Kan fibrations, and that the
mapping space from the point of `s` is weakly equivalent to the strict limit of this tower. Then `s`
gives a colimit diagram in the simplicial nerve. -/
theorem isColimitDiagram_of_fibration_eHomWhiskerRight
    (hC : ∀ x y : ForgetEnrichment SSet.{u} C, (x ⟶[SSet.{u}] y).KanComplex) (s : Cocone F)
    (hF : ∀ (n : ℕ) (y : ForgetEnrichment SSet.{u} C), Fibration (eHomWhiskerRight SSet.{u}
      (F.map (homOfLE (ULift.up_le.2 (Nat.le_succ n)) : ULift.up n ⟶ ULift.up (n + 1))) y))
    (hs : ∀ y : ForgetEnrichment SSet.{u} C,
      ∃ (c : Cone (F.op ⋙ (eHomFunctor SSet.{u} (ForgetEnrichment SSet.{u} C)).flip.obj y))
        (_ : IsLimit c) (α : (s.pt ⟶[SSet.{u}] y) ⟶ c.pt),
        (∀ n, α ≫ c.π.app n = eHomWhiskerRight SSet.{u} (s.ι.app n.unop) y) ∧
          simplicialGeometricWeakEquivalences α) :
    IsColimitDiagram (nerveCoconeDiagram ((ordinaryEquiv.{u, u + 1} C).functor.mapCocone s) ≫
      ordinaryToSimplicialNerve _) := by
  refine (isColimitDiagram_comp_ordinaryToSimplicialNerve_iff
    (D := ForgetEnrichment SSet.{u + 1} (simplicialEnrichmentULift.{u, u + 1} C))
    (fun x y ↦ (kanComplex_ulift_iff _).2 (hC x y)) _).2 fun y ↦ ?_
  let y' : ForgetEnrichment SSet.{u} C := (ordinaryEquiv.{u, u + 1} C).inverse.obj y
  obtain ⟨c, hc, α, hα, hα'⟩ := hs y'
  have hw {a b : ForgetEnrichment SSet.{u} C} (f : a ⟶ b) :
      eHomWhiskerRight SSet.{u + 1} ((ordinaryEquiv.{u, u + 1} C).functor.map f) y =
        SSet.uliftFunctor.{u + 1, u}.map (eHomWhiskerRight SSet.{u} f y') :=
    SplitUniverseQuillen.whiskerRight_map.{u, u + 1} C f y'
  refine isHomotopyLimit_of_lifted_fibrationTower (hC _ _) (fun n ↦ hF n y')
    (c := ((eHomFunctor SSet.{u} (ForgetEnrichment SSet.{u} C)).flip.obj y').mapCone s.op)
    hc α hα hα' (NatIso.ofComponents (fun j ↦ Iso.refl _) fun f ↦ ?_) (Iso.refl _) fun j ↦ ?_
  · exact (Category.comp_id _).trans ((hw _).trans (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans ((hw _).trans (Category.id_comp _).symm)

end HigherAlgebra.SimplicialCategory
