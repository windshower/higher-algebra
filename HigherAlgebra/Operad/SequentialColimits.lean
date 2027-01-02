module

public import HigherAlgebra.Operad.PreoperadModel
public import HigherAlgebra.CategoryTheory.FullyFaithfulEnrichedFunctor
public import HigherAlgebra.SimplicialCategory.NerveCoconeColimits
public import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import HigherToposTheory.Chapter6.CartesianSectionColimitComparison
import HigherAlgebra.Operad.AlgebraCore
import HigherAlgebra.MarkedSimplicialSet.LocalMappingSpaces
import HigherAlgebra.MarkedSimplicialSet.SequentialColimits
import HigherAlgebra.SimplicialCategory.MappingSpaceTowers
import HigherAlgebra.SimplicialSet.SequentialColimits
import HigherToposTheory.Chapter4.DerivedConeMappingTests
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Sequential colimits of ∞-operads

We describe the colimit of a sequence of monomorphisms of ∞-operads by marked simplicial sets over
`N(Fin∗)`. Such a sequence has a strict colimit `A`. A map from `A` to an ∞-operad `Q` exhibits `Q`
as the colimit in the ∞-category of ∞-operads if it induces weak equivalences of mapping spaces into
all ∞-operads (`isColimitDiagram_nerveCoconeDiagram_of_mono`). Indeed the monomorphisms induce Kan
fibrations of mapping spaces, so the strict limit of the mapping spaces is a homotopy limit.

The condition on `A ⟶ Q` holds if the map is a trivial Kan fibration that reflects marked edges
(`simplicialGeometricWeakEquivalences_precomp_of_trivialKanFibrations`). We give this case as a
condition on the maps from the objects of the sequence to `Q`
(`isColimitDiagram_nerveCoconeDiagram_of_hasLiftingProperty`).

The ∞-category of ∞-operads is here the nerve of a simplicial category `C` with a fully faithful
simplicial functor to the marked simplicial sets over `N(Fin∗)`.
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.SimplicialCategory
open HomotopicalAlgebra Limits
open HigherToposTheory (IsColimitDiagram nerveCoconeDiagram ordinaryToSimplicialNerve
  simplicialGeometricWeakEquivalences trivialKanFibrations)
open HigherToposTheory.SplitUniverseQuillen (ordinaryEquiv)

universe u

attribute [local instance] HigherToposTheory.kanQuillenModelCategory

namespace HigherAlgebra.Operad

/-- Let `f` be a trivial Kan fibration over `N(Fin∗)` such that an edge is marked if and only if its
image is marked. Then `f` induces weak equivalences of mapping spaces into all marked
∞-operads. -/
theorem simplicialGeometricWeakEquivalences_precomp_of_trivialKanFibrations
    {X Y : MarkedOver inertEdges.{u}} (f : X ⟶ Y) (hf : trivialKanFibrations f.hom.left.hom)
    (h : ∀ e, e ≫ f.hom.left.hom ∈ Y.obj.left.marked → e ∈ X.obj.left.marked)
    {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences (precomp f Z) := by
  obtain ⟨M, hM, hM', -⟩ := exists_modelCategory.{u}
  refine (hM' f).1 ?_ Z hZ
  suffices h' : trivialFibrations _ f from (weakEquivalence_iff f).2 h'.2
  rw [← cofibrations_rlp, hM]
  intro A B i hi
  have : Mono i.hom.left.hom := hi
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hf
  have := hf i.hom.left.hom this
  refine ⟨fun {a b} sq ↦ ?_⟩
  have sq' : CommSq a.hom.left.hom i.hom.left.hom f.hom.left.hom b.hom.left.hom :=
    ⟨congrArg (·.hom.left.hom) sq.w⟩
  refine ⟨⟨ObjectProperty.homMk (Over.homMk ⟨sq'.lift, fun {e} he ↦ h _ ?_⟩
    (HigherToposTheory.MarkedSSet.hom_ext ?_)), MarkedOver.hom_ext sq'.fac_left,
      MarkedOver.hom_ext sq'.fac_right⟩⟩
  · rw [Category.assoc, sq'.fac_right]
    exact b.hom.left.map_mem he
  · change sq'.lift ≫ X.obj.hom.hom = B.obj.hom.hom
    rw [← MarkedOver.hom_comp f, ← Category.assoc, sq'.fac_right, MarkedOver.hom_comp]

/-- A monomorphism induces Kan fibrations of mapping spaces into the marked ∞-operads. -/
private theorem IsMarkedOperad.fibration_precomp {Z : MarkedOver inertEdges.{u}}
    (hZ : IsMarkedOperad Z) {A B : MarkedOver inertEdges.{u}} (i : A ⟶ B)
    (hi : Mono i.hom.left.hom) : Fibration (precomp i Z) := by
  obtain ⟨_, hZ, hZ'⟩ := hZ
  have := MarkedOver.isLocallyPresentable const_mem_inertEdges.{u}
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u}
    (C := MarkedOver inertEdges.{u})
  have : HasFiniteLimits (MarkedOver inertEdges.{u}) := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits (MarkedOver inertEdges.{u}) :=
    hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  exact MarkedOver.fibration_precomp const_mem_inertEdges
    (isLocal_leftMarkedAnodyneOver_iff_hasInertLifts.2
      ⟨(HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance, hZ', hZ.1⟩)
    i hi

/-- **Sequential colimits of ∞-operads.** Let `C` be a simplicial category with a fully faithful
simplicial functor `G` to the marked simplicial sets over `N(Fin∗)` whose values are marked
∞-operads. Let `F` be a sequence of monomorphisms between objects of `C`, let `s` be a cocone over
`F`, and let `c` be the strict colimit of `F` as a marked simplicial set. If the map from the strict
colimit to the point of `s` induces weak equivalences of mapping spaces into all marked ∞-operads,
then `s` gives a colimit diagram in the simplicial nerve of `C`. -/
theorem isColimitDiagram_nerveCoconeDiagram_of_mono {C : Type (u + 1)} [EnrichedCategory SSet.{u} C]
    (G : EnrichedFunctor SSet.{u} C (MarkedOver inertEdges.{u})) [∀ x y, IsIso (G.map x y)]
    (hG : ∀ x, IsMarkedOperad (G.obj x))
    {F : ULift.{u + 1} ℕ ⥤ InducedCategory (MarkedOver inertEdges.{u}) G.obj} (s : Cocone F)
    (hF : ∀ n : ℕ, Mono (F.map (homOfLE (ULift.up_le.2 (Nat.le_succ n)) :
      ULift.up n ⟶ ULift.up (n + 1))).hom.hom.left.hom)
    {c : Cocone (F ⋙ inducedFunctor G.obj)} (hc : IsColimit c)
    (hs : ∀ Z, IsMarkedOperad Z →
      simplicialGeometricWeakEquivalences (precomp (hc.desc ((inducedFunctor _).mapCocone s)) Z)) :
    IsColimitDiagram (nerveCoconeDiagram
      ((preimageFunctor G ⋙ (ordinaryEquiv.{u, u + 1} C).functor).mapCocone s) ≫
        ordinaryToSimplicialNerve _) := by
  have h₁ {x y : C} (f : G.obj x ⟶ G.obj y) (z : C) := map_comp_eHomWhiskerRight G f z
  have hK (x y : C) : (x ⟶[SSet.{u}] y).KanComplex :=
    have := (hG y).kanComplex_hom (G.obj x)
    HigherToposTheory.CartesianSectionComparison.kanComplex_of_iso (asIso (G.map x y))
  have hF' {x y : C} (f : G.obj x ⟶ G.obj y) (hf : Mono f.hom.left.hom) (z : C) : Fibration
      (eHomWhiskerRight SSet.{u} ((preimageFunctor G).map (InducedCategory.homMk f))
        (ForgetEnrichment.of SSet.{u} z)) :=
    (fibration_iff _).2 ((MorphismProperty.arrow_mk_iso_iff (fibrations _)
      (Arrow.isoMk (asIso (G.map y z)) (asIso (G.map x z)) (h₁ f z))).2
        ((fibration_iff _).1 ((hG z).fibration_precomp f hf)))
  refine isColimitDiagram_of_fibration_eHomWhiskerRight hK ((preimageFunctor G).mapCocone s)
    (fun n y ↦ hF' _ (hF n) y) fun (y : C) ↦ ?_
  let T := (eHomFunctor SSet.{u} (MarkedOver inertEdges.{u})).flip.obj (G.obj y)
  have : T.IsRightAdjoint :=
    ((tensorCotensor const_mem_inertEdges.{u}).oppositeCotensorAdjunction _).isRightAdjoint
  let g (x : C) : (x ⟶[SSet.{u}] y) ≅ (G.obj x ⟶[SSet.{u}] G.obj y) := asIso (G.map x y)
  let e : (F ⋙ preimageFunctor G).op ⋙
      (eHomFunctor SSet.{u} (ForgetEnrichment SSet.{u} C)).flip.obj (ForgetEnrichment.of _ y) ≅
      (F ⋙ inducedFunctor G.obj).op ⋙ T :=
    NatIso.ofComponents (fun j ↦ g (F.obj j.unop)) fun f ↦ (h₁ _ y).symm
  refine ⟨(Cone.postcompose e.inv).obj (T.mapCone c.op),
    (IsLimit.postcomposeInvEquiv e _).symm (isLimitOfPreserves T hc.op),
    (g s.pt).hom ≫ precomp (hc.desc ((inducedFunctor _).mapCocone s)) (G.obj y), fun n ↦ ?_, ?_⟩
  · have h : precomp (hc.desc ((inducedFunctor _).mapCocone s)) (G.obj y) ≫
        precomp (c.ι.app n.unop) (G.obj y) = precomp (s.ι.app n.unop).hom (G.obj y) := by
      rw [← precomp_comp, hc.fac]
      rfl
    change ((g s.pt).hom ≫ precomp (hc.desc ((inducedFunctor _).mapCocone s)) (G.obj y)) ≫
      precomp (c.ι.app n.unop) (G.obj y) ≫ (g (F.obj n.unop)).inv = _
    rw [Category.assoc, reassoc_of% h, ← Category.assoc]
    exact (Iso.comp_inv_eq _).2 (h₁ _ y)
  · exact MorphismProperty.RespectsIso.precomp _ (g s.pt).hom _ (hs _ (hG y))

/-- Let `C` be a simplicial category with a fully faithful simplicial functor `G` to the marked
simplicial sets over `N(Fin∗)` whose values are marked ∞-operads. Let `s` be a cocone over a
sequence of monomorphisms. Suppose that the maps `s n` to the point of `s` reflect marked edges, and
that they lift against `∂Δᵐ ⟶ Δᵐ` if `n` is large with respect to `m`. Then `s` gives a colimit
diagram in the simplicial nerve of `C`. -/
theorem isColimitDiagram_nerveCoconeDiagram_of_hasLiftingProperty {C : Type (u + 1)}
    [EnrichedCategory SSet.{u} C]
    (G : EnrichedFunctor SSet.{u} C (MarkedOver inertEdges.{u})) [∀ x y, IsIso (G.map x y)]
    (hG : ∀ x, IsMarkedOperad (G.obj x))
    {F : ULift.{u + 1} ℕ ⥤ InducedCategory (MarkedOver inertEdges.{u}) G.obj} (s : Cocone F)
    (hF : ∀ n : ℕ, Mono (F.map (homOfLE (ULift.up_le.2 (Nat.le_succ n)) :
      ULift.up n ⟶ ULift.up (n + 1))).hom.hom.left.hom)
    (h₁ : ∀ n e, e ≫ (s.ι.app n).hom.hom.left.hom ∈ (G.obj s.pt).obj.left.marked →
      e ∈ (G.obj (F.obj n)).obj.left.marked)
    (h₂ : ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, HasLiftingProperty (SSet.boundary.{u} m).ι
      (s.ι.app (ULift.up n)).hom.hom.left.hom) :
    IsColimitDiagram (nerveCoconeDiagram
      ((preimageFunctor G ⋙ (ordinaryEquiv.{u, u + 1} C).functor).mapCocone s) ≫
        ordinaryToSimplicialNerve _) := by
  obtain ⟨c, ⟨hc⟩, ⟨hc'⟩, hm⟩ := exists_isColimit_sequence (F ⋙ inducedFunctor G.obj)
  refine isColimitDiagram_nerveCoconeDiagram_of_mono G hG s hF hc fun Z hZ ↦ ?_
  have hd (n) : (c.ι.app n).hom.left.hom ≫
      (hc.desc ((inducedFunctor _).mapCocone s)).hom.left.hom = (s.ι.app n).hom.hom.left.hom :=
    congrArg (·.hom.left.hom) (hc.fac ((inducedFunctor _).mapCocone s) n)
  refine simplicialGeometricWeakEquivalences_precomp_of_trivialKanFibrations _
    (SimplicialSet.trivialKanFibrations_of_isColimit_sequence hc' _ fun m ↦ ?_) (fun e he ↦ ?_) hZ
  · obtain ⟨n₀, hn₀⟩ := h₂ m
    exact ⟨n₀, fun n hn ↦ (hd (ULift.up n)).symm ▸ hn₀ n hn⟩
  · obtain ⟨n, a, rfl⟩ := SimplicialSet.exists_comp_ι_eq_of_isColimit_sequence hc' e
    have h := (Category.assoc a _ _).trans (congrArg (a ≫ ·) (hd (ULift.up n)))
    exact (c.ι.app (ULift.up n)).hom.left.map_mem (h₁ _ a (h ▸ he))

end HigherAlgebra.Operad
