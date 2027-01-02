module

public import HigherAlgebra.Operad.NaturalPreoperadFunctor
public import HigherAlgebra.Operad.SequentialColimits
import HigherAlgebra.Limits.ColimitDiagramsOnJoins
import HigherAlgebra.SimplicialCategory.JoinCocones

/-!
# Sequential colimits in the ∞-category of ∞-operads

Let `P 0 ⟶ P 1 ⟶ ⋯` be a sequence of monomorphisms of ∞-operads, and let `g k : P k ⟶ Q` be
compatible maps to an ∞-operad `Q`. Suppose that the maps `g k` reflect inert edges, and that they
lift against `∂Δᵐ ⟶ Δᵐ` if `k` is large with respect to `m`. We show that `Q` is the colimit of the
sequence in the ∞-category of ∞-operads (`exists_isInfinityColimit_of_mono`).

The ∞-category of ∞-operads is the nerve of any simplicial category as in
`HigherAlgebra.Operad.NaturalPreoperadFunctor`. The colimit cocone is the nerve of an ordinary
functor on the join of `ℕ` with a point.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsInfinityColimit ordinaryFunctorEnriched nerveToDiscreteSimplicialNerve
  nerveJoinIso overMappingSpaceVertexEquiv simplicialEnrichmentULift
  simplicialNerveFunctor simplicialUndercategory simplicialUndercategoryHomEquiv)
open HigherToposTheory.SplitUniverseQuillen (ordinaryEquiv ordinaryEquiv_homTo)
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinInl simplicialJoinBifunctor)
open scoped Simplicial SimplicialUnstraightening CategoryTheory.Prod

universe u

namespace HigherAlgebra.Operad

variable {C : Type (u + 1)} [EnrichedCategory SSet.{u} C] {X : C → SSet.{u}}
  [∀ P, (X P).Quasicategory] {p : ∀ P, X P ⟶ FinitePointed.nerve.{u}}
  (e : ∀ P Q : C, (P ⟶[SSet.{u}] Q) ≅ (equivalenceCore (algebraSubcomplex (p P) (p Q)) : SSet.{u}))

/-- The map of simplicial sets that underlies a morphism of the simplicial category of ∞-operads
with lifted mapping spaces. -/
noncomputable abbrev operadMapOfHom {P Q : C}
    (m : ForgetEnrichment.of SSet.{u + 1}
        (show TransportEnrichment SSet.uliftFunctor.{u + 1, u} C from P) ⟶
      ForgetEnrichment.of SSet.{u + 1}
        (show TransportEnrichment SSet.uliftFunctor.{u + 1, u} C from Q)) : X P ⟶ X Q :=
  (overMappingSpaceVertexEquiv (Over.mk (p P)) (Over.mk (p Q))
    (((e P Q).hom ≫ (equivalenceCore (algebraSubcomplex (p P) (p Q))).ι ≫
      (algebraSubcomplex (p P) (p Q)).ι).app (op ⦋0⦌)
        ((ForgetEnrichment.homTo SSet.{u + 1} m).app (op ⦋0⦌) PUnit.unit).down)).left

/-- Let `f` be a sequence of monomorphisms between ∞-operads `P k` and let `g k : P k ⟶ Q` be
compatible maps of ∞-operads that reflect inert edges. Suppose that `g k` lifts against `∂Δᵐ ⟶ Δᵐ`
if `k` is large with respect to `m`. Then there is a functor `F` on the join of `ℕ` with a point
that is given by the maps `f` and `g`, and its nerve makes `Q` a colimit of the sequence in the
∞-category of ∞-operads. -/
theorem exists_isInfinityColimit_of_mono (hp : ∀ P, IsInfinityOperad (p P))
    (hid : ∀ P : C, eId SSet.{u} P ≫ homSlice e P P = eId SSet.{u} (Over.mk (p P)))
    (hcomp : ∀ P Q R : C, eComp SSet.{u} P Q R ≫ homSlice e P R =
      (homSlice e P Q ⊗ₘ homSlice e Q R) ≫ eComp SSet.{u} (Over.mk (p P)) (Over.mk (p Q))
        (Over.mk (p R)))
    (P : ℕ → C) (Q : C) (f : ∀ {k l : ℕ}, k ≤ l → (X (P k) ⟶ X (P l))) (g : ∀ k, X (P k) ⟶ X Q)
    (hf : ∀ {k l : ℕ} (h : k ≤ l), IsOperadMap (p (P k)) (p (P l)) (f h))
    (hg : ∀ k, IsOperadMap (p (P k)) (p Q) (g k)) (f_refl : ∀ k, f (le_refl k) = 𝟙 _)
    (f_comp : ∀ {k l m : ℕ} (h : k ≤ l) (h' : l ≤ m), f h ≫ f h' = f (h.trans h'))
    (f_comp_g : ∀ {k l : ℕ} (h : k ≤ l), f h ≫ g l = g k)
    (f_mono : ∀ k, Mono (f (Nat.le_succ k)))
    (hg' : ∀ k a, IsInertEdge (p Q) (a ≫ g k) → IsInertEdge (p (P k)) a)
    (hg'' : ∀ m : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, HasLiftingProperty (boundary.{u} m).ι (g k))
    (t : (Δ[0] : SSet.{u + 1}) ⟶ nerve PUnit.{u + 2}) :
    ∃ F : Join (ULift.{u + 1} ℕ) PUnit.{u + 2} ⥤
        ForgetEnrichment SSet.{u + 1} (TransportEnrichment SSet.uliftFunctor.{u + 1, u} C),
      (∃ (hP : ∀ k : ℕ, F.obj (Join.left (ULift.up k)) = ForgetEnrichment.of SSet.{u + 1}
          (show TransportEnrichment SSet.uliftFunctor.{u + 1, u} C from P k))
        (hQ : F.obj (Join.right PUnit.unit) = ForgetEnrichment.of SSet.{u + 1}
          (show TransportEnrichment SSet.uliftFunctor.{u + 1, u} C from Q)),
        (∀ {k l : ℕ} (hkl : k ≤ l), operadMapOfHom e (eqToHom (hP k).symm ≫
          F.map ((Join.inclLeft (ULift.{u + 1} ℕ) PUnit.{u + 2}).map
            (homOfLE (show ULift.up k ≤ ULift.up l from hkl))) ≫ eqToHom (hP l)) = f hkl) ∧
        ∀ k : ℕ, operadMapOfHom e (eqToHom (hP k).symm ≫
          F.map (Join.edge (ULift.up k) PUnit.unit) ≫ eqToHom hQ) = g k) ∧
      let nerveF : nerve (Join (ULift.{u + 1} ℕ) PUnit.{u + 2}) ⟶
          simplicialNerveFunctor.obj (simplicialEnrichmentULift.{u, u + 1} C) :=
        nerveToDiscreteSimplicialNerve _ ≫ simplicialNerveFunctor.map (ordinaryFunctorEnriched F)
      let joinMap : simplicialJoin (nerve (ULift.{u + 1} ℕ)) (Δ[0] : SSet.{u + 1}) ⟶
          simplicialNerveFunctor.obj (simplicialEnrichmentULift.{u, u + 1} C) :=
        simplicialJoinBifunctor.map (𝟙 _ ×ₘ t) ≫
          (nerveJoinIso (ULift.{u + 1} ℕ) PUnit.{u + 2}).inv ≫ nerveF
      let D := simplicialJoinInl _ _ ≫ joinMap
      let c : (simplicialUndercategory D) _⦋0⦌ :=
        SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv D Δ[0]).symm ⟨joinMap, rfl⟩)
      IsInfinityColimit D c := by
  let G := naturalPreoperadFunctor hp e hid hcomp
  let F₀ : ULift.{u + 1} ℕ ⥤ InducedCategory (MarkedOver inertEdges.{u}) G.obj :=
    { obj k := P k.down
      map h := InducedCategory.homMk (naturalPreoperadMap (hf (ULift.up_le.1 (leOfHom h))))
      map_id k := InducedCategory.hom_ext (MarkedOver.hom_ext (f_refl _))
      map_comp h h' := InducedCategory.hom_ext (MarkedOver.hom_ext (f_comp _ _).symm) }
  let α : CategoryTheory.Prod.fst (ULift.{u + 1} ℕ) PUnit.{u + 2} ⋙ F₀ ⟶
      CategoryTheory.Prod.snd (ULift.{u + 1} ℕ) PUnit.{u + 2} ⋙ (Functor.const _).obj Q :=
    { app k := InducedCategory.homMk (naturalPreoperadMap (hg k.1.down))
      naturality k l h := InducedCategory.hom_ext (MarkedOver.hom_ext
        ((f_comp_g _).trans (Category.comp_id _).symm)) }
  let H := Join.mkFunctor F₀ ((Functor.const _).obj Q) α
  let U := preimageFunctor G ⋙ (ordinaryEquiv.{u, u + 1} C).functor
  have hU {P Q : C} (f : naturalPreoperad (p P) ⟶ naturalPreoperad (p Q)) :
      operadMapOfHom e (U.map (X := P) (Y := Q) (InducedCategory.homMk f)) = f.hom.left.hom := by
    rw [← overMappingSpaceVertexEquiv_preimageFunctor_map hp e hid hcomp f]
    have h := ordinaryEquiv_homTo.{u, u + 1} C ((preimageFunctor G).map (X := P) (Y := Q)
      (InducedCategory.homMk f))
    have h' := congrArg (fun k ↦ (k.app (op ⦋0⦌) PUnit.unit).down) h
    exact congrArg (fun x ↦ (overMappingSpaceVertexEquiv (Over.mk (p P)) (Over.mk (p Q))
      (((e P Q).hom ≫ (equivalenceCore (algebraSubcomplex (p P) (p Q))).ι ≫
        (algebraSubcomplex (p P) (p Q)).ι).app (op ⦋0⦌) x)).left) h'
  have hU' {P Q : C} (f : naturalPreoperad (p P) ⟶ naturalPreoperad (p Q)) :
      operadMapOfHom e (𝟙 _ ≫ U.map (X := P) (Y := Q) (InducedCategory.homMk f) ≫ 𝟙 _) =
        f.hom.left.hom :=
    (congrArg (operadMapOfHom e) ((Category.id_comp _).trans (Category.comp_id _))).trans (hU f)
  refine ⟨H ⋙ U, ⟨fun _ ↦ rfl, rfl, fun hkl ↦ hU' (naturalPreoperadMap (hf hkl)),
    fun k ↦ hU' (naturalPreoperadMap (hg k))⟩, ?_⟩
  intro nerveF joinMap D c
  refine (Limits.isInfinityColimit_simplicialJoin_iff joinMap).2 ?_
  let s : Cocone F₀ := joinCocone H
  have h₁ := isColimitDiagram_nerveCoconeDiagram_of_hasLiftingProperty G
    (fun P ↦ isMarkedOperad_naturalPreoperad (hp P)) s (fun n ↦ f_mono n)
    (fun n a ha ↦ ?_) hg''
  · have h₂ := simplicialJoin_nerve_comp_ordinaryFunctorEnriched
      (A := simplicialEnrichmentULift.{u, u + 1} C) (H ⋙ U) t
    exact (congrArg HigherToposTheory.IsColimitDiagram h₂).mpr h₁
  · exact (marked_naturalPreoperad (p (P n.down))).ge (hg' n.down a
      ((marked_naturalPreoperad (p Q)).le ha))

end HigherAlgebra.Operad
