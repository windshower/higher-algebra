module

public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Operad.Examples
public import HigherAlgebra.Quasicategory.InitialObjectUndercategory
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.PointedOperadAlgebras
import HigherAlgebra.Quasicategory.ArrowsOverMorphism
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase

/-!
# Algebras over the ∞-operad of pointed objects and the undercategory of the unit

Let `q : X ⟶ N(Fin⁎)` be a symmetric monoidal ∞-category with underlying ∞-category `C`, and let
`one` be a unit object of `C`. An algebra over the ∞-operad `𝔼₀` with values in `X` is the same as
an object of `C` with a morphism from `one`
(`exists_categoricalEquivalences_algebraSubcomplex_undercategory`).

An algebra over `𝔼₀` with values in `X` is an algebra with values in the base change of `X` to `𝔼₀`.
So restriction to the morphism `α : ⟨0⟩ ⟶ ⟨1⟩` is a trivial Kan fibration from algebras to edges of
`X` over `α`. The fiber of an ∞-operad over `⟨0⟩` is contractible, because it is equivalent to an
empty product. Therefore the edges over `α` are equivalent to the undercategory of `one`, by the
general statement on arrows over a morphism.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration evalAtVertex nerveEdge nerveVertex
  overMappingSpace overMappingSpaceVertexEquiv simplicialUndercategory
  simplicialUndercategoryProjection trivialKanFibrations)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (atMostOnePreimage)

variable {X : SSet.{u}} {q : X ⟶ FinitePointed.nerve.{u}}

/-- The inclusion of the ∞-operad `𝔼₀`. -/
private abbrev pointedNerve : nerve (WideSubcategory atMostOnePreimage.{u}) ⟶
    FinitePointed.nerve.{u} :=
  nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})

/-- Restriction along `f` followed by evaluation at a vertex is evaluation at its image. -/
private theorem pre_app_comp_evalAtVertex {A B : SSet.{u}} (f : A ⟶ B) (a : A _⦋0⦌) {b : B _⦋0⦌}
    (h : f.app (op ⦋0⦌) a = b) :
    (pre f).app X ≫ evalAtVertex a X = evalAtVertex b X := by
  subst h
  rw [HigherToposTheory.comp_evalAtVertex, ← Category.id_comp (evalAtVertex _ X),
    HigherToposTheory.comp_evalAtVertex]
  have h : uncurry ((pre f).app X) = f ▷ _ ≫ uncurry (𝟙 ((ihom B).obj X)) := by
    rw [← uncurry_pre_app, Category.id_comp]
  rw [h, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

/-- The fiber of an ∞-operad over `⟨0⟩` is contractible. -/
theorem IsInfinityOperad.categoricalEquivalences_nerveFiber_zero [X.Quasicategory]
    (h : IsInfinityOperad q) : categoricalEquivalences
      (stdSimplex.isTerminalObj₀.from (nerveFiber q (FinitePointed.obj 0))) := by
  have : IsEmpty (ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity)) := ⟨fun i ↦ i.down.elim0⟩
  have h' := (hasSegalObjects_iff_forall_categoricalEquivalences h.1 h.2.1).1 h.2.2
    (FinitePointed.obj 0) isEmptyElim isEmptyElim
  -- an empty product is a point
  let t := stdSimplex.isTerminalObj₀.from
    (∏ᶜ fun _ : ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity) ↦
      nerveFiber q (FinitePointed.obj 1))
  have ht : IsIso t := ⟨Pi.lift isEmptyElim, Pi.hom_ext _ _ isEmptyElim,
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
    (Pi.lift isEmptyElim ≫ t)]
  exact categoricalEquivalences.comp_mem _ _ h'
    (MorphismProperty.of_isIso categoricalEquivalences _)

/-- **Algebras over `𝔼₀` and arrows.** Let `q` be a coCartesian fibration of ∞-operads.
Restriction to the edge of the morphism `α : ⟨0⟩ ⟶ ⟨1⟩` is a trivial Kan fibration from the algebras
over `𝔼₀` with values in `X` to the edges of `X` over `α`. -/
theorem exists_trivialKanFibrations_algebraSubcomplex_pointed [X.Quasicategory]
    (hq : IsCocartesianFibration q) (h : IsInfinityOperad q)
    (α : (⟨FinitePointed.obj 0⟩ : WideSubcategory atMostOnePreimage.{u}) ⟶
      ⟨FinitePointed.obj 1⟩) :
    ∃ θ : (algebraSubcomplex
        (nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})) q : SSet.{u}) ⟶
          overMappingSpace (Over.mk (nerveEdge α ≫
            nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u}))) (Over.mk q),
      θ ≫ pullback.fst _ _ = (algebraSubcomplex _ q).ι ≫ pullback.fst _ _ ≫
        (pre (nerveEdge α)).app X ∧ trivialKanFibrations θ := by
  let sq := IsPullback.of_hasPullback q pointedNerve
  have h' : IsInfinityOperad (q ≫ 𝟙 _) := by rwa [Category.comp_id]
  have ht := HigherToposTheory.isCocartesianFibration_of_isPullback sq hq
  have := quasicategory_of_isPullback_isCocartesianFibration sq hq
  have hb := isOperadMap_structureMap pointedNerve
  have hr := isInfinityOperad_atMostOnePreimage.{u}
  have hT := hr.of_isPullback sq isInfinityOperad_id hb hq h'
  have hF := hr.1.isOperadFibration_of_isCocartesianFibration ht
  -- algebras with values in `X` are algebras with values in the base change
  obtain ⟨i, hi⟩ := exists_algebraSubcomplex_iso_relativeAlgebraSubcomplex sq hr.1 hq
  obtain ⟨θ, hθ, hθ'⟩ := exists_trivialKanFibrations_pointedAlgebras hT hF α
  obtain ⟨c, hc⟩ := exists_overMappingSpace_iso_of_isPullback sq (a := nerveEdge α) rfl
  refine ⟨i.hom ≫ θ ≫ c.hom, ?_, ?_⟩
  · refine ((Category.assoc _ _ _).trans (congrArg (i.hom ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (θ ≫ ·) hc).trans (Category.assoc _ _ _).symm)))).trans ?_
    refine (congrArg (i.hom ≫ ·) ((congrArg (· ≫ _) hθ).trans ((Category.assoc _ _ _).trans
      (congrArg (mapsOverInclusion _ _ _ ≫ ·) ((pre (nerveEdge α)).naturality _).symm)))).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ (pre (nerveEdge α)).app X) hi).trans (Category.assoc _ _ _))
    exact (congrArg (i.hom ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  · rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hθ' ⊢
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _)
      (MorphismProperty.comp_mem _ _ _ hθ' (MorphismProperty.rlp_of_isIso _ _))

/-- **Algebras over `𝔼₀` and the undercategory of the unit.** Let `q` be a coCartesian fibration of
∞-operads and let `e` be a coCartesian edge over the morphism `α : ⟨0⟩ ⟶ ⟨1⟩` with target `one`. The
edges of `X` over `α` are equivalent to the undercategory of `one` in the fiber `C` over `⟨1⟩`. The
equivalence sends an edge `x ⟶ y` over `α` to an arrow `one ⟶ y` in `C` whose composite with `e` is
the composite of the edge with an arrow over the identity of `⟨0⟩`. -/
private theorem exists_categoricalEquivalences_undercategory [X.Quasicategory]
    (hq : IsCocartesianFibration q) (h : IsInfinityOperad q)
    (α : (⟨FinitePointed.obj 0⟩ : WideSubcategory atMostOnePreimage.{u}) ⟶ ⟨FinitePointed.obj 1⟩)
    {e : (Δ[1] : SSet.{u}) ⟶ X}
    (he : e ≫ q = nerveEdge α ≫ nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u}))
    (hc : IsCocartesianEdge q e) {one : (nerveFiber q (FinitePointed.obj 1)) _⦋0⦌}
    (h₁ : stdSimplex.δ 0 ≫ e = SSet.const one ≫ nerveFiberι q (FinitePointed.obj 1)) :
    ∃ G : overMappingSpace (Over.mk (nerveEdge α ≫
          nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u}))) (Over.mk q) ⟶
        simplicialUndercategory
          (SSet.const one : (Δ[0] : SSet.{u}) ⟶ nerveFiber q (FinitePointed.obj 1)),
      categoricalEquivalences G ∧
      G ≫ simplicialUndercategoryProjection _ ≫ nerveFiberι q (FinitePointed.obj 1) =
        pullback.fst _ _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) X ∧
      ∀ f, ∃ σ τ : (Δ[2] : SSet.{u}) ⟶ X,
        stdSimplex.δ 0 ≫ σ = (overMappingSpaceVertexEquiv (Over.mk (nerveEdge α ≫
          nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u}))) (Over.mk q) f).left ∧
        stdSimplex.δ 2 ≫ τ = e ∧
        stdSimplex.δ 0 ≫ τ = undercategoryArrow (G.app (op ⦋0⦌) f) ≫
          nerveFiberι q (FinitePointed.obj 1) ∧
        stdSimplex.δ 1 ≫ σ = stdSimplex.δ 1 ≫ τ ∧
        stdSimplex.δ 2 ≫ σ ≫ q = SSet.const (nerveVertex (FinitePointed.obj 0)) := by
  have hα : nerveEdge α ≫ pointedNerve = nerveEdge α.hom := nerveEdge_comp_nerveMap _ _
  have : Subsingleton (FinitePointed.obj.{u} 0 ⟶ FinitePointed.obj 1) := ⟨fun f g ↦
    Pointed.Hom.ext (funext fun x ↦ x.casesOn (f.map_point.trans g.map_point.symm) fun i ↦
      i.down.elim0)⟩
  generalize nerveEdge α ≫ pointedNerve = a at he hα ⊢
  subst hα
  exact exists_categoricalEquivalence_arrowsOver_undercategory hq.categoricalFibrations
    h.categoricalEquivalences_nerveFiber_zero he hc h₁

/-- **Algebras over `𝔼₀` are objects under the unit.** Let `q` be a coCartesian fibration of
∞-operads with underlying ∞-category `C`, the fiber over `⟨1⟩`. Restriction `θ` to the edge of the
morphism `α : ⟨0⟩ ⟶ ⟨1⟩` is a trivial Kan fibration from the algebras over `𝔼₀` to the edges of `X`
over `α`. Let `e` be a coCartesian edge over `α`, and let `one` be its target. The edges over `α`
are equivalent to the undercategory of `one` in `C`. The composite equivalence sends an algebra `A`
to an arrow `one ⟶ A(⟨1⟩)`. For an edge `f : x ⟶ y` over `α`, the composite of `e` with its arrow
`one ⟶ y` is the composite of `f` with an arrow over the identity of `⟨0⟩`. -/
theorem exists_categoricalEquivalences_algebraSubcomplex_undercategory [X.Quasicategory]
    (hq : IsCocartesianFibration q) (h : IsInfinityOperad q)
    (α : (⟨FinitePointed.obj 0⟩ : WideSubcategory atMostOnePreimage.{u}) ⟶
      ⟨FinitePointed.obj 1⟩) :
    ∃ θ : (algebraSubcomplex
        (nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})) q : SSet.{u}) ⟶
          overMappingSpace (Over.mk (nerveEdge α ≫
            nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u}))) (Over.mk q),
      θ ≫ pullback.fst _ _ = (algebraSubcomplex _ q).ι ≫ pullback.fst _ _ ≫
        (pre (nerveEdge α)).app X ∧ trivialKanFibrations θ ∧
      ∀ (one : (nerveFiber q (FinitePointed.obj 1)) _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ X),
        e ≫ q = nerveEdge α ≫ nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u}) →
        IsCocartesianEdge q e →
        stdSimplex.δ 0 ≫ e = SSet.const one ≫ nerveFiberι q (FinitePointed.obj 1) →
        ∃ G : overMappingSpace (Over.mk (nerveEdge α ≫
              nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u}))) (Over.mk q) ⟶
            simplicialUndercategory
              (SSet.const one : (Δ[0] : SSet.{u}) ⟶ nerveFiber q (FinitePointed.obj 1)),
          categoricalEquivalences G ∧ categoricalEquivalences (θ ≫ G) ∧
          G ≫ simplicialUndercategoryProjection _ ≫ nerveFiberι q (FinitePointed.obj 1) =
            pullback.fst _ _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) X ∧
          θ ≫ G ≫ simplicialUndercategoryProjection _ ≫ nerveFiberι q (FinitePointed.obj 1) =
            (algebraSubcomplex _ q).ι ≫ pullback.fst _ _ ≫
              evalAtVertex (nerveVertex ⟨FinitePointed.obj 1⟩) X ∧
          ∀ f, ∃ σ τ : (Δ[2] : SSet.{u}) ⟶ X,
            stdSimplex.δ 0 ≫ σ = (overMappingSpaceVertexEquiv (Over.mk (nerveEdge α ≫
              nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u}))) (Over.mk q)
                f).left ∧
            stdSimplex.δ 2 ≫ τ = e ∧
            stdSimplex.δ 0 ≫ τ = undercategoryArrow (G.app (op ⦋0⦌) f) ≫
              nerveFiberι q (FinitePointed.obj 1) ∧
            stdSimplex.δ 1 ≫ σ = stdSimplex.δ 1 ≫ τ ∧
            stdSimplex.δ 2 ≫ σ ≫ q = SSet.const (nerveVertex (FinitePointed.obj 0)) := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_trivialKanFibrations_algebraSubcomplex_pointed hq h α
  refine ⟨θ, hθ, hθ', fun one e he hc h₁ ↦ ?_⟩
  obtain ⟨G, hG, hG₁, hG₂⟩ := exists_categoricalEquivalences_undercategory hq h α he hc h₁
  have hθ₂ : categoricalEquivalences θ := SSet.categoricalEquivalence_of_rlp_monomorphisms
    (HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms.le _ hθ')
  refine ⟨G, hG, categoricalEquivalences.comp_mem _ _ hθ₂ hG, hG₁, ?_, hG₂⟩
  have hv : (nerveEdge α).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      nerveVertex ⟨FinitePointed.obj 1⟩ := const_vertex_injective (by
    rw [← SSet.const_comp, ← stdSimplex.δ_zero_eq_const, δ_zero_nerveEdge])
  rw [hG₁, ← pre_app_comp_evalAtVertex (nerveEdge α) _ hv]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hθ).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

end HigherAlgebra.Operad
