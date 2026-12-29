module

public import HigherAlgebra.Operad.MonoidalColocalization
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherAlgebra.Quasicategory.ColocalizingEdgeLift
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MapsOverColocalization

/-!
# Colocalizations of ∞-categories of algebras

Let `r : O ⟶ N(Fin∗)` be an ∞-operad, `p : X ⟶ O` a coCartesian fibration of ∞-operads, and `D` a
class of objects over `⟨1⟩` that is stable under the operations of `p`. Let `L` be a functor over
`O` from `X` to the full subcategory on the direct sums of objects of `D`, with a natural
transformation `α` over `O` to the identity whose components are colocalizing. Let `a : K ⟶ O` be a
map. The algebras are the maps `K ⟶ X` over `O` that are maps of ∞-operads.

The functor `L` is a map of ∞-operads, so composition with `L` sends algebras to algebras. By the
general statement about maps over a base, this is a right adjoint of the inclusion of the algebras
with values in the full subcategory
(`HasFiberColocalizations.exists_isQuasicategoryLeftAdjoint_algebras`).

Let `T` be the value of `a` at a vertex, and suppose that `T` lies over `⟨1⟩`. Then the value of the
right adjoint at this vertex is computed in the fiber over `T`, by any colocalizing edge of this
fiber (`IsStableUnderOperations.exists_edge_evaluation`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsQuasicategoryLeftAdjoint
  evalAtVertex fullSubcategory ihom_map_comp_evalAtVertex)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SimplicialMap (IsFullyFaithful)
open HigherToposTheory.SliceClassification (homEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpacePostcompose)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {K X O : SSet.{u}} {s : K ⟶ FinitePointed.nerve.{u}} {a : K ⟶ O}
  {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O} {D : X _⦋0⦌ → Prop}

/-- A map to a full subcategory that defines a suboperad is a map of ∞-operads if and only if its
composite with the inclusion is. -/
theorem IsSuboperad.isOperadMap_comp_ι_iff [X.Quasicategory] {q : X ⟶ FinitePointed.nerve.{u}}
    {P : ObjectProperty X.HomotopyCategory} (hP : IsSuboperad q P) (hq : HasInertLifts q)
    {F : K ⟶ (fullSubcategory X P : SSet.{u})} :
    IsOperadMap s q (F ≫ (fullSubcategory X P).ι) ↔
      IsOperadMap s ((fullSubcategory X P).ι ≫ q) F := by
  refine ⟨fun h ↦ ⟨(Category.assoc _ _ _).symm.trans h.1, fun e he ↦ ?_⟩,
    fun h ↦ h.comp (hP.isOperadMap_ι hq)⟩
  obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  have he' := h.2 _ he
  rw [SSet.yonedaEquiv_symm_comp] at he' ⊢
  obtain ⟨M, N, f, hf, hc⟩ := (isInertEdge_iff (e := (Edge.mk' e).map (F ≫ _))).1 he'
  exact (isInertEdge_iff (e := (Edge.mk' e).map F)).2
    ⟨M, N, f, hf, (hP.isCocartesianLift_iff hq hf).2 hc⟩

variable [X.Quasicategory] [O.Quasicategory]

/-- Suppose that there are colocalizing edges in the fibers over the objects over `⟨1⟩`. Let `L`
be a colocalization over `O` onto the full subcategory on the direct sums of objects of `D`. Then
composition with `L` is a right adjoint of the inclusion of the algebras in this full subcategory
into the algebras in `X`. The counit is composition with `α`. -/
theorem HasFiberColocalizations.exists_isQuasicategoryLeftAdjoint_algebras
    (H : HasFiberColocalizations r p D) (hp : IsCocartesianFibration p) (hr : IsInfinityOperad r)
    (hq : IsInfinityOperad (p ≫ r)) (hD : IsRepleteClass (p ≫ r) D)
    {L : X ⟶ (fullSubcategory X (directSums (p ≫ r) D) : SSet.{u})}
    (hL : L ≫ (fullSubcategory X (directSums (p ≫ r) D)).ι ≫ p = p)
    (α : SSet.Homotopy (L ≫ (fullSubcategory X (directSums (p ≫ r) D)).ι) (𝟙 X))
    (hα : ∀ x, IsColocalizing (directSums (p ≫ r) D) (homEdge α x))
    (hαp : α.h ≫ p = fst _ _ ≫ p) :
    let ι := (fullSubcategory X (directSums (p ≫ r) D)).ι
    let A := mapsOverSubcomplex a p (IsOperadMap s (p ≫ r))
    let B := mapsOverSubcomplex a (ι ≫ p) (IsOperadMap s ((ι ≫ p) ≫ r))
    ∃ _ : (A : SSet.{u}).Quasicategory, ∃ (i : (B : SSet.{u}) ⟶ A) (f : (A : SSet.{u}) ⟶ B)
      (ε : SSet.Homotopy (f ≫ i) (𝟙 (A : SSet.{u}))),
      i ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (ihom K).map ι ∧
      Mono i ∧ IsFullyFaithful i ∧
      f ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (ihom K).map L ∧
      uncurry (ε.h ≫ mapsOverInclusion _ _ _) =
        (α_ K _ Δ[1]).inv ≫ uncurry (mapsOverInclusion _ _ _) ▷ Δ[1] ≫ α.h ∧
      IsQuasicategoryLeftAdjoint i f ∧
      ∀ b x, HasSimplicialHomotopyInverse
        (rightMappingSpacePostcompose (i.app (op ⦋0⦌) b) (homEdge ε x)) := by
  intro ι A B
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qA : (A : SSet.{u}).Quasicategory := quasicategory_mapsOverSubcomplex a p _
  have : InnerFibration (ι ≫ p) := innerFibration_fullSubcategory_ι_comp
  have qB : (B : SSet.{u}).Quasicategory := quasicategory_mapsOverSubcomplex a (ι ≫ p) _
  have hQ (F : K ⟶ (fullSubcategory X (directSums (p ≫ r) D) : SSet.{u})) :
      IsOperadMap s (p ≫ r) (F ≫ ι) ↔ IsOperadMap s ((ι ≫ p) ≫ r) F :=
    (hD.isSuboperad hq.1).isOperadMap_comp_ι_iff hq.1
  have hLo : IsOperadMap (p ≫ r) (ι ≫ p ≫ r) L := H.isOperadMap hp hr hq hD hL α hα
  obtain ⟨i, hi⟩ : ∃ i : (B : SSet.{u}) ⟶ A,
      i ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (ihom K).map ι :=
    exists_comp_mapsOverInclusion_eq_comp_map ι p a fun F ↦ (hQ F).2
  obtain ⟨f, hf⟩ : ∃ f : (A : SSet.{u}) ⟶ B,
      f ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (ihom K).map L := by
    have := exists_comp_mapsOverInclusion_eq_comp_map L (ι ≫ p) a
      (Q := IsOperadMap s (p ≫ r)) (Q' := IsOperadMap s ((ι ≫ p) ≫ r)) fun F hF ↦ hF.comp hLo
    rwa [hL] at this
  have hm : (f ≫ i) ≫ mapsOverInclusion _ _ _ =
      mapsOverInclusion _ _ _ ≫ (ihom K).map (L ≫ ι) := by
    rw [Category.assoc, hi, ← Category.assoc, hf, Category.assoc, ← Functor.map_comp]
  obtain ⟨ε, hε⟩ := exists_homotopy_mapsOverSubcomplex hm α hαp
  have hff := isFullyFaithful_of_comp_mapsOverInclusion (fun F ↦ (hQ F).1) hi
  have hc := hasSimplicialHomotopyInverse_postcompose_mapsOver hi hf hα hε
  exact ⟨qA, i, f, ε, hi, mono_of_comp_mapsOverInclusion hi, hff, hf, hε,
    isQuasicategoryLeftAdjoint_of_hasSimplicialHomotopyInverse hff ε hc, hc⟩

/-- A triangle in a simplicial set with a given boundary is a relation in the homotopy category. -/
private theorem exists_triangle_iff {Y : SSet.{u}} [Y.Quasicategory] {x y z : Y _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {g : Edge x z} :
    (∃ σ : (Δ[2] : SSet.{u}) ⟶ Y, stdSimplex.δ 2 ≫ σ = SSet.yonedaEquiv.symm e.edge ∧
      stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm f.edge ∧
      stdSimplex.δ 1 ≫ σ = SSet.yonedaEquiv.symm g.edge) ↔ homMk e ≫ homMk f = homMk g := by
  rw [← nonempty_compStruct_iff]
  constructor
  · rintro ⟨σ, h₂, h₀, h₁⟩
    refine ⟨Edge.CompStruct.mk (SSet.yonedaEquiv σ) ?_ ?_ ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  · rintro ⟨τ⟩
    refine ⟨SSet.yonedaEquiv.symm τ.simplex, ?_, ?_, ?_⟩
    · rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂]
    · rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀]
    · rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₁]

private theorem isColocalizing_of_edge_eq {P : ObjectProperty X.HomotopyCategory}
    {x y x' y' : X _⦋0⦌} {e : Edge x y} {e' : Edge x' y'} (h : e.edge = e'.edge)
    (he : IsColocalizing P e) : IsColocalizing P e' := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg (X.δ 1) h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e'.tgt_eq)
  rwa [← Edge.ext h]

/-- Let `D` be stable under the operations of `p`. Let `f` be the functor on algebras given by a
colocalization, with counit `ε`, and let `θ` be the evaluation of algebras at a vertex `v` with
values in the fiber over an object `T` over `⟨1⟩`. On algebras with values in the full subcategory
it factors through a map `θ'` to the objects of the fiber that belong to `D`. Let `A` be an algebra
and `δ : d ⟶ θ A` a colocalizing edge of the fiber, where `d` belongs to `D`. Then there is an
invertible edge `k : θ' (f A) ⟶ d` whose composite with `δ` is `θ (ε A)`. It is unique up to
homotopy. -/
theorem IsStableUnderOperations.exists_edge_evaluation (h : IsStableUnderOperations r p D)
    (hp : IsCocartesianFibration p) (hr : HasInertLifts r) (hD : IsRepleteClass (p ≫ r) D)
    {Q : (K ⟶ X) → Prop} {Q' : (K ⟶ (fullSubcategory X (directSums (p ≫ r) D) : SSet.{u})) → Prop}
    {i : (mapsOverSubcomplex a ((fullSubcategory X (directSums (p ≫ r) D)).ι ≫ p) Q' : SSet.{u}) ⟶
      mapsOverSubcomplex a p Q}
    (hi : i ≫ mapsOverInclusion _ _ _ =
      mapsOverInclusion _ _ _ ≫ (ihom K).map (fullSubcategory X (directSums (p ≫ r) D)).ι)
    {f : (mapsOverSubcomplex a p Q : SSet.{u}) ⟶
      mapsOverSubcomplex a ((fullSubcategory X (directSums (p ≫ r) D)).ι ≫ p) Q'}
    {l : X ⟶ X} {α : SSet.Homotopy l (𝟙 X)}
    (hα : ∀ x, IsColocalizing (directSums (p ≫ r) D) (homEdge α x))
    {ε : SSet.Homotopy (f ≫ i) (𝟙 (mapsOverSubcomplex a p Q : SSet.{u}))}
    (hε : uncurry (ε.h ≫ mapsOverInclusion a p Q) =
      (α_ K _ Δ[1]).inv ≫ uncurry (mapsOverInclusion a p Q) ▷ Δ[1] ≫ α.h)
    {T : O _⦋0⦌} (hT : r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1))
    [(strictFiber p T).Quasicategory] {v : K _⦋0⦌}
    {θ : (mapsOverSubcomplex a p Q : SSet.{u}) ⟶ strictFiber p T}
    (hθ : θ ≫ pullback.fst p (SSet.const T) = mapsOverInclusion a p Q ≫ evalAtVertex v X) :
    let P : ObjectProperty (strictFiber p T).HomotopyCategory := fun c ↦
      D ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) (HomotopyCategory.objEquiv c))
    ∃ θ' : (mapsOverSubcomplex a ((fullSubcategory X (directSums (p ≫ r) D)).ι ≫ p) Q' : SSet.{u}) ⟶
        (fullSubcategory (strictFiber p T) P : SSet.{u}),
      θ' ≫ (fullSubcategory (strictFiber p T) P).ι = i ≫ θ ∧
      ∀ (A : (mapsOverSubcomplex a p Q : SSet.{u}) _⦋0⦌)
        (d : (fullSubcategory (strictFiber p T) P : SSet.{u}) _⦋0⦌)
        (δ : Edge d.val (θ.app (op ⦋0⦌) A)), IsColocalizing P δ →
        ∃ k : Edge (θ'.app (op ⦋0⦌) (f.app (op ⦋0⦌) A)) d, IsIso (homMk k) ∧
          ∀ k' : Edge (θ'.app (op ⦋0⦌) (f.app (op ⦋0⦌) A)) d,
            (∃ σ : (Δ[2] : SSet.{u}) ⟶ strictFiber p T,
              stdSimplex.δ 2 ≫ σ =
                SSet.yonedaEquiv.symm k'.edge ≫ (fullSubcategory (strictFiber p T) P).ι ∧
              stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm δ.edge ∧
              stdSimplex.δ 1 ≫ σ = SSet.yonedaEquiv.symm (homEdge ε A).edge ≫ θ) ↔
            homMk k' = homMk k := by
  intro P
  let j : strictFiber p T ⟶ X := pullback.fst p (SSet.const T)
  have hPj (c : (strictFiber p T) _⦋0⦌) :
      directSums (p ≫ r) D (HomotopyCategory.mk (j.app (op ⦋0⦌) c)) ↔ D (j.app (op ⦋0⦌) c) :=
    hD.directSums_iff_of_one ((congrArg (r.app (op ⦋0⦌)) (strictFiber_over c)).trans hT)
  have hmem (B) : P (HomotopyCategory.mk ((i ≫ θ).app (op ⦋0⦌) B)) := by
    refine (hPj _).1 ((congrArg (fun x ↦ directSums (p ≫ r) D (HomotopyCategory.mk x)) ?_).mp
      (prop_mapsOverEvaluation_app hi v B))
    exact (ConcreteCategory.congr_hom (congr_app hθ (op ⦋0⦌)) (i.app (op ⦋0⦌) B)).symm
  let θ' : (mapsOverSubcomplex a ((fullSubcategory X (directSums (p ≫ r) D)).ι ≫ p) Q' :
      SSet.{u}) ⟶ (fullSubcategory (strictFiber p T) P : SSet.{u}) :=
    Subcomplex.lift (i ≫ θ) (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ hmem)
  have hθ' : θ' ≫ (fullSubcategory (strictFiber p T) P).ι = i ≫ θ := Subcomplex.lift_ι _ _
  refine ⟨θ', hθ', fun A d δ hδ ↦ ?_⟩
  let e : Edge (θ'.app (op ⦋0⦌) (f.app (op ⦋0⦌) A)).val (θ.app (op ⦋0⦌) A) :=
    ((homEdge ε A).map θ).ofEq
      (ConcreteCategory.congr_hom (congr_app hθ' (op ⦋0⦌)) (f.app (op ⦋0⦌) A)).symm rfl
  have he : IsColocalizing (directSums (p ≫ r) D) (e.map j) := by
    refine isColocalizing_of_edge_eq ?_ (hα ((mapsOverEvaluation a p Q v).app (op ⦋0⦌) A))
    refine (homEdge_map_mapsOverEvaluation hε A v).symm.trans ?_
    exact (ConcreteCategory.congr_hom (congr_app hθ (op ⦋1⦌)) (homEdge ε A).edge).symm
  obtain ⟨k, hk, _⟩ := IsColocalizing.exists_isIso_strictFiber hp
    (h.directSums_of_isCocartesianEdge hp hr hD) (e₀ := e) (e₁ := δ)
    (fun z hz ↦ hδ z ((hPj z).1 hz)) he
    ((hPj _).2 (prop_fullSubcategory (θ'.app (op ⦋0⦌) (f.app (op ⦋0⦌) A))))
    ((hPj _).2 (prop_fullSubcategory d))
  obtain ⟨k', hk', hk''⟩ := hδ.exists_edge_fullSubcategory k
  refine ⟨k', hk', fun l ↦ ?_⟩
  refine Iff.trans ?_ ((hk ▸ hk'' l :))
  refine Iff.trans ?_ (exists_triangle_iff (e := l.map (fullSubcategory (strictFiber p T) P).ι)
    (f := δ) (g := e))
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  rfl

end HigherAlgebra.Operad
