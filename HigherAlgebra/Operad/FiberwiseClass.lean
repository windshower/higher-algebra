module

public import HigherAlgebra.Operad.TensorFunctorStability
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter6.ProductConnectivity

/-!
# Classes of objects given on the fibers of a coCartesian fibration of ∞-operads

Let `r : O ⟶ N(Fin∗)` be an ∞-operad and `p : X ⟶ O` a coCartesian fibration of ∞-operads. For each
object `T` of `O` let `A T` be a property of the objects of the fiber of `p` over `T`. Only the
objects `T` over `⟨1⟩` matter. The objects of `X` over `⟨1⟩` that have the property `A T` in their
fiber form a class of objects, given by a property of the objects of the fiber of `p ≫ r` over `⟨1⟩`
(`fiberwiseProperty r A`).

Suppose that the tensor functors carry families of objects with the properties `A T` to objects with
these properties (`IsFiberwiseStable r p A`). Then the properties `A T` over different objects `T`
are related by the unary operations. It follows that the class is closed under all equivalences of
`X` over the identity of `⟨1⟩`, and not only under equivalences in the fibers. So the class is
stable under the operations of `p`, and the direct sums of its objects form a coCartesian fibration
of ∞-operads over `O`.

The file also describes direct sums of objects of a class by inert edges
(`IsRepleteClass.directSums_iff_forall_isInertEdge`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits Opposite SSet
open HigherAlgebra.FinitePointed (IsInert allToOne isInert_ρ ρ)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

private theorem allToOne_obj_one : allToOne (FinitePointed.obj.{u} 1) = 𝟙 _ := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  cases x with
  | none => rfl
  | some i => exact congrArg some (ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _))

private theorem ρ_obj_one (i : ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity)) :
    ρ (FinitePointed.obj.{u} 1) i = 𝟙 _ := by
  refine Pointed.Hom.ext (funext fun y ↦ Option.ext fun j ↦ ?_)
  have h := FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 (FinitePointed.obj.{u} 1)) i j y
  obtain rfl : j = i := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
  rwa [Category.id_comp] at h

/-! ### Direct sums and inert edges -/

/-- An object is a direct sum of objects of the class `D` if and only if the target of every inert
edge from it to an object over `⟨1⟩` belongs to `D`. -/
theorem IsRepleteClass.directSums_iff_forall_isInertEdge {X : SSet.{u}} [X.Quasicategory]
    {q : X ⟶ FinitePointed.nerve.{u}} {D : X _⦋0⦌ → Prop} (hD : IsRepleteClass q D)
    (hq : HasInertLifts q) {x : X _⦋0⦌} :
    directSums q D (HomotopyCategory.mk x) ↔
      ∀ (y : X _⦋0⦌) (e : Edge x y), IsInertEdge q (SSet.yonedaEquiv.symm e.edge) →
        q.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) → D y := by
  obtain ⟨N, hN⟩ : ∃ N, q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N :=
    ⟨_, (ComposableArrows.mk₀_surjective (q.app (op ⦋0⦌) x)).choose_spec⟩
  obtain ⟨z, e, hz, he⟩ := hq.exists_isDirectSum hN
  rw [hD.directSums_iff he]
  refine ⟨fun h y d hd hy ↦ ?_, fun h i ↦
    h (z i) (e i) (isInertEdge_iff.2 ⟨N, _, ρ N i, isInert_ρ N i, he.2 i⟩) (hz i)⟩
  obtain ⟨M, M', f, hf, hd⟩ := isInertEdge_iff.1 hd
  obtain rfl : M = N := nerveEquiv.symm.injective (hd.1.source.symm.trans hN)
  obtain rfl : M' = FinitePointed.obj 1 := nerveEquiv.symm.injective (hd.1.target.symm.trans hy)
  obtain ⟨i, hi⟩ := exists_comp_ρ_eq hf ⟨0⟩
  rw [ρ_obj_one] at hi
  obtain rfl : f = ρ M i := (Category.comp_id f).symm.trans hi
  obtain ⟨k, hk, -, hk'⟩ := (he.2 i).exists_invStruct hd
  exact hD.of_invStruct hk' hk (h i)

/-! ### Properties of the objects of the fibers -/

variable {X O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O}

/-- The map `G` from a product of fibers carries families of objects with the properties `A` to
objects with these properties. -/
def PreservesFiberwise (A : ∀ T : O _⦋0⦌, ObjectProperty (strictFiber p T).HomotopyCategory)
    {J : Type u} {T' : J → O _⦋0⦌} {U : O _⦋0⦌}
    (G : (∏ᶜ fun j ↦ strictFiber p (T' j)) ⟶ strictFiber p U) : Prop :=
  ∀ c : (∏ᶜ fun j ↦ strictFiber p (T' j) : SSet.{u}) _⦋0⦌,
    (∀ j, A (T' j) (HomotopyCategory.mk
      ((Pi.π (fun j ↦ strictFiber p (T' j)) j).app (op ⦋0⦌) c))) →
        A U (HomotopyCategory.mk (G.app (op ⦋0⦌) c))

/-- The operations of `p` carry families of objects with the properties `A` to objects with these
properties. This is asked for one tensor functor for each edge over an active morphism to `⟨1⟩`. -/
def IsFiberwiseStable (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
    (A : ∀ T : O _⦋0⦌, ObjectProperty (strictFiber p T).HomotopyCategory) : Prop :=
  ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
    (g : ∀ i, Edge T (T' i)) (f : Edge T U), IsDirectSum r T' T g → EdgeOver r f (allToOne N) →
      ∃ G, IsTensorFunctor p g f G ∧ PreservesFiberwise A G

/-- An object over `⟨1⟩` has this property if it has the property `A T` as an object of its fiber
over the object `T` of `O`. -/
def fiberwiseProperty (r : O ⟶ FinitePointed.nerve.{u})
    (A : ∀ T : O _⦋0⦌, ObjectProperty (strictFiber p T).HomotopyCategory) :
    ObjectProperty (nerveFiber (p ≫ r) (FinitePointed.obj 1)).HomotopyCategory := fun c ↦
  ∃ T, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) ∧
    ∃ a : (strictFiber p T) _⦋0⦌, (pullback.fst p (SSet.const T)).app (op ⦋0⦌) a =
      (nerveFiberι (p ≫ r) (FinitePointed.obj 1)).app (op ⦋0⦌) (HomotopyCategory.objEquiv c) ∧
        A T (HomotopyCategory.mk a)

variable {A : ∀ T : O _⦋0⦌, ObjectProperty (strictFiber p T).HomotopyCategory}

private theorem strictFiber_vertex_ext {T : O _⦋0⦌} {a b : (strictFiber p T) _⦋0⦌}
    (h : (pullback.fst p (SSet.const T)).app (op ⦋0⦌) a =
      (pullback.fst p (SSet.const T)).app (op ⦋0⦌) b) : a = b := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- An object of the fiber over `T` belongs to the class given by the properties `A` if and only if
it has the property `A T`. -/
theorem fiberClass_fiberwiseProperty_iff {T : O _⦋0⦌}
    (hT : r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1))
    (c : (strictFiber p T) _⦋0⦌) :
    fiberClass (fiberwiseProperty r A) ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) c) ↔
      A T (HomotopyCategory.mk c) := by
  constructor
  · rintro ⟨a, ha, T', hT', c', hc', h⟩
    have e := hc'.trans ha
    obtain rfl : T' = T :=
      (strictFiber_over c').symm.trans ((congrArg (p.app (op ⦋0⦌)) e).trans (strictFiber_over c))
    rwa [← strictFiber_vertex_ext e]
  · intro h
    obtain ⟨a, ha⟩ := exists_nerveFiber_vertex (p := p ≫ r)
      ((congrArg (r.app (op ⦋0⦌)) (strictFiber_over c)).trans hT)
    exact ⟨a, ha, T, hT, c, ha.symm, h⟩

namespace IsFiberwiseStable

variable [O.Quasicategory]

/-- The properties `A` are invariant under equivalences of `X` over the identity of `⟨1⟩`. -/
theorem prop_of_invStruct (h : IsFiberwiseStable r p A) [InnerFibration p]
    (hA : ∀ T, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      (A T).IsClosedUnderIsomorphisms)
    {T U : O _⦋0⦌} {x : (strictFiber p T) _⦋0⦌} {y : (strictFiber p U) _⦋0⦌}
    {k : Edge ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) x)
      ((pullback.fst p (SSet.const U)).app (op ⦋0⦌) y)}
    (hk : EdgeOver (p ≫ r) k (𝟙 (FinitePointed.obj 1))) (hk' : Nonempty k.InvStruct)
    (hx : A T (HomotopyCategory.mk x)) : A U (HomotopyCategory.mk y) := by
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have hT := (congrArg (r.app (op ⦋0⦌)) (strictFiber_over x)).symm.trans hk.source
  have hU := (congrArg (r.app (op ⦋0⦌)) (strictFiber_over y)).symm.trans hk.target
  have hid (Z : SSet.{u}) (z : Z _⦋0⦌) : IsIso (HomotopyCategory.homMk (Edge.id z)) :=
    ⟨HomotopyCategory.homMk (Edge.id z), by simp [HomotopyCategory.homMk_id],
      by simp [HomotopyCategory.homMk_id]⟩
  -- Use the unary operation given by the image of `k` in `O`.
  obtain ⟨G, hG, hG'⟩ := h (FinitePointed.obj 1) (fun _ ↦ T) T U (fun _ ↦ Edge.id T)
    ((k.map p).ofEq (strictFiber_over x) (strictFiber_over y))
    ⟨hT, fun i ↦ ⟨by rw [ρ_obj_one]; exact EdgeOver.id hT,
      have := hid O T
      isCocartesianEdge_of_isIso_homMk r _⟩⟩
    (by rw [allToOne_obj_one]; exact hk)
  obtain ⟨c, hc⟩ := HigherToposTheory.exists_pi_simplex
    (X := fun _ : ULift.{u} (Fin 1) ↦ strictFiber p T) fun _ ↦ x
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 hk'
  have := hid X ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) x)
  obtain ⟨i⟩ := hG.nonempty_iso (w := x) (c := c) (y := y)
    (fun i ↦ (Edge.id _).ofEq rfl (congrArg _ (hc i).symm))
    (fun i ↦ ⟨(SSet.σ_naturality_apply p 0 _).trans (congrArg (O.σ 0) (strictFiber_over x)),
      isCocartesianEdge_of_isIso_homMk p (Edge.id _)⟩) k rfl
    (isCocartesianEdge_of_isIso_homMk p k)
  have := hA U hU
  exact (A U).prop_of_iso i (hG' c fun i ↦ by rw [hc i]; exact hx)

variable [X.Quasicategory]

/-- The property of the objects over `⟨1⟩` is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_fiberwiseProperty (h : IsFiberwiseStable r p A)
    [InnerFibration p]
    (hA : ∀ T, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      (A T).IsClosedUnderIsomorphisms) :
    (fiberwiseProperty r A).IsClosedUnderIsomorphisms where
  of_iso {a b} i := by
    rintro ⟨T, hT, c, hc, hc'⟩
    obtain ⟨κ, hκ⟩ : ∃ κ : Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
        HomotopyCategory.homMk κ = i.hom :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.hom
    have : IsIso (HomotopyCategory.homMk κ) := hκ ▸ i.isIso_hom
    obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct κ).1 this
    let y := (nerveFiberι (p ≫ r) (FinitePointed.obj 1)).app (op ⦋0⦌) (HomotopyCategory.objEquiv b)
    have hy := HigherToposTheory.strictFiberVertex_fst p y rfl
    refine ⟨p.app (op ⦋0⦌) y, nerveFiber_over (p := p ≫ r) (HomotopyCategory.objEquiv b), _, hy,
      h.prop_of_invStruct hA
        (k := (κ.map (nerveFiberι (p ≫ r) (FinitePointed.obj 1))).ofEq hc.symm hy.symm)
        (edgeOver_map_nerveFiberι κ) ⟨(I.map _).ofEq rfl⟩ hc'⟩

/-- The class of objects over `⟨1⟩` given by the properties `A` is stable under the operations. -/
theorem isStableUnderOperations (h : IsFiberwiseStable r p A) (hp : IsCocartesianFibration p)
    [(fiberwiseProperty r A).IsClosedUnderIsomorphisms] :
    IsStableUnderOperations r p (fiberClass (fiberwiseProperty r A)) := by
  refine .of_exists hp (isRepleteClass_fiberClass _) fun N T' T U g f hT hf ↦ ?_
  obtain ⟨G, hG, hG'⟩ := h N T' T U g f hT hf
  exact ⟨G, hG, fun c hc ↦ (fiberClass_fiberwiseProperty_iff hf.target _).2
    (hG' c fun i ↦ (fiberClass_fiberwiseProperty_iff (hT.2 i).1.target _).1 (hc i))⟩

end IsFiberwiseStable

/-- An object is a direct sum of objects of the class given by the properties `A` if and only if the
target of every inert edge from it to an object over `⟨1⟩` has the property `A T` in its fiber. -/
theorem directSums_fiberwiseProperty_iff [X.Quasicategory] (hq : HasInertLifts (p ≫ r))
    [(fiberwiseProperty r A).IsClosedUnderIsomorphisms] {x : X _⦋0⦌} :
    directSums (p ≫ r) (fiberClass (fiberwiseProperty r A)) (HomotopyCategory.mk x) ↔
      ∀ (y : X _⦋0⦌) (e : Edge x y), IsInertEdge (p ≫ r) (SSet.yonedaEquiv.symm e.edge) →
        ∀ (T : O _⦋0⦌) (c : (strictFiber p T) _⦋0⦌),
          r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
            (pullback.fst p (SSet.const T)).app (op ⦋0⦌) c = y → A T (HomotopyCategory.mk c) := by
  rw [(isRepleteClass_fiberClass _).directSums_iff_forall_isInertEdge hq]
  refine forall₃_congr fun y e _ ↦ ⟨?_, fun h hy ↦ ?_⟩
  · rintro h T c hT rfl
    exact (fiberClass_fiberwiseProperty_iff hT c).1
      (h ((congrArg (r.app (op ⦋0⦌)) (strictFiber_over c)).trans hT))
  · have hc := HigherToposTheory.strictFiberVertex_fst p y rfl
    exact (congrArg (fiberClass (fiberwiseProperty r A)) hc).mp
      ((fiberClass_fiberwiseProperty_iff (T := p.app (op ⦋0⦌) y) hy _).2 (h _ _ hy hc))

end HigherAlgebra.Operad
