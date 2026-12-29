module

public import HigherAlgebra.Operad.FiberwiseClass
public import HigherAlgebra.Stable.ExactInEachVariable
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.ProductConnectivity

/-!
# Tensor functors and shifts in stable fibers

Let `r : O ⟶ N(Fin∗)` be an ∞-operad and `p : X ⟶ O` a coCartesian fibration of ∞-operads. Fix a
direct sum `T` of objects `T' i` of `O` over `⟨1⟩` and an edge `f : T ⟶ U`. Suppose that the fibers
over the `T' i` and over `U` are stable, that one tensor functor for `f` is exact in each variable,
and that one tensor functor for `f` carries families of objects with the properties `A` to objects
with these properties. Then every tensor functor for `f` carries families of objects of the shifts
of the `A (T' i)` by integers `n i` to objects of the shift of `A U` by the sum of the `n i`
(`IsTensorFunctor.shift_sum`). Two tensor functors for `f` are homotopic, so their values are
equivalent, and the statement follows from the one on functors that are exact in each variable. The
case of two objects is `IsTensorFunctor.shift_add`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HigherAlgebra.Stable Limits
  MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}
  {p : X ⟶ O} {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌}
  {g : ∀ i, Edge T (T' i)} {f : Edge T U}

/-- The values of two tensor functors for the same edges are equivalent. -/
theorem IsTensorFunctor.nonempty_iso_app (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p)
    (hq : IsInfinityOperad (p ≫ r)) (hT : IsDirectSum r T' T g)
    {G G' : (∏ᶜ fun i ↦ strictFiber p (T' i)) ⟶ strictFiber p U} (hG : IsTensorFunctor p g f G)
    (hG' : IsTensorFunctor p g f G') (c : (∏ᶜ fun i ↦ strictFiber p (T' i) : SSet.{u}) _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (G.app (op ⦋0⦌) c) ≅
      HomotopyCategory.mk (G'.app (op ⦋0⦌) c)) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have := quasicategory_strictFiber (p := p) U
  exact (hr.areHomotopic_of_isTensorFunctor hp hq hT (fun i ↦ Edge.CompStruct.idComp (g i))
    (Edge.CompStruct.idComp f) hG hG').iso_app_zero c

/-- Suppose that one tensor functor for `f` is exact in each variable, and that one tensor functor
for `f` preserves the properties `A`. Then every tensor functor for `f` carries families of objects
of the shifts of `A` by the integers `n i` to objects of the shift of `A` by the sum of the `n i`.
-/
theorem IsTensorFunctor.shift_sum (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p)
    (hq : IsInfinityOperad (p ≫ r)) (hT : IsDirectSum r T' T g)
    (hS : ∀ i, IsStable (strictFiber p (T' i))) (hU : IsStable (strictFiber p U))
    {A : ∀ T : O _⦋0⦌, ObjectProperty (strictFiber p T).HomotopyCategory}
    (hA : (A U).IsClosedUnderIsomorphisms)
    {G G₀ G₁ : (∏ᶜ fun i ↦ strictFiber p (T' i)) ⟶ strictFiber p U} (hG : IsTensorFunctor p g f G)
    (hG₀ : IsTensorFunctor p g f G₀) (hG₀' : IsExactInEachVariable G₀)
    (hG₁ : IsTensorFunctor p g f G₁) (hG₁' : PreservesFiberwise A G₁)
    (n : ULift.{u} (Fin N.arity) → ℤ) {c : (∏ᶜ fun i ↦ strictFiber p (T' i) : SSet.{u}) _⦋0⦌}
    (hc : ∀ i, shift (A (T' i)) (n i)
      (HomotopyCategory.mk ((Pi.π (fun i ↦ strictFiber p (T' i)) i).app (op ⦋0⦌) c))) :
    shift (A U) (∑ i, n i) (HomotopyCategory.mk (G.app (op ⦋0⦌) c)) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  have h₀ : shift (A U) (∑ i, n i) (HomotopyCategory.mk (G₀.app (op ⦋0⦌) c)) := by
    refine hG₀'.shift_sum hS hU hA (fun c hc ↦ ?_) n hc
    exact hA.of_iso (hG₁.nonempty_iso_app hr hp hq hT hG₀ c).some (hG₁' c hc)
  exact (isClosedUnderIsomorphisms_shift hU hA _).of_iso
    (hG₀.nonempty_iso_app hr hp hq hT hG c).some h₀

/-- The case of two variables of `IsTensorFunctor.shift_sum`, for a tensor functor that is written
as a functor on a product of two fibers. -/
theorem IsTensorFunctor.shift_add (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p)
    (hq : IsInfinityOperad (p ≫ r)) {T' : ULift.{u} (Fin 2) → O _⦋0⦌} {g : ∀ i, Edge T (T' i)}
    (hT : IsDirectSum r (N := FinitePointed.obj 2) T' T g)
    (hS : ∀ i, IsStable (strictFiber p (T' i))) (hU : IsStable (strictFiber p U))
    {A : ∀ T : O _⦋0⦌, ObjectProperty (strictFiber p T).HomotopyCategory}
    (hA : (A U).IsClosedUnderIsomorphisms)
    {G : strictFiber p (T' ⟨0⟩) ⊗ strictFiber p (T' ⟨1⟩) ⟶ strictFiber p U}
    (hG : IsTensorFunctor p g f
      (lift (Pi.π (fun i ↦ strictFiber p (T' i)) ⟨0⟩)
        (Pi.π (fun i ↦ strictFiber p (T' i)) ⟨1⟩) ≫ G))
    {G₀ G₁ : (∏ᶜ fun i ↦ strictFiber p (T' i)) ⟶ strictFiber p U}
    (hG₀ : IsTensorFunctor p g f G₀) (hG₀' : IsExactInEachVariable G₀)
    (hG₁ : IsTensorFunctor p g f G₁)
    (hG₁' : PreservesFiberwise A G₁) {m n : ℤ}
    {x : (strictFiber p (T' ⟨0⟩)) _⦋0⦌} {y : (strictFiber p (T' ⟨1⟩)) _⦋0⦌}
    (hx : shift (A (T' ⟨0⟩)) m (HomotopyCategory.mk x))
    (hy : shift (A (T' ⟨1⟩)) n (HomotopyCategory.mk y)) :
    shift (A U) (m + n) (HomotopyCategory.mk (G.app (op ⦋0⦌) (x, y))) := by
  let z (i : ULift.{u} (Fin 2)) : (strictFiber p (T' i)) _⦋0⦌ :=
    match i with
    | ⟨0⟩ => x
    | ⟨1⟩ => y
  obtain ⟨c, hc⟩ := HigherToposTheory.exists_pi_simplex (X := fun i ↦ strictFiber p (T' i)) z
  have h := hG.shift_sum hr hp hq hT hS hU hA hG₀ hG₀' hG₁ hG₁' (fun i ↦ ![m, n] i.down) (c := c)
    fun i ↦ by
      rw [hc i]
      match i with
      | ⟨0⟩ => exact hx
      | ⟨1⟩ => exact hy
  have hs : ∑ i : ULift.{u} (Fin 2), ![m, n] i.down = m + n :=
    (Equiv.ulift.sum_comp ![m, n]).trans (Fin.sum_univ_two _)
  have hxy : (lift (Pi.π (fun i ↦ strictFiber p (T' i)) ⟨0⟩)
      (Pi.π (fun i ↦ strictFiber p (T' i)) ⟨1⟩)).app (op ⦋0⦌) c = (x, y) :=
    Prod.ext (hc ⟨0⟩) (hc ⟨1⟩)
  exact (congrArg₂ (fun k w ↦ shift (A U) k (HomotopyCategory.mk (G.app (op ⦋0⦌) w))) hs hxy).mp h

end HigherAlgebra.Operad
