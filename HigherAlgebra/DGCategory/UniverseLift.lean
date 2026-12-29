module

public import HigherAlgebra.DGCategory.Nerve.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# The universe lift of a differential graded category

Let `D` be a differential graded category with objects in `Type w` and modules of morphisms in
`Type v`. The differential graded category `D.ulift` has the same objects, and its modules of
morphisms are the lifts of those of `D` to `Type (max w v)`. If `v ≤ w`, then its objects and its
morphisms lie in the same universe.

The coherent families of `D` and of `D.ulift` are the same up to the lift of their elements. So
every model of the nerve of `D` is also a model of the nerve of `D.ulift`, with the same simplicial
set.
-/

@[expose] public section

open CategoryTheory Finset

universe w v u

namespace HigherAlgebra.DGCategory

open DGNerve

variable {k : Type u} [CommRing k] {C : Type w} (D : DGCategory.{w, v} k C)

/-- The differential graded category with the modules of morphisms lifted to `Type (max w v)`. -/
noncomputable def ulift : DGCategory.{w, max w v} k C where
  Map X Y := ((ModuleCat.uliftFunctor.{w, v} k).mapHomologicalComplex _).obj (D.Map X Y)
  comp h := LinearMap.mk₂ k (fun g f => ULift.up (D.comp h g.down f.down))
    (fun g g' f => congrArg ULift.up (LinearMap.map_add₂ (D.comp h) g.down g'.down f.down))
    (fun a g f => congrArg ULift.up (LinearMap.map_smul₂ (D.comp h) a g.down f.down))
    (fun g f f' => congrArg ULift.up (map_add (D.comp h g.down) f.down f'.down))
    (fun a g f => congrArg ULift.up (map_smul (D.comp h g.down) a f.down))
  one X := ULift.up (D.one X)
  leibniz h g f := congrArg ULift.up (D.leibniz h g.down f.down)
  comp_one g := congrArg ULift.up (D.comp_one g.down)
  one_comp f := congrArg ULift.up (D.one_comp f.down)
  assoc h₁ h₂ h₃ h₄ f g h := congrArg ULift.up (D.assoc h₁ h₂ h₃ h₄ f.down g.down h.down)

variable {D}

/-- The linear identification of the modules of morphisms with their lifts. -/
noncomputable def liftEquiv {X Y : C} {p : ℤ} : (D.Map X Y).X p ≃ₗ[k] (D.ulift.Map X Y).X p :=
  ULift.moduleEquiv.symm

/-- The lift commutes with the differentials. -/
theorem d_liftEquiv {X Y : C} (p q : ℤ) (f : (D.Map X Y).X p) :
    (D.ulift.Map X Y).d p q (liftEquiv f) = liftEquiv ((D.Map X Y).d p q f) := rfl

/-- The lift commutes with the composition. -/
theorem comp_liftEquiv {X Y Z : C} {p q n : ℤ} (h : p + q = n) (g : (D.Map Y Z).X p)
    (f : (D.Map X Y).X q) :
    D.ulift.comp h (liftEquiv g) (liftEquiv f) = liftEquiv (D.comp h g f) := rfl

/-- Families for `D` are the same as families for `D.ulift`. -/
noncomputable def familyLift (n : ℕ) : D.Family n ≃ D.ulift.Family n where
  toFun x := ⟨x.1, fun I _ _ _ h => liftEquiv (x.2 I h)⟩
  invFun x := ⟨x.1, fun I _ _ _ h => liftEquiv.symm (x.2 I h)⟩

/-- A family is coherent exactly when its lift is coherent. -/
theorem isCoherent_familyLift_iff {n : ℕ} (x : D.Family n) :
    D.ulift.IsCoherent (familyLift n x) ↔ D.IsCoherent x := by
  refine forall₅_congr fun I a b m h => ?_
  refine Iff.trans (Eq.congr_right ?_) (liftEquiv (D := D)).injective.eq_iff
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (map_sum (liftEquiv (D := D)) _ _).symm
  exact ((map_zsmul (liftEquiv (D := D)) _ _).trans
    (congrArg _ (map_sub (liftEquiv (D := D)) _ _))).symm

/-- The lift commutes with the action of monotone maps. -/
theorem pullback_familyLift {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : D.Family n) :
    D.ulift.pullback α (familyLift n x) = familyLift m (D.pullback α x) := by
  have key {X Y : C} (h : X = Y) {q : ℤ} (hq : q = 0)
      (e : (((D.Map X X).X 0 : Type v)) = (D.Map X Y).X q)
      (e' : (((D.ulift.Map X X).X 0 : Type (max w v))) = (D.ulift.Map X Y).X q) :
      cast e' (D.ulift.one X) = liftEquiv (cast e (D.one X)) := by
    subst h hq
    rfl
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext J a b q h
  dsimp only [pullback, familyLift, Equiv.coe_fn_mk]
  split_ifs with h₁ h₂
  · rfl
  · exact key (congrArg x.1 h₂.2) (by have := h.2.2.2.2; have := h₂.1; lia) _ _
  · exact (map_zero _).symm

/-- A model of the nerve of `D` as a model of the nerve of `D.ulift`. -/
noncomputable def NerveModel.ulift (M : D.NerveModel) : D.ulift.NerveModel where
  toSSet := M.toSSet
  equiv n := (M.equiv n).trans
    ((familyLift n).subtypeEquiv fun x => (isCoherent_familyLift_iff x).symm)
  equiv_map m n α s := (congrArg (familyLift m) (M.equiv_map m n α s)).trans
    (pullback_familyLift _ _).symm

end HigherAlgebra.DGCategory
