module

public import HigherAlgebra.BarrBeck.ComparisonLeftAdjoint.Defs
public import HigherAlgebra.Quasicategory.ProductProjection
public import HigherToposTheory.Chapter3.RelativeNerveCocartesian
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Operad.Associative
import HigherAlgebra.Operad.AssociativeFiberOrders
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherToposTheory.Chapter3.RelativeNerveFibrations
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import all HigherToposTheory.Chapter1.MappingSpaces

/-!
# Free `T`-module functor, unit transformation, and strict bar resolution operators

This module constructs:
1. The strict free `T`-module functor `freeModObj C T : C ⟶ LModObjOfMonad C T` (`F''`) via the
   canonical `LM⊗`-algebra structure on `Fun(C, C)` induced by `T ∈ Alg(End(C))`, together with
   its unit transformation `freeModUnit C T : AdjunctionUnitTransformation (freeModObj C T)
   (forgetModObj C T)` coming from the unit morphism `⟨0⟩ ⟶ ⟨1⟩` in `Assoc⊗`.
2. The strict bar operator functors `barNegInfFunctor : NegInfSimplexCategoryᵒᵖ ⥤ LMObj` and
   `barOp : (AsSmall AugmentedSimplexCategory)ᵒᵖ × LMObj ⥤ LMObj` with their collapse
   transformations `barNegInfCollapse` and `barCollapse`, satisfying exact boundary identities
   at `[-1]`, on `Assoc⊗`, and at the module object `objM`.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter
  simplicialHomotopyOfCylinder)
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

/-! ### Part 1: Free module functor `freeModObj C T` and unit `freeModUnit C T` -/

/-- Auxiliary fold of `eMul` over a list of endomorphisms. -/
private def foldEnd {C : SSet.{u}} {d : SimplexCategoryᵒᵖ} {α : Type u}
    (l : List α) (f : α → ((ihom C).obj C).obj d) : ((ihom C).obj C).obj d :=
  (l.map f).foldr eMul (eOne d)

private theorem foldr_emptyAct_eq_inl {C : SSet.{u}} {d : SimplexCategoryᵒᵖ} {α : Type u}
    (l : List α) (x : α → ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1})
    (hx : ∀ i, (x i).isRight = false) :
    (l.map x).foldr
        (actionCombine (M := emptySSet.{u}) (fun _ y ↦ y.elim)) (Sum.inl (eOne d)) =
      Sum.inl (foldEnd l (fun i ↦ getLeft (x i) (hx i))) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change actionCombine (M := emptySSet.{u}) (fun _ y ↦ y.elim) (x a)
        ((t.map x).foldr (actionCombine (M := emptySSet.{u}) (fun _ y ↦ y.elim)) (Sum.inl (eOne d))) =
      Sum.inl (eMul (getLeft (x a) (hx a)) (foldEnd t (fun i ↦ getLeft (x i) (hx i))))
    rw [ih]
    have ha : ∀ (u : ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) (hu : u.isRight = false)
        (v : ((ihom C).obj C).obj d),
        actionCombine (M := emptySSet.{u}) (fun _ y ↦ y.elim) u (Sum.inl v) =
          Sum.inl (eMul (getLeft u hu) v) := by
      rintro (f | e) hu v
      · rfl
      · exact e.elim
    exact ha (x a) (hx a) _

private theorem foldr_actOnFun_all_false {C : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    {X : LMObj.{u}} (l : List (ULift.{u} (Fin X.base.arity)))
    (hl : ∀ i ∈ l, X.isModule i = false)
    (f : ULift.{u} (Fin X.base.arity) → ((ihom C).obj C).obj d) :
    (l.map fun i ↦ if X.isModule i then Sum.inr (f i) else Sum.inl (f i)).foldr
        (actionCombine (@actOnFun C C)) (Sum.inl (eOne d)) =
      Sum.inl (foldEnd l f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : X.isModule a = false := hl a List.mem_cons_self
    have ht : ∀ i ∈ t, X.isModule i = false := fun i hi ↦ hl i (List.mem_cons_of_mem _ hi)
    rw [List.map_cons, List.foldr_cons, ih ht]
    dsimp only [foldEnd]
    rw [List.map_cons, List.foldr_cons, ha]
    rfl

private theorem foldr_actOnFun_append_mod {C : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    {X : LMObj.{u}} (es : List (ULift.{u} (Fin X.base.arity)))
    (m0 : ULift.{u} (Fin X.base.arity))
    (hes : ∀ i ∈ es, X.isModule i = false) (hm0 : X.isModule m0 = true)
    (f : ULift.{u} (Fin X.base.arity) → ((ihom C).obj C).obj d) :
    ((es ++ [m0]).map fun i ↦ if X.isModule i then Sum.inr (f i) else Sum.inl (f i)).foldr
        (actionCombine (@actOnFun C C)) (Sum.inl (eOne d)) =
      Sum.inr (foldEnd (es ++ [m0]) f) := by
  induction es with
  | nil =>
    dsimp only [foldEnd]
    simp only [List.nil_append, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      hm0, ↓reduceIte]
    change Sum.inr (f m0) = Sum.inr (eMul (f m0) (eOne d))
    exact congrArg Sum.inr (eMul_one (f m0)).symm
  | cons a t ih =>
    have ha : X.isModule a = false := hes a List.mem_cons_self
    have ht : ∀ i ∈ t, X.isModule i = false := fun i hi ↦ hes i (List.mem_cons_of_mem _ hi)
    change actionCombine (@actOnFun C C)
        (if X.isModule a = true then Sum.inr (f a) else Sum.inl (f a))
        (((t ++ [m0]).map fun i ↦ if X.isModule i then Sum.inr (f i) else Sum.inl (f i)).foldr
          (actionCombine (@actOnFun C C)) (Sum.inl (eOne d))) =
      Sum.inr (eMul (f a) (foldEnd (t ++ [m0]) f))
    rw [ih ht, ha]
    rfl

/-- Forward natural transformation `lmToAssoc ⋙ FEnd C ⟶ FFun C C`. -/
def endToFunHom (C : SSet.{u}) : lmToAssoc ⋙ FEnd C ⟶ FFun C C where
  app X :=
    { app := fun d ↦ ↾fun x ↦
        ⟨fun i ↦ if X.isModule i then Sum.inr (getLeft (x.1 i) (x.2 i))
          else Sum.inl (getLeft (x.1 i) (x.2 i)),
         fun i ↦ by dsimp only; cases X.isModule i <;> rfl⟩
      naturality := fun {d₁ d₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
        have hu : ∀ (u : ((ihom C).obj C).obj d₁ ⊕ PEmpty.{u + 1}) (hu : u.isRight = false)
            (hu' : (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u).isRight = false)
            (b : Bool),
            (if b then
                (Sum.inr (getLeft (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u) hu') :
                  ((ihom C).obj C).obj d₂ ⊕ ((ihom C).obj C).obj d₂)
              else
                Sum.inl (getLeft (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u) hu')) =
              Sum.map (((ihom C).obj C).map θ) (((ihom C).obj C).map θ)
                (if b then Sum.inr (getLeft u hu) else Sum.inl (getLeft u hu)) := by
          rintro (f | e) hu hu' b
          · cases b <;> rfl
          · exact e.elim
        exact hu (x.1 i) (x.2 i) _ (X.isModule i) }
  naturality {X Y} α := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; funext j
    have hLHS := foldr_emptyAct_eq_inl (α.1.1.2 j) x.1 x.2
    have hget : ∀ (u : ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) (hu : u.isRight = false)
        (v : ((ihom C).obj C).obj d), u = Sum.inl v → getLeft u hu = v := by
      rintro (f | e) _ v hv
      · exact Sum.inl.inj hv
      · exact e.elim
    have hgl : ∀ hu, getLeft
        (((α.1.1.2 j).map x.1).foldr
          (actionCombine (M := emptySSet.{u}) (fun _ y ↦ y.elim)) (Sum.inl (eOne d)))
        hu = foldEnd (α.1.1.2 j) (fun i ↦ getLeft (x.1 i) (x.2 i)) :=
      fun hu ↦ hget _ hu _ hLHS
    have hGoal : (if Y.isModule j then
          Sum.inr (foldEnd (α.1.1.2 j) (fun i ↦ getLeft (x.1 i) (x.2 i)))
        else
          Sum.inl (foldEnd (α.1.1.2 j) (fun i ↦ getLeft (x.1 i) (x.2 i)))) =
      ((α.1.1.2 j).map fun i ↦ if X.isModule i then Sum.inr (getLeft (x.1 i) (x.2 i))
        else Sum.inl (getLeft (x.1 i) (x.2 i))).foldr
        (actionCombine (@actOnFun C C)) (Sum.inl (eOne d)) := by
      cases hj : Y.isModule j with
      | false =>
        have hall : ∀ i ∈ α.1.1.2 j, X.isModule i = false := by
          intro i hi
          cases hx : X.isModule i with
          | false => rfl
          | true =>
            exact absurd ((α.2.1 i j hx ((α.1.2.2 j i).1 hi)).symm.trans hj) (by decide)
        exact (foldr_actOnFun_all_false (α.1.1.2 j) hall _).symm
      | true =>
        obtain ⟨es, m0, hα, hes, hm0⟩ := α.2.2 j hj
        rw [hα]
        exact (foldr_actOnFun_append_mod es m0 hes hm0 _).symm
    change (if Y.isModule j then
          Sum.inr (getLeft (((α.1.1.2 j).map x.1).foldr
            (actionCombine (M := emptySSet.{u}) (fun _ y ↦ y.elim)) (Sum.inl (eOne d))) _)
        else
          Sum.inl (getLeft (((α.1.1.2 j).map x.1).foldr
            (actionCombine (M := emptySSet.{u}) (fun _ y ↦ y.elim)) (Sum.inl (eOne d))) _)) = _
    erw [hgl]
    exact hGoal

/-- Inverse natural transformation `FFun C C ⟶ lmToAssoc ⋙ FEnd C`. -/
def endToFunInv (C : SSet.{u}) : FFun C C ⟶ lmToAssoc ⋙ FEnd C where
  app X :=
    { app := fun d ↦ ↾fun y ↦
        ⟨fun i ↦ Sum.inl (Sum.elim id id (y.1 i)), fun _ ↦ rfl⟩
      naturality := fun {d₁ d₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext; funext i
        change (Sum.inl (Sum.elim id id
            (Sum.map (((ihom C).obj C).map θ) (((ihom C).obj C).map θ) (y.1 i))) :
            ((ihom C).obj C).obj d₂ ⊕ PEmpty.{u + 1}) =
          Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ)
            (Sum.inl (Sum.elim id id (y.1 i)))
        cases y.1 i <;> rfl }
  naturality {X Y} α := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y
    apply Subtype.ext; funext j
    have hsum : ∀ (l : List (ULift.{u} (Fin X.base.arity))),
        (l.map fun i ↦ (Sum.inl (Sum.elim id id (y.1 i)) :
            ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1})).foldr
          (actionCombine (M := emptySSet.{u}) (fun _ z ↦ z.elim)) (Sum.inl (eOne d)) =
        Sum.inl (foldEnd l (fun i ↦ Sum.elim id id (y.1 i))) := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        change actionCombine (M := emptySSet.{u}) (fun _ z ↦ z.elim)
            (Sum.inl (Sum.elim id id (y.1 a)))
            ((t.map fun i ↦ (Sum.inl (Sum.elim id id (y.1 i)) :
              ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1})).foldr
              (actionCombine (M := emptySSet.{u}) (fun _ z ↦ z.elim)) (Sum.inl (eOne d))) =
          Sum.inl (eMul (Sum.elim id id (y.1 a)) (foldEnd t (fun i ↦ Sum.elim id id (y.1 i))))
        rw [ih]; rfl
    have hy : ∀ i, y.1 i = if X.isModule i then Sum.inr (Sum.elim id id (y.1 i))
        else Sum.inl (Sum.elim id id (y.1 i)) := by
      intro i
      have h2 := y.2 i
      cases h : y.1 i with
      | inl f => rw [h] at h2; simp [← h2]
      | inr g => rw [h] at h2; simp [← h2]
    change (Sum.inl (Sum.elim id id
        (((α.1.1.2 j).map y.1).foldr (actionCombine (@actOnFun C C)) (Sum.inl (eOne d)))) :
          ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) =
      ((α.1.1.2 j).map fun i ↦ (Sum.inl (Sum.elim id id (y.1 i)) :
          ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1})).foldr
        (actionCombine (M := emptySSet.{u}) (fun _ z ↦ z.elim)) (Sum.inl (eOne d))
    rw [hsum (α.1.1.2 j)]
    have hmap : (α.1.1.2 j).map y.1 = (α.1.1.2 j).map
        (fun i ↦ if X.isModule i then Sum.inr (Sum.elim id id (y.1 i))
          else Sum.inl (Sum.elim id id (y.1 i))) :=
      List.map_congr_left (fun i _ ↦ hy i)
    rw [hmap]
    cases hj : Y.isModule j with
    | false =>
      have hall : ∀ i ∈ α.1.1.2 j, X.isModule i = false := by
        intro i hi
        cases hx : X.isModule i with
        | false => rfl
        | true =>
          exact absurd ((α.2.1 i j hx ((α.1.2.2 j i).1 hi)).symm.trans hj) (by decide)
      rw [foldr_actOnFun_all_false (α.1.1.2 j) hall]; rfl
    | true =>
      obtain ⟨es, m0, hα, hes, hm0⟩ := α.2.2 j hj
      rw [hα, foldr_actOnFun_append_mod es m0 hes hm0]; rfl

/-- Strict natural isomorphism `lmToAssoc ⋙ FEnd C ≅ FFun C C` exhibiting `Fun(C, C)` as a left
module over itself. -/
def endToFunNat (C : SSet.{u}) : lmToAssoc ⋙ FEnd C ≅ FFun C C where
  hom := endToFunHom C
  inv := endToFunInv C
  hom_inv_id := by
    apply NatTrans.ext; funext X; apply NatTrans.ext; funext d
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
    change (Sum.inl (Sum.elim id id (if X.isModule i then (Sum.inr (getLeft (x.1 i) (x.2 i)) :
        ((ihom C).obj C).obj d ⊕ ((ihom C).obj C).obj d) else Sum.inl (getLeft (x.1 i) (x.2 i)))) :
      ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) = x.1 i
    have hu : ∀ (u : ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) (hu : u.isRight = false) (b : Bool),
        (Sum.inl (Sum.elim id id (if b then (Sum.inr (getLeft u hu) :
            ((ihom C).obj C).obj d ⊕ ((ihom C).obj C).obj d) else Sum.inl (getLeft u hu))) :
          ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) = u := by
      rintro (f | e) hu b
      · cases b <;> rfl
      · exact e.elim
    exact hu (x.1 i) (x.2 i) (X.isModule i)
  inv_hom_id := by
    apply NatTrans.ext; funext X; apply NatTrans.ext; funext d
    apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext; funext i
    have h2 := y.2 i
    change (if X.isModule i then Sum.inr (Sum.elim id id (y.1 i))
      else Sum.inl (Sum.elim id id (y.1 i))) = y.1 i
    cases h : y.1 i with
    | inl f => rw [h] at h2; simp [← h2]
    | inr g => rw [h] at h2; simp [← h2]

/-- The nerve of `FiberOrderedOperators.toAssociativeOperators` is an isomorphism. -/
private theorem isIso_nerveMap_toAssociativeOperators :
    IsIso (nerveMap FiberOrderedOperators.toAssociativeOperators.{u}) := by
  refine Nerve.isIso_nerveMap FiberOrderedOperators.toAssociativeOperators ⟨?_, ?_⟩
  · intro a b h
    exact ULift.ext (congrArg (fun S : AssociativeOperators.{u} ↦ S.1.arity) h)
  · intro S
    refine ⟨⟨S.1.arity⟩, ?_⟩
    rcases S with ⟨⟨n⟩, f⟩
    exact Sigma.ext rfl (heq_of_eq (funext fun _ ↦ rfl))

/-- The forgetful functor `LM⊗ ⟶ Assoc⊗` is a map of ∞-operads. -/
theorem lmToAssoc_isOperadMap :
    HASpec.BarrBeck.isOperadMap lmMap.{u} assocMap.{u} (nerveMap lmToAssoc.{u}) := by
  have hcomp : nerveMap lmToAssoc.{u} ≫ assocMap = lmMap := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  refine ⟨hcomp, fun e he ↦ ?_⟩
  obtain ⟨⟨M, N, f, hf_eq, hf_in⟩, _⟩ := he
  refine ⟨⟨M, N, f, by rw [Category.assoc, hcomp]; exact hf_eq, hf_in⟩, ?_⟩
  let Φ : AssocObj.{u} ⥤ AssociativeOperators.{u} :=
    assocObjToFiberOrd ⋙ FiberOrderedOperators.toAssociativeOperators
  have hΦ_iso : IsIso (nerveMap Φ) := by
    have : IsIso (nerveMap assocObjToFiberOrd.{u}) := isIso_nerveMap_assocObjToFiberOrd
    have : IsIso (nerveMap FiberOrderedOperators.toAssociativeOperators.{u}) :=
      isIso_nerveMap_toAssociativeOperators
    have hEq : nerveMap Φ = nerveMap assocObjToFiberOrd ≫
        nerveMap FiberOrderedOperators.toAssociativeOperators := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
    rw [hEq]; infer_instance
  have hΦ_proj : nerveMap Φ ≫ nerveMap AssociativeOperators.projection = assocMap := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  let eA : (Δ[1] : SSet.{u}) ⟶ Assoc := e ≫ nerveMap lmToAssoc
  let arr := ComposableArrows.arrowEquiv (SSet.yonedaEquiv eA)
  have heA : eA = nerveEdge arr.hom := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv eA = ComposableArrows.arrowEquiv.symm arr
    exact (Equiv.symm_apply_apply _ _).symm
  have hInert : FinitePointed.IsInert (AssociativeOperators.projection.map (Φ.map arr.hom)) := by
    have hImg : AssociativeOperators.projection.map (Φ.map arr.hom) = assocForget.map arr.hom := rfl
    rw [hImg]
    have hedge : nerveEdge (assocForget.map arr.hom) = nerveEdge f := by
      have h1 : nerveEdge arr.hom ≫ assocMap = nerveEdge (assocForget.map arr.hom) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp]
        exact nerveMap_app_mk₁ assocForget arr.hom
      rw [← h1, ← heA]
      change (e ≫ nerveMap lmToAssoc) ≫ assocMap = nerveEdge f
      rw [Category.assoc, hcomp]; exact hf_eq
    have hArr : Arrow.mk (assocForget.map arr.hom) = Arrow.mk f :=
      ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective hedge)
    have hIn : ∀ {A B : FinitePointed.{u}} (g : A ⟶ B),
        Arrow.mk g = Arrow.mk f → FinitePointed.IsInert g := by
      rintro A B g h; cases h; exact hf_in
    exact hIn _ hArr
  have := AssociativeOperators.isStronglyCocartesian_of_isInert (Φ.map arr.hom) hInert
  have hCoc := Quasicategory.isCocartesianEdge_nerveMap AssociativeOperators.projection
    (Φ.map arr.hom)
  have hEdgeEq : SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (Φ.map arr.hom)) =
      eA ≫ nerveMap Φ := by
    rw [heA]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply]
    exact (nerveMap_app_mk₁ Φ arr.hom).symm
  rw [hEdgeEq] at hCoc
  have hpb : IsPullback (nerveMap Φ) assocMap
      (nerveMap AssociativeOperators.projection) (𝟙 FinitePointed.nerve.{u}) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hΦ_proj]⟩
  exact isCocartesianEdge_of_isPullback hpb eA hCoc

/-- The objects `⟨0⟩` and `⟨1⟩` in `AssocObj`. -/
abbrev obj0 : AssocObj.{u} := ⟨FinitePointed.obj 0⟩
abbrev obj1 : AssocObj.{u} := ⟨FinitePointed.obj 1⟩

/-- The unique active unit morphism `⟨0⟩ ⟶ ⟨1⟩` in `AssocObj`. -/
def assocUnitMor : obj0.{u} ⟶ obj1.{u} :=
  ⟨(⟨fun _ ↦ none, rfl⟩, fun _ ↦ []),
   ⟨fun _ ↦ List.nodup_nil, fun _ i ↦ i.down.elim0⟩⟩

/-- Projection from `(FEnd C).obj obj1` to `Fun(C, C)`. -/
def projEnd (C : SSet.{u}) : (FEnd C).obj obj1 ⟶ (ihom C).obj C where
  app _ := ↾fun x ↦ getLeft (x.1 ⟨0⟩) (x.2 ⟨0⟩)
  naturality d₁ d₂ θ := by
    apply ConcreteCategory.hom_ext; intro x
    have hu : ∀ (u : ((ihom C).obj C).obj d₁ ⊕ PEmpty.{u + 1}) (hu : u.isRight = false)
        (hu' : (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u).isRight = false),
        getLeft (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u) hu' =
          ((ihom C).obj C).map θ (getLeft u hu) := by
      rintro (f | e) hu hu'
      · rfl
      · exact e.elim
    exact hu (x.1 ⟨0⟩) (x.2 ⟨0⟩) _

/-- The `LM⊗`-section `LM ⟶ ActFun C C` induced by a monad `T ∈ Alg(End(C))`. -/
def freeModLift {C : SSet.{u}} (T : (AlgEnd C : SSet.{u}) _⦋0⦌) : LM.{u} ⟶ ActFun C C :=
  let t : Assoc.{u} ⟶ EndOp C := overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)
  (isPullback_relativeNerveReindex lmToAssoc.{u} (FEnd C)).lift
    (nerveMap lmToAssoc.{u} ≫ t) (𝟙 LM.{u})
    (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]) ≫
    relativeNerveMap (endToFunNat C).hom

theorem freeModLift_over {C : SSet.{u}} (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    freeModLift T ≫ ActFunProj C C = 𝟙 LM.{u} := by
  dsimp only [freeModLift]
  rw [Category.assoc, relativeNerveMap_projection]
  exact (isPullback_relativeNerveReindex lmToAssoc.{u} (FEnd C)).lift_snd _ _ _

theorem freeModLift_isOperadMap {C : SSet.{u}} [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    HASpec.BarrBeck.isOperadMap lmMap.{u} (ActFunProj C C ≫ lmMap.{u}) (freeModLift T) := by
  refine ⟨by rw [← Category.assoc, freeModLift_over, Category.id_comp], fun e he ↦ ?_⟩
  have hT : HASpec.BarrBeck.isOperadMap (𝟙 Assoc.{u} ≫ assocMap.{u}) (EndProj C ≫ assocMap.{u})
      (overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) :=
    (mem_fullSubcategory_obj_zero _ _).1 T.2
  rw [Category.id_comp] at hT
  have hInertA : HASpec.BarrBeck.inertEdge assocMap.{u} (e ≫ nerveMap lmToAssoc.{u}) :=
    lmToAssoc_isOperadMap.2 e he
  have hTe : HASpec.BarrBeck.inertEdge (EndProj C ≫ assocMap.{u})
      ((e ≫ nerveMap lmToAssoc.{u}) ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) :=
    hT.2 _ hInertA
  have hEndInner : InnerFibration (EndProj C) :=
    RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fEnd C)
  have hFunInner : InnerFibration (ActFunProj C C) :=
    RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fFun C C)
  have hProjEnd : ((e ≫ nerveMap lmToAssoc.{u}) ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫
      EndProj C = e ≫ nerveMap lmToAssoc.{u} := by
    rw [Category.assoc, overMap_over, Category.comp_id]
  have hCocEnd : IsCocartesianEdge (EndProj C)
      ((e ≫ nerveMap lmToAssoc.{u}) ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) :=
    (isCocartesianEdge_comp_iff_of_image (EndProj C) assocMap.{u} _
      (by rw [hProjEnd]; exact hInertA.2)).1 hTe.2
  let reindLift := (isPullback_relativeNerveReindex lmToAssoc.{u} (FEnd C)).lift
    (nerveMap lmToAssoc.{u} ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) (𝟙 LM.{u})
    (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp])
  have hCocReind : IsCocartesianEdge (relativeNerveProjection (lmToAssoc ⋙ FEnd C))
      (e ≫ reindLift) := by
    rw [isCocartesianEdge_relativeNerveReindex lmToAssoc (quasicategory_fEnd C)]
    rw [Category.assoc]
    have hfst : reindLift ≫ relativeNerveReindex lmToAssoc.{u} (FEnd C) =
        nerveMap lmToAssoc.{u} ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T) :=
      (isPullback_relativeNerveReindex lmToAssoc.{u} (FEnd C)).lift_fst _ _ _
    rw [hfst, ← Category.assoc]
    exact hCocEnd
  have hCocFun : IsCocartesianEdge (ActFunProj C C) (e ≫ freeModLift T) := by
    dsimp only [freeModLift]
    rw [← Category.assoc]
    exact isCocartesianEdge_relativeNerveMap (fun X ↦ quasicategory_fEnd C (lmToAssoc.obj X))
      (quasicategory_fFun C C) (endToFunNat C).hom (e ≫ reindLift) hCocReind
  have hImg : (e ≫ freeModLift T) ≫ ActFunProj C C = e := by
    rw [Category.assoc, freeModLift_over, Category.comp_id]
  refine ⟨?_, ?_⟩
  · obtain ⟨M, N, f, hf_eq, hf_in⟩ := he.1
    exact ⟨M, N, f, by rw [← Category.assoc, hImg]; exact hf_eq, hf_in⟩
  · exact (isCocartesianEdge_comp_iff_of_image (ActFunProj C C) lmMap.{u} (e ≫ freeModLift T)
      (by rw [hImg]; exact he.2)).2 hCocFun

/-- The raw vertex of `LModFun C C` corresponding to `freeModLift T`. -/
def freeModFunRaw {C : SSet.{u}} [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (LModFun C C : SSet.{u}) _⦋0⦌ :=
  let v : (FunOver (𝟙 LM.{u}) (ActFunProj C C)) _⦋0⦌ :=
    SSet.yonedaEquiv
      ((sectionSpaceHomEquiv (ActFunProj C C) (𝟙 LM.{u}) Δ[0]).symm
        ⟨fst LM.{u} Δ[0] ≫ freeModLift T, by
          rw [Category.assoc, freeModLift_over, Category.comp_id]⟩)
  have hv : overMap v = freeModLift T := by
    unfold overMap
    dsimp only [v]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.id_comp]
  ⟨v, (mem_fullSubcategory_obj_zero _ _).2 (by
    change HASpec.BarrBeck.isOperadMap (𝟙 LM.{u} ≫ lmMap.{u}) (ActFunProj C C ≫ lmMap.{u})
      (overMap v)
    rw [Category.id_comp, hv]
    exact freeModLift_isOperadMap T)⟩

theorem overMap_freeModFunRaw {C : SSet.{u}} [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    overMap ((LModFun C C).ι.app (op ⦋0⦌) (freeModFunRaw T)) = freeModLift T := by
  unfold overMap
  dsimp only [freeModFunRaw]
  change lift (𝟙 LM.{u}) (stdSimplex.isTerminalObj₀.from LM.{u}) ≫
      (sectionSpaceHomEquiv (ActFunProj C C) (𝟙 LM.{u}) Δ[0]
        (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val = freeModLift T
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst, Category.id_comp]

theorem restrictFun_freeModFunRaw {C : SSet.{u}} [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (restrictFun C C).app (op ⦋0⦌) (freeModFunRaw T) = (AlgEnd C).ι.app (op ⦋0⦌) T := by
  apply SSet.yonedaEquiv.symm.injective
  apply (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) Δ[0]).injective
  apply Subtype.ext
  have hL : SSet.yonedaEquiv.symm ((restrictFun C C).app (op ⦋0⦌) (freeModFunRaw T)) =
      SSet.yonedaEquiv.symm (freeModFunRaw T) ≫ restrictFun C C := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hL]
  erw [sectionSpaceHomEquiv_comp_parameter]
  dsimp only [restrictFun, restrictToEnd]
  erw [Equiv.apply_symm_apply (overMappingSpaceHomEquiv (Over.mk (𝟙 Assoc.{u}))
    (Over.mk (EndProj C)) (LModFun C C : SSet.{u}))]
  have hfam : (Assoc ◁ SSet.yonedaEquiv.symm (freeModFunRaw T)) ≫
      ((assocIncl ▷ (LModFun C C : SSet.{u})) ≫
        (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk (ActFunProj C C))
          (LModFun C C : SSet.{u}) (LModFun C C).ι).val) =
      fst Assoc Δ[0] ≫ assocIncl ≫ freeModLift T := by
    rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc]
    have hcomp : (LM ◁ SSet.yonedaEquiv.symm (freeModFunRaw T)) ≫
        (sectionSpaceHomEquiv (ActFunProj C C) (𝟙 LM.{u}) (LModFun C C : SSet.{u})
          (LModFun C C).ι).val =
        fst LM Δ[0] ≫ freeModLift T := by
      rw [← sectionSpaceHomEquiv_comp_parameter]
      have h1 : SSet.yonedaEquiv.symm (freeModFunRaw T) ≫ (LModFun C C).ι =
          SSet.yonedaEquiv.symm ((LModFun C C).ι.app (op ⦋0⦌) (freeModFunRaw T)) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [h1, ← fst_comp_overMap, overMap_freeModFunRaw]
    erw [hcomp]
    rw [whiskerRight_fst_assoc]
  rw [← Category.assoc]
  have hreind : ∀ w, (Assoc ◁ SSet.yonedaEquiv.symm (freeModFunRaw T)) ≫
      (isPullback_relativeNerveReindex assocToLM (FFun C C)).lift
        (assocIncl ▷ (LModFun C C : SSet.{u}) ≫
          (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk (ActFunProj C C))
            (LModFun C C : SSet.{u}) (LModFun C C).ι).val)
        (fst Assoc (LModFun C C : SSet.{u})) w =
      (isPullback_relativeNerveReindex assocToLM (FFun C C)).lift
        (fst Assoc Δ[0] ≫ assocIncl ≫ freeModLift T) (fst Assoc Δ[0])
        (by rw [Category.assoc, Category.assoc, freeModLift_over, Category.comp_id]; rfl) := by
    intro w
    apply (isPullback_relativeNerveReindex assocToLM (FFun C C)).hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst]
      exact hfam
    · rw [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd, whiskerLeft_fst]
  erw [hreind]
  have hR := (fst_comp_overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)).symm
  erw [hR]
  let t : Assoc.{u} ⟶ EndOp C := overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let ηAssoc : FEnd C ⟶ assocToLM ⋙ FFun C C :=
    { app := fun A ↦ (endToFunNat C).hom.app (assocToLM.obj A)
      naturality := fun _ _ f ↦ (endToFunNat C).hom.naturality (assocToLM.map f) }
  let rAssoc : EndOp C ⟶ relativeNerve (lmToAssoc ⋙ FEnd C) :=
    relativeNerveReindex assocToLM (lmToAssoc ⋙ FEnd C)
  have hbase : assocIncl.{u} ≫ freeModLift T =
      t ≫ relativeNerveMap ηAssoc ≫
        relativeNerveReindex assocToLM (FFun C C) := by
    dsimp only [freeModLift]
    rw [← Category.assoc]
    have hpb : assocIncl.{u} ≫
        (isPullback_relativeNerveReindex lmToAssoc (FEnd C)).lift
          (nerveMap lmToAssoc ≫ t) (𝟙 LM.{u})
          (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]) =
        t ≫ rAssoc := by
      apply (isPullback_relativeNerveReindex lmToAssoc (FEnd C)).hom_ext
      · rw [Category.assoc, IsPullback.lift_fst, Category.assoc]
        have hcomp : rAssoc ≫ relativeNerveReindex lmToAssoc (FEnd C) = 𝟙 (EndOp C) := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
          exact RelativeNerve.Simplex.ext_value rfl fun _ ↦ HEq.rfl
        rw [hcomp, Category.comp_id, ← Category.assoc]
        have hid : assocIncl.{u} ≫ nerveMap lmToAssoc.{u} = 𝟙 Assoc.{u} := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
        rw [hid, Category.id_comp]
      · rw [Category.assoc, IsPullback.lift_snd, Category.comp_id, Category.assoc]
        have hproj : rAssoc ≫ relativeNerveProjection (lmToAssoc ⋙ FEnd C) =
            EndProj C ≫ assocIncl.{u} := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
        rw [hproj, ← Category.assoc, overMap_over, Category.id_comp]
    rw [hpb, Category.assoc]
    congr 1
  have hlift : (isPullback_relativeNerveReindex assocToLM (FFun C C)).lift
      (fst Assoc Δ[0] ≫ assocIncl ≫ freeModLift T) (fst Assoc Δ[0])
      (by rw [Category.assoc, Category.assoc, freeModLift_over, Category.comp_id]; rfl) =
      fst Assoc Δ[0] ≫ t ≫ relativeNerveMap ηAssoc := by
    apply (isPullback_relativeNerveReindex assocToLM (FFun C C)).hom_ext
    · rw [IsPullback.lift_fst, hbase, Category.assoc, Category.assoc]
    · rw [IsPullback.lift_snd, Category.assoc, Category.assoc, relativeNerveMap_projection,
        overMap_over, Category.comp_id]
  rw [hlift, Category.assoc, Category.assoc]
  congr 1
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  apply SSet.hom_ext; intro e; apply ConcreteCategory.hom_ext; intro k
  apply Subtype.ext; funext i
  have hu : ∀ (u : ((ihom C).obj C).obj e ⊕ PEmpty.{u + 1}) (hu : u.isRight = false),
      (Sum.inl (getLeft (Sum.inl (getLeft u hu) :
          ((ihom C).obj C).obj e ⊕ ((ihom C).obj C).obj e) rfl) :
        ((ihom C).obj C).obj e ⊕ PEmpty.{u + 1}) = u := by
    rintro (f | e') hu
    · rfl
    · exact e'.elim
  exact hu ((t.app d s |>.value j).app e k |>.1 i) ((t.app d s |>.value j).app e k |>.2 i)

/-- The canonical free `T`-module vertex in `LModFunOfMonad C C T`. -/
def freeModFunVertex {C : SSet.{u}} [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (LModFunOfMonad C C T) _⦋0⦌ :=
  SSet.yonedaEquiv
    (pullback.lift (SSet.yonedaEquiv.symm (freeModFunRaw T)) (𝟙 (Δ[0] : SSet.{u})) (by
      rw [Category.id_comp]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, restrictFun_freeModFunRaw,
        SSet.yonedaEquiv_const]))

theorem fst_freeModFunVertex {C : SSet.{u}} [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (pullback.fst (restrictFun C C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app (op ⦋0⦌)
        (freeModFunVertex T) = freeModFunRaw T := by
  dsimp only [freeModFunVertex]
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- The free `T`-module functor `F'' : C ⟶ LModObjOfMonad C T`. -/
def freeModObj (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    C ⟶ LModObjOfMonad C T :=
  inducedModFunctor (freeModFunVertex T)

/-- The underlying endofunctor vertex `T₀ ∈ Fun(C, C)₀` of a monad `T ∈ Alg(End(C))`. -/
def monadEndoVertex (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    ((ihom C).obj C) _⦋0⦌ :=
  let t : Assoc.{u} ⟶ EndOp C := overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let lift1 : (Δ[0] : SSet.{u}) ⟶ (FEnd C).obj obj1 :=
    (isPullback_relativeNerveFiber (FEnd C) obj1).lift
      (SSet.const (nerveEquiv.symm obj1) ≫ t) (𝟙 Δ[0])
      (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp])
  (projEnd C).app (op ⦋0⦌) (SSet.yonedaEquiv lift1)

theorem forgetFun_freeModFunRaw {C : SSet.{u}} [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (forgetFun C C).app (op ⦋0⦌) (freeModFunRaw T) = monadEndoVertex C T := by
  let ptM : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
  let pt1 : (Δ[0] : SSet.{u}) ⟶ Assoc := SSet.const (nerveEquiv.symm obj1)
  let t : Assoc.{u} ⟶ EndOp C := overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let e0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  let lift1 : (Δ[0] : SSet.{u}) ⟶ (lmToAssoc ⋙ FEnd C).obj objM :=
    (isPullback_relativeNerveFiber (FEnd C) obj1).lift (pt1 ≫ t) (𝟙 Δ[0])
      (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp])
  let fam : LM ⊗ (LModFun C C : SSet.{u}) ⟶ ActFun C C :=
    (sectionSpaceHomEquiv (ActFunProj C C) (𝟙 LM.{u}) (LModFun C C : SSet.{u}) (LModFun C C).ι).val
  let liftM : (LModFun C C : SSet.{u}) ⟶ (FFun C C).obj objM :=
    (isPullback_relativeNerveFiber (FFun C C) objM).lift
      ((λ_ (LModFun C C : SSet.{u})).inv ≫ (e0.inv ▷ _) ≫ (ptM ▷ _) ≫ fam)
      (stdSimplex.isTerminalObj₀.from _)
      (by
        have hfam : fam ≫ ActFunProj C C = fst LM _ := by
          simpa using (sectionSpaceHomEquiv (ActFunProj C C) (𝟙 LM.{u}) (LModFun C C : SSet.{u})
            (LModFun C C).ι).property
        rw [Category.assoc, Category.assoc, Category.assoc, hfam]
        simp only [← Category.assoc, whiskerRight_fst]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _; rfl)
  have hfib : SSet.yonedaEquiv.symm (freeModFunRaw T) ≫ liftM =
      lift1 ≫ (endToFunNat C).hom.app objM := by
    apply (isPullback_relativeNerveFiber (FFun C C) objM).hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, ← Category.assoc _ (λ_ _).inv,
        leftUnitor_inv_naturality, Category.assoc, ← Category.assoc _ (e0.inv ▷ _),
        MonoidalCategory.whisker_exchange, Category.assoc, ← Category.assoc _ (ptM ▷ _),
        MonoidalCategory.whisker_exchange, Category.assoc,
        ← sectionSpaceHomEquiv_comp_parameter]
      have h1 : SSet.yonedaEquiv.symm (freeModFunRaw T) ≫ (LModFun C C).ι =
          SSet.yonedaEquiv.symm ((LModFun C C).ι.app (op ⦋0⦌) (freeModFunRaw T)) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [h1, ← fst_comp_overMap, overMap_freeModFunRaw]
      have hterm : ((λ_ (Δ[0] : SSet.{u})).inv ≫ fst (𝟙_ SSet.{u}) Δ[0]) ≫ e0.inv = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← Category.assoc, ← Category.assoc,
        ← Category.assoc, hterm, Category.id_comp]
      have hnat : (endToFunNat C).hom.app objM ≫ relativeNerveFiberInclusion (FFun C C) objM =
          relativeNerveFiberInclusion (lmToAssoc ⋙ FEnd C) objM ≫
            relativeNerveMap (endToFunNat C).hom := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
        change stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
            SSet.yonedaEquiv.symm (((endToFunNat C).hom.app objM).app d x) =
          (stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
            SSet.yonedaEquiv.symm x) ≫ (endToFunNat C).hom.app objM
        rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
      rw [Category.assoc, hnat]
      dsimp only [freeModLift]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply (isPullback_relativeNerveReindex lmToAssoc (FEnd C)).hom_ext
      · rw [Category.assoc, IsPullback.lift_fst, Category.assoc]
        have hre : relativeNerveFiberInclusion (lmToAssoc ⋙ FEnd C) objM ≫
            relativeNerveReindex lmToAssoc (FEnd C) =
            relativeNerveFiberInclusion (FEnd C) obj1 := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
          exact RelativeNerve.Simplex.ext_value rfl fun _ ↦ HEq.rfl
        erw [hre, IsPullback.lift_fst, ← Category.assoc]
      · rw [Category.assoc, IsPullback.lift_snd, Category.comp_id, Category.assoc]
        have hproj : relativeNerveFiberInclusion (lmToAssoc ⋙ FEnd C) objM ≫
            relativeNerveProjection (lmToAssoc ⋙ FEnd C) =
            stdSimplex.isTerminalObj₀.from _ ≫ ptM := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
        rw [hproj, ← Category.assoc]
        exact (congrArg (· ≫ ptM)
          (stdSimplex.isTerminalObj₀.hom_ext
            (lift1 ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]))).trans (Category.id_comp _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have happ := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ (FFun C C).obj objM ↦
    (projM (@actOnFun C C) (@actOnFun_one C C) (@actOnFun_mul C C) (@actOnFun_nat C C)).app
      (op ⦋0⦌) (SSet.yonedaEquiv f)) hfib
  have hLHS : (forgetFun C C).app (op ⦋0⦌) (freeModFunRaw T) =
      (projM (@actOnFun C C) (@actOnFun_one C C) (@actOnFun_mul C C) (@actOnFun_nat C C)).app
        (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (freeModFunRaw T) ≫ liftM)) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
  rw [hLHS, happ, SSet.yonedaEquiv_comp]
  change getLeft ((SSet.yonedaEquiv lift1).1 ⟨(0 : Fin 1)⟩)
      ((SSet.yonedaEquiv lift1).2 ⟨(0 : Fin 1)⟩) = monadEndoVertex C T
  rfl

theorem freeModObj_comp_forgetModObj (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    freeModObj C T ≫ forgetModObj C T =
      (SSet.functionSpaceVertexEquiv C C).symm (monadEndoVertex C T) := by
  dsimp only [freeModObj]
  rw [inducedModFunctor_comp_forgetModObj (freeModFunVertex T)
    (isInducedModFunctor_inducedModFunctor _), fst_freeModFunVertex, forgetFun_freeModFunRaw]

theorem freeModUnitBaseEq (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (SSet.yonedaEquiv (nerveEdge assocUnitMor ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T))).base =
      ComposableArrows.mk₁ assocUnitMor := by
  have hproj : (nerveEdge assocUnitMor ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ EndProj C =
      nerveEdge assocUnitMor := by
    rw [Category.assoc, overMap_over, Category.comp_id]
  exact (congrArg SSet.yonedaEquiv hproj).trans (Equiv.apply_symm_apply _ _)

/-- The edge `id_C ⟶ T₀` in `Fun(C, C)` obtained by evaluating `T` on the unit morphism
`assocUnitMor : ⟨0⟩ ⟶ ⟨1⟩`. -/
def freeModUnitEdge (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ (ihom C).obj C :=
  let e := nerveEdge assocUnitMor ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let h1 : (SSet.yonedaEquiv e).base.obj 1 = obj1 :=
    congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 1) (freeModUnitBaseEq C T)
  (SSet.yonedaEquiv e).value 1 ≫ eqToHom (congrArg (FEnd C).obj h1) ≫ projEnd C

theorem freeModUnitEdge_zero (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    stdSimplex.δ 1 ≫ freeModUnitEdge C T = SSet.const (eOne (op ⦋0⦌)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  dsimp only [freeModUnitEdge]
  let e := nerveEdge assocUnitMor ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)
  have hBaseEq : (SSet.yonedaEquiv e).base = ComposableArrows.mk₁ assocUnitMor :=
    freeModUnitBaseEq C T
  have h0 : stdSimplex.δ 1 ≫ (SSet.yonedaEquiv e).value 1 =
      (SSet.yonedaEquiv e).value 0 ≫
        (FEnd C).map ((SSet.yonedaEquiv e).base.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) := by
    have hcomp := (SSet.yonedaEquiv e).compatible (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have hpre : stdSimplex.map (RelativeNerve.prefixInclusion
        (show (0 : Fin 2).val ≤ (1 : Fin 2).val by decide)) = stdSimplex.δ 1 := by
      congr 1; apply SimplexCategory.Hom.ext; ext x; fin_cases x; rfl
    rw [hpre] at hcomp
    exact hcomp
  rw [← Category.assoc, h0]
  have hy1 : SSet.yonedaEquiv (((SSet.yonedaEquiv e).value 0 ≫
        (FEnd C).map ((SSet.yonedaEquiv e).base.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))) ≫
        eqToHom (congrArg (FEnd C).obj
          (congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 1) (freeModUnitBaseEq C T))) ≫
        projEnd C) =
      (projEnd C).app (op ⦋0⦌)
        ((eqToHom (congrArg (FEnd C).obj
          (congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 1) (freeModUnitBaseEq C T)))).app
          (op ⦋0⦌)
          (((FEnd C).map ((SSet.yonedaEquiv e).base.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))).app
            (op ⦋0⦌) (SSet.yonedaEquiv ((SSet.yonedaEquiv e).value 0)))) := by
    have ha := SSet.yonedaEquiv_comp
      ((SSet.yonedaEquiv e).value 0 ≫
        (FEnd C).map ((SSet.yonedaEquiv e).base.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))))
      (eqToHom (congrArg (FEnd C).obj
        (congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 1) (freeModUnitBaseEq C T))) ≫
        projEnd C)
    have hb := SSet.yonedaEquiv_comp ((SSet.yonedaEquiv e).value 0)
      ((FEnd C).map ((SSet.yonedaEquiv e).base.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))))
    exact ha.trans (by rw [hb]; rfl)
  rw [hy1]
  have hval : ∀ {A B : AssocObj.{u}} (f : A ⟶ B) (hA : A = obj0) (hB : B = obj1)
      (hf : HEq f assocUnitMor) (x : ((FEnd C).obj A) _⦋0⦌),
      (projEnd C).app (op ⦋0⦌) ((eqToHom (congrArg (FEnd C).obj hB)).app (op ⦋0⦌)
        (((FEnd C).map f).app (op ⦋0⦌) x)) = eOne (op ⦋0⦌) := by
    rintro A B f rfl rfl hf x
    obtain rfl : f = assocUnitMor := eq_of_heq hf
    rfl
  exact hval _ (congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 0) hBaseEq)
    (congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 1) hBaseEq)
    (by
      have hmap : HEq ((SSet.yonedaEquiv e).base.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
          ((ComposableArrows.mk₁ assocUnitMor).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) := by
        rw [hBaseEq]
      exact hmap)
    (SSet.yonedaEquiv ((SSet.yonedaEquiv e).value 0))

theorem freeModUnitEdge_one (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    stdSimplex.δ 0 ≫ freeModUnitEdge C T = SSet.const (monadEndoVertex C T) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  dsimp only [freeModUnitEdge, monadEndoVertex]
  let t : Assoc.{u} ⟶ EndOp C := overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let e : (Δ[1] : SSet.{u}) ⟶ EndOp C := nerveEdge assocUnitMor ≫ t
  let h1 : (SSet.yonedaEquiv e).base.obj 1 = obj1 :=
    congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 1) (freeModUnitBaseEq C T)
  let lift1 : (Δ[0] : SSet.{u}) ⟶ (FEnd C).obj obj1 :=
    (isPullback_relativeNerveFiber (FEnd C) obj1).lift
      (SSet.const (nerveEquiv.symm obj1) ≫ t) (𝟙 Δ[0])
      (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp])
  rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
  congr 1
  suffices hEq : stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫
      eqToHom (congrArg (FEnd C).obj h1) = lift1 by
    rw [Category.assoc, hEq]
  apply (isPullback_relativeNerveFiber (FEnd C) obj1).hom_ext
  · rw [IsPullback.lift_fst]
    have hδ0 : stdSimplex.δ 0 ≫ nerveEdge assocUnitMor = SSet.const (nerveEquiv.symm obj1) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      erw [SSet.yonedaEquiv_const]
      exact ComposableArrows.ext₀ rfl
    rw [← hδ0, Category.assoc]
    change (stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫ eqToHom (congrArg (FEnd C).obj h1)) ≫
        relativeNerveFiberInclusion (FEnd C) obj1 = stdSimplex.δ 0 ≫ e
    apply SSet.yonedaEquiv.injective
    have hbase : (SSet.yonedaEquiv ((stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫
          eqToHom (congrArg (FEnd C).obj h1)) ≫
          relativeNerveFiberInclusion (FEnd C) obj1)).base =
        (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e)).base := by
      have hproj : (stdSimplex.δ 0 ≫ e) ≫ EndProj C = SSet.const (nerveEquiv.symm obj1) := by
        rw [Category.assoc]
        have he : e ≫ EndProj C = nerveEdge assocUnitMor := by
          dsimp only [e]; rw [Category.assoc, overMap_over, Category.comp_id]
        rw [he, hδ0]
      have hR := (congrArg SSet.yonedaEquiv hproj).trans (SSet.yonedaEquiv_const _)
      exact hR.symm
    refine RelativeNerve.Simplex.ext_value hbase fun j ↦ ?_
    have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
    subst hj
    have hL : HEq ((SSet.yonedaEquiv ((stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫
          eqToHom (congrArg (FEnd C).obj h1)) ≫
          relativeNerveFiberInclusion (FEnd C) obj1)).value 0)
        (stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫ eqToHom (congrArg (FEnd C).obj h1)) := by
      have h1' : SSet.yonedaEquiv ((stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫
            eqToHom (congrArg (FEnd C).obj h1)) ≫
            relativeNerveFiberInclusion (FEnd C) obj1) =
          (relativeNerveFiberInclusion (FEnd C) obj1).app (op ⦋0⦌)
            (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫
              eqToHom (congrArg (FEnd C).obj h1))) :=
        SSet.yonedaEquiv_comp _ _
      have h1'' : HEq ((SSet.yonedaEquiv ((stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫
            eqToHom (congrArg (FEnd C).obj h1)) ≫
            relativeNerveFiberInclusion (FEnd C) obj1)).value 0)
          (((relativeNerveFiberInclusion (FEnd C) obj1).app (op ⦋0⦌)
            (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫
              eqToHom (congrArg (FEnd C).obj h1)))).value 0) := by
        rw [h1']
      refine h1''.trans (heq_of_eq ?_)
      change stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_refl 0)) ≫
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
      rw [Equiv.symm_apply_apply]
      have hpre : RelativeNerve.prefixInclusion (Nat.le_refl 0) = 𝟙 ⦋0⦌ := by
        apply SimplexCategory.Hom.ext; ext x
        exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      erw [hpre, CategoryTheory.Functor.map_id stdSimplex ⦋0⦌, Category.id_comp]
    have hsim : SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e) =
        (EndOp C).map (SimplexCategory.δ (n := 0) 0).op (SSet.yonedaEquiv e) :=
      (SSet.yonedaEquiv_naturality (SimplexCategory.δ (n := 0) 0) e).symm
    have hR : HEq ((SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e)).value 0)
        (stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1) := by
      have hpr : RelativeNerve.prefixRestriction (SimplexCategory.δ (n := 0) 0) 0 =
          SimplexCategory.δ (n := 0) 0 := by
        apply SimplexCategory.Hom.ext; ext x; fin_cases x; rfl
      have hEq : HEq ((SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e)).value 0)
          (((EndOp C).map (SimplexCategory.δ (n := 0) 0).op (SSet.yonedaEquiv e)).value 0) := by
        rw [hsim]
      refine hEq.trans ?_
      change HEq (stdSimplex.map (RelativeNerve.prefixRestriction (SimplexCategory.δ (n := 0) 0) 0) ≫
          (SSet.yonedaEquiv e).value 1) _
      rw [hpr]
      exact HEq.rfl
    have hheq : ∀ {X Y : AssocObj.{u}} (hXY : X = Y) (g : (Δ[0] : SSet.{u}) ⟶ (FEnd C).obj X),
        HEq (g ≫ eqToHom (congrArg (FEnd C).obj hXY)) g := by
      rintro X _ rfl g
      rw [eqToHom_refl, Category.comp_id]
    refine hL.trans ?_
    rw [← Category.assoc]
    exact (hheq h1 (stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1)).trans hR.symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Helper identifying `ι₀` and `ι₁` on `uncurry e` with the two endpoints of an edge `e`
in `Fun(C, C)`. -/
theorem functionSpaceVertexEquiv_symm_eOne (C : SSet.{u}) :
    (SSet.functionSpaceVertexEquiv C C).symm (eOne (C := C) (op ⦋0⦌)) = 𝟙 C := by
  let R : (Δ[0] : SSet.{u}) ⊗ C ⟶ C :=
    (β_ (Δ[0] : SSet.{u}) C).hom ≫ uncurry (SSet.yonedaEquiv.symm (eOne (C := C) (op ⦋0⦌)))
  have htr : HigherAlgebra.Limits.transpose R = SSet.yonedaEquiv.symm (eOne (C := C) (op ⦋0⦌)) := by
    rw [HigherAlgebra.Limits.transpose, SymmetricCategory.symmetry_assoc, curry_uncurry]
  have hval := HigherAlgebra.Limits.functionSpaceVertexEquiv_symm_transpose_app R
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  rw [htr] at hval
  have happ : (SSet.yonedaEquiv.symm (eOne (C := C) (op ⦋0⦌))).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = eOne (C := C) (op ⦋0⦌) := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  rw [happ] at hval
  rw [hval]
  dsimp only [HigherToposTheory.ColimitPreservingBifunctors.sliceRight, R, eOne]
  rw [Equiv.symm_apply_apply, uncurry_curry,
    CartesianMonoidalCategory.braiding_hom_fst, CartesianMonoidalCategory.lift_snd]

private theorem lift_uncurry_eq_functionSpaceVertexEquiv_symm {C D : SSet.{u}}
    (v : ((ihom D).obj C) _⦋0⦌) :
    lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D) ≫ uncurry (SSet.yonedaEquiv.symm v) =
      (SSet.functionSpaceVertexEquiv D C).symm v := by
  let R : (Δ[0] : SSet.{u}) ⊗ D ⟶ C :=
    (β_ (Δ[0] : SSet.{u}) D).hom ≫ uncurry (SSet.yonedaEquiv.symm v)
  have htr : HigherAlgebra.Limits.transpose R = SSet.yonedaEquiv.symm v := by
    rw [HigherAlgebra.Limits.transpose, SymmetricCategory.symmetry_assoc, curry_uncurry]
  have hval := HigherAlgebra.Limits.functionSpaceVertexEquiv_symm_transpose_app R
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  rw [htr] at hval
  have happ : (SSet.yonedaEquiv.symm v).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = v := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  rw [happ] at hval
  rw [hval]
  dsimp only [HigherToposTheory.ColimitPreservingBifunctors.sliceRight, R]
  rw [← Category.assoc]
  congr 1

/-- The unit transformation `η'' : 𝟙 C ⟶ F'' ≫ G''` of the free-forgetful adjunction on
`LModObjOfMonad C T`. -/
def freeModUnit (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    AdjunctionUnitTransformation (freeModObj C T) (forgetModObj C T) :=
  simplicialHomotopyOfCylinder (uncurry (freeModUnitEdge C T))
    (by
      have h0 : (ι₀ : C ⟶ C ⊗ Δ[1]) =
          lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫ (C ◁ stdSimplex.δ 1) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, whiskerLeft_snd]
          change SSet.const (stdSimplex.obj₀Equiv.symm 0) =
            stdSimplex.isTerminalObj₀.from C ≫ stdSimplex.δ 1
          rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from C)]
          congr 1
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective
          apply Fin.ext; rfl
      rw [h0, Category.assoc, ← uncurry_natural_left, freeModUnitEdge_zero]
      have hconst : (SSet.const (eOne (C := C) (op ⦋0⦌)) : (Δ[0] : SSet.{u}) ⟶ (ihom C).obj C) =
          SSet.yonedaEquiv.symm (eOne (C := C) (op ⦋0⦌)) := (SSet.yonedaEquiv_symm_zero _).symm
      rw [hconst, lift_uncurry_eq_functionSpaceVertexEquiv_symm, functionSpaceVertexEquiv_symm_eOne])
    (by
      have h1 : (ι₁ : C ⟶ C ⊗ Δ[1]) =
          lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫ (C ◁ stdSimplex.δ 0) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, whiskerLeft_snd]
          change SSet.const (stdSimplex.obj₀Equiv.symm 1) =
            stdSimplex.isTerminalObj₀.from C ≫ stdSimplex.δ 0
          rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from C)]
          congr 1
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective
          apply Fin.ext; rfl
      rw [h1, Category.assoc, ← uncurry_natural_left, freeModUnitEdge_one,
        freeModObj_comp_forgetModObj]
      have hconst : (SSet.const (monadEndoVertex C T) : (Δ[0] : SSet.{u}) ⟶ (ihom C).obj C) =
          SSet.yonedaEquiv.symm (monadEndoVertex C T) := (SSet.yonedaEquiv_symm_zero _).symm
      rw [hconst, lift_uncurry_eq_functionSpaceVertexEquiv_symm])

/-! ### Part 2: Strict bar operators (`cutPullback`, `barNegInfFunctor`, `barOp`, `barCollapse`) -/

/-- The right-adjoint cut pullback `f^*(c) = max { x | f(x) ≤ c }` for a morphism in `Δ_{-∞}`. -/
def cutPullback {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (hf : f 0 = 0)
    (c : Fin (m + 1)) : Fin (n + 1) :=
  (Finset.univ.filter fun x : Fin (n + 1) ↦ f x ≤ c).max'
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ 0, by rw [hf]; exact Fin.zero_le c⟩⟩

theorem le_cutPullback_iff {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (hf : f 0 = 0)
    (x : Fin (n + 1)) (c : Fin (m + 1)) :
    x ≤ cutPullback f hf c ↔ f x ≤ c := by
  constructor
  · intro h
    have hmem : cutPullback f hf c ∈ Finset.univ.filter (fun y : Fin (n + 1) ↦ f y ≤ c) :=
      Finset.max'_mem _ _
    exact le_trans (f.monotone h) (Finset.mem_filter.1 hmem).2
  · intro h
    exact Finset.le_max' _ x (Finset.mem_filter.2 ⟨Finset.mem_univ x, h⟩)

theorem cutPullback_monotone {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (hf : f 0 = 0) :
    Monotone (cutPullback f hf) := fun c₁ c₂ h ↦
  (le_cutPullback_iff f hf _ c₂).2 (le_trans ((le_cutPullback_iff f hf _ c₁).1 le_rfl) h)

theorem cutPullback_id {n : ℕ} (c : Fin (n + 1)) :
    cutPullback (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) rfl c = c :=
  le_antisymm ((le_cutPullback_iff OrderHom.id rfl _ c).1 le_rfl)
    ((le_cutPullback_iff OrderHom.id rfl c c).2 le_rfl)

theorem cutPullback_comp {n m k : ℕ}
    (f : Fin (n + 1) →o Fin (m + 1)) (hf : f 0 = 0)
    (g : Fin (m + 1) →o Fin (k + 1)) (hg : g 0 = 0) (c : Fin (k + 1)) :
    cutPullback (g.comp f) (by change g (f 0) = 0; rw [hf, hg]) c =
      cutPullback f hf (cutPullback g hg c) := by
  apply le_antisymm
  · rw [le_cutPullback_iff, le_cutPullback_iff]
    exact (le_cutPullback_iff (g.comp f) _ _ c).1 le_rfl
  · rw [le_cutPullback_iff]
    exact (le_cutPullback_iff g hg _ c).1 ((le_cutPullback_iff f hf _ _).1 le_rfl)

theorem cutPullback_last {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (hf : f 0 = 0) :
    cutPullback f hf (Fin.last m) = Fin.last n :=
  le_antisymm (Fin.le_last _) ((le_cutPullback_iff f hf (Fin.last n) (Fin.last m)).2 (Fin.le_last _))

theorem cutPullback_zero_of_pos {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (hf : f 0 = 0)
    (hpos : ∀ i : Fin n, f i.succ ≠ 0) :
    cutPullback f hf 0 = 0 := by
  have hle : f (cutPullback f hf 0) ≤ 0 := (le_cutPullback_iff f hf _ 0).1 le_rfl
  have h0 : f (cutPullback f hf 0) = 0 := le_antisymm hle (Fin.zero_le _)
  by_contra hne
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 hne
  exact hpos i (hi.symm ▸ h0)

/-- Filtering `List.finRange` along a composite with a monotone inner map flattens cleanly. -/
theorem filter_finRange_flatMap_monotone {n m k : ℕ}
    (u : Fin (k + 1) → Fin (m + 1)) (v : Fin (m + 1) → Fin (n + 1))
    (hu : Monotone u) (e : Fin (n + 1)) :
    ((List.finRange (m + 1)).filter (fun d ↦ decide (v d = e))).flatMap
      (fun d ↦ (List.finRange (k + 1)).filter (fun c ↦ decide (u c = d))) =
    (List.finRange (k + 1)).filter (fun c ↦ decide (v (u c) = e)) := by
  have hnodupL : (((List.finRange (m + 1)).filter (fun d ↦ decide (v d = e))).flatMap
      (fun d ↦ (List.finRange (k + 1)).filter (fun c ↦ decide (u c = d)))).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun d _ ↦ (List.nodup_finRange _).filter _, ?_⟩
    exact ((List.nodup_finRange _).filter _).imp fun {d₁ d₂} hne c hc₁ hc₂ ↦ by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hc₁ hc₂
      exact hne (hc₁.symm.trans hc₂)
  have hnodupR : ((List.finRange (k + 1)).filter (fun c ↦ decide (v (u c) = e))).Nodup :=
    (List.nodup_finRange _).filter _
  have hperm :
      (((List.finRange (m + 1)).filter (fun d ↦ decide (v d = e))).flatMap
        (fun d ↦ (List.finRange (k + 1)).filter (fun c ↦ decide (u c = d)))).Perm
      ((List.finRange (k + 1)).filter (fun c ↦ decide (v (u c) = e))) := by
    rw [List.perm_ext_iff_of_nodup hnodupL hnodupR]
    intro c
    simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨d, hd, hcd⟩ ↦ hcd ▸ hd, fun h ↦ ⟨u c, h, rfl⟩⟩
  have hpwR : ((List.finRange (k + 1)).filter (fun c ↦ decide (v (u c) = e))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hpwL : (((List.finRange (m + 1)).filter (fun d ↦ decide (v d = e))).flatMap
      (fun d ↦ (List.finRange (k + 1)).filter (fun c ↦ decide (u c = d)))).Pairwise (· < ·) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun d _ ↦ (List.pairwise_lt_finRange _).filter _, ?_⟩
    exact ((List.pairwise_lt_finRange _).filter _).imp fun {d₁ d₂} hlt c₁ hc₁ c₂ hc₂ ↦ by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hc₁ hc₂
      by_contra hge
      have hle : c₂ ≤ c₁ := not_lt.1 hge
      have hu_le : u c₂ ≤ u c₁ := hu hle
      rw [hc₁, hc₂] at hu_le
      exact not_lt.2 hu_le hlt
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd (lt_trans h1 h2) (lt_irrefl _)) hpwL hpwR

/-- Inclusion functor `Δ_+ ⥤ Δ_{-∞}` sending `[-1] ↦ ⟨0⟩` and `[n] ↦ ⟨n + 1⟩`. -/
def augToNegInf : AugmentedSimplexCategory ⥤ NegInfSimplexCategory where
  obj
    | .star => ⟨0⟩
    | .of n => ⟨n.len + 1⟩
  map {a b} f :=
    match a, b, f with
    | .star, _, _ => ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩, rfl⟩
    | .of _, .star, f => (WithInitial.false_of_to_star f).elim
    | .of _, .of _, f => NegInfSimplexCategory.inclusion.map (WithInitial.down f)
  map_id a := by
    cases a with
    | star =>
      apply Subtype.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
    | of n =>
      exact NegInfSimplexCategory.inclusion.map_id n
  map_comp {a b c} f g := by
    cases a with
    | star =>
      apply Subtype.ext; apply OrderHom.ext; funext i; fin_cases i
      change (0 : Fin _) = _
      exact (match b, c, g with
        | .star, _, _ => rfl
        | .of _, .star, g => (WithInitial.false_of_to_star g).elim
        | .of _, .of _, _ => rfl)
    | of n =>
      cases b with
      | star => exact (WithInitial.false_of_to_star f).elim
      | of m =>
        cases c with
        | star => exact (WithInitial.false_of_to_star g).elim
        | of k =>
          exact NegInfSimplexCategory.inclusion.map_comp (WithInitial.down f) (WithInitial.down g)

theorem augToNegInf_succ_ne_zero {a b : AugmentedSimplexCategory} (f : a ⟶ b)
    (i : Fin (augToNegInf.obj a).size) :
    (augToNegInf.map f).1 i.succ ≠ 0 := by
  cases a with
  | star => exact i.elim0
  | of n =>
    cases b with
    | star => exact (WithInitial.false_of_to_star f).elim
    | of m =>
      exact Fin.succ_ne_zero _

/-- Cyclic shift bijection `Fin (1 + k) ≃ Fin (k + 1)` putting `Fin.last k` at index `0` and
`q : Fin k` at index `q + 1`. -/
def barShiftEquiv (k : ℕ) : Fin (1 + k) ≃ Fin (k + 1) where
  toFun p :=
    if h : p.val = 0 then Fin.last k
    else ⟨p.val - 1, by omega⟩
  invFun c :=
    if h : c = Fin.last k then ⟨0, by omega⟩
    else ⟨c.val + 1, by have := c.isLt; have : c.val ≠ k := fun he ↦ h (Fin.ext he); omega⟩
  left_inv p := by
    by_cases h : p.val = 0
    · simp [h, Fin.ext_iff]
    · have hne : (⟨p.val - 1, by omega⟩ : Fin (k + 1)) ≠ Fin.last k := by
        intro he; have := congrArg Fin.val he; dsimp at this; omega
      simp [h, hne, Fin.ext_iff]; omega
  right_inv c := by
    dsimp only
    by_cases h : c = Fin.last k
    · rw [dite_eq_left h, dite_eq_left rfl, h]
    · have hne : c.val + 1 ≠ 0 := Nat.succ_ne_zero _
      rw [dite_eq_right h, dite_eq_right hne]
      apply Fin.ext; dsimp only; omega

theorem barShiftEquiv_zero (k : ℕ) (p : Fin (1 + k)) (hp : p.val = 0) :
    barShiftEquiv k p = Fin.last k := by
  change (if h : p.val = 0 then Fin.last k else _) = Fin.last k
  rw [dite_eq_left hp]

theorem barShiftEquiv_symm_last (k : ℕ) :
    ((barShiftEquiv k).symm (Fin.last k)).val = 0 := by
  change (if h : Fin.last k = Fin.last k then (⟨0, by omega⟩ : Fin (1 + k)) else _).val = 0
  rw [dite_eq_left rfl]

theorem barShiftEquiv_symm_ne_zero (k : ℕ) (c : Fin (k + 1)) (hc : c ≠ Fin.last k) :
    ((barShiftEquiv k).symm c).val ≠ 0 := by
  change (if h : c = Fin.last k then (⟨0, by omega⟩ : Fin (1 + k)) else _).val ≠ 0
  rw [dite_eq_right hc]
  exact Nat.succ_ne_zero _

private theorem filter_finRange_getLast_eq_last {k : ℕ} (p : Fin (k + 1) → Bool)
    (hp : p (Fin.last k) = true) :
    ∃ hne : ((List.finRange (k + 1)).filter p) ≠ [],
      ((List.finRange (k + 1)).filter p).getLast hne = Fin.last k := by
  set L := (List.finRange (k + 1)).filter p
  have hmem : Fin.last k ∈ L := List.mem_filter.2 ⟨List.mem_finRange _, hp⟩
  have hne : L ≠ [] := List.ne_nil_of_mem hmem
  refine ⟨hne, le_antisymm (Fin.le_last _) ?_⟩
  have hpw : L.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  by_contra hlt
  have hlt' : L.getLast hne < Fin.last k := not_le.1 hlt
  let idx := L.idxOf (Fin.last k)
  have hidx : idx < L.length := List.idxOf_lt_length_of_mem hmem
  have hget : L[idx]'hidx = Fin.last k := List.getElem_idxOf hidx
  rcases lt_or_eq_of_le (Nat.le_pred_of_lt hidx) with hlti | heqi
  · have hlt2 := List.pairwise_iff_getElem.1 hpw idx (L.length - 1) hidx
      (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) hlti
    rw [hget, ← List.getLast_eq_getElem hne] at hlt2
    exact absurd (lt_trans hlt2 hlt') (lt_irrefl _)
  · have heq : L[idx]'hidx = L.getLast hne := by
      rw [List.getLast_eq_getElem hne]; congr 1
    rw [hget] at heq
    exact absurd (heq ▸ hlt') (lt_irrefl _)

/-- Object of `barNegInfFunctor` at `k : Δ_{-∞}ᵒᵖ`. -/
abbrev barNegInfObj (k : NegInfSimplexCategoryᵒᵖ) : LMObj.{u} :=
  ⟨FinitePointed.obj (1 + k.unop.size), fun p ↦ decide (p.down.val = 0)⟩

/-- The strict functor `barNegInfFunctor : Δ_{-∞}ᵒᵖ ⥤ LM⊗` sending `k` to `(⟨1 + k⟩, {0})`
(with module slot at `0` = `Fin.last k`, algebra slots at `1..k` = `0..k-1`, ordered by
`barShiftEquiv`). -/
def barNegInfFunctor : NegInfSimplexCategoryᵒᵖ ⥤ LMObj.{u} where
  obj := barNegInfObj
  map {b a} f :=
    let g := f.unop
    let toF : Option (ULift.{u} (Fin (1 + b.unop.size))) →
        Option (ULift.{u} (Fin (1 + a.unop.size))) :=
      Option.map fun p ↦ ULift.up ((barShiftEquiv a.unop.size).symm
        (cutPullback g.1 g.2 (barShiftEquiv b.unop.size p.down)))
    let fib (d : ULift.{u} (Fin (1 + a.unop.size))) :
        List (ULift.{u} (Fin (1 + b.unop.size))) :=
      ((List.finRange (b.unop.size + 1)).filter
        (fun c ↦ decide (cutPullback g.1 g.2 c = barShiftEquiv a.unop.size d.down))).map
        (fun c ↦ ULift.up ((barShiftEquiv b.unop.size).symm c))
    ⟨⟨(⟨toF, rfl⟩, fib),
      ⟨fun d ↦ ((List.nodup_finRange _).filter _).map (fun c₁ c₂ h ↦
          (barShiftEquiv b.unop.size).symm.injective (congrArg ULift.down h)),
       fun d p ↦ by
        simp only [fib, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, toF, Option.map_some, Option.some.injEq]
        constructor
        · rintro ⟨c, hc, rfl⟩
          exact congrArg ULift.up (by simp [hc])
        · intro hp
          refine ⟨barShiftEquiv b.unop.size p.down, ?_, by simp⟩
          have := congrArg (fun x ↦ barShiftEquiv a.unop.size x.down) hp
          simpa using this⟩⟩,
     ⟨fun p d hp hpd ↦ by
        simp only [decide_eq_true_eq] at hp ⊢
        simp only [toF, Option.map_some, Option.some.injEq] at hpd
        rw [barShiftEquiv_zero _ _ hp, cutPullback_last] at hpd
        have hd : d.down = (barShiftEquiv a.unop.size).symm (Fin.last a.unop.size) :=
          (congrArg ULift.down hpd).symm
        rw [hd, barShiftEquiv_symm_last],
      fun d hd ↦ by
        simp only [decide_eq_true_eq] at hd
        have hd' : barShiftEquiv a.unop.size d.down = Fin.last a.unop.size :=
          barShiftEquiv_zero _ _ hd
        let P : Fin (b.unop.size + 1) → Bool :=
          fun c ↦ decide (cutPullback g.1 g.2 c = Fin.last a.unop.size)
        obtain ⟨hL_ne, hgetLast⟩ := filter_finRange_getLast_eq_last P
          (by simp [P, cutPullback_last])
        refine ⟨((List.finRange (b.unop.size + 1)).filter P).dropLast.map
            (fun c ↦ ULift.up ((barShiftEquiv b.unop.size).symm c)),
          ULift.up ((barShiftEquiv b.unop.size).symm (Fin.last b.unop.size)), ?_, ?_, ?_⟩
        · have hfib : fib d = ((List.finRange (b.unop.size + 1)).filter P).map
              (fun c ↦ ULift.up ((barShiftEquiv b.unop.size).symm c)) := by
            dsimp only [fib, P]; rw [hd']
          change fib d = _
          rw [hfib]
          conv_lhs => rw [← List.dropLast_append_getLast hL_ne, hgetLast]
          rw [List.map_append, List.map_singleton]
        · intro i hi
          rw [List.mem_map] at hi
          obtain ⟨c, hc, rfl⟩ := hi
          have hne : c ≠ Fin.last b.unop.size := by
            intro hceq
            have hnd : ((List.finRange (b.unop.size + 1)).filter P).Nodup :=
              (List.nodup_finRange _).filter _
            rw [← List.dropLast_append_getLast hL_ne, hgetLast, List.nodup_append] at hnd
            exact hnd.2.2 c hc (Fin.last b.unop.size) (List.mem_singleton_self _) hceq
          change decide (((barShiftEquiv b.unop.size).symm c).val = 0) = false
          exact decide_eq_false (barShiftEquiv_symm_ne_zero _ _ hne)
        · change decide (((barShiftEquiv b.unop.size).symm (Fin.last b.unop.size)).val = 0) = true
          exact decide_eq_true (barShiftEquiv_symm_last _)⟩⟩
  map_id k := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x
      cases x with
      | none => rfl
      | some p =>
        change some (ULift.up ((barShiftEquiv k.unop.size).symm
          (cutPullback OrderHom.id rfl (barShiftEquiv k.unop.size p.down)))) = some p
        simp [cutPullback_id]
    · funext d
      change ((List.finRange (k.unop.size + 1)).filter
        (fun c ↦ decide (cutPullback OrderHom.id rfl c = barShiftEquiv k.unop.size d.down))).map
        (fun c ↦ ULift.up ((barShiftEquiv k.unop.size).symm c)) = [d]
      have hnd : ((List.finRange (k.unop.size + 1)).filter
          (fun c ↦ decide (cutPullback OrderHom.id rfl c = barShiftEquiv k.unop.size d.down))).Nodup :=
        (List.nodup_finRange _).filter _
      have hfilt : (List.finRange (k.unop.size + 1)).filter
          (fun c ↦ decide (cutPullback OrderHom.id rfl c = barShiftEquiv k.unop.size d.down)) =
          [barShiftEquiv k.unop.size d.down] :=
        List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hnd
          (List.nodup_singleton _)).2 fun c ↦ by simp [cutPullback_id])
      rw [hfilt]; simp
  map_comp {c b a} g f := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x
      cases x with
      | none => rfl
      | some p =>
        change some (ULift.up ((barShiftEquiv a.unop.size).symm
          (cutPullback (g.unop.1.comp f.unop.1) _ (barShiftEquiv c.unop.size p.down)))) =
          some (ULift.up ((barShiftEquiv a.unop.size).symm
            (cutPullback f.unop.1 f.unop.2 (barShiftEquiv b.unop.size
              ((barShiftEquiv b.unop.size).symm
                (cutPullback g.unop.1 g.unop.2 (barShiftEquiv c.unop.size p.down)))))))
        rw [Equiv.apply_symm_apply, cutPullback_comp]
    · funext d
      change ((List.finRange (c.unop.size + 1)).filter
          (fun x ↦ decide (cutPullback (g.unop.1.comp f.unop.1) _ x =
            barShiftEquiv a.unop.size d.down))).map
          (fun x ↦ ULift.up ((barShiftEquiv c.unop.size).symm x)) =
        (((List.finRange (b.unop.size + 1)).filter
            (fun y ↦ decide (cutPullback f.unop.1 f.unop.2 y =
              barShiftEquiv a.unop.size d.down))).map
            (fun y ↦ ULift.up ((barShiftEquiv b.unop.size).symm y))).flatMap
          (fun y ↦ ((List.finRange (c.unop.size + 1)).filter
            (fun x ↦ decide (cutPullback g.unop.1 g.unop.2 x =
              barShiftEquiv b.unop.size y.down))).map
            (fun x ↦ ULift.up ((barShiftEquiv c.unop.size).symm x)))
      rw [List.flatMap_map]
      simp only [Equiv.apply_symm_apply]
      have hfm :
          (((List.finRange (b.unop.size + 1)).filter
              (fun y ↦ decide (cutPullback f.unop.1 f.unop.2 y = barShiftEquiv a.unop.size d.down))).flatMap
            (fun y ↦ (List.finRange (c.unop.size + 1)).filter
              (fun x ↦ decide (cutPullback g.unop.1 g.unop.2 x = y)))).map
            (fun x ↦ ULift.up ((barShiftEquiv c.unop.size).symm x)) =
          ((List.finRange (b.unop.size + 1)).filter
              (fun y ↦ decide (cutPullback f.unop.1 f.unop.2 y = barShiftEquiv a.unop.size d.down))).flatMap
            (fun y ↦ ((List.finRange (c.unop.size + 1)).filter
              (fun x ↦ decide (cutPullback g.unop.1 g.unop.2 x = y))).map
              (fun x ↦ ULift.up ((barShiftEquiv c.unop.size).symm x))) :=
        List.map_flatMap
      rw [← hfm, filter_finRange_flatMap_monotone (cutPullback g.unop.1 g.unop.2)
          (cutPullback f.unop.1 f.unop.2) (cutPullback_monotone g.unop.1 g.unop.2)]
      congr 1
      apply List.filter_congr
      intro x _
      rw [cutPullback_comp]

/-- Component of `barNegInfCollapse` at `k : Δ_{-∞}ᵒᵖ`. -/
def barNegInfCollapseApp (k : NegInfSimplexCategoryᵒᵖ) :
    barNegInfObj.{u} k ⟶ objM.{u} :=
  ⟨⟨(⟨Option.map (fun _ ↦ ULift.up (0 : Fin 1)), rfl⟩,
     fun _ ↦ (List.finRange (k.unop.size + 1)).map
       (fun c ↦ ULift.up ((barShiftEquiv k.unop.size).symm c))),
    ⟨fun _ ↦ (List.nodup_finRange _).map (fun c₁ c₂ h ↦
        (barShiftEquiv k.unop.size).symm.injective (congrArg ULift.down h)),
     fun j p ↦ by
      have hj : j = ULift.up (0 : Fin 1) := ULift.ext (Subsingleton.elim (α := Fin 1) _ _)
      subst hj
      simp only [List.mem_map, List.mem_finRange, true_and, Option.map_some, iff_true]
      exact ⟨barShiftEquiv k.unop.size p.down, ULift.ext (Equiv.symm_apply_apply _ _)⟩⟩⟩,
   ⟨fun _ _ _ _ ↦ rfl, fun j _ ↦ by
    have hne : List.finRange (k.unop.size + 1) ≠ [] := by
      simp [List.finRange_succ]
    have hlast : (List.finRange (k.unop.size + 1)).getLast hne = Fin.last k.unop.size := by
      rw [List.getLast_eq_getElem hne]
      simp [Fin.last]
    refine ⟨(List.finRange (k.unop.size + 1)).dropLast.map
        (fun c ↦ ULift.up ((barShiftEquiv k.unop.size).symm c)),
      ULift.up ((barShiftEquiv k.unop.size).symm (Fin.last k.unop.size)), ?_, ?_, ?_⟩
    · change (List.finRange (k.unop.size + 1)).map
        (fun c ↦ ULift.up ((barShiftEquiv k.unop.size).symm c)) = _
      conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
      rw [List.map_append, List.map_singleton]
    · intro i hi
      rw [List.mem_map] at hi
      obtain ⟨c, hc, rfl⟩ := hi
      have hne' : c ≠ Fin.last k.unop.size := by
        intro heq
        have hnd : (List.finRange (k.unop.size + 1)).Nodup := List.nodup_finRange _
        rw [← List.dropLast_append_getLast hne, hlast, List.nodup_append] at hnd
        exact hnd.2.2 c hc (Fin.last k.unop.size) (List.mem_singleton_self _) heq
      change decide (((barShiftEquiv k.unop.size).symm c).val = 0) = false
      exact decide_eq_false (barShiftEquiv_symm_ne_zero _ _ hne')
    · change decide (((barShiftEquiv k.unop.size).symm (Fin.last k.unop.size)).val = 0) = true
      exact decide_eq_true (barShiftEquiv_symm_last _)⟩⟩

/-- The strict collapse natural transformation `barNegInfFunctor ⟶ const objM`. -/
def barNegInfCollapse : barNegInfFunctor.{u} ⟶ (Functor.const _).obj objM.{u} where
  app := barNegInfCollapseApp
  naturality {b a} f := by
    rw [Functor.const_obj_map]
    erw [Category.comp_id]
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x; cases x <;> rfl
    · funext j
      change (((List.finRange (a.unop.size + 1)).map
            (fun d ↦ ULift.up ((barShiftEquiv a.unop.size).symm d))).flatMap
          (fun d ↦ ((List.finRange (b.unop.size + 1)).filter
            (fun c ↦ decide (cutPullback f.unop.1 f.unop.2 c =
              barShiftEquiv a.unop.size d.down))).map
            (fun c ↦ ULift.up ((barShiftEquiv b.unop.size).symm c)))) =
        (List.finRange (b.unop.size + 1)).map (fun c ↦ ULift.up ((barShiftEquiv b.unop.size).symm c))
      rw [List.flatMap_map]
      simp only [Equiv.apply_symm_apply]
      have hfm :
          ((List.finRange (a.unop.size + 1)).flatMap
            (fun d ↦ (List.finRange (b.unop.size + 1)).filter
              (fun c ↦ decide (cutPullback f.unop.1 f.unop.2 c = d)))).map
            (fun c ↦ ULift.up ((barShiftEquiv b.unop.size).symm c)) =
          (List.finRange (a.unop.size + 1)).flatMap
            (fun d ↦ ((List.finRange (b.unop.size + 1)).filter
              (fun c ↦ decide (cutPullback f.unop.1 f.unop.2 c = d))).map
              (fun c ↦ ULift.up ((barShiftEquiv b.unop.size).symm c))) :=
        List.map_flatMap
      rw [← hfm]
      have hflat := filter_finRange_flatMap_monotone (n := 0) (cutPullback f.unop.1 f.unop.2)
        (fun _ ↦ (0 : Fin 1)) (cutPullback_monotone f.unop.1 f.unop.2) 0
      simp only [decide_true, List.filter_true] at hflat
      rw [hflat]

/-! ### The general bar operator `barOp : (AsSmall Δ_+)ᵒᵖ × LM⊗ ⥤ LM⊗` -/

/-- The list of module-colored indices of an object `X ∈ LM⊗`. -/
def mSlots (X : LMObj.{u}) : List (Fin X.base.arity) :=
  (List.finRange X.base.arity).filter fun i ↦ X.isModule ⟨i⟩

theorem mSlots_nodup (X : LMObj.{u}) : (mSlots X).Nodup :=
  (List.nodup_finRange _).filter _

theorem mem_mSlots_iff (X : LMObj.{u}) (i : Fin X.base.arity) :
    i ∈ mSlots X ↔ X.isModule ⟨i⟩ = true := by
  simp [mSlots]

/-- The number of module-colored indices of `X`. -/
def mCount (X : LMObj.{u}) : ℕ := (mSlots X).length

/-- The arity of `barOp.obj (I, X)` when `k = size I`: original slots first, then `k` extra
algebra slots per module slot. Note `barArity 0 X = X.base.arity` definitionally! -/
def barArity (k : ℕ) (X : LMObj.{u}) : ℕ := X.base.arity + mCount X * k

/-- Conceptual index type of `barOp.obj (I, X)`. -/
abbrev BarIdx (k : ℕ) (X : LMObj.{u}) : Type :=
  { p : Fin X.base.arity × Fin (k + 1) // X.isModule ⟨p.1⟩ = false → p.2 = Fin.last k }

/-- Explicit bijection `Fin (barArity k X) ≃ BarIdx k X` preserving original indices `0 .. n-1`
at `(i, Fin.last k)`. -/
def barDecode (k : ℕ) (X : LMObj.{u}) : Fin (barArity k X) ≃ BarIdx k X where
  toFun p :=
    if h : p.val < X.base.arity then
      ⟨(⟨p.val, h⟩, Fin.last k), fun _ ↦ rfl⟩
    else
      have hlt : p.val - X.base.arity < mCount X * k := by
        have := p.isLt; dsimp only [barArity] at this; omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hlt
        · exact hk
      have hr : (p.val - X.base.arity) / k < (mSlots X).length :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      let i : Fin X.base.arity := (mSlots X)[(p.val - X.base.arity) / k]'hr
      have hi : X.isModule ⟨i⟩ = true := (mem_mSlots_iff X i).1 (List.getElem_mem hr)
      ⟨(i, ⟨(p.val - X.base.arity) % k, Nat.lt_succ_of_lt (Nat.mod_lt _ hk)⟩),
        fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩
  invFun q :=
    if h : q.1.2 = Fin.last k then
      ⟨q.1.1.val, Nat.lt_of_lt_of_le q.1.1.isLt (Nat.le_add_right _ _)⟩
    else
      have hm : X.isModule ⟨q.1.1⟩ = true := by
        cases hx : X.isModule ⟨q.1.1⟩ with
        | true => rfl
        | false => exact absurd (q.2 hx) h
      have hmem : q.1.1 ∈ mSlots X := (mem_mSlots_iff X q.1.1).2 hm
      let r := (mSlots X).idxOf q.1.1
      have hr : r < mCount X := List.idxOf_lt_length_of_mem hmem
      have hq : q.1.2.val < k := by
        have := q.1.2.isLt
        have hne : q.1.2.val ≠ k := fun he ↦ h (Fin.ext he)
        omega
      ⟨X.base.arity + r * k + q.1.2.val, by
        dsimp only [barArity]
        have h1 : (r + 1) * k ≤ mCount X * k := Nat.mul_le_mul_right k hr
        have h2 : r * k + k = (r + 1) * k := by rw [Nat.succ_mul]
        omega⟩
  left_inv p := by
    by_cases h : p.val < X.base.arity
    · simp [h]
    · have hlt : p.val - X.base.arity < mCount X * k := by
        have := p.isLt; dsimp only [barArity] at this; omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hlt
        · exact hk
      have hr : (p.val - X.base.arity) / k < (mSlots X).length :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hmod : (p.val - X.base.arity) % k < k := Nat.mod_lt _ hk
      have hne : (⟨(p.val - X.base.arity) % k, Nat.lt_succ_of_lt hmod⟩ : Fin (k + 1)) ≠
          Fin.last k := by
        intro he; have := congrArg Fin.val he; dsimp at this; omega
      simp only [h, ↓reduceDIte, hne, Fin.ext_iff]
      rw [List.Nodup.idxOf_getElem (mSlots_nodup X) _ hr]
      have hdm := Nat.div_add_mod (p.val - X.base.arity) k
      rw [Nat.mul_comm] at hdm
      omega
  right_inv q := by
    rcases q with ⟨⟨i, c⟩, hc⟩
    by_cases h : c = Fin.last k
    · subst h
      simp [i.isLt]
    · have hm : X.isModule ⟨i⟩ = true := by
        cases hx : X.isModule ⟨i⟩ with
        | true => rfl
        | false => exact absurd (hc hx) h
      have hmem : i ∈ mSlots X := (mem_mSlots_iff X i).2 hm
      have hq : c.val < k := by
        have := c.isLt
        have hne : c.val ≠ k := fun he ↦ h (Fin.ext he)
        omega
      have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
      have hnot : ¬ (X.base.arity + (mSlots X).idxOf i * k + c.val < X.base.arity) := by omega
      simp only [h, ↓reduceDIte, hnot]
      apply Subtype.ext; apply Prod.ext
      · have hsub : X.base.arity + (mSlots X).idxOf i * k + c.val - X.base.arity =
            (mSlots X).idxOf i * k + c.val := by omega
        have hdiv : ((mSlots X).idxOf i * k + c.val) / k = (mSlots X).idxOf i := by
          rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hq, Nat.add_zero]
        simp only [hsub, hdiv, List.getElem_idxOf]
      · apply Fin.ext
        have hsub : X.base.arity + (mSlots X).idxOf i * k + c.val - X.base.arity =
            (mSlots X).idxOf i * k + c.val := by omega
        simp only [hsub]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]

theorem barDecode_lt (k : ℕ) (X : LMObj.{u}) (p : Fin (barArity k X))
    (hp : p.val < X.base.arity) :
    barDecode k X p = ⟨(⟨p.val, hp⟩, Fin.last k), fun _ ↦ rfl⟩ := by
  unfold barDecode; simp [hp]

theorem barDecode_ge (k : ℕ) (X : LMObj.{u}) (p : Fin (barArity k X))
    (hnot : ¬ p.val < X.base.arity) :
    (barDecode k X p).1.2.val = (p.val - X.base.arity) % k := by
  unfold barDecode; simp [hnot]

theorem barDecode_symm_last (k : ℕ) (X : LMObj.{u}) (q : BarIdx k X)
    (hq : q.1.2 = Fin.last k) :
    ((barDecode k X).symm q).val = q.1.1.val := by
  unfold barDecode; simp [hq]

theorem barDecode_symm_ne_last (k : ℕ) (X : LMObj.{u}) (q : BarIdx k X)
    (hq : q.1.2 ≠ Fin.last k) :
    ((barDecode k X).symm q).val = X.base.arity + (mSlots X).idxOf q.1.1 * k + q.1.2.val := by
  unfold barDecode; simp [hq]

theorem barDecode_zero (X : LMObj.{u}) (p : Fin (barArity 0 X)) :
    barDecode 0 X p = ⟨(p, 0), fun _ ↦ rfl⟩ := by
  rw [barDecode_lt 0 X p p.isLt]
  exact Subtype.ext (Prod.ext (Fin.ext rfl) rfl)

theorem barDecode_symm_zero (X : LMObj.{u}) (q : BarIdx 0 X) :
    (barDecode 0 X).symm q = q.1.1 := by
  have hq : q.1.2 = Fin.last 0 := Subsingleton.elim (α := Fin 1) q.1.2 (Fin.last 0)
  exact Fin.ext (barDecode_symm_last 0 X q hq)

/-- Pointed map on `BarIdx` for `barOp`. -/
def barIdxToFun {a b : AugmentedSimplexCategory} (f : a ⟶ b)
    {X Y : LMObj.{u}} (φ : X ⟶ Y) :
    Option (BarIdx (augToNegInf.obj b).size X) → Option (BarIdx (augToNegInf.obj a).size Y) :=
  fun x ↦
    match x with
    | none => none
    | some ⟨(i, c), _⟩ =>
      match φ.1.1.1.toFun (some ⟨i⟩) with
      | none => none
      | some j =>
        if hj : Y.isModule j = true then
          if X.isModule ⟨i⟩ = true then
            some ⟨(j.down, cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c),
              fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩
          else
            some ⟨(j.down, 0), fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩
        else
          some ⟨(j.down, Fin.last (augToNegInf.obj a).size), fun _ ↦ rfl⟩

/-- Fiber list on `BarIdx` for `barOp`. -/
def barIdxFiber {a b : AugmentedSimplexCategory} (f : a ⟶ b)
    {X Y : LMObj.{u}} (φ : X ⟶ Y)
    (q : BarIdx (augToNegInf.obj a).size Y) :
    List (BarIdx (augToNegInf.obj b).size X) :=
  if Y.isModule ⟨q.1.1⟩ = true then
    (φ.1.1.2 ⟨q.1.1⟩).flatMap fun i ↦
      if hi : X.isModule i = true then
        ((List.finRange ((augToNegInf.obj b).size + 1)).filter
          (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = q.1.2))).map
          fun c ↦ ⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩
      else if q.1.2 = 0 then
        [⟨(i.down, Fin.last (augToNegInf.obj b).size), fun _ ↦ rfl⟩]
      else
        []
  else
    (φ.1.1.2 ⟨q.1.1⟩).map fun i ↦ ⟨(i.down, Fin.last (augToNegInf.obj b).size), fun _ ↦ rfl⟩

private theorem flatMap_barIdx_false {a b : AugmentedSimplexCategory} (f : a ⟶ b)
    {X : LMObj.{u}} (es : List (ULift.{u} (Fin X.base.arity)))
    (hes : ∀ i ∈ es, X.isModule i = false) (d : Fin ((augToNegInf.obj a).size + 1)) :
    es.flatMap (fun i ↦
        if hi : X.isModule i = true then
          ((List.finRange ((augToNegInf.obj b).size + 1)).filter
            (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = d))).map
            fun c ↦ ⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩
        else if d = 0 then
          [⟨(i.down, Fin.last (augToNegInf.obj b).size), fun _ ↦ rfl⟩]
        else []) =
      if d = 0 then
        es.map fun i ↦ (⟨(i.down, Fin.last (augToNegInf.obj b).size), fun _ ↦ rfl⟩ :
          BarIdx (augToNegInf.obj b).size X)
      else [] := by
  induction es with
  | nil => split_ifs <;> rfl
  | cons u t ih =>
    have hu : X.isModule u = false := hes u List.mem_cons_self
    have ht : ∀ i ∈ t, X.isModule i = false := fun i hi ↦ hes i (List.mem_cons_of_mem _ hi)
    rw [List.flatMap_cons, dite_eq_right (by rw [hu]; decide), ih ht]
    by_cases hd : d = 0
    · simp [hd]
    · simp [hd]

theorem barIdxFiber_nodup {a b : AugmentedSimplexCategory} (f : a ⟶ b)
    {X Y : LMObj.{u}} (φ : X ⟶ Y) (q : BarIdx (augToNegInf.obj a).size Y) :
    (barIdxFiber f φ q).Nodup := by
  dsimp only [barIdxFiber]
  by_cases hj : Y.isModule ⟨q.1.1⟩ = true
  · rw [ite_eq_left hj, List.nodup_flatMap]
    refine ⟨fun i _ ↦ ?_, (φ.1.2.1 ⟨q.1.1⟩).imp fun {i₁ i₂} hne x hx₁ hx₂ ↦ ?_⟩
    · by_cases hi : X.isModule i = true
      · rw [dite_eq_left hi]
        exact ((List.nodup_finRange _).filter _).map fun c₁ c₂ h ↦
          congrArg (fun z : BarIdx _ _ ↦ z.1.2) h
      · rw [dite_eq_right hi]
        by_cases h0 : q.1.2 = 0
        · rw [ite_eq_left h0]; exact List.nodup_singleton _
        · rw [ite_eq_right h0]; exact List.nodup_nil
    · have hget (i : ULift.{u} (Fin X.base.arity))
          (hx : x ∈ (if hi : X.isModule i = true then
            ((List.finRange ((augToNegInf.obj b).size + 1)).filter
              (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = q.1.2))).map
              fun c ↦ ⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩
            else if q.1.2 = 0 then
              [⟨(i.down, Fin.last (augToNegInf.obj b).size), fun _ ↦ rfl⟩]
            else [])) : x.1.1 = i.down := by
        by_cases hi : X.isModule i = true
        · rw [dite_eq_left hi, List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
        · rw [dite_eq_right hi] at hx
          by_cases h0 : q.1.2 = 0
          · rw [ite_eq_left h0, List.mem_singleton] at hx; subst hx; rfl
          · rw [ite_eq_right h0] at hx; cases hx
      exact hne (ULift.ext ((hget i₁ hx₁).symm.trans (hget i₂ hx₂)))
  · rw [ite_eq_right hj]
    exact (φ.1.2.1 ⟨q.1.1⟩).map fun i₁ i₂ h ↦ ULift.ext (congrArg (fun z : BarIdx _ _ ↦ z.1.1) h)

theorem mem_barIdxFiber_iff {a b : AugmentedSimplexCategory} (f : a ⟶ b)
    {X Y : LMObj.{u}} (φ : X ⟶ Y) (q : BarIdx (augToNegInf.obj a).size Y)
    (p : BarIdx (augToNegInf.obj b).size X) :
    p ∈ barIdxFiber f φ q ↔ barIdxToFun f φ (some p) = some q := by
  rcases p with ⟨⟨i, c⟩, hc⟩
  rcases q with ⟨⟨j, d⟩, hd⟩
  dsimp only [barIdxFiber, barIdxToFun]
  by_cases hj : Y.isModule ⟨j⟩ = true
  · rw [ite_eq_left hj, List.mem_flatMap]
    constructor
    · rintro ⟨i', hi', hmem⟩
      have hφ : φ.1.1.1.toFun (some i') = some ⟨j⟩ := (φ.1.2.2 ⟨j⟩ i').1 hi'
      by_cases hi0 : X.isModule i' = true
      · rw [dite_eq_left hi0, List.mem_map] at hmem
        obtain ⟨c', hc', hEq⟩ := hmem
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hc'
        have hiEq : i'.down = i := congrArg (fun z : BarIdx _ _ ↦ z.1.1) hEq
        have hcEq : c' = c := congrArg (fun z : BarIdx _ _ ↦ z.1.2) hEq
        subst hcEq
        have hi'Eq : i' = ⟨i⟩ := ULift.ext hiEq
        subst hi'Eq
        simp [hφ, hj, hi0, hc']
      · rw [dite_eq_right hi0] at hmem
        by_cases hd0 : d = 0
        · rw [ite_eq_left hd0, List.mem_singleton] at hmem
          have hiEq : i = i'.down := congrArg (fun z : BarIdx _ _ ↦ z.1.1) hmem
          have hi'Eq : i' = ⟨i⟩ := ULift.ext hiEq.symm
          subst hi'Eq
          simp [hφ, hj, hi0, hd0]
        · rw [ite_eq_right hd0] at hmem; cases hmem
    · intro hEq
      cases hφ : φ.1.1.1.toFun (some ⟨i⟩) with
      | none => simp [hφ] at hEq
      | some j' =>
        simp only [hφ] at hEq
        by_cases hj' : Y.isModule j' = true
        · rw [dite_eq_left hj'] at hEq
          by_cases hi : X.isModule ⟨i⟩ = true
          · rw [ite_eq_left hi] at hEq
            simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hEq
            obtain ⟨hjEq, hcd⟩ := hEq
            have hj'Eq : j' = ⟨j⟩ := ULift.ext hjEq
            subst hj'Eq
            refine ⟨⟨i⟩, (φ.1.2.2 ⟨j⟩ ⟨i⟩).2 hφ, ?_⟩
            rw [dite_eq_left hi, List.mem_map]
            exact ⟨c, List.mem_filter.2 ⟨List.mem_finRange c, decide_eq_true hcd⟩, rfl⟩
          · rw [ite_eq_right hi] at hEq
            simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hEq
            obtain ⟨hjEq, hd0⟩ := hEq
            have hj'Eq : j' = ⟨j⟩ := ULift.ext hjEq
            subst hj'Eq
            have hc' : c = Fin.last _ := hc (Bool.eq_false_iff.2 hi)
            refine ⟨⟨i⟩, (φ.1.2.2 ⟨j⟩ ⟨i⟩).2 hφ, ?_⟩
            rw [dite_eq_right hi, ite_eq_left hd0.symm, List.mem_singleton]
            exact Subtype.ext (Prod.ext rfl hc')
        · rw [dite_eq_right hj'] at hEq
          simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hEq
          have hj'Eq : j' = ⟨j⟩ := ULift.ext hEq.1
          subst hj'Eq
          exact absurd hj hj'
  · rw [ite_eq_right hj, List.mem_map]
    have hYfalse : Y.isModule ⟨j⟩ = false := Bool.eq_false_iff.2 hj
    have hdlast : d = Fin.last _ := hd hYfalse
    constructor
    · rintro ⟨i', hi', hEq⟩
      have hiEq : i'.down = i := congrArg (fun z : BarIdx _ _ ↦ z.1.1) hEq
      have hi'Eq : i' = ⟨i⟩ := ULift.ext hiEq
      subst hi'Eq
      have hφ : φ.1.1.1.toFun (some ⟨i⟩) = some ⟨j⟩ := (φ.1.2.2 ⟨j⟩ ⟨i⟩).1 hi'
      simp [hφ, hj, hdlast]
    · intro hEq
      cases hφ : φ.1.1.1.toFun (some ⟨i⟩) with
      | none => simp [hφ] at hEq
      | some j' =>
        simp only [hφ] at hEq
        by_cases hj' : Y.isModule j' = true
        · rw [dite_eq_left hj'] at hEq
          by_cases hi : X.isModule ⟨i⟩ = true
          · rw [ite_eq_left hi] at hEq
            simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hEq
            have hj'Eq : j' = ⟨j⟩ := ULift.ext hEq.1
            subst hj'Eq; exact absurd hj' hj
          · rw [ite_eq_right hi] at hEq
            simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hEq
            have hj'Eq : j' = ⟨j⟩ := ULift.ext hEq.1
            subst hj'Eq; exact absurd hj' hj
        · rw [dite_eq_right hj'] at hEq
          simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hEq
          have hj'Eq : j' = ⟨j⟩ := ULift.ext hEq.1
          subst hj'Eq
          have hXfalse : X.isModule ⟨i⟩ = false := by
            cases hx : X.isModule ⟨i⟩ with
            | false => rfl
            | true => exact absurd (φ.2.1 ⟨i⟩ ⟨j⟩ hx hφ) hj
          exact ⟨⟨i⟩, (φ.1.2.2 ⟨j⟩ ⟨i⟩).2 hφ, Subtype.ext (Prod.ext rfl (hc hXfalse).symm)⟩

private theorem barIdxFiber_comp {a b c : AugmentedSimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    {X Y Z : LMObj.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (q : BarIdx (augToNegInf.obj a).size Z) :
    (barIdxFiber f ψ q).flatMap (barIdxFiber g φ) = barIdxFiber (f ≫ g) (φ ≫ ψ) q := by
  rcases q with ⟨⟨z, e⟩, he⟩
  dsimp only [barIdxFiber]
  by_cases hz : Z.isModule ⟨z⟩ = true
  · rw [ite_eq_left hz, ite_eq_left hz]
    obtain ⟨es₂, y₀, hψ, hes₂, hy₀⟩ := ψ.2.2 ⟨z⟩ hz
    obtain ⟨es₁, x₀, hφ, hes₁, hx₀⟩ := φ.2.2 y₀ hy₀
    have hcomp_fib : (φ ≫ ψ).1.1.2 ⟨z⟩ = (es₂.flatMap φ.1.1.2 ++ es₁) ++ [x₀] := by
      change (ψ.1.1.2 ⟨z⟩).flatMap φ.1.1.2 = _
      rw [hψ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hφ,
        List.append_assoc]
    have hes_all : ∀ i ∈ es₂.flatMap φ.1.1.2 ++ es₁, X.isModule i = false := by
      intro i hi
      rcases List.mem_append.1 hi with hi2 | hi1
      · rw [List.mem_flatMap] at hi2
        obtain ⟨y, hy, hiy⟩ := hi2
        cases hx : X.isModule i with
        | false => rfl
        | true =>
          exact absurd ((φ.2.1 i y hx ((φ.1.2.2 y i).1 hiy)).symm.trans (hes₂ y hy)) (by decide)
      · exact hes₁ i hi1
    have hL_y0 (d : Fin ((augToNegInf.obj b).size + 1)) :
        barIdxFiber g φ ⟨(y₀.down, d), fun hf ↦ absurd (hy₀.symm.trans hf) (by decide)⟩ =
          (if d = 0 then es₁.map (fun i ↦ (⟨(i.down, Fin.last _), fun _ ↦ rfl⟩ : BarIdx _ X))
            else []) ++
          ((List.finRange ((augToNegInf.obj c).size + 1)).filter
            (fun t ↦ decide (cutPullback (augToNegInf.map g).1 (augToNegInf.map g).2 t = d))).map
            (fun t ↦ ⟨(x₀.down, t), fun hf ↦ absurd (hx₀.symm.trans hf) (by decide)⟩) := by
      dsimp only [barIdxFiber]
      rw [ite_eq_left hy₀, hφ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, dite_eq_left hx₀, flatMap_barIdx_false g es₁ hes₁ d]
    rw [hcomp_fib, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      dite_eq_left hx₀, flatMap_barIdx_false (f ≫ g) _ hes_all e]
    rw [hψ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      dite_eq_left hy₀, flatMap_barIdx_false f es₂ hes₂ e, List.flatMap_append]
    have hflat_es2 :
        (es₂.map (fun y ↦ (⟨(y.down, Fin.last _), fun _ ↦ rfl⟩ : BarIdx _ Y))).flatMap
          (barIdxFiber g φ) =
        (es₂.flatMap φ.1.1.2).map (fun i ↦ (⟨(i.down, Fin.last _), fun _ ↦ rfl⟩ : BarIdx _ X)) := by
      rw [List.flatMap_map, List.map_flatMap]
      apply List.flatMap_congr
      intro y hy
      dsimp only [barIdxFiber]
      rw [ite_eq_right (by rw [hes₂ y hy]; decide)]
    have hcut0 : cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 0 = 0 :=
      cutPullback_zero_of_pos _ _ (augToNegInf_succ_ne_zero f)
    have hcut_comp : ∀ t,
        cutPullback (augToNegInf.map (f ≫ g)).1 (augToNegInf.map (f ≫ g)).2 t =
        cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2
          (cutPullback (augToNegInf.map g).1 (augToNegInf.map g).2 t) := by
      intro t
      have hm : augToNegInf.map (f ≫ g) = augToNegInf.map f ≫ augToNegInf.map g :=
        augToNegInf.map_comp f g
      have h1 : cutPullback (augToNegInf.map (f ≫ g)).1 (augToNegInf.map (f ≫ g)).2 t =
          cutPullback (augToNegInf.map f ≫ augToNegInf.map g).1
            (augToNegInf.map f ≫ augToNegInf.map g).2 t :=
        congrArg (fun h : augToNegInf.obj a ⟶ augToNegInf.obj c ↦ cutPullback h.1 h.2 t) hm
      exact h1.trans (cutPullback_comp (augToNegInf.map f).1 (augToNegInf.map f).2
        (augToNegInf.map g).1 (augToNegInf.map g).2 t)
    have hflat_cs :
        (((List.finRange ((augToNegInf.obj b).size + 1)).filter
            (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e))).flatMap
          (fun d ↦ (List.finRange ((augToNegInf.obj c).size + 1)).filter
            (fun t ↦ decide (cutPullback (augToNegInf.map g).1 (augToNegInf.map g).2 t = d)))) =
        (List.finRange ((augToNegInf.obj c).size + 1)).filter
          (fun t ↦ decide (cutPullback (augToNegInf.map (f ≫ g)).1
            (augToNegInf.map (f ≫ g)).2 t = e)) := by
      rw [filter_finRange_flatMap_monotone
        (cutPullback (augToNegInf.map g).1 (augToNegInf.map g).2)
        (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2)
        (cutPullback_monotone _ _) e]
      apply List.filter_congr
      intro t _; rw [hcut_comp t]
    by_cases he0 : e = 0
    · rw [ite_eq_left he0, ite_eq_left he0, hflat_es2, List.map_append, List.append_assoc]
      congr 1
      rw [List.flatMap_map]
      have hfr : List.finRange ((augToNegInf.obj b).size + 1) =
          0 :: (List.finRange (augToNegInf.obj b).size).map Fin.succ := List.finRange_succ
      have hdec0 : decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 0 = e) = true :=
        decide_eq_true (hcut0.trans he0.symm)
      rw [hfr, List.filter_cons, ite_eq_left hdec0, List.flatMap_cons]
      have hrest : ∀ d ∈ ((List.finRange (augToNegInf.obj b).size).map Fin.succ).filter
          (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e)),
          d ≠ 0 := by
        intro d hd
        have hd' := (List.mem_filter.1 hd).1
        rw [List.mem_map] at hd'
        obtain ⟨d', _, rfl⟩ := hd'
        exact Fin.succ_ne_zero d'
      have htail :
          (((List.finRange (augToNegInf.obj b).size).map Fin.succ).filter
              (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e))).flatMap
            (fun d ↦ barIdxFiber g φ ⟨(y₀.down, d), fun hf ↦ absurd (hy₀.symm.trans hf) (by decide)⟩) =
          ((((List.finRange (augToNegInf.obj b).size).map Fin.succ).filter
              (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e))).flatMap
            (fun d ↦ (List.finRange ((augToNegInf.obj c).size + 1)).filter
              (fun t ↦ decide (cutPullback (augToNegInf.map g).1 (augToNegInf.map g).2 t = d)))).map
            (fun t ↦ ⟨(x₀.down, t), fun hf ↦ absurd (hx₀.symm.trans hf) (by decide)⟩) := by
        rw [List.map_flatMap]
        apply List.flatMap_congr
        intro d hd
        rw [hL_y0 d, ite_eq_right (hrest d hd), List.nil_append]
      have hstep2 :
          (List.finRange ((augToNegInf.obj b).size + 1)).filter
              (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e)) =
          0 :: ((List.finRange (augToNegInf.obj b).size).map Fin.succ).filter
              (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e)) := by
        rw [hfr, List.filter_cons, ite_eq_left hdec0]
      have hcs0 :
          ((List.finRange ((augToNegInf.obj c).size + 1)).filter
              (fun t ↦ decide (cutPullback (augToNegInf.map g).1 (augToNegInf.map g).2 t = 0))) ++
            (((List.finRange (augToNegInf.obj b).size).map Fin.succ).filter
                (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e))).flatMap
              (fun d ↦ (List.finRange ((augToNegInf.obj c).size + 1)).filter
                (fun t ↦ decide (cutPullback (augToNegInf.map g).1 (augToNegInf.map g).2 t = d))) =
          (List.finRange ((augToNegInf.obj c).size + 1)).filter
            (fun t ↦ decide (cutPullback (augToNegInf.map (f ≫ g)).1
              (augToNegInf.map (f ≫ g)).2 t = e)) := by
        rw [← hflat_cs, hstep2, List.flatMap_cons]
      rw [hL_y0 0, ite_eq_left rfl, htail, List.append_assoc, ← List.map_append, hcs0]
    · rw [ite_eq_right he0, ite_eq_right he0, List.flatMap_nil, List.nil_append,
        List.nil_append, List.flatMap_map]
      have hne0 : ∀ d ∈ (List.finRange ((augToNegInf.obj b).size + 1)).filter
          (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e)),
          d ≠ 0 := by
        intro d hd h0
        subst h0
        have := (List.mem_filter.1 hd).2
        simp [hcut0] at this
        exact he0 this.symm
      rw [← hflat_cs, List.map_flatMap]
      apply List.flatMap_congr
      intro d hd
      rw [hL_y0 d, ite_eq_right (hne0 d hd), List.nil_append]
  · rw [ite_eq_right hz, ite_eq_right hz, List.flatMap_map]
    change (ψ.1.1.2 ⟨z⟩).flatMap (fun y ↦ barIdxFiber g φ ⟨(y.down, Fin.last _), fun _ ↦ rfl⟩) =
      ((ψ.1.1.2 ⟨z⟩).flatMap φ.1.1.2).map (fun i ↦ ⟨(i.down, Fin.last _), fun _ ↦ rfl⟩)
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro y hy
    have hYfalse : Y.isModule y = false := by
      cases h : Y.isModule y with
      | false => rfl
      | true => exact absurd (ψ.2.1 y ⟨z⟩ h ((ψ.1.2.2 ⟨z⟩ y).1 hy)) hz
    dsimp only [barIdxFiber]
    rw [ite_eq_right (by rw [hYfalse]; decide)]

/-- Object map of `barOp`. -/
abbrev barOpObj (p : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ × LMObj.{u}) : LMObj.{u} :=
  let k := (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size
  ⟨FinitePointed.obj (barArity k p.2),
    fun i ↦ p.2.isModule ⟨(barDecode k p.2 i.down).1.1⟩ &&
      decide ((barDecode k p.2 i.down).1.2 = Fin.last k)⟩

/-- Morphism map of `barOp`. -/
def barOpMap {p₁ p₂ : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ × LMObj.{u}} (α : p₁ ⟶ p₂) :
    barOpObj.{u} p₁ ⟶ barOpObj.{u} p₂ :=
  let f : AsSmall.down.obj p₂.1.unop ⟶ AsSmall.down.obj p₁.1.unop := AsSmall.down.map α.1.unop
  let φ : p₁.2 ⟶ p₂.2 := α.2
  let k := (augToNegInf.obj (AsSmall.down.obj p₁.1.unop)).size
  let l := (augToNegInf.obj (AsSmall.down.obj p₂.1.unop)).size
  let toF : Option (ULift.{u} (Fin (barArity k p₁.2))) →
      Option (ULift.{u} (Fin (barArity l p₂.2))) := fun x ↦
    (barIdxToFun f φ (x.map fun u ↦ barDecode k p₁.2 u.down)).map
      fun q ↦ ULift.up ((barDecode l p₂.2).symm q)
  let fib (j : ULift.{u} (Fin (barArity l p₂.2))) :
      List (ULift.{u} (Fin (barArity k p₁.2))) :=
    (barIdxFiber f φ (barDecode l p₂.2 j.down)).map fun q ↦ ULift.up ((barDecode k p₁.2).symm q)
  ⟨⟨(⟨toF, rfl⟩, fib),
    ⟨fun j ↦ (barIdxFiber_nodup f φ _).map fun q₁ q₂ h ↦
        (barDecode k p₁.2).symm.injective (congrArg ULift.down h),
     fun j i ↦ by
      simp only [fib, List.mem_map, toF, Option.map_some]
      constructor
      · rintro ⟨q, hq, hiq⟩
        have hq' : q = barDecode k p₁.2 i.down := by
          have := congrArg (fun u ↦ barDecode k p₁.2 u.down) hiq
          simpa using this
        subst hq'
        rw [(mem_barIdxFiber_iff f φ _ _).1 hq]
        simp only [Option.map_some, Option.some.injEq, Equiv.symm_apply_apply]
        exact ULift.ext rfl
      · intro h
        cases hb : barIdxToFun f φ (some (barDecode k p₁.2 i.down)) with
        | none => simp [hb] at h
        | some q =>
          simp only [hb, Option.map_some, Option.some.injEq] at h
          have hq : q = barDecode l p₂.2 j.down := by
            have := congrArg (fun u ↦ barDecode l p₂.2 u.down) h
            simpa using this
          subst hq
          exact ⟨barDecode k p₁.2 i.down, (mem_barIdxFiber_iff f φ _ _).2 hb,
            by simp only [Equiv.symm_apply_apply]; exact ULift.ext rfl⟩⟩⟩,
   ⟨fun i j hi hij ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
      simp only [toF] at hij
      cases hb : barIdxToFun f φ (some (barDecode k p₁.2 i.down)) with
      | none => simp [hb] at hij
      | some q =>
        simp only [hb, Option.map_some, Option.some.injEq] at hij
        have hqj : barDecode l p₂.2 j.down = q := by
          have := congrArg (fun u ↦ barDecode l p₂.2 u.down) hij
          simpa using this.symm
        rw [hqj]
        rcases hdi : barDecode k p₁.2 i.down with ⟨⟨i₀, c⟩, hc⟩
        rw [hdi] at hi hb
        dsimp only [barIdxToFun] at hb
        cases hφ : φ.1.1.1.toFun (some ⟨i₀⟩) with
        | none => simp [hφ] at hb
        | some j₀ =>
          have hj₀ : p₂.2.isModule j₀ = true := φ.2.1 ⟨i₀⟩ j₀ hi.1 hφ
          simp only [hφ, hj₀, ↓reduceDIte, hi.1, ↓reduceIte, Option.some.injEq] at hb
          subst hb
          have hc_last : c = Fin.last k := hi.2
          exact ⟨hj₀, by
            change cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = Fin.last l
            rw [hc_last]; exact cutPullback_last _ _⟩,
    fun j hj ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      rcases hdj : barDecode l p₂.2 j.down with ⟨⟨j₀, d⟩, hd⟩
      rw [hdj] at hj
      rcases hj with ⟨hj₀, hdlast⟩
      subst hdlast
      obtain ⟨es, m0, hφ, hes, hm0⟩ := φ.2.2 ⟨j₀⟩ hj₀
      let P : Fin (k + 1) → Bool :=
        fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = Fin.last l)
      obtain ⟨hcs_ne, hcs_getLast⟩ := filter_finRange_getLast_eq_last P
        (decide_eq_true (cutPullback_last _ _))
      have hfib_eq : barIdxFiber f φ ⟨(j₀, Fin.last l), hd⟩ =
          (if Fin.last l = 0 then
            es.map (fun i ↦ (⟨(i.down, Fin.last k), fun _ ↦ rfl⟩ : BarIdx k p₁.2))
          else []) ++
          (((List.finRange (k + 1)).filter P).dropLast.map fun c ↦
            (⟨(m0.down, c), fun hf ↦ absurd (hm0.symm.trans hf) (by decide)⟩ : BarIdx k p₁.2)) ++
          [⟨(m0.down, Fin.last k), fun hf ↦ absurd (hm0.symm.trans hf) (by decide)⟩] := by
        dsimp only [barIdxFiber]
        rw [ite_eq_left hj₀, hφ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, dite_eq_left hm0, flatMap_barIdx_false f es hes (Fin.last l),
          List.append_assoc]
        congr 1
        change ((List.finRange (k + 1)).filter P).map
          (fun c ↦ (⟨(m0.down, c), fun hf ↦ absurd (hm0.symm.trans hf) (by decide)⟩ :
            BarIdx k p₁.2)) = _
        conv_lhs => rw [← List.dropLast_append_getLast hcs_ne, hcs_getLast]
        rw [List.map_append, List.map_singleton]
      let pre := ((if Fin.last l = 0 then
            es.map (fun i ↦ (⟨(i.down, Fin.last k), fun _ ↦ rfl⟩ : BarIdx k p₁.2))
          else []) ++
          (((List.finRange (k + 1)).filter P).dropLast.map fun c ↦
            (⟨(m0.down, c), fun hf ↦ absurd (hm0.symm.trans hf) (by decide)⟩ :
            BarIdx k p₁.2))).map
          fun q ↦ ULift.up ((barDecode k p₁.2).symm q)
      let mIdx : ULift.{u} (Fin (barArity k p₁.2)) :=
        ULift.up ((barDecode k p₁.2).symm ⟨(m0.down, Fin.last k),
          fun hf ↦ absurd (hm0.symm.trans hf) (by decide)⟩)
      refine ⟨pre, mIdx, ?_, ?_, ?_⟩
      · dsimp only [fib, pre, mIdx]
        rw [hdj, hfib_eq, List.map_append, List.map_singleton]
      · intro u hu
        rw [List.mem_map] at hu
        obtain ⟨q, hq, rfl⟩ := hu
        change (p₁.2.isModule ⟨(barDecode k p₁.2 ((barDecode k p₁.2).symm q)).1.1⟩ &&
          decide ((barDecode k p₁.2 ((barDecode k p₁.2).symm q)).1.2 = Fin.last k)) = false
        rw [Equiv.apply_symm_apply, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        rcases List.mem_append.1 hq with hqe | hqc
        · by_cases hl0 : Fin.last l = 0
          · rw [ite_eq_left hl0, List.mem_map] at hqe
            obtain ⟨i, hi, rfl⟩ := hqe
            exact .inl (hes i hi)
          · rw [ite_eq_right hl0] at hqe; cases hqe
        · rw [List.mem_map] at hqc
          obtain ⟨c, hc, rfl⟩ := hqc
          refine .inr fun heq ↦ ?_
          have hnd : ((List.finRange (k + 1)).filter P).Nodup := (List.nodup_finRange _).filter _
          rw [← List.dropLast_append_getLast hcs_ne, hcs_getLast, List.nodup_append] at hnd
          exact hnd.2.2 c hc (Fin.last k) (List.mem_singleton_self _) heq
      · change (p₁.2.isModule ⟨(barDecode k p₁.2 mIdx.down).1.1⟩ &&
          decide ((barDecode k p₁.2 mIdx.down).1.2 = Fin.last k)) = true
        dsimp only [mIdx]
        rw [Equiv.apply_symm_apply]
        simp [hm0]⟩⟩

/-- The strict bar operator functor `barOp : (AsSmall Δ_+)ᵒᵖ × LM⊗ ⥤ LM⊗`. -/
def barOp : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ × LMObj.{u} ⥤ LMObj.{u} where
  obj := barOpObj
  map := barOpMap
  map_id p := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x
      cases x with
      | none => rfl
      | some u =>
        change (barIdxToFun (𝟙 (AsSmall.down.obj p.1.unop)) (𝟙 p.2)
          (some (barDecode _ p.2 u.down))).map
          (fun q ↦ ULift.up ((barDecode _ p.2).symm q)) = some u
        rcases hdu : barDecode _ p.2 u.down with ⟨⟨i, c⟩, hc⟩
        have hcut : cutPullback (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).1
            (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).2 c = c := by
          have hm : augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop)) =
              𝟙 (augToNegInf.obj (AsSmall.down.obj p.1.unop)) := augToNegInf.map_id _
          rw [hm]; exact cutPullback_id c
        dsimp only [barIdxToFun]
        have hid : (𝟙 p.2 : p.2 ⟶ p.2).1.1.1.toFun (some ⟨i⟩) = some ⟨i⟩ := rfl
        rw [hid]
        dsimp only
        by_cases hi : p.2.isModule ⟨i⟩ = true
        · rw [dite_eq_left hi, ite_eq_left hi]
          have hq : (⟨(i, cutPullback (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).1
              (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).2 c),
              fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩ : BarIdx _ p.2) = ⟨(i, c), hc⟩ :=
            Subtype.ext (Prod.ext rfl hcut)
          rw [hq, ← hdu]; simp
        · rw [dite_eq_right hi]
          have hcl : c = Fin.last _ := hc (Bool.eq_false_iff.2 hi)
          have hq : (⟨(i, Fin.last _), fun _ ↦ rfl⟩ : BarIdx _ p.2) = ⟨(i, c), hc⟩ :=
            Subtype.ext (Prod.ext rfl hcl.symm)
          rw [hq, ← hdu]; simp
    · funext j
      change (barIdxFiber (𝟙 (AsSmall.down.obj p.1.unop)) (𝟙 p.2) (barDecode _ p.2 j.down)).map
        (fun q ↦ ULift.up ((barDecode _ p.2).symm q)) = [j]
      rcases hdj : barDecode _ p.2 j.down with ⟨⟨i, c⟩, hc⟩
      have hcut : ∀ t, cutPullback (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).1
          (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).2 t = t := by
        intro t
        have hm : augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop)) =
            𝟙 (augToNegInf.obj (AsSmall.down.obj p.1.unop)) := augToNegInf.map_id _
        rw [hm]; exact cutPullback_id t
      have hfib : barIdxFiber (𝟙 (AsSmall.down.obj p.1.unop)) (𝟙 p.2) ⟨(i, c), hc⟩ =
          [⟨(i, c), hc⟩] := by
        dsimp only [barIdxFiber]
        have hid : (𝟙 p.2 : p.2 ⟶ p.2).1.1.2 ⟨i⟩ = [⟨i⟩] := rfl
        rw [hid]
        by_cases hi : p.2.isModule ⟨i⟩ = true
        · rw [ite_eq_left hi, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            dite_eq_left hi]
          have hnd : ((List.finRange ((augToNegInf.obj (AsSmall.down.obj p.1.unop)).size + 1)).filter
              (fun t ↦ decide (cutPullback (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).1
                (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).2 t = c))).Nodup :=
            (List.nodup_finRange _).filter _
          have hfilt : (List.finRange ((augToNegInf.obj (AsSmall.down.obj p.1.unop)).size + 1)).filter
              (fun t ↦ decide (cutPullback (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).1
                (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).2 t = c)) = [c] :=
            List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hnd
              (List.nodup_singleton _)).2 fun t ↦ by
                simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
                  List.mem_singleton]
                rw [hcut t])
          rw [hfilt]; rfl
        · rw [ite_eq_right hi]
          have hcl : c = Fin.last _ := hc (Bool.eq_false_iff.2 hi)
          simp [hcl]
      rw [hfib, ← hdj]; simp
  map_comp {p₁ p₂ p₃} α β := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x
      cases x with
      | none => rfl
      | some u =>
        let f := AsSmall.down.map β.1.unop
        let g := AsSmall.down.map α.1.unop
        let φ := α.2
        let ψ := β.2
        have hcomp_fib : ∀ q,
            barIdxFiber (f ≫ g) (φ ≫ ψ) q = (barIdxFiber f ψ q).flatMap (barIdxFiber g φ) :=
          fun q ↦ (barIdxFiber_comp f g φ ψ q).symm
        change (barIdxToFun (f ≫ g) (φ ≫ ψ) (some (barDecode _ p₁.2 u.down))).map
            (fun q ↦ ULift.up ((barDecode _ p₃.2).symm q)) =
          (barIdxToFun f ψ (((barIdxToFun g φ (some (barDecode _ p₁.2 u.down))).map
            (fun q ↦ ULift.up ((barDecode _ p₂.2).symm q))).map
            (fun v ↦ barDecode _ p₂.2 v.down))).map
            (fun q ↦ ULift.up ((barDecode _ p₃.2).symm q))
        rw [Option.map_map]
        let m := (augToNegInf.obj (AsSmall.down.obj p₂.1.unop)).size
        have hcomp_id : ((fun v : ULift.{u} (Fin (barArity m p₂.2)) ↦ barDecode m p₂.2 v.down) ∘
            (fun q : BarIdx m p₂.2 ↦ ULift.up ((barDecode m p₂.2).symm q))) = _root_.id := by
          funext q; exact Equiv.apply_symm_apply _ _
        rw [hcomp_id, Option.map_id]
        dsimp only [_root_.id]
        congr 1
        cases h1 : barIdxToFun g φ (some (barDecode _ p₁.2 u.down)) with
        | none =>
          cases h12 : barIdxToFun (f ≫ g) (φ ≫ ψ) (some (barDecode _ p₁.2 u.down)) with
          | none => rfl
          | some q =>
            have hmem := (mem_barIdxFiber_iff (f ≫ g) (φ ≫ ψ) q _).2 h12
            rw [hcomp_fib, List.mem_flatMap] at hmem
            obtain ⟨r, _, hr⟩ := hmem
            have h1' := (mem_barIdxFiber_iff g φ r _).1 hr
            rw [h1] at h1'; cases h1'
        | some r =>
          cases h2 : barIdxToFun f ψ (some r) with
          | none =>
            cases h12 : barIdxToFun (f ≫ g) (φ ≫ ψ) (some (barDecode _ p₁.2 u.down)) with
            | none => rfl
            | some q =>
              have hmem := (mem_barIdxFiber_iff (f ≫ g) (φ ≫ ψ) q _).2 h12
              rw [hcomp_fib, List.mem_flatMap] at hmem
              obtain ⟨r', hr'1, hr'2⟩ := hmem
              have heq := (mem_barIdxFiber_iff g φ r' _).1 hr'2
              rw [h1] at heq
              obtain rfl := Option.some.inj heq
              have h2' := (mem_barIdxFiber_iff f ψ q r).1 hr'1
              rw [h2] at h2'; cases h2'
          | some q =>
            have hr1 := (mem_barIdxFiber_iff g φ r _).2 h1
            have hq2 := (mem_barIdxFiber_iff f ψ q r).2 h2
            have hmem : barDecode _ p₁.2 u.down ∈ barIdxFiber (f ≫ g) (φ ≫ ψ) q := by
              rw [hcomp_fib, List.mem_flatMap]; exact ⟨r, hq2, hr1⟩
            exact (mem_barIdxFiber_iff (f ≫ g) (φ ≫ ψ) q _).1 hmem
    · funext j
      let f := AsSmall.down.map β.1.unop
      let g := AsSmall.down.map α.1.unop
      change (barIdxFiber (f ≫ g) (α.2 ≫ β.2) (barDecode _ p₃.2 j.down)).map
          (fun q ↦ ULift.up ((barDecode _ p₁.2).symm q)) =
        ((barIdxFiber f β.2 (barDecode _ p₃.2 j.down)).map
          (fun r ↦ ULift.up ((barDecode _ p₂.2).symm r))).flatMap
          (fun r ↦ (barIdxFiber g α.2 (barDecode _ p₂.2 r.down)).map
            (fun q ↦ ULift.up ((barDecode _ p₁.2).symm q)))
      rw [List.flatMap_map]
      simp only [Equiv.apply_symm_apply]
      have hfm :
          ((barIdxFiber f β.2 (barDecode _ p₃.2 j.down)).flatMap (barIdxFiber g α.2)).map
            (fun q ↦ ULift.up ((barDecode _ p₁.2).symm q)) =
          (barIdxFiber f β.2 (barDecode _ p₃.2 j.down)).flatMap
            (fun r ↦ (barIdxFiber g α.2 r).map
              (fun q ↦ ULift.up ((barDecode _ p₁.2).symm q))) :=
        List.map_flatMap
      rw [← hfm, barIdxFiber_comp]

private theorem flatMap_barCollapse_false {k : ℕ} {X : LMObj.{u}}
    (es : List (ULift.{u} (Fin X.base.arity))) (hes : ∀ i ∈ es, X.isModule i = false) :
    es.flatMap (fun i ↦
        if hi : X.isModule i = true then
          (List.finRange (k + 1)).map fun c ↦
            (⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩ : BarIdx k X)
        else
          [⟨(i.down, Fin.last k), fun _ ↦ rfl⟩]) =
      es.map fun i ↦ (⟨(i.down, Fin.last k), fun _ ↦ rfl⟩ : BarIdx k X) := by
  induction es with
  | nil => rfl
  | cons u t ih =>
    have hu := hes u List.mem_cons_self
    have ht : ∀ i ∈ t, X.isModule i = false := fun i hi ↦ hes i (List.mem_cons_of_mem _ hi)
    rw [List.flatMap_cons, dite_eq_right (by rw [hu]; decide), List.singleton_append,
      List.map_cons, ih ht]

/-- Component of `barCollapse` at `p = (I, X)`. -/
def barCollapseApp (p : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ × LMObj.{u}) :
    barOpObj.{u} p ⟶ p.2 :=
  let toF : Option (ULift.{u} (Fin (barArity (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size p.2))) →
      Option (ULift.{u} (Fin p.2.base.arity)) :=
    Option.map fun u ↦ ULift.up (barDecode (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size p.2 u.down).1.1
  let fib (i : ULift.{u} (Fin p.2.base.arity)) :
      List (ULift.{u} (Fin (barArity (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size p.2))) :=
    if hi : p.2.isModule i = true then
      (List.finRange ((augToNegInf.obj (AsSmall.down.obj p.1.unop)).size + 1)).map fun c ↦
        ULift.up ((barDecode (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size p.2).symm
          ⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩)
    else
      [ULift.up ((barDecode (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size p.2).symm
        ⟨(i.down, Fin.last (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size), fun _ ↦ rfl⟩)]
  ⟨⟨(⟨toF, rfl⟩, fib),
    ⟨fun i ↦ by
      dsimp only [fib]
      by_cases hi : p.2.isModule i = true
      · rw [dite_eq_left hi]
        exact (List.nodup_finRange _).map fun c₁ c₂ h ↦ by
          have := (barDecode _ p.2).symm.injective (congrArg ULift.down h)
          exact congrArg (fun z : BarIdx _ p.2 ↦ z.1.2) this
      · rw [dite_eq_right hi]; exact List.nodup_singleton _,
     fun i u ↦ by
      dsimp only [fib, toF]
      simp only [Option.map_some, Option.some.injEq]
      by_cases hi : p.2.isModule i = true
      · rw [dite_eq_left hi]
        simp only [List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨c, rfl⟩; simp
        · intro hu
          have hi' : (barDecode _ p.2 u.down).1.1 = i.down := congrArg ULift.down hu
          refine ⟨(barDecode _ p.2 u.down).1.2, ?_⟩
          apply ULift.ext
          apply (barDecode _ p.2).injective
          rw [Equiv.apply_symm_apply]
          exact Subtype.ext (Prod.ext hi'.symm rfl)
      · rw [dite_eq_right hi]
        simp only [List.mem_singleton]
        constructor
        · rintro rfl; simp
        · intro hu
          have hi' : (barDecode _ p.2 u.down).1.1 = i.down := congrArg ULift.down hu
          have hfalse : p.2.isModule ⟨(barDecode _ p.2 u.down).1.1⟩ = false := by
            rw [hi']; exact Bool.eq_false_iff.2 hi
          have hc' : (barDecode _ p.2 u.down).1.2 = Fin.last _ := (barDecode _ p.2 u.down).2 hfalse
          apply ULift.ext
          apply (barDecode _ p.2).injective
          rw [Equiv.apply_symm_apply]
          exact Subtype.ext (Prod.ext hi' hc')⟩⟩,
   ⟨fun u i hu hui ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
      simp only [toF, Option.map_some, Option.some.injEq] at hui
      subst hui; exact hu.1,
    fun i hi ↦ by
      have hne : List.finRange ((augToNegInf.obj (AsSmall.down.obj p.1.unop)).size + 1) ≠ [] := by
        simp [List.finRange_succ]
      have hlast : (List.finRange ((augToNegInf.obj (AsSmall.down.obj p.1.unop)).size + 1)).getLast hne =
          Fin.last (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size := by
        rw [List.getLast_eq_getElem hne]; simp [Fin.last]
      refine ⟨(List.finRange ((augToNegInf.obj (AsSmall.down.obj p.1.unop)).size + 1)).dropLast.map
          (fun c ↦ ULift.up ((barDecode (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size p.2).symm
            ⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩)),
        ULift.up ((barDecode (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size p.2).symm
          ⟨(i.down, Fin.last _), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩),
        ?_, ?_, ?_⟩
      · dsimp only [fib]
        rw [dite_eq_left hi]
        conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
        rw [List.map_append, List.map_singleton]
      · intro u hu
        rw [List.mem_map] at hu
        obtain ⟨c, hc, rfl⟩ := hu
        simp only [Equiv.apply_symm_apply, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        refine .inr fun heq ↦ ?_
        have hnd : (List.finRange ((augToNegInf.obj (AsSmall.down.obj p.1.unop)).size + 1)).Nodup :=
          List.nodup_finRange _
        rw [← List.dropLast_append_getLast hne, hlast, List.nodup_append] at hnd
        exact hnd.2.2 c hc (Fin.last _) (List.mem_singleton_self _) heq
      · simp [hi]⟩⟩

/-- The strict collapse natural transformation `barCollapse : barOp ⟶ Prod.snd`. -/
def barCollapse : barOp.{u} ⟶ CategoryTheory.Prod.snd _ _ where
  app := barCollapseApp
  naturality {p₁ p₂} α := by
    let f : AsSmall.down.obj p₂.1.unop ⟶ AsSmall.down.obj p₁.1.unop := AsSmall.down.map α.1.unop
    let φ : p₁.2 ⟶ p₂.2 := α.2
    let k := (augToNegInf.obj (AsSmall.down.obj p₁.1.unop)).size
    let l := (augToNegInf.obj (AsSmall.down.obj p₂.1.unop)).size
    have hfib_eq (j : ULift.{u} (Fin p₂.2.base.arity)) :
        ((if hj : p₂.2.isModule j = true then
            (List.finRange (l + 1)).map fun d ↦
              (⟨(j.down, d), fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩ : BarIdx l p₂.2)
          else
            [⟨(j.down, Fin.last l), fun _ ↦ rfl⟩]).flatMap (barIdxFiber f φ)) =
        (φ.1.1.2 j).flatMap fun i ↦
          if hi : p₁.2.isModule i = true then
            (List.finRange (k + 1)).map fun c ↦
              (⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩ : BarIdx k p₁.2)
          else
            [⟨(i.down, Fin.last k), fun _ ↦ rfl⟩] := by
      by_cases hj : p₂.2.isModule j = true
      · rw [dite_eq_left hj]
        obtain ⟨es, m0, hφ, hes, hm0⟩ := φ.2.2 j hj
        rw [hφ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          dite_eq_left hm0, flatMap_barCollapse_false es hes, List.flatMap_map]
        have hstep (d : Fin (l + 1)) :
            barIdxFiber f φ ⟨(j.down, d), fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩ =
            (if d = 0 then es.map (fun i ↦ (⟨(i.down, Fin.last k), fun _ ↦ rfl⟩ : BarIdx k p₁.2))
              else []) ++
            ((List.finRange (k + 1)).filter
              (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = d))).map
              fun c ↦ ⟨(m0.down, c), fun hf ↦ absurd (hm0.symm.trans hf) (by decide)⟩ := by
          dsimp only [barIdxFiber]
          rw [ite_eq_left hj, hφ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, dite_eq_left hm0, flatMap_barIdx_false f es hes d]
        have hfr : List.finRange (l + 1) = 0 :: (List.finRange l).map Fin.succ := List.finRange_succ
        rw [hfr, List.flatMap_cons, hstep 0, ite_eq_left rfl, List.append_assoc]
        congr 1
        have htail :
            ((List.finRange l).map Fin.succ).flatMap
              (fun d ↦ barIdxFiber f φ ⟨(j.down, d), fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩) =
            (((List.finRange l).map Fin.succ).flatMap
              (fun d ↦ (List.finRange (k + 1)).filter
                (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = d)))).map
              (fun c ↦ ⟨(m0.down, c), fun hf ↦ absurd (hm0.symm.trans hf) (by decide)⟩) := by
          rw [List.map_flatMap]
          apply List.flatMap_congr
          intro d hd
          rw [List.mem_map] at hd
          obtain ⟨d', _, rfl⟩ := hd
          rw [hstep d'.succ, ite_eq_right (Fin.succ_ne_zero d'), List.nil_append]
        rw [htail, ← List.map_append]
        congr 1
        have hflat := filter_finRange_flatMap_monotone (n := 0)
          (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2)
          (fun _ ↦ (0 : Fin 1)) (cutPullback_monotone _ _) 0
        simp only [decide_true, List.filter_true] at hflat
        have hstep2 :
            (List.finRange (l + 1)).flatMap
              (fun d ↦ (List.finRange (k + 1)).filter
                (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = d))) =
            ((List.finRange (k + 1)).filter
                (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = 0))) ++
              ((List.finRange l).map Fin.succ).flatMap
                (fun d ↦ (List.finRange (k + 1)).filter
                  (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = d))) := by
          rw [hfr, List.flatMap_cons]
        rw [← hstep2]
        exact hflat
      · rw [dite_eq_right hj, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        dsimp only [barIdxFiber]
        rw [ite_eq_right hj]
        have hall : ∀ i ∈ φ.1.1.2 j, p₁.2.isModule i = false := by
          intro i hi
          cases hx : p₁.2.isModule i with
          | false => rfl
          | true => exact absurd (φ.2.1 i j hx ((φ.1.2.2 j i).1 hi)) hj
        exact (flatMap_barCollapse_false (φ.1.1.2 j) hall).symm
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x
      cases x with
      | none =>
        exact ((barOp.map α ≫ barCollapseApp p₂).1.1.1.map_point).trans
          ((barCollapseApp p₁ ≫
            (CategoryTheory.Prod.snd (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ LMObj.{u}).map α).1.1.1.map_point).symm
      | some u =>
        rcases hdu : barDecode k p₁.2 u.down with ⟨⟨i, c⟩, hc⟩
        change ((barIdxToFun f φ (some (barDecode k p₁.2 u.down))).map
            (fun q ↦ ULift.up ((barDecode l p₂.2).symm q))).map
            (fun v ↦ ULift.up (barDecode l p₂.2 v.down).1.1) =
          φ.1.1.1.toFun (some ⟨(barDecode k p₁.2 u.down).1.1⟩)
        rw [hdu]
        dsimp only [barIdxToFun]
        cases hφ : φ.1.1.1.toFun (some ⟨i⟩) with
        | none => rfl
        | some j =>
          dsimp only
          by_cases hj : p₂.2.isModule j = true
          · rw [dite_eq_left hj]
            by_cases hi : p₁.2.isModule ⟨i⟩ = true
            · rw [ite_eq_left hi]; simp
            · rw [ite_eq_right hi]; simp
          · rw [dite_eq_right hj]; simp
    · funext j
      change ((if hj : p₂.2.isModule j = true then
            (List.finRange (l + 1)).map fun d ↦
              ULift.up ((barDecode l p₂.2).symm ⟨(j.down, d),
                fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩)
          else
            [ULift.up ((barDecode l p₂.2).symm ⟨(j.down, Fin.last l), fun _ ↦ rfl⟩)]).flatMap
          fun v ↦ (barIdxFiber f φ (barDecode l p₂.2 v.down)).map
            fun q ↦ ULift.up ((barDecode k p₁.2).symm q)) =
        (φ.1.1.2 j).flatMap fun i ↦
          if hi : p₁.2.isModule i = true then
            (List.finRange (k + 1)).map fun c ↦
              ULift.up ((barDecode k p₁.2).symm ⟨(i.down, c),
                fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩)
          else
            [ULift.up ((barDecode k p₁.2).symm ⟨(i.down, Fin.last k), fun _ ↦ rfl⟩)]
      have hL :
          ((if hj : p₂.2.isModule j = true then
              (List.finRange (l + 1)).map fun d ↦
                ULift.up ((barDecode l p₂.2).symm ⟨(j.down, d),
                  fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩)
            else
              [ULift.up ((barDecode l p₂.2).symm ⟨(j.down, Fin.last l), fun _ ↦ rfl⟩)]).flatMap
            fun v ↦ (barIdxFiber f φ (barDecode l p₂.2 v.down)).map
              fun q ↦ ULift.up ((barDecode k p₁.2).symm q)) =
          ((if hj : p₂.2.isModule j = true then
              (List.finRange (l + 1)).map fun d ↦
                (⟨(j.down, d), fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩ : BarIdx l p₂.2)
            else
              [⟨(j.down, Fin.last l), fun _ ↦ rfl⟩]).flatMap (barIdxFiber f φ)).map
            fun q ↦ ULift.up ((barDecode k p₁.2).symm q) := by
        by_cases hj : p₂.2.isModule j = true
        · rw [dite_eq_left hj, dite_eq_left hj, List.flatMap_map, List.flatMap_map,
            List.map_flatMap]
          simp only [Equiv.apply_symm_apply]
        · rw [dite_eq_right hj, dite_eq_right hj]; simp
      have hR :
          ((φ.1.1.2 j).flatMap fun i ↦
            if hi : p₁.2.isModule i = true then
              (List.finRange (k + 1)).map fun c ↦
                ULift.up ((barDecode k p₁.2).symm ⟨(i.down, c),
                  fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩)
            else
              [ULift.up ((barDecode k p₁.2).symm ⟨(i.down, Fin.last k), fun _ ↦ rfl⟩)]) =
          ((φ.1.1.2 j).flatMap fun i ↦
            if hi : p₁.2.isModule i = true then
              (List.finRange (k + 1)).map fun c ↦
                (⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩ : BarIdx k p₁.2)
            else
              [⟨(i.down, Fin.last k), fun _ ↦ rfl⟩]).map
            fun q ↦ ULift.up ((barDecode k p₁.2).symm q) := by
        rw [List.map_flatMap]
        apply List.flatMap_congr
        intro i _
        by_cases hi : p₁.2.isModule i = true
        · rw [dite_eq_left hi, dite_eq_left hi, List.map_map]; rfl
        · rw [dite_eq_right hi, dite_eq_right hi]; rfl
      rw [hL, hR, hfib_eq j]

/-! ### Exact boundary identities for `barOp` and `barCollapse` -/

/-- The empty ordinal vertex `[-1]` in `(AsSmall Δ_+)ᵒᵖ`. -/
abbrev augStar : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  op (AsSmall.up.obj WithInitial.star)

theorem barOp_star_obj (X : LMObj.{u}) : barOp.obj (augStar, X) = X := by
  rcases X with ⟨⟨n⟩, isM⟩
  change (⟨FinitePointed.obj (barArity 0 ⟨FinitePointed.obj n, isM⟩), _⟩ : LMObj.{u}) =
    ⟨FinitePointed.obj n, isM⟩
  congr 1
  funext i
  change (isM ⟨(barDecode 0 ⟨FinitePointed.obj n, isM⟩ i.down).1.1⟩ &&
      decide ((barDecode 0 ⟨FinitePointed.obj n, isM⟩ i.down).1.2 = Fin.last 0)) = isM i
  erw [barDecode_zero]
  change (isM ⟨i.down⟩ && decide ((0 : Fin 1) = Fin.last 0)) = isM i
  rw [show decide ((0 : Fin 1) = Fin.last 0) = true from rfl, Bool.and_true]
  rfl

theorem barCollapse_star (X : LMObj.{u}) :
    barCollapse.app (augStar, X) = eqToHom (barOp_star_obj X) := by
  have heq_hom : ∀ {A B : LMObj.{u}} (hAB : A = B) (u : ULift.{u} (Fin A.base.arity))
      (hu : u.down.val < B.base.arity),
      (eqToHom hAB).1.1.1.toFun (some u) = some ⟨⟨u.down.val, hu⟩⟩ := by
    rintro A _ rfl u _; rfl
  have heq_fib : ∀ {A B : LMObj.{u}} (hAB : A = B) (j : ULift.{u} (Fin B.base.arity))
      (hj : j.down.val < A.base.arity),
      (eqToHom hAB).1.1.2 j = [⟨⟨j.down.val, hj⟩⟩] := by
    rintro A _ rfl j _; rfl
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · apply Pointed.Hom.ext; funext x
    cases x with
    | none =>
      exact (barCollapse.app (augStar, X)).1.1.1.map_point.trans
        (eqToHom (barOp_star_obj X)).1.1.1.map_point.symm
    | some u =>
      have h1 : (barCollapse.app (augStar, X)).1.1.1.toFun (some u) =
          some ⟨(barDecode 0 X u.down).1.1⟩ := rfl
      rw [h1, heq_hom (barOp_star_obj X) u u.down.isLt]
      have hdec := barDecode_zero X u.down
      rw [hdec]; rfl
  · funext i
    rw [heq_fib (barOp_star_obj X) i i.down.isLt]
    change (if hi : X.isModule i = true then
        (List.finRange 1).map fun c ↦
          ULift.up ((barDecode 0 X).symm ⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩)
      else
        [ULift.up ((barDecode 0 X).symm ⟨(i.down, Fin.last 0), fun _ ↦ rfl⟩)]) = [i]
    by_cases hi : X.isModule i = true
    · rw [dite_eq_left hi]; simp [barDecode_symm_zero]; rfl
    · rw [dite_eq_right hi]; simp [barDecode_symm_zero]; rfl

theorem mCount_assocToLM (A : AssocObj.{u}) : mCount (assocToLM.obj A) = 0 := by
  dsimp only [mCount, mSlots, assocToLM]
  simp

theorem barArity_assocToLM (k : ℕ) (A : AssocObj.{u}) :
    barArity k (assocToLM.obj A) = A.base.arity := by
  dsimp only [barArity]
  rw [mCount_assocToLM, Nat.zero_mul, Nat.add_zero]

theorem barOp_assocToLM_obj (I : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) (A : AssocObj.{u}) :
    barOp.obj (I, assocToLM.obj A) = assocToLM.obj A := by
  have ha : barArity (augToNegInf.obj (AsSmall.down.obj I.unop)).size (assocToLM.obj A) =
      A.base.arity := barArity_assocToLM _ A
  have hmk : ∀ {n m : ℕ}, n = m →
      (⟨FinitePointed.obj n, fun _ ↦ false⟩ : LMObj.{u}) = ⟨FinitePointed.obj m, fun _ ↦ false⟩ := by
    rintro n _ rfl; rfl
  exact hmk ha

/-- Exact equality of functors `((𝟭 _) × assocToLM) ⋙ barOp = Prod.snd ⋙ assocToLM`. -/
theorem barOp_comp_assocToLM :
    Functor.prod (𝟭 (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) assocToLM.{u} ⋙ barOp.{u} =
      CategoryTheory.Prod.snd _ _ ⋙ assocToLM.{u} := by
  refine CategoryTheory.Functor.ext (fun p ↦ barOp_assocToLM_obj p.1 p.2) fun p₁ p₂ α ↦ ?_
  have h2 := barOp_assocToLM_obj p₂.1 p₂.2
  have hcol (I : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) (A : AssocObj.{u}) :
      barCollapse.app (I, assocToLM.obj A) = eqToHom (barOp_assocToLM_obj I A) := by
    let k := (augToNegInf.obj (AsSmall.down.obj I.unop)).size
    have ha : barArity k (assocToLM.obj A) = A.base.arity := barArity_assocToLM k A
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x
      cases x with
      | none =>
        exact (barCollapse.app (I, assocToLM.obj A)).1.1.1.map_point.trans
          (eqToHom (barOp_assocToLM_obj I A)).1.1.1.map_point.symm
      | some u =>
        have hlt : u.down.val < A.base.arity := by rw [← ha]; exact u.down.isLt
        have hL : (barCollapse.app (I, assocToLM.obj A)).1.1.1.toFun (some u) =
            some (ULift.up ⟨u.down.val, hlt⟩) := by
          change some (ULift.up (barDecode k (assocToLM.obj A) u.down).1.1) = _
          rw [barDecode_lt k (assocToLM.obj A) u.down hlt]
        rw [hL]
        have hR : ∀ {X Y : LMObj.{u}} (hXY : X = Y) (u : ULift.{u} (Fin X.base.arity))
            (hu : u.down.val < Y.base.arity),
            (eqToHom hXY).1.1.1.toFun (some u) = some ⟨⟨u.down.val, hu⟩⟩ := by
          rintro X _ rfl u hu; rfl
        exact (hR (barOp_assocToLM_obj I A) u hlt).symm
    · funext i
      have hR : ∀ {X Y : LMObj.{u}} (hXY : X = Y) (j : ULift.{u} (Fin Y.base.arity))
          (hj : j.down.val < X.base.arity),
          (eqToHom hXY).1.1.2 j = [⟨⟨j.down.val, hj⟩⟩] := by
        rintro X _ rfl j hj; rfl
      have hi_lt : i.down.val < (barOp.obj (I, assocToLM.obj A)).base.arity := by
        change i.down.val < barArity k (assocToLM.obj A)
        rw [ha]; exact i.down.isLt
      rw [hR (barOp_assocToLM_obj I A) i hi_lt]
      change [ULift.up ((barDecode k (assocToLM.obj A)).symm ⟨(i.down, Fin.last k), fun _ ↦ rfl⟩)] = _
      congr 1; apply ULift.ext; apply Fin.ext
      exact barDecode_symm_last k (assocToLM.obj A) ⟨(i.down, Fin.last k), fun _ ↦ rfl⟩ rfl
  have hnat := barCollapse.naturality
    (show (p₁.1, assocToLM.obj p₁.2) ⟶ (p₂.1, assocToLM.obj p₂.2) from (α.1, assocToLM.map α.2))
  rw [hcol p₁.1 p₁.2, hcol p₂.1 p₂.2] at hnat
  have hnat' := congrArg (· ≫ eqToHom h2.symm) hnat
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hnat'
  exact hnat'

/-- Exact equality of `barOp.obj (I, objM)` and `barNegInfFunctor.obj (op (augToNegInf.obj I))`. -/
theorem barOp_objM_eq_barNegInf_obj (I : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
    barOp.obj (I, objM.{u}) =
      barNegInfFunctor.obj (op (augToNegInf.obj (AsSmall.down.obj I.unop))) := by
  let k := (augToNegInf.obj (AsSmall.down.obj I.unop)).size
  have hm : mCount objM.{u} = 1 := rfl
  have ha : barArity k objM.{u} = 1 + k := by
    dsimp only [barArity]; rw [hm, Nat.one_mul]
  have hdec (p : Fin (barArity k objM.{u})) :
      (barDecode k objM.{u} p).1.2 = Fin.last k ↔ p.val = 0 := by
    by_cases h0 : p.val = 0
    · have hlt : p.val < 1 := by omega
      rw [barDecode_lt k objM.{u} p hlt]
      simp [h0]
    · have hnot : ¬ (p.val < 1) := by omega
      have hp_lt : p.val < 1 + k := by simpa [ha] using p.isLt
      have hlt : p.val - 1 < k := by omega
      have hk : 0 < k := by omega
      have hval : (barDecode k objM.{u} p).1.2.val = (p.val - 1) % k :=
        barDecode_ge k objM.{u} p hnot
      have hmod : (p.val - 1) % k < k := Nat.mod_lt _ hk
      constructor
      · intro heq
        have := congrArg Fin.val heq
        rw [hval, Fin.val_last] at this
        omega
      · intro hp0; exact absurd hp0 h0
  change (⟨FinitePointed.obj (barArity k objM.{u}),
      fun p ↦ true && decide ((barDecode k objM.{u} p.down).1.2 = Fin.last k)⟩ : LMObj.{u}) =
    ⟨FinitePointed.obj (1 + k), fun p ↦ decide (p.down.val = 0)⟩
  have hfn : (fun p : ULift.{u} (Fin (barArity k objM.{u})) ↦
      true && decide ((barDecode k objM.{u} p.down).1.2 = Fin.last k)) =
      fun p ↦ decide (p.down.val = 0) := by
    funext p; rw [Bool.true_and, decide_eq_decide]; exact hdec p.down
  rw [hfn]
  have hmk : ∀ {n m : ℕ}, n = m →
      (⟨FinitePointed.obj n, fun p ↦ decide (p.down.val = 0)⟩ : LMObj.{u}) =
        ⟨FinitePointed.obj m, fun p ↦ decide (p.down.val = 0)⟩ := by
    rintro n _ rfl; rfl
  exact hmk ha

/-- Exact equality of functors `barOp (-, objM) = (AsSmall.down ⋙ augToNegInf).op ⋙ barNegInfFunctor`. -/
theorem barOp_objM_eq_barNegInf :
    Functor.diag (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ ⋙
      Functor.prod (𝟭 (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ)
        ((Functor.const (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ).obj objM.{u}) ⋙
      barOp.{u} =
    (AsSmall.down ⋙ augToNegInf).op ⋙ barNegInfFunctor.{u} := by
  have hdec (k : ℕ) (p : Fin (1 + k)) :
      (barDecode k objM.{u} ⟨p.val, by
        dsimp only [barArity]; rw [show mCount objM.{u} = 1 from rfl, Nat.one_mul]; exact p.isLt⟩).1.2 =
        barShiftEquiv k p := by
    by_cases h0 : p.val = 0
    · have hlt : p.val < 1 := by omega
      rw [barDecode_lt k objM.{u} _ hlt, barShiftEquiv_zero k p h0]
    · have hnot : ¬ (p.val < 1) := by omega
      have hlt : p.val - 1 < k := by have := p.isLt; omega
      apply Fin.ext
      rw [barDecode_ge k objM.{u} _ hnot, Nat.mod_eq_of_lt hlt]
      change p.val - 1 = (if h : p.val = 0 then Fin.last k else ⟨p.val - 1, _⟩).val
      rw [dite_eq_right h0]
  have hsymm (k : ℕ) (c : Fin (k + 1)) :
      ((barDecode k objM.{u}).symm ⟨(0, c), fun hf ↦ by cases hf⟩).val =
        ((barShiftEquiv k).symm c).val := by
    by_cases hc : c = Fin.last k
    · subst hc
      rw [barDecode_symm_last k objM.{u} _ rfl, barShiftEquiv_symm_last k]; rfl
    · rw [barDecode_symm_ne_last k objM.{u} _ hc]
      change 1 + (mSlots objM.{u}).idxOf 0 * k + c.val =
        (if h : c = Fin.last k then (⟨0, by omega⟩ : Fin (1 + k))
          else ⟨c.val + 1, by have := c.isLt; have : c.val ≠ k := fun he ↦ h (Fin.ext he); omega⟩).val
      rw [dite_eq_right hc]
      have hidx : (mSlots objM.{u}).idxOf 0 = 0 := rfl
      rw [hidx, Nat.zero_mul, Nat.add_zero, Nat.add_comm]
  refine CategoryTheory.Functor.ext (fun I ↦ barOp_objM_eq_barNegInf_obj I) fun I₁ I₂ f ↦ ?_
  suffices hsq :
      barOp.map (show (I₁, objM.{u}) ⟶ (I₂, objM.{u}) from (f, 𝟙 objM.{u})) ≫
        eqToHom (barOp_objM_eq_barNegInf_obj I₂) =
      eqToHom (barOp_objM_eq_barNegInf_obj I₁) ≫
        barNegInfFunctor.map (augToNegInf.map (AsSmall.down.map f.unop)).op by
    have hsq' := congrArg (· ≫ eqToHom (barOp_objM_eq_barNegInf_obj I₂).symm) hsq
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hsq'
    exact hsq'
  let k := (augToNegInf.obj (AsSmall.down.obj I₁.unop)).size
  let l := (augToNegInf.obj (AsSmall.down.obj I₂.unop)).size
  have ha₁ : barArity k objM.{u} = 1 + k := by
    dsimp only [barArity]; rw [show mCount objM.{u} = 1 from rfl, Nat.one_mul]
  have ha₂ : barArity l objM.{u} = 1 + l := by
    dsimp only [barArity]; rw [show mCount objM.{u} = 1 from rfl, Nat.one_mul]
  have heq_hom {A B : LMObj.{u}} (hA : A = B) (u : ULift.{u} (Fin A.base.arity)) :
      (eqToHom hA).1.1.1.toFun (some u) =
        some ⟨⟨u.down.val, by rw [← hA]; exact u.down.isLt⟩⟩ := by
    subst hA; rfl
  have heq_fib {A B : LMObj.{u}} (hA : A = B) (j : ULift.{u} (Fin B.base.arity)) :
      (eqToHom hA).1.1.2 j = [⟨⟨j.down.val, by rw [hA]; exact j.down.isLt⟩⟩] := by
    subst hA; rfl
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · apply Pointed.Hom.ext; funext x
    cases x with
    | none =>
      exact ((barOp.map (show (I₁, objM.{u}) ⟶ (I₂, objM.{u}) from (f, 𝟙 objM.{u})) ≫
          eqToHom (barOp_objM_eq_barNegInf_obj I₂)).1.1.1.map_point).trans
        ((eqToHom (barOp_objM_eq_barNegInf_obj I₁) ≫
          barNegInfFunctor.map (augToNegInf.map (AsSmall.down.map f.unop)).op).1.1.1.map_point).symm
    | some u =>
      change (eqToHom (barOp_objM_eq_barNegInf_obj I₂)).1.1.1.toFun
          ((barOp.map (show (I₁, objM.{u}) ⟶ (I₂, objM.{u}) from (f, 𝟙 objM.{u}))).1.1.1.toFun (some u)) =
        (barNegInfFunctor.map (augToNegInf.map (AsSmall.down.map f.unop)).op).1.1.1.toFun
          ((eqToHom (barOp_objM_eq_barNegInf_obj I₁)).1.1.1.toFun (some u))
      rw [heq_hom (barOp_objM_eq_barNegInf_obj I₁) u]
      have hL : (barOp.map (show (I₁, objM.{u}) ⟶ (I₂, objM.{u}) from (f, 𝟙 objM.{u}))).1.1.1.toFun
            (some u) =
          some (ULift.up ((barDecode l objM.{u}).symm
            ⟨(0, cutPullback (augToNegInf.map (AsSmall.down.map f.unop)).1
              (augToNegInf.map (AsSmall.down.map f.unop)).2
              (barDecode k objM.{u} u.down).1.2), fun hf ↦ by cases hf⟩)) := by
        rcases hdu : barDecode k objM.{u} u.down with ⟨⟨i, c⟩, hc⟩
        have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        subst hi
        change (barIdxToFun (AsSmall.down.map f.unop) (𝟙 objM.{u})
          (some (barDecode k objM.{u} u.down))).map
          (fun q ↦ ULift.up ((barDecode l objM.{u}).symm q)) = _
        rw [hdu]
        rfl
      rw [hL]
      erw [heq_hom (barOp_objM_eq_barNegInf_obj I₂)]
      apply congrArg some; apply ULift.ext; apply Fin.ext
      change ((barDecode l objM.{u}).symm _).val = ((barShiftEquiv l).symm _).val
      rw [hsymm l]
      congr 2
      apply congrArg (cutPullback (augToNegInf.map (AsSmall.down.map f.unop)).1
        (augToNegInf.map (AsSmall.down.map f.unop)).2)
      exact hdec k ⟨u.down.val, by rw [← ha₁]; exact u.down.isLt⟩
  · funext d
    change ((eqToHom (barOp_objM_eq_barNegInf_obj I₂)).1.1.2 d).flatMap
        (barOp.map (show (I₁, objM.{u}) ⟶ (I₂, objM.{u}) from (f, 𝟙 objM.{u}))).1.1.2 =
      ((barNegInfFunctor.map (augToNegInf.map (AsSmall.down.map f.unop)).op).1.1.2 d).flatMap
        (eqToHom (barOp_objM_eq_barNegInf_obj I₁)).1.1.2
    rw [heq_fib (barOp_objM_eq_barNegInf_obj I₂) d, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hR : ((barNegInfFunctor.map (augToNegInf.map (AsSmall.down.map f.unop)).op).1.1.2 d).flatMap
        (eqToHom (barOp_objM_eq_barNegInf_obj I₁)).1.1.2 =
        ((List.finRange (k + 1)).filter
          (fun c ↦ decide (cutPullback (augToNegInf.map (AsSmall.down.map f.unop)).1
            (augToNegInf.map (AsSmall.down.map f.unop)).2 c = barShiftEquiv l d.down))).map
          (fun c ↦ ULift.up ⟨((barShiftEquiv k).symm c).val,
            by change ((barShiftEquiv k).symm c).val < barArity k objM.{u}
               rw [ha₁]; exact ((barShiftEquiv k).symm c).isLt⟩) := by
      have hfm : ∀ L : List (Fin (k + 1)),
          (L.map (fun c ↦ ULift.up ((barShiftEquiv k).symm c))).flatMap
            (eqToHom (barOp_objM_eq_barNegInf_obj I₁)).1.1.2 =
          L.map (fun c ↦ ULift.up ⟨((barShiftEquiv k).symm c).val,
            by change ((barShiftEquiv k).symm c).val < barArity k objM.{u}
               rw [ha₁]; exact ((barShiftEquiv k).symm c).isLt⟩) := by
        intro L
        induction L with
        | nil => rfl
        | cons c t ih =>
          rw [List.map_cons, List.map_cons]
          erw [List.flatMap_cons, heq_fib (barOp_objM_eq_barNegInf_obj I₁)]
          rw [List.singleton_append, ih]
      exact hfm _
    rw [hR]
    change (barIdxFiber (AsSmall.down.map f.unop) (𝟙 objM.{u}) (barDecode l objM.{u} _)).map
        (fun q ↦ ULift.up ((barDecode k objM.{u}).symm q)) = _
    have hdec_d : (barDecode l objM.{u} ⟨d.down.val, by rw [ha₂]; exact d.down.isLt⟩).1.2 =
        barShiftEquiv l d.down := hdec l d.down
    rcases hdd : barDecode l objM.{u} ⟨d.down.val, by rw [ha₂]; exact d.down.isLt⟩ with ⟨⟨j, c0⟩, hj⟩
    rw [hdd] at hdec_d
    have hj0 : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst hj0
    dsimp only at hdec_d
    subst hdec_d
    dsimp only [barIdxFiber]
    have h1 : (𝟙 objM.{u} : objM.{u} ⟶ objM.{u}).1.1.2 ⟨0⟩ = [⟨0⟩] := rfl
    erw [hdd]
    rw [ite_eq_left rfl, h1, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      dite_eq_left rfl, List.map_map]
    apply List.map_congr_left
    intro c _
    apply ULift.ext; apply Fin.ext
    exact hsymm k c

/-! ### Part 3: Bar action on `LModObjOfMonad C T`, `barFamily`, `barSplit`, and `barSimplicial` -/

/-- Product isomorphism `nerve A ⊗ nerve B ≅ nerve (A × B)`. -/
def nerveProdIso (A B : Type u) [SmallCategory A] [SmallCategory B] :
    nerve A ⊗ nerve B ≅ nerve (A × B) where
  hom := nerveProdComparison A B
  inv :=
    { app _ := ↾fun x ↦ (x ⋙ CategoryTheory.Prod.fst A B, x ⋙ CategoryTheory.Prod.snd A B)
      naturality _ _ _ := rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
    change (((nerveProdComparison A B).app n x) ⋙ CategoryTheory.Prod.fst A B,
      ((nerveProdComparison A B).app n x) ⋙ CategoryTheory.Prod.snd A B) = x
    rw [HigherToposTheory.nerveProdComparison_app]
    exact Prod.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp; rfl)
      (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp; rfl)
  inv_hom_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
    have happ := HigherToposTheory.nerveProdComparison_app A B n
      (x ⋙ CategoryTheory.Prod.fst A B, x ⋙ CategoryTheory.Prod.snd A B)
    change (nerveProdComparison A B).app n
      (x ⋙ CategoryTheory.Prod.fst A B, x ⋙ CategoryTheory.Prod.snd A B) = x
    rw [happ]
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
      apply Prod.ext <;> (simp; rfl)

theorem nerveProdIso_inv_comp_fst {A B : Type u} [SmallCategory A] [SmallCategory B] :
    (nerveProdIso A B).inv ≫ fst (nerve A) (nerve B) =
      nerveMap (CategoryTheory.Prod.fst A B) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

theorem nerveProdIso_inv_comp_snd {A B : Type u} [SmallCategory A] [SmallCategory B] :
    (nerveProdIso A B).inv ≫ snd (nerve A) (nerve B) =
      nerveMap (CategoryTheory.Prod.snd A B) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

theorem nerveProdIso_hom_comp_snd {A B : Type u} [SmallCategory A] [SmallCategory B] :
    (nerveProdIso A B).hom ≫ nerveMap (CategoryTheory.Prod.snd A B) =
      snd (nerve A) (nerve B) := by
  rw [← nerveProdIso_inv_comp_snd, Iso.hom_inv_id_assoc]

theorem nerveProdIso_hom_comp_fst {A B : Type u} [SmallCategory A] [SmallCategory B] :
    (nerveProdIso A B).hom ≫ nerveMap (CategoryTheory.Prod.fst A B) =
      fst (nerve A) (nerve B) := by
  rw [← nerveProdIso_inv_comp_fst, Iso.hom_inv_id_assoc]

theorem nerveProdIso_naturality {A₁ A₂ B₁ B₂ : Type u}
    [SmallCategory A₁] [SmallCategory A₂] [SmallCategory B₁] [SmallCategory B₂]
    (F : A₁ ⥤ A₂) (G : B₁ ⥤ B₂) :
    (nerveMap F ⊗ₘ nerveMap G) ≫ (nerveProdIso A₂ B₂).hom =
      (nerveProdIso A₁ B₁).hom ≫ nerveMap (Functor.prod F G) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
  change (nerveProdComparison A₂ B₂).app d (p.1 ⋙ F, p.2 ⋙ G) =
    ((nerveProdComparison A₁ B₁).app d p) ⋙ Functor.prod F G
  erw [HigherToposTheory.nerveProdComparison_app, HigherToposTheory.nerveProdComparison_app]
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    apply Prod.ext <;> (simp; rfl)

private theorem isHomLift_lmForget_iff {X Y : LMObj.{u}} {f : X.base ⟶ Y.base} (φ : X ⟶ Y) :
    lmForget.{u}.IsHomLift f φ ↔ φ.1.1.1 = f :=
  ⟨fun h ↦ (@IsHomLift.eq_of_isHomLift _ _ _ _ lmForget X Y f φ h).symm,
    fun h ↦ h ▸ IsHomLift.map (p := lmForget) φ⟩

/-- Every morphism in `LMObj` whose underlying `FinitePointed` morphism is inert is
strongly cocartesian for `lmForget : LMObj ⥤ FinitePointed`. -/
theorem isStronglyCocartesian_lmForget_of_inert {X Y : LMObj.{u}} (ψ : X ⟶ Y)
    (hψ : HASpec.BarrBeck.inert ψ.1.1.1) :
    lmForget.{u}.IsStronglyCocartesian (lmForget.{u}.map ψ) ψ where
  universal_property' {Z} g α hα := by
    have hg : ψ.1.1.1 ≫ g = α.1.1.1 := ((isHomLift_lmForget_iff α).1 hα).symm
    have hfib_len : ∀ j : ULift.{u} (Fin Y.base.arity),
        ∃ i : ULift.{u} (Fin X.base.arity), ψ.1.1.2 j = [i] := by
      intro j
      obtain ⟨x, hx, huniq⟩ := hψ j
      cases x with
      | none => rw [ψ.1.1.1.map_point] at hx; cases hx
      | some i =>
        refine ⟨i, List.perm_singleton.1 ?_⟩
        rw [List.perm_ext_iff_of_nodup (ψ.1.2.1 j) (List.nodup_singleton i)]
        intro a
        rw [ψ.1.2.2 j a, List.mem_singleton]
        exact ⟨fun ha ↦ Option.some.inj (huniq (some a) ha), fun ha ↦ ha ▸ hx⟩
    have hisM : ∀ (i : ULift.{u} (Fin X.base.arity)) (j : ULift.{u} (Fin Y.base.arity)),
        ψ.1.1.1.toFun (some i) = some j → X.isModule i = Y.isModule j := by
      intro i j hij
      cases hY : Y.isModule j with
      | true =>
        obtain ⟨es, x₀, hψj, _, hx₀⟩ := ψ.2.2 j hY
        obtain ⟨i₀, hi₀⟩ := hfib_len j
        have heq : es ++ [x₀] = [i₀] := hψj.symm.trans hi₀
        have hmem : i ∈ ψ.1.1.2 j := (ψ.1.2.2 j i).2 hij
        rw [hi₀, List.mem_singleton] at hmem
        have hx₀_eq : x₀ = i₀ := by
          have hm : x₀ ∈ es ++ [x₀] := List.mem_append_right _ (List.mem_singleton_self _)
          rw [heq, List.mem_singleton] at hm
          exact hm
        rw [hmem, ← hx₀_eq, hx₀]
      | false =>
        cases hX : X.isModule i with
        | false => rfl
        | true => exact absurd ((ψ.2.1 i j hX hij).symm.trans hY) (by decide)
    let pre (j : ULift.{u} (Fin Y.base.arity)) : ULift.{u} (Fin X.base.arity) :=
      Classical.choose (hfib_len j)
    have hpre (j : ULift.{u} (Fin Y.base.arity)) : ψ.1.1.2 j = [pre j] :=
      Classical.choose_spec (hfib_len j)
    have hpre_fun (j : ULift.{u} (Fin Y.base.arity)) : ψ.1.1.1.toFun (some (pre j)) = some j :=
      (ψ.1.2.2 j (pre j)).1 (by rw [hpre j]; exact List.mem_singleton_self _)
    have hpre_eq : ∀ (i : ULift.{u} (Fin X.base.arity)) (j : ULift.{u} (Fin Y.base.arity)),
        ψ.1.1.1.toFun (some i) = some j → i = pre j := by
      intro i j hij
      have hm : i ∈ ψ.1.1.2 j := (ψ.1.2.2 j i).2 hij
      rw [hpre j, List.mem_singleton] at hm
      exact hm
    let fib (k : ULift.{u} (Fin Z.base.arity)) : List (ULift.{u} (Fin Y.base.arity)) :=
      (α.1.1.2 k).filterMap (fun i ↦ ψ.1.1.1.toFun (some i))
    have hfib_flat (k : ULift.{u} (Fin Z.base.arity)) :
        (fib k).flatMap ψ.1.1.2 = α.1.1.2 k := by
      have hstep : ∀ L : List (ULift.{u} (Fin X.base.arity)),
          (∀ i ∈ L, α.1.1.1.toFun (some i) = some k) →
          (L.filterMap (fun i ↦ ψ.1.1.1.toFun (some i))).flatMap ψ.1.1.2 = L := by
        intro L hL
        induction L with
        | nil => rfl
        | cons a t ih =>
          have ha : α.1.1.1.toFun (some a) = some k := hL a (List.mem_cons_self ..)
          have hga : g.toFun (ψ.1.1.1.toFun (some a)) = some k := by
            have := congrArg (fun h : X.base ⟶ Z.base ↦ h.toFun (some a)) hg
            exact this.trans ha
          cases hψa : ψ.1.1.1.toFun (some a) with
          | none =>
            rw [hψa] at hga
            exact Option.noConfusion (g.map_point.symm.trans hga)
          | some j =>
            rw [List.filterMap_cons, hψa, List.flatMap_cons, hpre j, ← hpre_eq a j hψa,
              List.singleton_append, ih (fun i hi ↦ hL i (List.mem_cons_of_mem _ hi))]
      exact hstep (α.1.1.2 k) (fun i hi ↦ (α.1.2.2 k i).1 hi)
    have hfib_mem (k : ULift.{u} (Fin Z.base.arity)) (j : ULift.{u} (Fin Y.base.arity)) :
        j ∈ fib k ↔ g.toFun (some j) = some k := by
      simp only [fib, List.mem_filterMap]
      constructor
      · rintro ⟨i, hi, hij⟩
        have ha : α.1.1.1.toFun (some i) = some k := (α.1.2.2 k i).1 hi
        have hga : g.toFun (ψ.1.1.1.toFun (some i)) = some k := by
          have := congrArg (fun h : X.base ⟶ Z.base ↦ h.toFun (some i)) hg
          exact this.trans ha
        rwa [hij] at hga
      · intro hgj
        refine ⟨pre j, (α.1.2.2 k (pre j)).2 ?_, hpre_fun j⟩
        have h1 := congrArg (fun h : X.base ⟶ Z.base ↦ h.toFun (some (pre j))) hg
        exact h1.symm.trans ((congrArg g.toFun (hpre_fun j)).trans hgj)
    have hfib_nodup (k : ULift.{u} (Fin Z.base.arity)) : (fib k).Nodup := by
      have hnd : ((fib k).flatMap ψ.1.1.2).Nodup := by rw [hfib_flat k]; exact α.1.2.1 k
      have hmap : (fib k).flatMap ψ.1.1.2 = (fib k).map pre := by
        induction (fib k) with
        | nil => rfl
        | cons j t ih => rw [List.flatMap_cons, hpre j, List.singleton_append, List.map_cons, ih]
      rw [hmap] at hnd
      exact List.Nodup.of_map pre hnd
    let β : Y ⟶ Z :=
      ⟨⟨(g, fib), ⟨hfib_nodup, hfib_mem⟩⟩,
       ⟨fun j k hj hjk ↦ by
          have hi : X.isModule (pre j) = true := (hisM (pre j) j (hpre_fun j)).trans hj
          have hα' : α.1.1.1.toFun (some (pre j)) = some k := by
            have h1 := congrArg (fun h : X.base ⟶ Z.base ↦ h.toFun (some (pre j))) hg
            exact h1.symm.trans ((congrArg g.toFun (hpre_fun j)).trans hjk)
          exact α.2.1 (pre j) k hi hα',
        fun k hk ↦ by
          obtain ⟨es, x₀, hαk, hes, hx₀⟩ := α.2.2 k hk
          have hx₀_ne : ψ.1.1.1.toFun (some x₀) ≠ none := by
            intro hnone
            have hαx : α.1.1.1.toFun (some x₀) = some k :=
              (α.1.2.2 k x₀).1 (by rw [hαk]; exact List.mem_append_right _ (List.mem_singleton_self _))
            have h1 := congrArg (fun h : X.base ⟶ Z.base ↦ h.toFun (some x₀)) hg
            change g.toFun (ψ.1.1.1.toFun (some x₀)) = α.1.1.1.toFun (some x₀) at h1
            rw [hnone, hαx] at h1
            exact Option.noConfusion (g.map_point.symm.trans h1)
          obtain ⟨y₀, hy₀⟩ := Option.ne_none_iff_exists'.1 hx₀_ne
          refine ⟨es.filterMap (fun i ↦ ψ.1.1.1.toFun (some i)), y₀, ?_, ?_, ?_⟩
          · dsimp only [fib]
            rw [hαk, List.filterMap_append, List.filterMap_cons, hy₀, List.filterMap_nil]
          · intro j hj
            rw [List.mem_filterMap] at hj
            obtain ⟨i, hi, hij⟩ := hj
            exact (hisM i j hij).symm.trans (hes i hi)
          · exact (hisM x₀ y₀ hy₀).symm.trans hx₀⟩⟩
    refine ⟨β, ⟨(isHomLift_lmForget_iff β).2 rfl, ?_⟩, ?_⟩
    · apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact hg
      · funext k; exact hfib_flat k
    · intro β' ⟨hβ'_lift, hcomp⟩
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact (isHomLift_lmForget_iff β').1 hβ'_lift
      · funext k
        have h1 : (β'.1.1.2 k).flatMap ψ.1.1.2 = (fib k).flatMap ψ.1.1.2 :=
          (congrArg (fun h : X ⟶ Z ↦ h.1.1.2 k) hcomp).trans (hfib_flat k).symm
        have hmap : ∀ L : List (ULift.{u} (Fin Y.base.arity)), L.flatMap ψ.1.1.2 = L.map pre := by
          intro L; induction L with
          | nil => rfl
          | cons j t ih => rw [List.flatMap_cons, hpre j, List.singleton_append, List.map_cons, ih]
        rw [hmap, hmap] at h1
        exact List.map_injective_iff.2 (fun j₁ j₂ h ↦
          Option.some.inj ((hpre_fun j₁).symm.trans
            ((congrArg (fun i ↦ ψ.1.1.1.toFun (some i)) h).trans (hpre_fun j₂)))) h1

/-- Any inert morphism in `LMObj` gives an inert edge in `LM`. -/
theorem inertEdge_lmMap_of_inert {X Y : LMObj.{u}} (ψ : X ⟶ Y)
    (hψ : HASpec.BarrBeck.inert ψ.1.1.1) :
    HASpec.BarrBeck.inertEdge lmMap.{u} (nerveEdge ψ) := by
  refine ⟨⟨X.base, Y.base, ψ.1.1.1, ?_, hψ⟩, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact nerveMap_app_mk₁ lmForget ψ
  · have := isStronglyCocartesian_lmForget_of_inert ψ hψ
    exact Quasicategory.isCocartesianEdge_nerveMap lmForget ψ

/-- An edge in `LM` is inert iff its underlying `LMObj` morphism is inert. -/
theorem inert_of_inertEdge_lmMap (e : (Δ[1] : SSet.{u}) ⟶ LM.{u})
    (he : HASpec.BarrBeck.inertEdge lmMap.{u} e) :
    HASpec.BarrBeck.inert (ComposableArrows.arrowEquiv (SSet.yonedaEquiv e)).hom.1.1.1 := by
  obtain ⟨⟨M, N, f, hf_eq, hf_in⟩, _⟩ := he
  let arr := ComposableArrows.arrowEquiv (SSet.yonedaEquiv e)
  have he_eq : e = nerveEdge arr.hom := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv e = ComposableArrows.arrowEquiv.symm arr
    exact (Equiv.symm_apply_apply _ _).symm
  have hedge : nerveEdge arr.hom.1.1.1 = nerveEdge f := by
    have h1 : nerveEdge arr.hom ≫ lmMap = nerveEdge arr.hom.1.1.1 := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact nerveMap_app_mk₁ lmForget arr.hom
    rw [← h1, ← he_eq]; exact hf_eq
  have hArr : Arrow.mk arr.hom.1.1.1 = Arrow.mk f :=
    ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective hedge)
  have hIn : ∀ {A B : FinitePointed.{u}} (g : A ⟶ B),
      Arrow.mk g = Arrow.mk f → HASpec.BarrBeck.inert g := by
    rintro A B g h; cases h; exact hf_in
  exact hIn _ hArr

/-- Every morphism `barOp.map (𝟙 I, φ)` for inert `φ` is inert. -/
theorem barOp_map_id_isInert (I : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ)
    {X Y : LMObj.{u}} (φ : X ⟶ Y) (hφ : HASpec.BarrBeck.inert φ.1.1.1) :
    HASpec.BarrBeck.inert
      (barOp.map (show (I, X) ⟶ (I, Y) from (𝟙 I, φ))).1.1.1 := by
  let k := (augToNegInf.obj (AsSmall.down.obj I.unop)).size
  intro j
  have hlen : ∀ y : ULift.{u} (Fin Y.base.arity),
      ∃ x : ULift.{u} (Fin X.base.arity), φ.1.1.2 y = [x] := by
    intro y
    obtain ⟨u, hu, huniq⟩ := hφ y
    cases u with
    | none => rw [φ.1.1.1.map_point] at hu; cases hu
    | some x =>
      refine ⟨x, List.perm_singleton.1 ?_⟩
      rw [List.perm_ext_iff_of_nodup (φ.1.2.1 y) (List.nodup_singleton x)]
      intro a
      rw [φ.1.2.2 y a, List.mem_singleton]
      exact ⟨fun ha ↦ Option.some.inj (huniq (some a) ha), fun ha ↦ ha ▸ hu⟩
  have hfib_singleton : ∃ i : ULift.{u} (Fin (barOpObj (I, X)).base.arity),
      (barOp.map (show (I, X) ⟶ (I, Y) from (𝟙 I, φ))).1.1.2 j = [i] := by
    change ∃ i, (barIdxFiber (AsSmall.down.map (𝟙 I).unop) φ
        (barDecode k Y j.down)).map (fun q ↦ ULift.up ((barDecode k X).symm q)) = [i]
    rcases hdj : barDecode k Y j.down with ⟨⟨y, c⟩, hc⟩
    obtain ⟨x, hx⟩ := hlen ⟨y⟩
    have hid : AsSmall.down.map (𝟙 I).unop = 𝟙 (AsSmall.down.obj I.unop) :=
      AsSmall.down.map_id _
    have hcut : ∀ d : Fin (k + 1),
        cutPullback (augToNegInf.map (AsSmall.down.map (𝟙 I).unop)).1
          (augToNegInf.map (AsSmall.down.map (𝟙 I).unop)).2 d = d := by
      intro d
      have hm : augToNegInf.map (AsSmall.down.map (𝟙 I).unop) =
          (⟨OrderHom.id, rfl⟩ : augToNegInf.obj (AsSmall.down.obj I.unop) ⟶
            augToNegInf.obj (AsSmall.down.obj I.unop)) := by
        rw [hid, augToNegInf.map_id]; rfl
      have h1 : cutPullback (augToNegInf.map (AsSmall.down.map (𝟙 I).unop)).1
          (augToNegInf.map (AsSmall.down.map (𝟙 I).unop)).2 d =
          cutPullback (OrderHom.id : Fin (k + 1) →o Fin (k + 1)) rfl d :=
        congrArg (fun h : augToNegInf.obj (AsSmall.down.obj I.unop) ⟶ _ ↦ cutPullback h.1 h.2 d) hm
      exact h1.trans (cutPullback_id d)
    have hfilt : (List.finRange (k + 1)).filter
        (fun d ↦ decide (cutPullback (augToNegInf.map (AsSmall.down.map (𝟙 I).unop)).1
          (augToNegInf.map (AsSmall.down.map (𝟙 I).unop)).2 d = c)) = [c] := by
      apply List.perm_singleton.1
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (List.nodup_singleton c)]
      intro d
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        List.mem_singleton]
      exact ⟨fun h ↦ (hcut d).symm.trans h, fun h ↦ (hcut d).trans h⟩
    dsimp only [barIdxFiber]
    by_cases hy : Y.isModule ⟨y⟩ = true
    · rw [ite_eq_left hy, hx, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hxM : X.isModule x = true := by
        obtain ⟨es, x₀, hφy, _, hx₀⟩ := φ.2.2 ⟨y⟩ hy
        have hm : x₀ ∈ φ.1.1.2 ⟨y⟩ := by rw [hφy]; exact List.mem_append_right _ (List.mem_singleton_self _)
        rw [hx, List.mem_singleton] at hm
        exact hm ▸ hx₀
      rw [dite_eq_left hxM, hfilt, List.map_singleton, List.map_singleton]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right hy, hx, List.map_singleton, List.map_singleton]
      exact ⟨_, rfl⟩
  obtain ⟨i, hi⟩ := hfib_singleton
  refine ⟨some i, ((barOp.map (show (I, X) ⟶ (I, Y) from (𝟙 I, φ))).1.2.2 j i).1
    (by rw [hi]; exact List.mem_singleton_self _), ?_⟩
  intro u hu
  cases u with
  | none => rw [(barOp.map (show (I, X) ⟶ (I, Y) from (𝟙 I, φ))).1.1.1.map_point] at hu; cases hu
  | some a =>
    have ha := ((barOp.map (show (I, X) ⟶ (I, Y) from (𝟙 I, φ))).1.2.2 j a).2 hu
    erw [hi, List.mem_singleton] at ha
    exact congrArg some ha

private theorem δ_one_nerveEdge' {A : Type u} [SmallCategory A] {a b : A} (f : a ⟶ b) :
    stdSimplex.δ (1 : Fin 2) ≫ nerveEdge f = SSet.const (nerveEquiv.symm a) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  erw [SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

private theorem δ_zero_nerveEdge' {A : Type u} [SmallCategory A] {a b : A} (f : a ⟶ b) :
    stdSimplex.δ (0 : Fin 2) ≫ nerveEdge f = SSet.const (nerveEquiv.symm b) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  erw [SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

/-- General bar-action builder: given a functor `Φ : A × LMObj ⥤ LMObj` with a collapse
natural transformation `κ : Φ ⟶ Prod.snd` that preserves inert morphisms on each fiber and
restricts to `eqToHom` on `assocToLM`, induces a functor
`nerve A ⊗ LModObjOfMonad C T ⟶ LModObjOfMonad C T`. -/
def mkBarAction {C : SSet.{u}} [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    {A : Type u} [SmallCategory A]
    (Φ : A × LMObj.{u} ⥤ LMObj.{u})
    (κ : Φ ⟶ CategoryTheory.Prod.snd A LMObj.{u})
    (hInert : ∀ (a : A) {X Y : LMObj.{u}} (φ : X ⟶ Y),
      HASpec.BarrBeck.inert φ.1.1.1 →
      HASpec.BarrBeck.inert (Φ.map (show (a, X) ⟶ (a, Y) from (𝟙 a, φ))).1.1.1)
    (hAssoc : Functor.prod (𝟭 A) assocToLM.{u} ⋙ Φ =
      CategoryTheory.Prod.snd A AssocObj.{u} ⋙ assocToLM.{u})
    (hκAssoc : ∀ (a : A) (X : AssocObj.{u}),
      κ.app (a, assocToLM.obj X) =
        eqToHom (congrArg (fun F : A × AssocObj.{u} ⥤ LMObj.{u} ↦ F.obj (a, X)) hAssoc)) :
    nerve A ⊗ LModObjOfMonad C T ⟶ LModObjOfMonad C T := by
  let B := LModObjOfMonad C T
  let fstB : B ⟶ (LModObj C : SSet.{u}) :=
    pullback.fst (restrictObj C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)
  let fam : LM.{u} ⊗ B ⟶ ActObj C :=
    (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).val
  have hfam_proj : fam ≫ ActObjProj C = fst LM.{u} B := by
    simpa [Category.comp_id] using
      (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).property
  let swap : LM.{u} ⊗ (nerve A ⊗ B) ⟶ (nerve A ⊗ LM.{u}) ⊗ B :=
    (α_ LM.{u} (nerve A) B).inv ≫ ((β_ LM.{u} (nerve A)).hom ▷ B)
  let baseNerve : LM.{u} ⊗ (nerve A ⊗ B) ⟶ nerve (A × LMObj.{u}) :=
    swap ≫ fst (nerve A ⊗ LM.{u}) B ≫ (nerveProdIso A LMObj.{u}).hom
  let pullLift : LM.{u} ⊗ (nerve A ⊗ B) ⟶ relativeNerve (Φ ⋙ FObj C) :=
    (isPullback_relativeNerveReindex Φ (FObj C)).lift
      (swap ≫ (((nerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) ≫ fam)
      baseNerve
      (by
        change (swap ≫ (((nerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) ≫ fam) ≫ ActObjProj C =
          baseNerve ≫ nerveMap Φ
        rw [Category.assoc, Category.assoc, Category.assoc, hfam_proj, whiskerRight_fst]
        dsimp only [baseNerve]; simp only [Category.assoc])
  let pushFam : LM.{u} ⊗ (nerve A ⊗ B) ⟶ ActObj C :=
    pullLift ≫ relativeNerveMap (Functor.whiskerRight κ (FObj C)) ≫
      relativeNerveReindex (CategoryTheory.Prod.snd A LMObj.{u}) (FObj C)
  have hpush_proj : pushFam ≫ ActObjProj C = fst LM.{u} (nerve A ⊗ B) := by
    dsimp only [pushFam]
    rw [Category.assoc, Category.assoc,
      (isPullback_relativeNerveReindex (CategoryTheory.Prod.snd A LMObj.{u}) (FObj C)).w,
      ← Category.assoc _ (relativeNerveProjection _), relativeNerveMap_projection,
      ← Category.assoc pullLift, (isPullback_relativeNerveReindex Φ (FObj C)).lift_snd]
    dsimp only [baseNerve, swap]
    rw [Category.assoc, Category.assoc, Category.assoc, nerveProdIso_hom_comp_snd]
    simp
  let rawMap : nerve A ⊗ B ⟶ FunOver (𝟙 LM.{u}) (ActObjProj C) :=
    (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (nerve A ⊗ B)).symm
      ⟨pushFam, by rw [hpush_proj, Category.comp_id]⟩
  -- Check that every vertex `(a, M)` gives an operad map `LM ⟶ ActObj C`.
  have hAlg : Subcomplex.range rawMap ≤ LModObj C := by
    apply HigherToposTheory.range_le_fullSubcategory_of_vertices
    intro v
    change HASpec.BarrBeck.isOperadMap (𝟙 LM.{u} ≫ lmMap.{u}) (ActObjProj C ≫ lmMap.{u})
      (overMap (rawMap.app (op ⦋0⦌) v))
    rw [Category.id_comp]
    let a : A := ((fst (nerve A) B).app (op ⦋0⦌) v).obj 0
    let M : B _⦋0⦌ := (snd (nerve A) B).app (op ⦋0⦌) v
    let Φa : LMObj.{u} ⥤ LMObj.{u} :=
      (Functor.diag LMObj.{u}) ⋙ Functor.prod ((Functor.const LMObj.{u}).obj a) (𝟭 LMObj.{u}) ⋙ Φ
    let κa : Φa ⟶ 𝟭 LMObj.{u} :=
      { app := fun X ↦ κ.app (a, X)
        naturality := fun _ _ f ↦ κ.naturality (show (a, _) ⟶ (a, _) from (𝟙 a, f)) }
    let mMap : LM.{u} ⟶ ActObj C := overMap ((LModObj C).ι.app (op ⦋0⦌) (fstB.app (op ⦋0⦌) M))
    have hM_op : HASpec.BarrBeck.isOperadMap lmMap.{u} (ActObjProj C ≫ lmMap.{u}) mMap := by
      have h := (mem_fullSubcategory_obj_zero _ _).1 (fstB.app (op ⦋0⦌) M).2
      change HASpec.BarrBeck.isOperadMap (𝟙 LM.{u} ≫ lmMap.{u}) (ActObjProj C ≫ lmMap.{u}) mMap at h
      rwa [Category.id_comp] at h
    have hover : overMap (rawMap.app (op ⦋0⦌) v) =
        (isPullback_relativeNerveReindex Φa (FObj C)).lift (nerveMap Φa ≫ mMap) (𝟙 LM.{u})
          (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]) ≫
          relativeNerveMap (Functor.whiskerRight κa (FObj C)) := by
      have hv : SSet.yonedaEquiv.symm (rawMap.app (op ⦋0⦌) v) =
          SSet.yonedaEquiv.symm v ≫ rawMap := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      unfold overMap
      rw [hv, sectionSpaceHomEquiv_comp_parameter]
      have happ : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (nerve A ⊗ B) rawMap).val =
          pushFam := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [happ]
      let sec0 : LM.{u} ⟶ LM.{u} ⊗ (nerve A ⊗ B) :=
        lift (𝟙 LM.{u}) (stdSimplex.isTerminalObj₀.from LM.{u}) ≫ (LM.{u} ◁ SSet.yonedaEquiv.symm v)
      have hsec_base : sec0 ≫ baseNerve =
          nerveMap ((Functor.diag LMObj.{u}) ⋙
            Functor.prod ((Functor.const LMObj.{u}).obj a) (𝟭 LMObj.{u})) := by
        apply (Iso.cancel_iso_inv_right _ _ (nerveProdIso A LMObj.{u})).1
        apply CartesianMonoidalCategory.hom_ext
        · have hfst : SSet.yonedaEquiv.symm v ≫ fst (nerve A) B =
              SSet.const (nerveEquiv.symm a) := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            erw [SSet.yonedaEquiv_const]
            exact ComposableArrows.ext₀ rfl
          have hL : sec0 ≫ baseNerve ≫ (nerveProdIso A LMObj.{u}).inv ≫ fst (nerve A) LM.{u} =
              stdSimplex.isTerminalObj₀.from LM.{u} ≫ SSet.yonedaEquiv.symm v ≫ fst (nerve A) B := by
            dsimp only [sec0, baseNerve, swap]
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
            simp
          rw [Category.assoc, Category.assoc, hL, hfst, nerveProdIso_inv_comp_fst]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
          exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by simp; rfl)
        · have hL : sec0 ≫ baseNerve ≫ (nerveProdIso A LMObj.{u}).inv ≫ snd (nerve A) LM.{u} =
              𝟙 LM.{u} := by
            dsimp only [sec0, baseNerve, swap]
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
            simp
          rw [Category.assoc, Category.assoc, hL, nerveProdIso_inv_comp_snd]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
      have hsec_fam : sec0 ≫ swap ≫ (((nerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) ≫ fam =
          nerveMap Φa ≫ mMap := by
        have hcomp : sec0 ≫ swap ≫ (((nerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) =
            lift (nerveMap Φa) (stdSimplex.isTerminalObj₀.from LM.{u} ≫
              SSet.yonedaEquiv.symm v ≫ snd (nerve A) B) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, lift_fst, whiskerRight_fst]
            have h1 : sec0 ≫ swap ≫ fst (nerve A ⊗ LM.{u}) B ≫
                (nerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ =
                (sec0 ≫ baseNerve) ≫ nerveMap Φ := by
              dsimp only [baseNerve]; simp only [Category.assoc]
            erw [h1, hsec_base]
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
          · dsimp only [sec0, swap]
            simp
        have hassoc : sec0 ≫ swap ≫ (((nerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) ≫ fam =
            (sec0 ≫ swap ≫ (((nerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B)) ≫ fam := by
          simp only [Category.assoc]
        rw [hassoc, hcomp]
        have hsnd : SSet.yonedaEquiv.symm v ≫ snd (nerve A) B = SSet.yonedaEquiv.symm M := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [hsnd]
        have hlift : lift (nerveMap Φa) (stdSimplex.isTerminalObj₀.from LM.{u} ≫
            SSet.yonedaEquiv.symm M) =
            nerveMap Φa ≫ lift (𝟙 LM.{u}) (stdSimplex.isTerminalObj₀.from LM.{u}) ≫
              (LM.{u} ◁ SSet.yonedaEquiv.symm M) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
              (nerveMap Φa ≫ stdSimplex.isTerminalObj₀.from LM.{u})
              (stdSimplex.isTerminalObj₀.from LM.{u})]
        rw [hlift, Category.assoc, Category.assoc]
        congr 1
        dsimp only [fam]
        rw [← sectionSpaceHomEquiv_comp_parameter]
        have hM1 : SSet.yonedaEquiv.symm M ≫ fstB ≫ (LModObj C).ι =
            SSet.yonedaEquiv.symm ((LModObj C).ι.app (op ⦋0⦌) (fstB.app (op ⦋0⦌) M)) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
        rw [hM1]
        unfold overMap; rfl
      change sec0 ≫ pushFam = _
      dsimp only [pushFam]
      rw [← Category.assoc, ← Category.assoc]
      have hpull : sec0 ≫ pullLift =
          (isPullback_relativeNerveReindex Φa (FObj C)).lift (nerveMap Φa ≫ mMap) (𝟙 LM.{u})
            (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]) ≫
          relativeNerveReindex ((Functor.diag LMObj.{u}) ⋙
            Functor.prod ((Functor.const LMObj.{u}).obj a) (𝟭 LMObj.{u})) (Φ ⋙ FObj C) := by
        apply (isPullback_relativeNerveReindex Φ (FObj C)).hom_ext
        · have hre : relativeNerveReindex ((Functor.diag LMObj.{u}) ⋙
              Functor.prod ((Functor.const LMObj.{u}).obj a) (𝟭 LMObj.{u})) (Φ ⋙ FObj C) ≫
              relativeNerveReindex Φ (FObj C) =
              relativeNerveReindex Φa (FObj C) := by
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
            exact RelativeNerve.Simplex.ext_value rfl fun _ ↦ HEq.rfl
          rw [Category.assoc sec0, Category.assoc]
          erw [IsPullback.lift_fst, hre, IsPullback.lift_fst]
          exact hsec_fam
        · rw [Category.assoc sec0, Category.assoc,
            (isPullback_relativeNerveReindex ((Functor.diag LMObj.{u}) ⋙
              Functor.prod ((Functor.const LMObj.{u}).obj a) (𝟭 LMObj.{u})) (Φ ⋙ FObj C)).w,
            ← Category.assoc, IsPullback.lift_snd, Category.id_comp]
          erw [IsPullback.lift_snd]
          exact hsec_base
      rw [hpull, Category.assoc, Category.assoc]
      congr 1
    rw [hover]
    have hover_proj : ((isPullback_relativeNerveReindex Φa (FObj C)).lift (nerveMap Φa ≫ mMap)
        (𝟙 LM.{u}) (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]) ≫
        relativeNerveMap (Functor.whiskerRight κa (FObj C))) ≫ ActObjProj C = 𝟙 LM.{u} := by
      rw [Category.assoc]
      erw [relativeNerveMap_projection, IsPullback.lift_snd]
    refine ⟨by rw [← Category.assoc, hover_proj, Category.id_comp], fun e he ↦ ?_⟩
    let arr := ComposableArrows.arrowEquiv (SSet.yonedaEquiv e)
    have he_eq : e = nerveEdge arr.hom := by
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv e = ComposableArrows.arrowEquiv.symm arr
      exact (Equiv.symm_apply_apply _ _).symm
    have hΦa_e : e ≫ nerveMap Φa = nerveEdge (Φa.map arr.hom) := by
      rw [he_eq]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact nerveMap_app_mk₁ Φa arr.hom
    have hInertΦ : HASpec.BarrBeck.inertEdge lmMap.{u} (e ≫ nerveMap Φa) := by
      rw [hΦa_e]
      exact inertEdge_lmMap_of_inert (Φa.map arr.hom)
        (hInert a arr.hom (inert_of_inertEdge_lmMap e he))
    have hMe : HASpec.BarrBeck.inertEdge (ActObjProj C ≫ lmMap.{u})
        ((e ≫ nerveMap Φa) ≫ mMap) := hM_op.2 _ hInertΦ
    have hInner : InnerFibration (ActObjProj C) :=
      RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fObj C)
    have hCocM : IsCocartesianEdge (ActObjProj C) ((e ≫ nerveMap Φa) ≫ mMap) :=
      (isCocartesianEdge_comp_iff_of_image (ActObjProj C) lmMap.{u} _
        (by rw [Category.assoc, overMap_over, Category.comp_id]; exact hInertΦ.2)).1 hMe.2
    have hCocLift : IsCocartesianEdge (relativeNerveProjection (Φa ⋙ FObj C))
        (e ≫ (isPullback_relativeNerveReindex Φa (FObj C)).lift (nerveMap Φa ≫ mMap) (𝟙 LM.{u})
          (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp])) := by
      rw [isCocartesianEdge_relativeNerveReindex Φa (quasicategory_fObj C), Category.assoc,
        IsPullback.lift_fst, ← Category.assoc]
      exact hCocM
    have hCocRes : IsCocartesianEdge (ActObjProj C)
        (e ≫ (isPullback_relativeNerveReindex Φa (FObj C)).lift (nerveMap Φa ≫ mMap) (𝟙 LM.{u})
          (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]) ≫
          relativeNerveMap (Functor.whiskerRight κa (FObj C))) := by
      rw [← Category.assoc]
      exact isCocartesianEdge_relativeNerveMap (fun X ↦ quasicategory_fObj C (Φa.obj X))
        (quasicategory_fObj C) (Functor.whiskerRight κa (FObj C)) _ hCocLift
    have hImg : (e ≫ (isPullback_relativeNerveReindex Φa (FObj C)).lift (nerveMap Φa ≫ mMap)
        (𝟙 LM.{u}) (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]) ≫
        relativeNerveMap (Functor.whiskerRight κa (FObj C))) ≫ ActObjProj C = e := by
      rw [Category.assoc, hover_proj, Category.comp_id]
    refine ⟨?_, ?_⟩
    · obtain ⟨M, N, f, hf_eq, hf_in⟩ := he.1
      exact ⟨M, N, f, by rw [← Category.assoc, hImg]; exact hf_eq, hf_in⟩
    · exact (isCocartesianEdge_comp_iff_of_image (ActObjProj C) lmMap.{u} _
        (by rw [hImg]; exact he.2)).2 hCocRes
  let liftMod : nerve A ⊗ B ⟶ (LModObj C : SSet.{u}) := Subcomplex.lift rawMap hAlg
  -- Check that restriction to `Assoc` equals `T` strictly.
  have hRes : liftMod ≫ restrictObj C =
      stdSimplex.isTerminalObj₀.from (nerve A ⊗ B) ≫
        SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) := by
    have hB_res : fstB ≫ restrictObj C =
        stdSimplex.isTerminalObj₀.from B ≫ SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) := by
      have hcond := pullback.condition (f := restrictObj C)
        (g := (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _))
      dsimp only [fstB]
      rw [hcond]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hTarget : stdSimplex.isTerminalObj₀.from (nerve A ⊗ B) ≫
        SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) = snd (nerve A) B ≫ fstB ≫ restrictObj C := by
      rw [hB_res, ← Category.assoc]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hTarget]
    apply (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (nerve A ⊗ B)).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_parameter]
    have hres_eq : (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (LModObj C : SSet.{u})
        (restrictObj C)).val =
        (isPullback_relativeNerveReindex assocToLM (FObj C)).lift
          ((assocIncl ▷ (LModObj C : SSet.{u})) ≫
            (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u})
              (LModObj C).ι).val)
          (fst Assoc (LModObj C : SSet.{u}))
          (by
            have hfam' := (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u})
              (LModObj C : SSet.{u}) (LModObj C).ι).property
            rw [Category.assoc]
            change (assocIncl ▷ (LModObj C : SSet.{u})) ≫ _ ≫ ActObjProj C =
              fst Assoc (LModObj C : SSet.{u}) ≫ assocIncl
            rw [hfam', Category.comp_id, whiskerRight_fst]) ≫
        relativeNerveMap (fEndIsoAssocFObj C).inv := by
      have happ := congrArg Subtype.val (Equiv.apply_symm_apply
        (overMappingSpaceHomEquiv (Over.mk (𝟙 Assoc.{u})) (Over.mk (EndProj C))
          (LModObj C : SSet.{u})) _)
      exact happ
    rw [sectionSpaceHomEquiv_comp_parameter, hres_eq, ← Category.assoc, ← Category.assoc,
      ← Category.assoc]
    congr 1
    apply (isPullback_relativeNerveReindex assocToLM (FObj C)).hom_ext
    · rw [Category.assoc, Category.assoc, IsPullback.lift_fst,
        ← Category.assoc, ← Category.assoc, whisker_exchange, Category.assoc, Category.assoc,
        whisker_exchange, Category.assoc]
      have hL1 : (LM.{u} ◁ liftMod) ≫
          (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val =
          pushFam := by
        rw [← sectionSpaceHomEquiv_comp_parameter]
        have : liftMod ≫ (LModObj C).ι = rawMap := Subcomplex.lift_ι _ _
        rw [this]
        exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hR1 : (LM.{u} ◁ fstB) ≫
          (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val =
          fam := by
        rw [← sectionSpaceHomEquiv_comp_parameter]; rfl
      rw [hL1, hR1]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
      let aArr : ComposableArrows A d.unop.len := (fst (nerve A) B).app d p.2
      let xArr : ComposableArrows AssocObj.{u} d.unop.len := p.1
      have hpair : ((assocIncl ▷ (nerve A ⊗ B)) ≫ baseNerve).app d p =
          (nerveMap (Functor.prod (𝟭 A) assocToLM.{u})).app d
            ((nerveProdIso A AssocObj.{u}).hom.app d (aArr, xArr)) := by
        have h1 := HigherToposTheory.nerveProdComparison_app A LMObj.{u} d
          (aArr, (nerveMap assocToLM.{u}).app d xArr)
        have h2 := HigherToposTheory.nerveProdComparison_app A AssocObj.{u} d (aArr, xArr)
        change (nerveProdComparison A LMObj.{u}).app d (aArr, xArr ⋙ assocToLM.{u}) =
          (nerveProdComparison A AssocObj.{u}).app d (aArr, xArr) ⋙
            Functor.prod (𝟭 A) assocToLM.{u}
        rw [h1, h2]
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by apply Prod.ext <;> rfl
      have hΦ_eq : ((assocIncl ▷ (nerve A ⊗ B)) ≫ baseNerve).app d p ⋙ Φ =
          xArr ⋙ assocToLM.{u} := by
        rw [hpair]
        change ((nerveProdComparison A AssocObj.{u}).app d (aArr, xArr)) ⋙
            (Functor.prod (𝟭 A) assocToLM.{u} ⋙ Φ) = xArr ⋙ assocToLM.{u}
        rw [hAssoc]
        have h2 := HigherToposTheory.nerveProdComparison_app A AssocObj.{u} d (aArr, xArr)
        rw [h2]
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ rfl
      have hbase_eq : (((assocIncl ▷ (nerve A ⊗ B)) ≫ pushFam).app d p).base =
          (((assocIncl ▷ (nerve A ⊗ B)) ≫ (LM.{u} ◁ snd (nerve A) B) ≫ fam).app d p).base := by
        have h1 : ((assocIncl ▷ (nerve A ⊗ B)) ≫ pushFam) ≫ ActObjProj C =
            fst Assoc.{u} (nerve A ⊗ B) ≫ assocIncl.{u} := by
          rw [Category.assoc, hpush_proj, whiskerRight_fst]
        have h2 : ((assocIncl ▷ (nerve A ⊗ B)) ≫ (LM.{u} ◁ snd (nerve A) B) ≫ fam) ≫
            ActObjProj C = fst Assoc.{u} (nerve A ⊗ B) ≫ assocIncl.{u} := by
          rw [Category.assoc, Category.assoc, hfam_proj, whiskerLeft_fst, whiskerRight_fst]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app h1 d) p).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h2 d) p).symm
      refine RelativeNerve.Simplex.ext_value hbase_eq fun j ↦ ?_
      have hpull_fst : ((assocIncl ▷ (nerve A ⊗ B)) ≫ pullLift) ≫
          relativeNerveReindex Φ (FObj C) =
          (assocIncl ▷ (nerve A ⊗ B)) ≫ swap ≫
            (((nerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) ≫ fam := by
        rw [Category.assoc, IsPullback.lift_fst]
      have harg_eq : ((assocIncl ▷ (nerve A ⊗ B)) ≫ swap ≫
            (((nerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B)).app d p =
          ((assocIncl ▷ (nerve A ⊗ B)) ≫ (LM.{u} ◁ snd (nerve A) B)).app d p := by
        apply Prod.ext
        · exact hΦ_eq
        · rfl
      have hfam_val : ((assocIncl ▷ (nerve A ⊗ B)) ≫ pullLift ≫
            relativeNerveReindex Φ (FObj C)).app d p =
          ((assocIncl ▷ (nerve A ⊗ B)) ≫ (LM.{u} ◁ snd (nerve A) B) ≫ fam).app d p := by
        rw [← Category.assoc, hpull_fst]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Category.assoc _ _ _).symm d) p).symm.trans
          (congrArg (fam.app d) harg_eq)
      have hκ_eq : κ.app ((((assocIncl ▷ (nerve A ⊗ B)) ≫ baseNerve).app d p).obj j) =
          eqToHom (congrArg (fun F : ComposableArrows LMObj.{u} d.unop.len ↦ F.obj j) hΦ_eq) := by
        have hobj_pair : (((assocIncl ▷ (nerve A ⊗ B)) ≫ baseNerve).app d p).obj j =
            (aArr.obj j, assocToLM.obj (xArr.obj j)) := by
          rw [hpair]
          have h2 := HigherToposTheory.nerveProdComparison_app A AssocObj.{u} d (aArr, xArr)
          change (Functor.prod (𝟭 A) assocToLM.{u}).obj
            (((nerveProdComparison A AssocObj.{u}).app d (aArr, xArr)).obj j) = _
          rw [h2]; rfl
        have hstep : ∀ {q₁ q₂ : A × LMObj.{u}} (hq : q₁ = q₂)
            (hΦ : Φ.obj q₁ = (CategoryTheory.Prod.snd A LMObj.{u}).obj q₁)
            (hΦ₂ : Φ.obj q₂ = (CategoryTheory.Prod.snd A LMObj.{u}).obj q₂),
            κ.app q₂ = eqToHom hΦ₂ → κ.app q₁ = eqToHom hΦ := by
          rintro q₁ _ rfl _ _ h; exact h
        exact hstep hobj_pair _ _ (hκAssoc (aArr.obj j) (xArr.obj j))
      have hval_pull : HEq ((((assocIncl ▷ (nerve A ⊗ B)) ≫ pullLift).app d p).value j)
          ((((assocIncl ▷ (nerve A ⊗ B)) ≫ (LM.{u} ◁ snd (nerve A) B) ≫ fam).app d p).value j) := by
        have h := congrArg (fun s : (ActObj C).obj d ↦ s.value j) hfam_val
        exact heq_of_eq h
      have hheq_map : ∀ {X₁ X₂ : LMObj.{u}} (hX : X₁ = X₂) (g : Δ[j.val] ⟶ (FObj C).obj X₁),
          HEq (g ≫ (FObj C).map (eqToHom hX)) g := by
        rintro X₁ _ rfl g; rw [eqToHom_refl, (FObj C).map_id, Category.comp_id]
      change HEq (((((assocIncl ▷ (nerve A ⊗ B)) ≫ pullLift).app d p).value j) ≫
          (FObj C).map (κ.app ((((assocIncl ▷ (nerve A ⊗ B)) ≫ baseNerve).app d p).obj j))) _
      rw [hκ_eq]
      exact (hheq_map _ _).trans hval_pull
    · rw [Category.assoc, Category.assoc, IsPullback.lift_snd, whiskerLeft_fst,
        Category.assoc, whiskerLeft_fst, whiskerLeft_fst]
  exact pullback.lift liftMod (stdSimplex.isTerminalObj₀.from (nerve A ⊗ B)) hRes

/-- Formula for the underlying `ActObj C`-valued family of `mkBarAction`. -/
theorem mkBarAction_fam {C : SSet.{u}} [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    {A : Type u} [SmallCategory A]
    (Φ : A × LMObj.{u} ⥤ LMObj.{u})
    (κ : Φ ⟶ CategoryTheory.Prod.snd A LMObj.{u})
    (hInert : ∀ (a : A) {X Y : LMObj.{u}} (φ : X ⟶ Y),
      HASpec.BarrBeck.inert φ.1.1.1 →
      HASpec.BarrBeck.inert (Φ.map (show (a, X) ⟶ (a, Y) from (𝟙 a, φ))).1.1.1)
    (hAssoc : Functor.prod (𝟭 A) assocToLM.{u} ⋙ Φ =
      CategoryTheory.Prod.snd A AssocObj.{u} ⋙ assocToLM.{u})
    (hκAssoc : ∀ (a : A) (X : AssocObj.{u}),
      κ.app (a, assocToLM.obj X) =
        eqToHom (congrArg (fun F : A × AssocObj.{u} ⥤ LMObj.{u} ↦ F.obj (a, X)) hAssoc)) :
    let B := LModObjOfMonad C T
    let fstB : B ⟶ (LModObj C : SSet.{u}) :=
      pullback.fst (restrictObj C)
        (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)
    let fam : LM.{u} ⊗ B ⟶ ActObj C :=
      (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).val
    let swap : LM.{u} ⊗ (nerve A ⊗ B) ⟶ (nerve A ⊗ LM.{u}) ⊗ B :=
      (α_ LM.{u} (nerve A) B).inv ≫ ((β_ LM.{u} (nerve A)).hom ▷ B)
    let baseNerve : LM.{u} ⊗ (nerve A ⊗ B) ⟶ nerve (A × LMObj.{u}) :=
      swap ≫ fst (nerve A ⊗ LM.{u}) B ≫ (nerveProdIso A LMObj.{u}).hom
    (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (nerve A ⊗ B)
        (mkBarAction T Φ κ hInert hAssoc hκAssoc ≫ fstB ≫ (LModObj C).ι)).val =
      (isPullback_relativeNerveReindex Φ (FObj C)).lift
        (swap ≫ (((nerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) ≫ fam)
        baseNerve
        (by
          have hfam_proj : fam ≫ ActObjProj C = fst LM.{u} B := by
            simpa [Category.comp_id] using
              (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).property
          change (swap ≫ (((nerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) ≫ fam) ≫
            ActObjProj C = baseNerve ≫ nerveMap Φ
          rw [Category.assoc, Category.assoc, Category.assoc, hfam_proj, whiskerRight_fst]
          dsimp only [baseNerve]; simp only [Category.assoc]) ≫
      relativeNerveMap (Functor.whiskerRight κ (FObj C)) ≫
      relativeNerveReindex (CategoryTheory.Prod.snd A LMObj.{u}) (FObj C) := by
  dsimp only [mkBarAction]
  rw [← Category.assoc _ (pullback.fst _ _), pullback.lift_fst, Subcomplex.lift_ι]
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- The strict bar resolution family
`barFamily C T : augmentedSimplicialObjectIndex ⊗ LModObjOfMonad C T ⟶ LModObjOfMonad C T`. -/
def barFamily (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    augmentedSimplicialObjectIndex.{u} ⊗ LModObjOfMonad C T ⟶ LModObjOfMonad C T :=
  mkBarAction T barOp.{u} barCollapse.{u} barOp_map_id_isInert barOp_comp_assocToLM
    (fun I A ↦ by
      let k := (augToNegInf.obj (AsSmall.down.obj I.unop)).size
      have ha : barArity k (assocToLM.obj A) = A.base.arity := barArity_assocToLM k A
      have hobj : barOp.obj (I, assocToLM.obj A) = assocToLM.obj A := barOp_assocToLM_obj I A
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · apply Pointed.Hom.ext; funext x
        cases x with
        | none =>
          exact (barCollapse.app (I, assocToLM.obj A)).1.1.1.map_point.trans
            (eqToHom hobj).1.1.1.map_point.symm
        | some u =>
          have hlt : u.down.val < A.base.arity := by rw [← ha]; exact u.down.isLt
          have hL : (barCollapse.app (I, assocToLM.obj A)).1.1.1.toFun (some u) =
              some (ULift.up ⟨u.down.val, hlt⟩) := by
            change some (ULift.up (barDecode k (assocToLM.obj A) u.down).1.1) = _
            rw [barDecode_lt k (assocToLM.obj A) u.down hlt]
          rw [hL]
          have hR : ∀ {X Y : LMObj.{u}} (hXY : X = Y) (u : ULift.{u} (Fin X.base.arity))
              (hu : u.down.val < Y.base.arity),
              (eqToHom hXY).1.1.1.toFun (some u) = some ⟨⟨u.down.val, hu⟩⟩ := by
            rintro X _ rfl u hu; rfl
          exact (hR hobj u hlt).symm
      · funext i
        have hR : ∀ {X Y : LMObj.{u}} (hXY : X = Y) (j : ULift.{u} (Fin Y.base.arity))
            (hj : j.down.val < X.base.arity),
            (eqToHom hXY).1.1.2 j = [⟨⟨j.down.val, hj⟩⟩] := by
          rintro X _ rfl j hj; rfl
        have hi_lt : i.down.val < (barOp.obj (I, assocToLM.obj A)).base.arity := by
          change i.down.val < barArity k (assocToLM.obj A)
          rw [ha]; exact i.down.isLt
        rw [hR hobj i hi_lt]
        change [ULift.up ((barDecode k (assocToLM.obj A)).symm
          ⟨(i.down, Fin.last k), fun _ ↦ rfl⟩)] = _
        congr 1; apply ULift.ext; apply Fin.ext
        exact barDecode_symm_last k (assocToLM.obj A) ⟨(i.down, Fin.last k), fun _ ↦ rfl⟩ rfl)

/-- Helper: vertex in `augmentedSimplicialObjectIndex` corresponding to an object `I`. -/
abbrev augOpVertex (I : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
    augmentedSimplicialObjectIndex.{u} _⦋0⦌ :=
  nerveEquiv.symm I

/-- The `[n]` object in `(AsSmall Δ_+)ᵒᵖ`. -/
abbrev augObj (n : ℕ) : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  op (AsSmall.up.obj (WithInitial.of ⦋n⦌))

/-- Evaluation of `barFamily C T` at `I = [-1]` is strictly the identity on `LModObjOfMonad C T`. -/
theorem barFamily_star (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    lift (SSet.const (augOpVertex augStar)) (𝟙 (LModObjOfMonad C T)) ≫ barFamily C T =
      𝟙 (LModObjOfMonad C T) := by
  let B := LModObjOfMonad C T
  let fstB : B ⟶ (LModObj C : SSet.{u}) :=
    pullback.fst (restrictObj C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)
  change lift (SSet.const (augOpVertex augStar)) (𝟙 _) ≫ barFamily C T =
    𝟙 (pullback (restrictObj C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _))
  apply pullback.hom_ext
  · apply (cancel_mono (LModObj C).ι).1
    apply (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B).injective
    apply Subtype.ext
    rw [Category.assoc, Category.assoc, Category.id_comp, sectionSpaceHomEquiv_comp_parameter]
    dsimp only [barFamily]
    rw [mkBarAction_fam]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
    have hconst : (lift (SSet.const (augOpVertex augStar)) (𝟙 B) ≫
        fst (nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) B).app d p.2 =
        ComposableArrows.mk₀ augStar ⋙ (Functor.const _) := by
      rw [lift_fst]
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
    let fam : LM.{u} ⊗ B ⟶ ActObj C :=
      (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).val
    have hbarStar : ∀ (x : ComposableArrows LMObj.{u} d.unop.len),
        ((nerveProdComparison (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ LMObj.{u}).app d
          ((lift (SSet.const (augOpVertex augStar)) (𝟙 B) ≫
            fst _ B).app d p.2, x)) ⋙ barOp.{u} = x := by
      intro x
      rw [hconst, HigherToposTheory.nerveProdComparison_app]
      refine CategoryTheory.Functor.ext (fun j ↦ barOp_star_obj (x.obj j)) fun i j h ↦ ?_
      have hnat := barCollapse.naturality
        (show (augStar, x.obj i) ⟶ (augStar, x.obj j) from (𝟙 augStar, x.map h))
      rw [barCollapse_star, barCollapse_star] at hnat
      have hnat' := congrArg (· ≫ eqToHom (barOp_star_obj (x.obj j)).symm) hnat
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hnat'
      exact hnat'
    refine RelativeNerve.Simplex.ext_value rfl fun j ↦ ?_
    have hκ : barCollapse.app
        (((nerveProdComparison (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ LMObj.{u}).app d
          ((lift (SSet.const (augOpVertex augStar)) (𝟙 B) ≫
            fst _ B).app d p.2, p.1)).obj j) =
        eqToHom (congrArg (fun F : ComposableArrows LMObj.{u} d.unop.len ↦ F.obj j)
          (hbarStar p.1)) := by
      have hobj : ((nerveProdComparison (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ LMObj.{u}).app d
          ((lift (SSet.const (augOpVertex augStar)) (𝟙 B) ≫
            fst _ B).app d p.2, p.1)).obj j = (augStar, p.1.obj j) := by
        rw [hconst, HigherToposTheory.nerveProdComparison_app]; rfl
      have hstep : ∀ {q₁ q₂ : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ × LMObj.{u}}
          (hq : q₁ = q₂) (h1 : barOp.obj q₁ = q₁.2) (h2 : barOp.obj q₂ = q₂.2),
          barCollapse.app q₂ = eqToHom h2 → barCollapse.app q₁ = eqToHom h1 := by
        rintro q₁ _ rfl _ _ h; exact h
      exact hstep hobj _ _ (barCollapse_star (p.1.obj j))
    have hheq_map : ∀ {X₁ X₂ : LMObj.{u}} (hX : X₁ = X₂) (g : Δ[j.val] ⟶ (FObj C).obj X₁),
        HEq (g ≫ (FObj C).map (eqToHom hX)) g := by
      rintro X₁ _ rfl g; rw [eqToHom_refl, (FObj C).map_id, Category.comp_id]
    have harg : ((((nerveProdComparison (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ LMObj.{u}).app d
          ((lift (SSet.const (augOpVertex augStar)) (𝟙 B) ≫
            fst _ B).app d p.2, p.1)) ⋙ barOp.{u}), p.2) = p :=
      Prod.ext (hbarStar p.1) rfl
    have hval := congrArg (fun q : (LM.{u} ⊗ B).obj d ↦ (fam.app d q).value j) harg
    change HEq (_ ≫ (FObj C).map (barCollapse.app _)) ((fam.app d p).value j)
    rw [hκ]
    exact (hheq_map _ _).trans (heq_of_eq hval)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The endofunctor `barZero C T : LModObjOfMonad C T ⟶ LModObjOfMonad C T`
obtained by evaluating `barFamily C T` at `[0]`. -/
def barZero (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    LModObjOfMonad C T ⟶ LModObjOfMonad C T :=
  lift (SSet.const (augOpVertex (augObj 0))) (𝟙 (LModObjOfMonad C T)) ≫ barFamily C T

/-- The canonical augmentation morphism `[0] ⟶ [-1]` in `(AsSmall Δ_+)ᵒᵖ`. -/
def augZeroToStar : augObj.{u} 0 ⟶ augStar.{u} :=
  Quiver.Hom.op (AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)))

/-- The augmentation homotopy `barAug C T : SSet.Homotopy (barZero C T) (𝟙 (LModObjOfMonad C T))`. -/
def barAug (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    SSet.Homotopy (barZero C T) (𝟙 (LModObjOfMonad C T)) :=
  let edgeOp : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u} :=
    nerveEdge augZeroToStar.{u}
  simplicialHomotopyOfCylinder
    ((β_ (LModObjOfMonad C T) (Δ[1] : SSet.{u})).hom ≫ (edgeOp ▷ LModObjOfMonad C T) ≫
      barFamily C T)
    (by
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ edgeOp = SSet.const (augOpVertex (augObj 0)) :=
        δ_one_nerveEdge' augZeroToStar.{u}
      dsimp only [barZero]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, lift_fst]
        have hι : (ι₀ : LModObjOfMonad C T ⟶ LModObjOfMonad C T ⊗ Δ[1]) ≫
            snd (LModObjOfMonad C T) Δ[1] =
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
          apply stdSimplex.ext; intro i; rfl
        rw [← Category.assoc, hι, Category.assoc, h0, SSet.comp_const]
      · simp)
    (by
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ edgeOp = SSet.const (augOpVertex augStar) :=
        δ_zero_nerveEdge' augZeroToStar.{u}
      rw [← barFamily_star C T, ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, lift_fst]
        have hι : (ι₁ : LModObjOfMonad C T ⟶ LModObjOfMonad C T ⊗ Δ[1]) ≫
            snd (LModObjOfMonad C T) Δ[1] =
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
          apply stdSimplex.ext; intro i; rfl
        rw [← Category.assoc, hι, Category.assoc, h1, SSet.comp_const]
      · simp)

/-- Augmented bar resolution diagram `N(Δ_+)ᵒᵖ ⟶ LModObjOfMonad C T` of a `T`-module `M`. -/
def barAugDiagram (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (M : (LModObjOfMonad C T) _⦋0⦌) :
    augmentedSimplicialObjectIndex.{u} ⟶ LModObjOfMonad C T :=
  lift (𝟙 _) (SSet.const M) ≫ barFamily C T

/-- Simplicial bar resolution `N(Δ)ᵒᵖ ⟶ LModObjOfMonad C T` of a `T`-module `M`. -/
def barSimplicial (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (M : (LModObjOfMonad C T) _⦋0⦌) :
    (simplexCategoryNerve.{u}).op ⟶ LModObjOfMonad C T :=
  simplicialObjectAugmentationInclusion.{u} ≫ barAugDiagram C T M

/-- Split extension `barSplit C T M : N(Δ_{-∞})ᵒᵖ ⟶ C` of the underlying simplicial object
`barSimplicial C T M ≫ forgetModObj C T`. -/
def barSplit (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (M : (LModObjOfMonad C T) _⦋0⦌) :
    negInfIndex.{u} ⟶ C :=
  let fstB : LModObjOfMonad C T ⟶ (LModObj C : SSet.{u}) :=
    pullback.fst (restrictObj C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)
  let mMap : LM.{u} ⟶ ActObj C :=
    overMap ((LModObj C).ι.app (op ⦋0⦌) (fstB.app (op ⦋0⦌) M))
  let FNeg : (AsSmall.{u} NegInfSimplexCategory)ᵒᵖ ⥤ LMObj.{u} :=
    AsSmall.down.op ⋙ barNegInfFunctor.{u}
  let κNeg : FNeg ⟶ (Functor.const _).obj objM.{u} :=
    Functor.whiskerLeft AsSmall.down.op barNegInfCollapse.{u}
  let reindLift : nerve (AsSmall.{u} NegInfSimplexCategory)ᵒᵖ ⟶
      relativeNerve (FNeg ⋙ FObj C) :=
    (isPullback_relativeNerveReindex FNeg (FObj C)).lift
      (nerveMap FNeg ≫ mMap) (𝟙 _)
      (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp])
  let pushed : nerve (AsSmall.{u} NegInfSimplexCategory)ᵒᵖ ⟶
      relativeNerve ((Functor.const (AsSmall.{u} NegInfSimplexCategory)ᵒᵖ).obj objM ⋙ FObj C) :=
    reindLift ≫ relativeNerveMap (Functor.whiskerRight κNeg (FObj C))
  let toFiber : nerve (AsSmall.{u} NegInfSimplexCategory)ᵒᵖ ⟶ (FObj C).obj objM :=
    (isPullback_relativeNerveFiber (FObj C) objM).lift
      (pushed ≫ relativeNerveReindex ((Functor.const _).obj objM) (FObj C))
      (stdSimplex.isTerminalObj₀.from _)
      (by
        rw [Category.assoc,
          (isPullback_relativeNerveReindex ((Functor.const _).obj objM) (FObj C)).w]
        dsimp only [pushed, reindLift]
        rw [Category.assoc, ← Category.assoc _ (relativeNerveProjection _),
          relativeNerveMap_projection, ← Category.assoc, IsPullback.lift_snd, Category.id_comp]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by simp; rfl))
  (nerveOpIso (AsSmall.{u} NegInfSimplexCategory)).inv ≫ toFiber ≫
    projM (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C)

/-- Restriction of `barSplit C T M` along `augToNegInf` agrees strictly with
`barAugDiagram C T M ≫ forgetModObj C T`. -/
theorem barSplit_restrict_aug (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (M : (LModObjOfMonad C T) _⦋0⦌) :
    nerveMap (AsSmall.down ⋙ augToNegInf ⋙ AsSmall.up).op ≫
      (nerveOpIso (AsSmall.{u} NegInfSimplexCategory)).hom ≫ barSplit C T M =
      barAugDiagram C T M ≫ forgetModObj C T := by
  let B := LModObjOfMonad C T
  let fstB : B ⟶ (LModObj C : SSet.{u}) :=
    pullback.fst (restrictObj C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)
  let mMap : LM.{u} ⟶ ActObj C :=
    overMap ((LModObj C).ι.app (op ⦋0⦌) (fstB.app (op ⦋0⦌) M))
  dsimp only [barSplit, barAugDiagram, barFamily, forgetModObj, forgetObj]
  erw [← Category.assoc _ (nerveOpIso _).inv, Iso.hom_inv_id, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  apply (isPullback_relativeNerveFiber (FObj C) objM).hom_ext
  · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, IsPullback.lift_fst,
      IsPullback.lift_fst]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    have hbase : ∀ (I : ComposableArrows (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ d.unop.len),
        (I ⋙ (AsSmall.down ⋙ augToNegInf ⋙ AsSmall.up).op) ⋙
          (AsSmall.down.op ⋙ barNegInfFunctor) =
        ((nerveProdComparison _ LMObj.{u}).app d (I, ComposableArrows.mk₀ objM ⋙
          (Functor.const _))) ⋙ barOp.{u} := by
      intro I
      rw [HigherToposTheory.nerveProdComparison_app]
      have h := congrArg (fun F ↦ I ⋙ F) barOp_objM_eq_barNegInf.{u}
      exact h.symm
    refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
    have hobj := barOp_objM_eq_barNegInf_obj (s.obj j)
    have hcol : barCollapse.app (s.obj j, objM.{u}) =
        eqToHom hobj ≫ barNegInfCollapse.app (op (augToNegInf.obj (AsSmall.down.obj (s.obj j).unop))) := by
      let k := (augToNegInf.obj (AsSmall.down.obj (s.obj j).unop)).size
      have ha : barArity k objM.{u} = 1 + k := by
        dsimp only [barArity]; rw [show mCount objM.{u} = 1 from rfl, Nat.one_mul]
      have heq_hom {A₁ A₂ : LMObj.{u}} (hA : A₁ = A₂) (u : ULift.{u} (Fin A₁.base.arity)) :
          (eqToHom hA).1.1.1.toFun (some u) =
            some ⟨⟨u.down.val, by rw [← hA]; exact u.down.isLt⟩⟩ := by
        subst hA; rfl
      have heq_fib {A₁ A₂ : LMObj.{u}} (hA : A₁ = A₂) (i : ULift.{u} (Fin A₂.base.arity)) :
          (eqToHom hA).1.1.2 i = [⟨⟨i.down.val, by rw [hA]; exact i.down.isLt⟩⟩] := by
        subst hA; rfl
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · apply Pointed.Hom.ext; funext x
        cases x with
        | none =>
          exact (barCollapse.app (s.obj j, objM.{u})).1.1.1.map_point.trans
            (eqToHom hobj ≫ barNegInfCollapse.app _).1.1.1.map_point.symm
        | some u =>
          change some (ULift.up (barDecode k objM.{u} u.down).1.1) =
            (barNegInfCollapse.app _).1.1.1.toFun ((eqToHom hobj).1.1.1.toFun (some u))
          rw [heq_hom hobj u]
          apply congrArg some; apply ULift.ext; exact Subsingleton.elim (α := Fin 1) _ _
      · funext i
        change (if hi : objM.{u}.isModule i = true then
            (List.finRange (k + 1)).map fun c ↦
              ULift.up ((barDecode k objM.{u}).symm ⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩)
          else _) =
          ((barNegInfCollapse.app _).1.1.2 i).flatMap (eqToHom hobj).1.1.2
        rw [dite_eq_left rfl]
        have hfm : ∀ L : List (Fin (k + 1)),
            (L.map (fun c ↦ ULift.up ((barShiftEquiv k).symm c))).flatMap (eqToHom hobj).1.1.2 =
            L.map (fun c ↦ ULift.up ⟨((barShiftEquiv k).symm c).val,
              by change ((barShiftEquiv k).symm c).val < barArity k objM.{u}
                 rw [ha]; exact ((barShiftEquiv k).symm c).isLt⟩) := by
          intro L; induction L with
          | nil => rfl
          | cons c t ih =>
            rw [List.map_cons, List.map_cons]
            erw [List.flatMap_cons, heq_fib hobj]
            rw [List.singleton_append, ih]
        change _ = (((List.finRange (k + 1)).map (fun c ↦ ULift.up ((barShiftEquiv k).symm c))).flatMap
          (eqToHom hobj).1.1.2)
        rw [hfm]
        apply List.map_congr_left
        intro c _
        apply ULift.ext; apply Fin.ext
        have hi0 : i.down = 0 := Subsingleton.elim (α := Fin 1) _ _
        by_cases hc : c = Fin.last k
        · subst hc
          rw [barDecode_symm_last k objM.{u} _ rfl, barShiftEquiv_symm_last k, hi0]; rfl
        · rw [barDecode_symm_ne_last k objM.{u} _ hc]
          change 1 + (mSlots objM.{u}).idxOf i.down * k + c.val =
            (if h : c = Fin.last k then (⟨0, by omega⟩ : Fin (1 + k))
              else ⟨c.val + 1, by have := c.isLt; have : c.val ≠ k := fun he ↦ h (Fin.ext he); omega⟩).val
          rw [dite_eq_right hc, hi0]
          have hidx : (mSlots objM.{u}).idxOf (0 : Fin 1) = 0 := rfl
          rw [hidx, Nat.zero_mul, Nat.add_zero, Nat.add_comm]
    have hEqVal : ∀ {X₁ X₂ : LMObj.{u}} (hX : X₁ = X₂)
        (g₁ : Δ[j.val] ⟶ (FObj C).obj X₁) (g₂ : Δ[j.val] ⟶ (FObj C).obj X₂)
        (hg : HEq g₁ g₂) (f : X₂ ⟶ objM.{u}),
        g₂ ≫ (FObj C).map f = g₁ ≫ (FObj C).map (eqToHom hX ≫ f) := by
      rintro X₁ _ rfl g₁ g₂ hg f
      cases eq_of_heq hg
      rw [eqToHom_refl, Category.id_comp]
    have hm_eq : HEq ((mMap.app d (((nerveProdComparison _ LMObj.{u}).app d
          (s, ComposableArrows.mk₀ objM ⋙ (Functor.const _))) ⋙ barOp.{u})).value j)
        ((mMap.app d ((s ⋙ (AsSmall.down ⋙ augToNegInf ⋙ AsSmall.up).op) ⋙
          (AsSmall.down.op ⋙ barNegInfFunctor))).value j) := by
      have hm := congrArg (fun F ↦ (mMap.app d F).value j) (hbase s).symm
      exact heq_of_eq hm
    have hRval : ((((lift (𝟙 _) (SSet.const M) ≫
          mkBarAction T barOp.{u} barCollapse.{u} barOp_map_id_isInert barOp_comp_assocToLM _ ≫
          fstB ≫ (isPullback_relativeNerveFiber (FObj C) objM).lift _ _ _) ≫
          relativeNerveFiberInclusion (FObj C) objM).app d s).value j) =
        ((mMap.app d (((nerveProdComparison _ LMObj.{u}).app d
          (s, ComposableArrows.mk₀ objM ⋙ (Functor.const _))) ⋙ barOp.{u})).value j) ≫
        (FObj C).map (barCollapse.app (s.obj j, objM.{u})) := by
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, IsPullback.lift_fst]
      dsimp only [mkBarAction]
      rw [← Category.assoc _ fstB, pullback.lift_fst]
      have hfam_M : ∀ (x : ComposableArrows LMObj.{u} d.unop.len),
          ((sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).val).app d
            (x, (SSet.const M : augmentedSimplicialObjectIndex.{u} ⟶ B).app d s) =
          mMap.app d x := by
        intro x
        have hcomp : (LM.{u} ◁ SSet.yonedaEquiv.symm M) ≫
            (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).val =
            fst LM.{u} Δ[0] ≫ mMap := by
          rw [← sectionSpaceHomEquiv_comp_parameter]
          have h1 : SSet.yonedaEquiv.symm M ≫ fstB ≫ (LModObj C).ι =
              SSet.yonedaEquiv.symm ((LModObj C).ι.app (op ⦋0⦌) (fstB.app (op ⦋0⦌) M)) := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply]
          rw [h1, ← fst_comp_overMap]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp d)
          (x, stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
      have happ := congrArg Subtype.val (Equiv.apply_symm_apply
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u})
          (nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ ⊗ B)) _)
      have hsub : (LM.{u} ◁ Subcomplex.lift _ _) ≫
          (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val =
          _ := by
        rw [← sectionSpaceHomEquiv_comp_parameter, Subcomplex.lift_ι]
        exact happ
      erw [← hfam_M]
      rfl
    rw [hRval, hcol]
    exact hEqVal hobj _ _ hm_eq _
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Restriction of `barSplit C T M` along `negInfOrdinaryIncl` equals
`barSimplicial C T M ≫ forgetModObj C T`. -/
theorem barSplit_restrict_ord (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (M : (LModObjOfMonad C T) _⦋0⦌) :
    negInfOrdinaryIncl.{u} ≫ barSplit C T M = barSimplicial C T M ≫ forgetModObj C T := by
  dsimp only [barSimplicial]
  rw [Category.assoc, ← barSplit_restrict_aug C T M]
  dsimp only [negInfOrdinaryIncl]
  change _ = simplicialObjectAugmentationInclusion.{u} ≫
    nerveMap (AsSmall.down ⋙ augToNegInf ⋙ AsSmall.up).op ≫
    (nerveOpIso (AsSmall.{u} NegInfSimplexCategory)).hom ≫ barSplit C T M
  erw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [simplicialObjectAugmentationInclusion_eq, Category.assoc]
  have h1 : nerveMap (AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up).op ≫
      nerveMap (AsSmall.down ⋙ augToNegInf ⋙ AsSmall.up).op =
      nerveMap (AsSmall.down ⋙ NegInfSimplexCategory.inclusion ⋙ AsSmall.up).op := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  erw [← Category.assoc _ (nerveMap _), h1, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint
