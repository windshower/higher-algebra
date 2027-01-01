module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
import HigherAlgebra.FinitePointed.Active

/-!
# Basic definitions for the relative tensor product functor

Shared definitions matching the presentation of `Tens^⊗_≻` and operadic colimits in
Higher Algebra, Definition 4.4.2.10.
-/

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (IsCocartesianEdge nerveEdge relativeSimplicialUndercategory
  simplicialUndercategory simplicialUndercategoryHomEquiv
  simplicialUndercategoryRelativeComparison trivialKanFibrations)
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinInl simplicialJoinInr)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

/-- The `Fin∗`-active predicate on pointed morphisms. -/
def isActive {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ i : ULift.{u} (Fin M.arity), ∃ j : ULift.{u} (Fin N.arity), f.toFun (some i) = some j

theorem isActive_iff_preimage {M N : FinitePointed.{u}} (f : M ⟶ N) :
    isActive f ↔ f.toFun ⁻¹' {none} = {none} := by
  rw [FinitePointed.active_iff_exists]
  constructor
  · intro h; choose a ha using h; exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩ i; exact ⟨a i, ha i⟩

/-- First inert block projection `⟨M + N⟩ ⟶ M`. -/
def finProj₁ (M N : FinitePointed.{u}) : FinitePointed.obj (M.arity + N.arity) ⟶ M :=
  ⟨fun x ↦ x.bind fun k ↦ if h : k.down.val < M.arity then some ⟨⟨k.down.val, h⟩⟩ else none, rfl⟩

/-- Second inert block projection `⟨M + N⟩ ⟶ N`. -/
def finProj₂ (M N : FinitePointed.{u}) : FinitePointed.obj (M.arity + N.arity) ⟶ N :=
  ⟨fun x ↦ x.bind fun k ↦
    if h : M.arity ≤ k.down.val then some ⟨⟨k.down.val - M.arity, by
      have hk := k.down.isLt; dsimp at hk; omega⟩⟩ else none, rfl⟩

/-- Adding a fixed second block on the right of an active morphism. -/
def addActive {M M' : FinitePointed.{u}} (α : M ⟶ M') (N : FinitePointed.{u}) :
    FinitePointed.obj (M.arity + N.arity) ⟶ FinitePointed.obj (M'.arity + N.arity) :=
  ⟨fun x ↦ x.bind fun k ↦
    if h : k.down.val < M.arity then
      (α.toFun (some ⟨⟨k.down.val, h⟩⟩)).map fun j ↦ ⟨⟨j.down.val, by
        have hj := j.down.isLt; dsimp; omega⟩⟩
    else some ⟨⟨M'.arity + (k.down.val - M.arity), by
      have hk := k.down.isLt; dsimp at hk; dsimp; omega⟩⟩, rfl⟩

/-- Fiberwise linear order on the preimages of ordinary elements under `α`. -/
def isFiberwiseOrder {M N : FinitePointed.{u}} (α : M ⟶ N)
    (le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop) : Prop :=
  (∀ a b, le a b → ∃ j, α.toFun (some a) = some j ∧ α.toFun (some b) = some j) ∧
  (∀ a j, α.toFun (some a) = some j → le a a) ∧
  (∀ a b c, le a b → le b c → le a c) ∧
  (∀ a b, le a b → le b a → a = b) ∧
  ∀ a b j, α.toFun (some a) = some j → α.toFun (some b) = some j → le a b ∨ le b a

/-- Objects of the category `Tens`. -/
abbrev TensObj : Type u :=
  Σ (S : FinitePointed.{u}) (k : ℕ),
    { c : (ULift.{u} (Fin S.arity) → Fin (k + 1)) ×
          (ULift.{u} (Fin S.arity) → Fin (k + 1)) //
      ∀ i, c.1 i ≤ c.2 i ∧ (c.2 i).val ≤ (c.1 i).val + 1 }

/-- Morphism condition for `Tens`. -/
def tensHomProp {x y : TensObj.{u}}
    (α : x.1 ⟶ y.1)
    (le : ULift.{u} (Fin x.1.arity) → ULift.{u} (Fin x.1.arity) → Prop)
    (lam : (⦋y.2.1⦌ : SimplexCategory) ⟶ ⦋x.2.1⦌) : Prop :=
  isFiberwiseOrder α le ∧
  ∀ j : ULift.{u} (Fin y.1.arity),
    ((∀ i, α.toFun (some i) ≠ some j) →
      lam.toOrderHom (y.2.2.1.1 j) = lam.toOrderHom (y.2.2.1.2 j)) ∧
    (∀ i₀, α.toFun (some i₀) = some j →
      (∀ i, α.toFun (some i) = some j → le i₀ i) →
      lam.toOrderHom (y.2.2.1.1 j) = x.2.2.1.1 i₀) ∧
    (∀ i₁, α.toFun (some i₁) = some j →
      (∀ i, α.toFun (some i) = some j → le i i₁) →
      lam.toOrderHom (y.2.2.1.2 j) = x.2.2.1.2 i₁) ∧
    ∀ i i', α.toFun (some i) = some j → α.toFun (some i') = some j →
      le i i' → i ≠ i' →
      (∀ a, α.toFun (some a) = some j → le i a → le a i' → a = i ∨ a = i') →
      x.2.2.1.2 i = x.2.2.1.1 i'

/-- Morphisms in `Tens`. -/
abbrev TensHom (x y : TensObj.{u}) : Type u :=
  { p : ((x.1 ⟶ y.1) ×
         (ULift.{u} (Fin x.1.arity) → ULift.{u} (Fin x.1.arity) → Prop)) ×
        ((⦋y.2.1⦌ : SimplexCategory) ⟶ ⦋x.2.1⦌) //
    tensHomProp p.1.1 p.1.2 p.2 }

/-- Unary object of `Tens_[1]` with endpoints `c₀ ≤ c₁` in `Fin 2`. -/
def mkTensOneObj (c₀ c₁ : Fin 2) (h : c₀ ≤ c₁) : TensObj.{u} :=
  ⟨FinitePointed.obj 1, 1, ⟨(fun _ ↦ c₀, fun _ ↦ c₁), fun _ ↦ ⟨h, by omega⟩⟩⟩

/-- The face map `d¹ : [1] ⟶ [2]` sending `0 ↦ 0` and `1 ↦ 2`. -/
def d1Map : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ if i = 0 then 0 else 2,
    fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The universe-lifted nerve of `Δ^op`. -/
abbrev deltaOpU : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)

/-- Active subcomplex of a simplicial set over `N(Fin∗)`. -/
def activeSubcomplex {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex where
  obj n := {s | ∀ θ : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
    p.app (op ⦋1⦌) (X.map θ.op s) = ComposableArrows.mk₁ f ∧ isActive f}
  map g s hs θ := by
    have h := hs (θ ≫ g.unop)
    rwa [op_comp, Functor.map_comp, types_comp_apply, Quiver.Hom.op_unop] at h

/-- Restriction of a map over `N(Fin∗)` to active subcomplexes. -/
def activeMap {X Y : SSet.{u}} {pX : X ⟶ FinitePointed.nerve.{u}}
    {pY : Y ⟶ FinitePointed.nerve.{u}} (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    (activeSubcomplex pX : SSet.{u}) ⟶ (activeSubcomplex pY : SSet.{u}) where
  app n := TypeCat.ofHom fun s ↦ ⟨f.app n s.1, fun θ ↦ by
    obtain ⟨M, N, α, hα, hact⟩ := s.2 θ
    refine ⟨M, N, α, ?_, hact⟩
    have hn := congrArg (fun t ↦ pY.app (op ⦋1⦌) t)
      (congrFun (congrArg (fun m ↦ m.hom) (f.naturality θ.op)) s.1)
    have hcomp := congrFun (congrArg (fun m ↦ m.hom) (NatTrans.congr_app hf (op ⦋1⦌)))
      (X.map θ.op s.1)
    simpa only [types_comp_apply, NatTrans.comp_app] using (hn.symm.trans hcomp).trans hα⟩
  naturality _ _ g := by
    ext s
    exact Subtype.ext (congrFun (congrArg (fun m ↦ m.hom) (f.naturality g)) s.1)

/-- The subcomplex of `activeSubcomplex p` spanned by vertices over `⟨1⟩`. -/
def fiberOneSubcomplex {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
    (activeSubcomplex p : SSet.{u}).Subcomplex where
  obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
    p.app (op ⦋0⦌) ((activeSubcomplex p).ι.app (op ⦋0⦌)
      ((activeSubcomplex p : SSet.{u}).map v.op s)) =
      ComposableArrows.mk₀ (FinitePointed.obj 1)}
  map g s hs v := by
    have h := hs (v ≫ g.unop)
    rwa [op_comp, Functor.map_comp, types_comp_apply, Quiver.Hom.op_unop] at h

/-- Evaluation map from a simplicial undercategory to the ambient simplicial set. -/
def underEv {K X : SSet.{u}} (d : K ⟶ X) : simplicialUndercategory d ⟶ X :=
  simplicialJoinInr K (simplicialUndercategory d) ≫
    (simplicialUndercategoryHomEquiv d (simplicialUndercategory d) (𝟙 _)).val

/-- Weak operadic `q`-colimit diagram condition (HA 3.1.1.2). -/
def isWeakOperadicColimit {C O K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})) : Prop :=
  let qAct := activeMap q rfl
  let ψ := simplicialUndercategoryRelativeComparison (simplicialJoinInl K (Δ[0] : SSet.{u})) p qAct
  let evRel : relativeSimplicialUndercategory (simplicialJoinInl K (Δ[0] : SSet.{u})) p qAct ⟶
      (activeSubcomplex r : SSet.{u}) :=
    pullback.snd _ _ ≫ underEv (p ≫ qAct)
  let incl : pullback evRel (fiberOneSubcomplex r).ι ⟶
      relativeSimplicialUndercategory (simplicialJoinInl K (Δ[0] : SSet.{u})) p qAct :=
    pullback.fst evRel (fiberOneSubcomplex r).ι
  trivialKanFibrations (pullback.snd ψ incl)

/-- Right-concatenation endofunctor `(- ⊕ Y)` on `activeSubcomplex pX`. -/
def isAddRightFunctor {X : SSet.{u}} (pX : X ⟶ FinitePointed.nerve.{u}) (Y : X _⦋0⦌)
    (G : (activeSubcomplex pX : SSet.{u}) ⟶ (activeSubcomplex pX : SSet.{u})) : Prop :=
  ∃ (N : FinitePointed.{u}), pX.app (op ⦋0⦌) Y = ComposableArrows.mk₀ N ∧
  ∃ (π₁ : SSet.Homotopy (G ≫ (activeSubcomplex pX).ι) (activeSubcomplex pX).ι)
    (π₂ : SSet.Homotopy (G ≫ (activeSubcomplex pX).ι) (SSet.const Y)),
    (∀ (x : (activeSubcomplex pX : SSet.{u}) _⦋0⦌) (M : FinitePointed.{u}),
      pX.app (op ⦋0⦌) x.1 = ComposableArrows.mk₀ M →
      pX.app (op ⦋0⦌) (G.app (op ⦋0⦌) x).1 =
        ComposableArrows.mk₀ (FinitePointed.obj (M.arity + N.arity)) ∧
      let e₁ := lift (SSet.const x) (𝟙 Δ[1]) ≫ π₁.h
      let e₂ := lift (SSet.const x) (𝟙 Δ[1]) ≫ π₂.h
      e₁ ≫ pX = nerveEdge (finProj₁ M N) ∧ IsCocartesianEdge pX e₁ ∧
      e₂ ≫ pX = nerveEdge (finProj₂ M N) ∧ IsCocartesianEdge pX e₂) ∧
    ∀ (e : (activeSubcomplex pX : SSet.{u}) _⦋1⦌) (M M' : FinitePointed.{u}) (α : M ⟶ M'),
      pX.app (op ⦋1⦌) e.1 = ComposableArrows.mk₁ α →
      pX.app (op ⦋1⦌) (G.app (op ⦋1⦌) e).1 = ComposableArrows.mk₁ (addActive α N)

/-- Operadic `q`-colimit diagram condition (HA 3.1.1.2). -/
def isOperadicColimit {C O K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})) : Prop :=
  ∀ Y : C _⦋0⦌, ∃ G : (activeSubcomplex (q ≫ r) : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}),
    isAddRightFunctor (q ≫ r) Y G ∧ isWeakOperadicColimit r q (p ≫ G)

end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
