module

public import HASpec.Ch04.S07.S03.I013
public import HigherAlgebra.Module.AbsoluteColimits
public import HigherAlgebra.Module.ForgetfulFibration
import HigherAlgebra.Limits.ProductDiagrams
import HigherAlgebra.Module.LeftModuleReflection
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.Generalized.Families
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.ProductProjection
import HigherAlgebra.Quasicategory.RelativeNerveCylinder
import HigherToposTheory.Chapter3.RelativeNerveCocartesian
import HigherToposTheory.Chapter3.RelativeNerveFibrations
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import all HigherToposTheory.Chapter1.MappingSpaces

/-!
# Bridge between the Barr–Beck monad model and the left-module operad library

The reviewed Barr–Beck statements in `HASpec.BarrBeck` model `Assoc⊗` and `LM⊗` via duplicate-free
fiber lists (`AssocObj`, `LMObj`) and left actions of `End(C)` via the relative nerve `ActObj C`.
This module builds strict category isomorphisms to `FiberOrderedOperators` and
`LeftModuleOperators`, proves that `ActObjProj C : ActObj C ⟶ LM` is a coCartesian fibration of
∞-operads, and identifies `LModObjOfMonad C T` with `LeftModulesOver`, importing quasicategory
structure, conservativity of `forgetModObj C T`, and absolute colimits of modules.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

/-! ### Part 1: Strict isomorphism between `AssocObj`/`LMObj` and `FiberOrderedOperators`/`LeftModuleOperators` -/

/-- Order relation induced by position in a list. -/
def listRel {α : Type u} [DecidableEq α] (l : List α) (a b : α) : Prop :=
  letI : BEq α := instBEqOfDecidableEq
  a ∈ l ∧ b ∈ l ∧ l.idxOf a ≤ l.idxOf b

private theorem idxOf_map_injective {α β : Type u} [DecidableEq α] [DecidableEq β]
    [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = a
    · subst h; simp
    · have h' : f x ≠ f a := fun he ↦ h (hf he)
      rw [List.map_cons, List.idxOf_cons_ne _ h', List.idxOf_cons_ne _ h, ih]

private theorem listRel_append_iff {α : Type u} [DecidableEq α] {l₁ l₂ : List α}
    (hd : l₁.Disjoint l₂) {a b : α} :
    listRel (l₁ ++ l₂) a b ↔
      listRel l₁ a b ∨ listRel l₂ a b ∨ (a ∈ l₁ ∧ b ∈ l₂) := by
  let : BEq α := instBEqOfDecidableEq
  have h1 {x : α} (hx : x ∈ l₁) : (l₁ ++ l₂).idxOf x = l₁.idxOf x :=
    List.idxOf_append_of_mem hx
  have h2 {x : α} (hx : x ∈ l₂) : (l₁ ++ l₂).idxOf x = l₁.length + l₂.idxOf x :=
    List.idxOf_append_of_notMem (fun h ↦ hd h hx)
  have hlt {x : α} (hx : x ∈ l₁) : l₁.idxOf x < l₁.length := List.idxOf_lt_length_of_mem hx
  constructor
  · rintro ⟨ha, hb, hle⟩
    rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
    · rw [h1 ha, h1 hb] at hle; exact .inl ⟨ha, hb, hle⟩
    · exact .inr (.inr ⟨ha, hb⟩)
    · rw [h2 ha, h1 hb] at hle
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hle) (hlt hb))
        (Nat.lt_irrefl _)
    · rw [h2 ha, h2 hb] at hle; exact .inr (.inl ⟨ha, hb, Nat.le_of_add_le_add_left hle⟩)
  · rintro (⟨ha, hb, hle⟩ | ⟨ha, hb, hle⟩ | ⟨ha, hb⟩)
    · exact ⟨List.mem_append_left _ ha, List.mem_append_left _ hb, by rwa [h1 ha, h1 hb]⟩
    · exact ⟨List.mem_append_right _ ha, List.mem_append_right _ hb, by
        rw [h2 ha, h2 hb]; exact Nat.add_le_add_left hle _⟩
    · exact ⟨List.mem_append_left _ ha, List.mem_append_right _ hb, by
        rw [h1 ha, h2 hb]; exact Nat.le_trans (Nat.le_of_lt (hlt ha)) (Nat.le_add_right _ _)⟩

private theorem listRel_flatMap_iff {α β : Type u} [DecidableEq α] [DecidableEq β]
    {bs : List β} (hbs : bs.Nodup) {g : β → List α}
    (hdisj : ∀ b₁ b₂, b₁ ≠ b₂ → (g b₁).Disjoint (g b₂)) {a b : α} :
    listRel (bs.flatMap g) a b ↔
      ∃ i j, a ∈ g i ∧ b ∈ g j ∧ listRel bs i j ∧ (i = j → listRel (g i) a b) := by
  let : BEq α := instBEqOfDecidableEq
  let : BEq β := instBEqOfDecidableEq
  induction bs with
  | nil =>
    simp [listRel]
  | cons x xs ih =>
    rw [List.nodup_cons] at hbs
    have hdisjHead : (g x).Disjoint (xs.flatMap g) := by
      intro z hz1 hz2
      rw [List.mem_flatMap] at hz2
      obtain ⟨y, hy, hz2⟩ := hz2
      exact hdisj x y (fun h ↦ hbs.1 (h ▸ hy)) hz1 hz2
    have hih := ih hbs.2
    rw [List.flatMap_cons, listRel_append_iff hdisjHead]
    constructor
    · rintro (h | h | ⟨ha, hb⟩)
      · exact ⟨x, x, h.1, h.2.1, ⟨List.mem_cons_self, List.mem_cons_self, le_rfl⟩, fun _ ↦ h⟩
      · obtain ⟨i, j, hi, hj, hij, hEq⟩ := hih.1 h
        refine ⟨i, j, hi, hj, ⟨List.mem_cons_of_mem _ hij.1, List.mem_cons_of_mem _ hij.2.1, ?_⟩, hEq⟩
        have hix : i ≠ x := fun h ↦ hbs.1 (h ▸ hij.1)
        have hjx : j ≠ x := fun h ↦ hbs.1 (h ▸ hij.2.1)
        change (x :: xs).idxOf i ≤ (x :: xs).idxOf j
        rw [List.idxOf_cons_ne _ hix.symm, List.idxOf_cons_ne _ hjx.symm]
        exact Nat.succ_le_succ hij.2.2
      · rw [List.mem_flatMap] at hb
        obtain ⟨j, hj, hbj⟩ := hb
        have hjx : j ≠ x := fun h ↦ hbs.1 (h ▸ hj)
        refine ⟨x, j, ha, hbj, ⟨List.mem_cons_self, List.mem_cons_of_mem _ hj, ?_⟩,
          fun h ↦ absurd h.symm hjx⟩
        change (x :: xs).idxOf x ≤ (x :: xs).idxOf j
        rw [List.idxOf_cons_self]; exact Nat.zero_le _
    · rintro ⟨i, j, hi, hj, ⟨him, hjm, hle⟩, hEq⟩
      rcases List.mem_cons.1 him with hix | him' <;> rcases List.mem_cons.1 hjm with hjx | hjm'
      · subst hix; subst hjx; exact .inl (hEq rfl)
      · subst hix; exact .inr (.inr ⟨hi, List.mem_flatMap.2 ⟨j, hjm', hj⟩⟩)
      · have hne : i ≠ x := fun h ↦ hbs.1 (h ▸ him')
        rw [hjx] at hle
        change (x :: xs).idxOf i ≤ (x :: xs).idxOf x at hle
        rw [List.idxOf_cons_ne _ hne.symm, List.idxOf_cons_self] at hle
        exact absurd hle (Nat.not_succ_le_zero _)
      · have hne1 : i ≠ x := fun h ↦ hbs.1 (h ▸ him')
        have hne2 : j ≠ x := fun h ↦ hbs.1 (h ▸ hjm')
        change (x :: xs).idxOf i ≤ (x :: xs).idxOf j at hle
        rw [List.idxOf_cons_ne _ hne1.symm, List.idxOf_cons_ne _ hne2.symm] at hle
        exact .inr (.inl (hih.2 ⟨i, j, hi, hj, ⟨him', hjm', Nat.le_of_succ_le_succ hle⟩, hEq⟩))

/-- The fiberwise order relation induced by a morphism in `HASpec.BarrBeck.AssocObj`. -/
def assocRel {X Y : AssocObj.{u}} (α : X ⟶ Y)
    (a b : ULift.{u} (Fin X.base.arity)) : Prop :=
  ∃ j, listRel (α.1.2 j) a b

theorem isFiberwiseOrder_assocRel {X Y : AssocObj.{u}} (α : X ⟶ Y) :
    FinitePointed.IsFiberwiseOrder α.1.1 (assocRel α) := by
  let : BEq (ULift.{u} (Fin X.base.arity)) := instBEqOfDecidableEq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro a b ⟨j, ha, hb, -⟩
    exact ⟨j, (α.2.2 j a).1 ha, (α.2.2 j b).1 hb⟩
  · intro a j hj
    exact ⟨j, (α.2.2 j a).2 hj, (α.2.2 j a).2 hj, le_rfl⟩
  · rintro a b c ⟨j, ha, hb, h1⟩ ⟨k, hb', hc, h2⟩
    obtain rfl : j = k := Option.some.inj (((α.2.2 j b).1 hb).symm.trans ((α.2.2 k b).1 hb'))
    exact ⟨j, ha, hc, le_trans h1 h2⟩
  · rintro a b ⟨j, ha, hb, h1⟩ ⟨k, hb', ha', h2⟩
    obtain rfl : j = k := Option.some.inj (((α.2.2 j a).1 ha).symm.trans ((α.2.2 k a).1 ha'))
    exact (List.idxOf_inj ha).1 (le_antisymm h1 h2)
  · intro a b j ha hb
    have ha' := (α.2.2 j a).2 ha
    have hb' := (α.2.2 j b).2 hb
    exact (le_total ((α.1.2 j).idxOf a) ((α.1.2 j).idxOf b)).imp
      (fun h ↦ ⟨j, ha', hb', h⟩) (fun h ↦ ⟨j, hb', ha', h⟩)

/-- Object map from `AssocObj` to `FiberOrderedOperators`. -/
abbrev assocObjToFO (X : AssocObj.{u}) : FiberOrderedOperators.{u} := ⟨X.base.arity⟩

/-- Morphism map from `AssocObj` to `FiberOrderedOperators`. -/
def assocMapToFiberOrd {X Y : AssocObj.{u}} (α : X ⟶ Y) :
    assocObjToFO X ⟶ assocObjToFO Y :=
  FiberOrderedOperators.Hom.ofRel (S := assocObjToFO X) (T := assocObjToFO Y)
    α.1.1 (assocRel α) (isFiberwiseOrder_assocRel α)

theorem assocMapToFiberOrd_rel_iff {X Y : AssocObj.{u}} (α : X ⟶ Y)
    (a b : ULift.{u} (Fin X.base.arity)) :
    FiberOrderedOperators.Hom.rel (assocMapToFiberOrd α) a b ↔ assocRel α a b :=
  FiberOrderedOperators.Hom.rel_ofRel (S := assocObjToFO X) (T := assocObjToFO Y)
    (isFiberwiseOrder_assocRel α) a b

private theorem assocMapToFiberOrd_toAssociative {X Y : AssocObj.{u}} (α : X ⟶ Y) :
    FiberOrderedOperators.Hom.toAssociative (assocMapToFiberOrd α) =
      ⟨(α.1.1, assocRel α), isFiberwiseOrder_assocRel α⟩ :=
  Subtype.ext (Prod.ext rfl (funext fun a ↦ funext fun b ↦
    propext (assocMapToFiberOrd_rel_iff α a b)))

/-- Strict isomorphism from `HASpec.BarrBeck.AssocObj` to `HigherAlgebra.FiberOrderedOperators`. -/
def assocObjToFiberOrd : AssocObj.{u} ⥤ FiberOrderedOperators.{u} where
  obj := assocObjToFO
  map α := assocMapToFiberOrd α
  map_id X := by
    apply FiberOrderedOperators.Hom.toAssociative_injective
    change (assocMapToFiberOrd (assocId X)).toAssociative =
      (FiberOrderedOperators.id (assocObjToFO X)).toAssociative
    rw [assocMapToFiberOrd_toAssociative, FiberOrderedOperators.toAssociative_id]
    refine Subtype.ext (Prod.ext rfl (funext fun a ↦ funext fun b ↦ propext ⟨?_, ?_⟩))
    · rintro ⟨j, ha, hb, -⟩
      simp only [assocId, List.mem_singleton] at ha hb
      exact ha.trans hb.symm
    · rintro rfl
      exact ⟨a, by simp [assocId], by simp [assocId], le_rfl⟩
  map_comp {X Y Z} α β := by
    apply FiberOrderedOperators.Hom.toAssociative_injective
    change (assocMapToFiberOrd (assocComp α β)).toAssociative =
      (FiberOrderedOperators.comp (assocMapToFiberOrd α) (assocMapToFiberOrd β)).toAssociative
    rw [FiberOrderedOperators.toAssociative_comp, assocMapToFiberOrd_toAssociative,
      assocMapToFiberOrd_toAssociative, assocMapToFiberOrd_toAssociative]
    refine Subtype.ext (Prod.ext rfl (funext fun a ↦ funext fun b ↦ propext ?_))
    have hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → (α.1.2 j₁).Disjoint (α.1.2 j₂) := by
      intro j₁ j₂ hne z hz1 hz2
      exact hne (Option.some.inj (((α.2.2 j₁ z).1 hz1).symm.trans ((α.2.2 j₂ z).1 hz2)))
    constructor
    · rintro ⟨k, h⟩
      change listRel ((β.1.2 k).flatMap α.1.2) a b at h
      rw [listRel_flatMap_iff (β.2.1 k) hdisj] at h
      obtain ⟨i, j, hi, hj, hij, hEq⟩ := h
      exact ⟨i, j, (α.2.2 i a).1 hi, (α.2.2 j b).1 hj, ⟨k, hij⟩, fun h' ↦ ⟨i, hEq h'⟩⟩
    · rintro ⟨i, j, hi, hj, ⟨k, hij⟩, hEq⟩
      refine ⟨k, (listRel_flatMap_iff (β.2.1 k) hdisj).2
        ⟨i, j, (α.2.2 i a).2 hi, (α.2.2 j b).2 hj, hij, fun h' ↦ ?_⟩⟩
      obtain ⟨m, hm⟩ := hEq h'
      obtain rfl : m = i := Option.some.inj (((α.2.2 m a).1 hm.1).symm.trans hi)
      exact hm

private noncomputable def fiberSortedList {X Y : AssocObj.{u}}
    (g : assocObjToFO X ⟶ assocObjToFO Y) (j : ULift.{u} (Fin Y.base.arity)) :
    List (FinitePointed.Fiber g.1 j) := by
  classical
  let r := (g.2 j).1
  have : IsTrans (FinitePointed.Fiber g.1 j) r := ⟨(g.2 j).2.2.1⟩
  have : Std.Antisymm r := ⟨(g.2 j).2.2.2.1⟩
  have : Std.Total r := ⟨(g.2 j).2.2.2.2⟩
  exact Finset.univ.sort r

private theorem fiberSortedList_nodup {X Y : AssocObj.{u}}
    (g : assocObjToFO X ⟶ assocObjToFO Y) (j : ULift.{u} (Fin Y.base.arity)) :
    (fiberSortedList g j).Nodup := by
  classical
  let r := (g.2 j).1
  have : IsTrans (FinitePointed.Fiber g.1 j) r := ⟨(g.2 j).2.2.1⟩
  have : Std.Antisymm r := ⟨(g.2 j).2.2.2.1⟩
  have : Std.Total r := ⟨(g.2 j).2.2.2.2⟩
  exact Finset.sort_nodup Finset.univ r

private theorem mem_fiberSortedList {X Y : AssocObj.{u}}
    (g : assocObjToFO X ⟶ assocObjToFO Y) (j : ULift.{u} (Fin Y.base.arity))
    (a : FinitePointed.Fiber g.1 j) :
    a ∈ fiberSortedList g j := by
  classical
  let r := (g.2 j).1
  have : IsTrans (FinitePointed.Fiber g.1 j) r := ⟨(g.2 j).2.2.1⟩
  have : Std.Antisymm r := ⟨(g.2 j).2.2.2.1⟩
  have : Std.Total r := ⟨(g.2 j).2.2.2.2⟩
  exact (Finset.mem_sort r).2 (Finset.mem_univ a)

private theorem pairwise_fiberSortedList {X Y : AssocObj.{u}}
    (g : assocObjToFO X ⟶ assocObjToFO Y) (j : ULift.{u} (Fin Y.base.arity)) :
    (fiberSortedList g j).Pairwise (g.2 j).1 := by
  classical
  let r := (g.2 j).1
  have : IsTrans (FinitePointed.Fiber g.1 j) r := ⟨(g.2 j).2.2.1⟩
  have : Std.Antisymm r := ⟨(g.2 j).2.2.2.1⟩
  have : Std.Total r := ⟨(g.2 j).2.2.2.2⟩
  exact Finset.pairwise_sort Finset.univ r

private noncomputable def fiberOrdToAssocMap {X Y : AssocObj.{u}}
    (g : assocObjToFO X ⟶ assocObjToFO Y) : X ⟶ Y :=
  ⟨(g.1, fun j ↦ (fiberSortedList g j).map Subtype.val),
    ⟨fun j ↦ (fiberSortedList_nodup g j).map Subtype.val_injective,
     fun j i ↦ by
      rw [List.mem_map]
      exact ⟨fun ⟨a, _, ha⟩ ↦ ha ▸ a.2, fun h ↦ ⟨⟨i, h⟩, mem_fiberSortedList g j ⟨i, h⟩, rfl⟩⟩⟩⟩

private theorem assocMapToFiberOrd_fiberOrdToAssocMap {X Y : AssocObj.{u}}
    (g : assocObjToFO X ⟶ assocObjToFO Y) :
    assocMapToFiberOrd (fiberOrdToAssocMap g) = g := by
  let : BEq (ULift.{u} (Fin X.base.arity)) := instBEqOfDecidableEq
  refine FiberOrderedOperators.Hom.ext_rel (S := assocObjToFO X) (T := assocObjToFO Y)
    (f := assocMapToFiberOrd (fiberOrdToAssocMap g)) (g := g) rfl fun a b ↦ ?_
  rw [assocMapToFiberOrd_rel_iff]
  change (∃ j, listRel ((fiberSortedList g j).map Subtype.val) a b) ↔ g.rel a b
  constructor
  · rintro ⟨j, ha, hb, hle⟩
    have ha' : g.1.toFun (some a) = some j := ((fiberOrdToAssocMap g).2.2 j a).1 ha
    have hb' : g.1.toFun (some b) = some j := ((fiberOrdToAssocMap g).2.2 j b).1 hb
    let L := fiberSortedList g j
    have hP : L.Pairwise (g.2 j).1 := pairwise_fiberSortedList g j
    have haL : ⟨a, ha'⟩ ∈ L := mem_fiberSortedList g j ⟨a, ha'⟩
    have hbL : ⟨b, hb'⟩ ∈ L := mem_fiberSortedList g j ⟨b, hb'⟩
    let : BEq (FinitePointed.Fiber g.1 j) := instBEqOfDecidableEq
    have hidxA : (L.map Subtype.val).idxOf a = L.idxOf ⟨a, ha'⟩ :=
      idxOf_map_injective Subtype.val_injective L ⟨a, ha'⟩
    have hidxB : (L.map Subtype.val).idxOf b = L.idxOf ⟨b, hb'⟩ :=
      idxOf_map_injective Subtype.val_injective L ⟨b, hb'⟩
    change (L.map Subtype.val).idxOf a ≤ (L.map Subtype.val).idxOf b at hle
    rw [hidxA, hidxB] at hle
    rw [FiberOrderedOperators.Hom.rel_iff g ha' hb']
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hget := List.pairwise_iff_getElem.1 hP (L.idxOf ⟨a, ha'⟩) (L.idxOf ⟨b, hb'⟩)
        (List.idxOf_lt_length_of_mem haL) (List.idxOf_lt_length_of_mem hbL) hlt
      simpa [List.getElem_idxOf] using hget
    · have hEq : (⟨a, ha'⟩ : FinitePointed.Fiber g.1 j) = ⟨b, hb'⟩ :=
        (List.idxOf_inj haL).1 heq
      rw [hEq]; exact (g.2 j).2.1 _
  · intro hab
    obtain ⟨j, ha', hb', hr⟩ := hab
    let L := fiberSortedList g j
    have hP : L.Pairwise (g.2 j).1 := pairwise_fiberSortedList g j
    have haL : ⟨a, ha'⟩ ∈ L := mem_fiberSortedList g j ⟨a, ha'⟩
    have hbL : ⟨b, hb'⟩ ∈ L := mem_fiberSortedList g j ⟨b, hb'⟩
    let : BEq (FinitePointed.Fiber g.1 j) := instBEqOfDecidableEq
    refine ⟨j, ((fiberOrdToAssocMap g).2.2 j a).2 ha', ((fiberOrdToAssocMap g).2.2 j b).2 hb', ?_⟩
    change (L.map Subtype.val).idxOf a ≤ (L.map Subtype.val).idxOf b
    rw [idxOf_map_injective Subtype.val_injective L ⟨a, ha'⟩,
      idxOf_map_injective Subtype.val_injective L ⟨b, hb'⟩]
    by_contra hlt
    have hlt' : L.idxOf ⟨b, hb'⟩ < L.idxOf ⟨a, ha'⟩ := Nat.lt_of_not_le hlt
    have hba := List.pairwise_iff_getElem.1 hP (L.idxOf ⟨b, hb'⟩) (L.idxOf ⟨a, ha'⟩)
      (List.idxOf_lt_length_of_mem hbL) (List.idxOf_lt_length_of_mem haL) hlt'
    simp only [List.getElem_idxOf] at hba
    have hEq := (g.2 j).2.2.2.1 _ _ hr hba
    rw [hEq] at hlt'
    exact Nat.lt_irrefl _ hlt'

private theorem assocMapToFiberOrd_injective {X Y : AssocObj.{u}} :
    Function.Injective (assocMapToFiberOrd (X := X) (Y := Y)) := by
  let : BEq (ULift.{u} (Fin X.base.arity)) := instBEqOfDecidableEq
  intro α β h
  have h1 : α.1.1 = β.1.1 := congrArg Sigma.fst h
  refine Subtype.ext (Prod.ext h1 (funext fun j ↦ ?_))
  have hrel : ∀ a b, listRel (α.1.2 j) a b ↔ listRel (β.1.2 j) a b := by
    intro a b
    have hEq : assocRel α a b ↔ assocRel β a b := by
      rw [← assocMapToFiberOrd_rel_iff α, ← assocMapToFiberOrd_rel_iff β, h]
    constructor
    · intro hab
      obtain ⟨k, hk⟩ := hEq.1 ⟨j, hab⟩
      have hjk : k = j := Option.some.inj (((β.2.2 k a).1 hk.1).symm.trans
        ((congrArg (fun f : X.base ⟶ Y.base ↦ f.toFun (some a)) h1).symm.trans
          ((α.2.2 j a).1 hab.1)))
      exact hjk ▸ hk
    · intro hab
      obtain ⟨k, hk⟩ := hEq.2 ⟨j, hab⟩
      have hjk : k = j := Option.some.inj (((α.2.2 k a).1 hk.1).symm.trans
        ((congrArg (fun f : X.base ⟶ Y.base ↦ f.toFun (some a)) h1).trans
          ((β.2.2 j a).1 hab.1)))
      exact hjk ▸ hk
  have hperm : (α.1.2 j).Perm (β.1.2 j) :=
    (List.perm_ext_iff_of_nodup (α.2.1 j) (β.2.1 j)).2 fun z ↦ by
      rw [α.2.2, β.2.2, h1]
  have hpw (l : List (ULift.{u} (Fin X.base.arity))) (hl : l.Nodup) :
      l.Pairwise (fun a b ↦ listRel l a b ∧ a ≠ b) := by
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    have hpm : l[p] ∈ l := List.getElem_mem hp
    have hqm : l[q] ∈ l := List.getElem_mem hq
    refine ⟨⟨hpm, hqm, ?_⟩, fun he ↦ Nat.ne_of_lt hpq ((List.Nodup.getElem_inj_iff hl).1 he)⟩
    rw [List.Nodup.idxOf_getElem hl p hp, List.Nodup.idxOf_getElem hl q hq]
    exact Nat.le_of_lt hpq
  have hpwβ : (β.1.2 j).Pairwise (fun a b ↦ listRel (α.1.2 j) a b ∧ a ≠ b) :=
    (hpw (β.1.2 j) (β.2.1 j)).imp fun hab ↦ ⟨(hrel _ _).2 hab.1, hab.2⟩
  exact hperm.eq_of_pairwise (fun a _ b _ h1 h2 ↦
    absurd ((List.idxOf_inj h1.1.1).1 (le_antisymm h1.1.2.2 h2.1.2.2)) h1.2)
    (hpw (α.1.2 j) (α.2.1 j)) hpwβ

theorem isIso_nerveMap_assocObjToFiberOrd : IsIso (nerveMap assocObjToFiberOrd.{u}) := by
  have : assocObjToFiberOrd.{u}.Full :=
    ⟨fun g ↦ ⟨fiberOrdToAssocMap g, assocMapToFiberOrd_fiberOrdToAssocMap g⟩⟩
  have : assocObjToFiberOrd.{u}.Faithful :=
    ⟨fun h ↦ assocMapToFiberOrd_injective h⟩
  refine Nerve.isIso_nerveMap assocObjToFiberOrd ⟨?_, fun n ↦ ⟨⟨FinitePointed.obj n.down⟩, rfl⟩⟩
  intro a b h
  rcases a with ⟨⟨na⟩⟩
  rcases b with ⟨⟨nb⟩⟩
  have hn : na = nb := congrArg ULift.down h
  subst hn; rfl

/-- Object map from `LMObj` to `LeftModuleOperators`. -/
abbrev lmObjToLeftModObj (X : LMObj.{u}) : LeftModuleOperators.{u} :=
  ⟨assocObjToFO ⟨X.base⟩, {i | X.isModule i = true}⟩

/-- Morphism map from `LMObj` to `LeftModuleOperators`. -/
def lmMapToLeftMod {X Y : LMObj.{u}} (α : X ⟶ Y) :
    lmObjToLeftModObj X ⟶ lmObjToLeftModObj Y := by
  let : BEq (ULift.{u} (Fin X.base.arity)) := instBEqOfDecidableEq
  refine ⟨assocMapToFiberOrd α.1, (LeftModuleOperators.isOperation_iff _).2 ?_⟩
  refine ⟨fun i hi j hij ↦ α.2.1 i j hi hij, fun j hj ↦ ?_⟩
  obtain ⟨es, m, hα, hes, hm⟩ := α.2.2 j hj
  have hmMem : m ∈ α.1.1.2 j := by rw [hα]; simp
  refine ⟨m, hm, (α.1.2.2 j m).1 hmMem, fun i' hi' hij' ↦ ?_, fun x hx ↦ ?_⟩
  · have hiMem : i' ∈ α.1.1.2 j := (α.1.2.2 j i').2 hij'
    rw [hα] at hiMem
    rcases List.mem_append.1 hiMem with hiEs | hiM
    · exact absurd (hi'.symm.trans (hes i' hiEs)) (by decide)
    · exact List.mem_singleton.1 hiM
  · rw [assocMapToFiberOrd_rel_iff]
    have hxMem : x ∈ α.1.1.2 j := (α.1.2.2 j x).2 hx
    refine ⟨j, hxMem, hmMem, ?_⟩
    have hmNot : m ∉ es := fun h ↦ absurd (hm.symm.trans (hes m h)) (by decide)
    have hidxM : (α.1.1.2 j).idxOf m = es.length := by
      rw [hα, List.idxOf_append_of_notMem hmNot, List.idxOf_cons_self, Nat.add_zero]
    change (α.1.1.2 j).idxOf x ≤ (α.1.1.2 j).idxOf m
    rw [hidxM]
    have hlt := List.idxOf_lt_length_of_mem hxMem
    have hlen : (α.1.1.2 j).length = es.length + 1 := by
      rw [hα, List.length_append, List.length_singleton]
    rw [hlen] at hlt
    exact Nat.le_of_lt_succ hlt

/-- Strict isomorphism from `HASpec.BarrBeck.LMObj` to `HigherAlgebra.LeftModuleOperators`. -/
def lmObjToLeftMod : LMObj.{u} ⥤ LeftModuleOperators.{u} where
  obj := lmObjToLeftModObj
  map α := lmMapToLeftMod α
  map_id X := by
    apply Subtype.ext
    exact assocObjToFiberOrd.map_id ⟨X.base⟩
  map_comp α β := by
    apply Subtype.ext
    exact assocObjToFiberOrd.map_comp α.1 β.1

private noncomputable def leftModToLMMap {X Y : LMObj.{u}}
    (g : lmObjToLeftModObj X ⟶ lmObjToLeftModObj Y) : X ⟶ Y := by
  let : BEq (ULift.{u} (Fin X.base.arity)) := instBEqOfDecidableEq
  let α : (⟨X.base⟩ : AssocObj.{u}) ⟶ ⟨Y.base⟩ := fiberOrdToAssocMap g.1
  have hα : assocMapToFiberOrd α = g.1 := assocMapToFiberOrd_fiberOrdToAssocMap g.1
  have hg := (LeftModuleOperators.isOperation_iff g.1).1 g.2
  refine ⟨α, ⟨fun i j hi hij ↦ hg.1 i hi j hij, fun j hj ↦ ?_⟩⟩
  obtain ⟨m, hm, hmj, huniq, hmax⟩ := hg.2 j hj
  have hmMem : m ∈ α.1.2 j := (α.2.2 j m).2 hmj
  have hne : α.1.2 j ≠ [] := fun h ↦ by rw [h] at hmMem; exact List.not_mem_nil hmMem
  have hlast : (α.1.2 j).getLast hne = m := by
    let last := (α.1.2 j).getLast hne
    have hlastMem : last ∈ α.1.2 j := List.getLast_mem hne
    have hlastj : α.1.1.toFun (some last) = some j := (α.2.2 j last).1 hlastMem
    have hrel := hmax last hlastj
    rw [← hα, assocMapToFiberOrd_rel_iff] at hrel
    obtain ⟨k, h1, h2, hle⟩ := hrel
    have hkj : k = j := Option.some.inj (((α.2.2 k last).1 h1).symm.trans hlastj)
    rw [hkj] at hle
    have hidxLast : (α.1.2 j).idxOf last = (α.1.2 j).length - 1 := by
      have hlen : 0 < (α.1.2 j).length := List.length_pos_of_ne_nil hne
      have hget : (α.1.2 j)[(α.1.2 j).length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = last :=
        (List.getLast_eq_getElem hne).symm
      simpa only [hget] using
        List.Nodup.idxOf_getElem (α.2.1 j) ((α.1.2 j).length - 1) (Nat.sub_lt hlen Nat.zero_lt_one)
    have hmLt := List.idxOf_lt_length_of_mem hmMem
    have hidxEq : (α.1.2 j).idxOf last = (α.1.2 j).idxOf m :=
      le_antisymm hle (by omega)
    exact (List.idxOf_inj hlastMem).1 hidxEq
  refine ⟨(α.1.2 j).dropLast, m, ?_, fun i hi ↦ ?_, hm⟩
  · rw [← hlast, List.dropLast_append_getLast hne]
  · cases hci : X.isModule i with
    | false => rfl
    | true =>
      have hiMem : i ∈ α.1.2 j := List.dropLast_subset _ hi
      obtain rfl : i = m := huniq i hci ((α.2.2 j i).1 hiMem)
      have hnd := α.2.1 j
      rw [← List.dropLast_append_getLast hne, hlast, List.nodup_append] at hnd
      exact False.elim (hnd.2.2 i hi i List.mem_cons_self rfl)

theorem isIso_nerveMap_lmObjToLeftMod : IsIso (nerveMap lmObjToLeftMod.{u}) := by
  classical
  have : lmObjToLeftMod.{u}.Full := ⟨fun g ↦
    ⟨leftModToLMMap g, Subtype.ext (assocMapToFiberOrd_fiberOrdToAssocMap g.1)⟩⟩
  have : lmObjToLeftMod.{u}.Faithful :=
    ⟨fun h ↦ Subtype.ext (assocMapToFiberOrd_injective (congrArg Subtype.val h))⟩
  refine Nerve.isIso_nerveMap lmObjToLeftMod ⟨?_, ?_⟩
  · rintro ⟨⟨na⟩, ma⟩ ⟨⟨nb⟩, mb⟩ h
    have hn : na = nb := congrArg (fun t : LeftModuleOperators ↦ t.1.down) h
    subst hn
    congr 1
    funext i
    have hset : ({z | ma z = true} : Set (ULift.{u} (Fin na))) = {z | mb z = true} :=
      eq_of_heq (Sigma.ext_iff.1 h).2
    have hiff : ma i = true ↔ mb i = true := by
      have := Set.ext_iff.1 hset i
      simpa only [Set.mem_ofPred_eq] using this
    cases ha : ma i <;> cases hb : mb i <;> simp_all
  · intro X
    refine ⟨⟨FinitePointed.obj X.1.down, fun i ↦ decide (i ∈ X.2)⟩, ?_⟩
    refine Sigma.ext rfl (heq_of_eq (Set.ext fun i ↦ ?_))
    change decide (i ∈ X.2) = true ↔ i ∈ X.2
    exact decide_eq_true_iff

/-- The isomorphism `LM ≅ nerve LeftModuleOperators` induced by `lmObjToLeftMod`. -/
def lmNerveIso : LM.{u} ≅ nerve LeftModuleOperators.{u} :=
  have := isIso_nerveMap_lmObjToLeftMod.{u}
  asIso (nerveMap lmObjToLeftMod.{u})

/-- The isomorphism `Assoc ≅ nerve FiberOrderedOperators` induced by `assocObjToFiberOrd`. -/
def assocNerveIso : Assoc.{u} ≅ nerve FiberOrderedOperators.{u} :=
  have := isIso_nerveMap_assocObjToFiberOrd.{u}
  asIso (nerveMap assocObjToFiberOrd.{u})

theorem lmNerveIso_hom_comp_leftModuleOperad :
    lmNerveIso.{u}.hom ≫ leftModuleOperad = lmMap := by
  ext n x
  rfl

theorem assocIncl_comp_lmNerveIso_hom :
    assocIncl.{u} ≫ lmNerveIso.hom = assocNerveIso.hom ≫ associativeInclusion := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  change (x ⋙ assocToLM) ⋙ lmObjToLeftMod =
    (x ⋙ assocObjToFiberOrd) ⋙ LeftModuleOperators.ofAssociative
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · refine Sigma.ext rfl (heq_of_eq (Set.ext fun k ↦ ?_))
    change (false = true) ↔ k ∈ (∅ : Set _)
    simp
  · apply Subtype.ext
    have hEq : ∀ {A B A' B' : LeftModuleOperators.{u}} (hA : A = A') (hB : B' = B) (f : A' ⟶ B'),
        (eqToHom hA ≫ f ≫ eqToHom hB).1 =
          eqToHom (congrArg Sigma.fst hA) ≫ f.1 ≫ eqToHom (congrArg Sigma.fst hB) := by
      rintro _ _ _ _ rfl rfl _; simp
    refine Eq.trans ?_ (hEq _ _ _).symm
    change assocMapToFiberOrd (x.map hij) = eqToHom rfl ≫ assocMapToFiberOrd (x.map hij) ≫ eqToHom rfl
    simp

theorem lmNerveIso_hom_objM :
    lmNerveIso.{u}.hom.app (op ⦋0⦌) (nerveEquiv.symm objM) = moduleVertex := by
  refine ComposableArrows.ext₀ ?_
  refine Sigma.ext rfl (heq_of_eq (Set.ext fun i ↦ ?_))
  change (true = true) ↔ i ∈ Set.univ
  simp

/-! ### Part 2: `ActObjProj C` is a coCartesian fibration of ∞-operads -/

/-- The fiber simplicial set for a single color (`true` = module `C`, `false` = algebra `End(C)`). -/
abbrev colorFiber (C : SSet.{u}) (b : Bool) : SSet.{u} :=
  match b with
  | true => C
  | false => (ihom C).obj C

/-- Extract a value in `colorFiber C b` from a tagged sum element. -/
def colorExtract (C : SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (b : Bool) (u : ((ihom C).obj C).obj d ⊕ C.obj d) (hu : u.isRight = b) :
    (colorFiber C b).obj d :=
  match b, u, hu with
  | true, Sum.inr c, _ => c
  | false, Sum.inl f, _ => f
  | true, Sum.inl _, h => False.elim (by cases h)
  | false, Sum.inr _, h => False.elim (by cases h)

/-- Embed a value of `colorFiber C b` into the tagged sum. -/
def colorEmbed (C : SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (b : Bool) (v : (colorFiber C b).obj d) : ((ihom C).obj C).obj d ⊕ C.obj d :=
  match b, v with
  | true, c => Sum.inr c
  | false, f => Sum.inl f

theorem colorEmbed_isRight (C : SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (b : Bool) (v : (colorFiber C b).obj d) :
    (colorEmbed C b v).isRight = b := by
  cases b <;> rfl

theorem colorExtract_colorEmbed (C : SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (b : Bool) (v : (colorFiber C b).obj d) :
    colorExtract C b (colorEmbed C b v) (colorEmbed_isRight C b v) = v := by
  cases b <;> rfl

theorem colorEmbed_colorExtract (C : SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (b : Bool) (u : ((ihom C).obj C).obj d ⊕ C.obj d) (hu : u.isRight = b) :
    colorEmbed C b (colorExtract C b u hu) = u := by
  cases b <;> cases u <;> first | rfl | cases hu

theorem colorExtract_map (C : SSet.{u}) {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
    (b : Bool) (u : ((ihom C).obj C).obj d₁ ⊕ C.obj d₁) (hu : u.isRight = b)
    (hu' : (Sum.map (((ihom C).obj C).map θ) (C.map θ) u).isRight = b) :
    colorExtract C b (Sum.map (((ihom C).obj C).map θ) (C.map θ) u) hu' =
      (colorFiber C b).map θ (colorExtract C b u hu) := by
  cases b <;> cases u <;> first | rfl | cases hu

theorem colorEmbed_map (C : SSet.{u}) {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
    (b : Bool) (v : (colorFiber C b).obj d₁) :
    colorEmbed C b ((colorFiber C b).map θ v) =
      Sum.map (((ihom C).obj C).map θ) (C.map θ) (colorEmbed C b v) := by
  cases b <;> rfl

/-- Coordinate projection from `(FObj C).obj X` to `colorFiber C (X.isModule i)`. -/
def colorProj (C : SSet.{u}) (X : LMObj.{u}) (i : ULift.{u} (Fin X.base.arity)) :
    (FObj C).obj X ⟶ colorFiber C (X.isModule i) where
  app d := ↾fun x ↦ colorExtract C (X.isModule i) (x.1 i) (x.2 i)
  naturality _ _ θ := by
    apply ConcreteCategory.hom_ext; intro x
    exact colorExtract_map C θ (X.isModule i) (x.1 i) (x.2 i) _

/-- The fiber of `FObj C` at `X` is strictly isomorphic to the finite product of `C` and `End(C)`. -/
def actionObjIsoPi (C : SSet.{u}) (X : LMObj.{u}) :
    (FObj C).obj X ≅ ∏ᶜ (fun i : ULift.{u} (Fin X.base.arity) ↦ colorFiber C (X.isModule i)) := by
  let F (i : ULift.{u} (Fin X.base.arity)) : SSet.{u} := colorFiber C (X.isModule i)
  let mkHom : (∏ᶜ F) ⟶ (FObj C).obj X :=
    { app := fun d ↦ ↾fun p ↦
        ⟨fun i ↦ colorEmbed C (X.isModule i) ((Pi.π F i).app d p),
         fun i ↦ colorEmbed_isRight C (X.isModule i) _⟩
      naturality := fun d₁ d₂ θ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        apply Subtype.ext; funext i
        have hnat : (Pi.π F i).app d₂ ((∏ᶜ F).map θ p) = (F i).map θ ((Pi.π F i).app d₁ p) :=
          ConcreteCategory.congr_hom ((Pi.π F i).naturality θ) p
        change colorEmbed C (X.isModule i) ((Pi.π F i).app d₂ ((∏ᶜ F).map θ p)) =
          Sum.map (((ihom C).obj C).map θ) (C.map θ)
            (colorEmbed C (X.isModule i) ((Pi.π F i).app d₁ p))
        rw [hnat, colorEmbed_map] }
  refine ⟨Pi.lift (colorProj C X), mkHom, ?_, ?_⟩
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; funext i
    have hπ : (Pi.π F i).app d ((Pi.lift (colorProj C X)).app d x) = (colorProj C X i).app d x := by
      change ((Pi.lift (colorProj C X) ≫ Pi.π F i).app d) x = _
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_comp_π (colorProj C X) i) d) x
    change colorEmbed C (X.isModule i) ((Pi.π F i).app d ((Pi.lift (colorProj C X)).app d x)) =
      x.1 i
    rw [hπ]
    exact colorEmbed_colorExtract C (X.isModule i) (x.1 i) (x.2 i)
  · apply Pi.hom_ext; intro i
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro p
    exact colorExtract_colorEmbed C (X.isModule i) ((Pi.π F i).app d p)

theorem quasicategory_fObj (C : SSet.{u}) [C.Quasicategory] (X : LMObj.{u}) :
    ((FObj C).obj X).Quasicategory := by
  have hF : ∀ i : ULift.{u} (Fin X.base.arity), (colorFiber C (X.isModule i)).Quasicategory := by
    intro i; cases X.isModule i
    · exact functorSimplicialSet_quasicategory C C
    · exact ‹C.Quasicategory›
  have : (∏ᶜ fun i : ULift.{u} (Fin X.base.arity) ↦ colorFiber C (X.isModule i)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors hF
  let : InnerFibration (actionObjIsoPi C X).hom :=
    (innerFibration_iff _).2 (MorphismProperty.of_isIso _ _)
  exact quasicategory_of_innerFibration (actionObjIsoPi C X).hom

theorem quasicategory_actObj (C : SSet.{u}) [C.Quasicategory] :
    (ActObj C).Quasicategory :=
  RelativeNerve.quasicategory_relativeNerve (quasicategory_fObj C)

theorem isCocartesianFibration_actObjProj (C : SSet.{u}) [C.Quasicategory] :
    IsCocartesianFibration (ActObjProj C) :=
  RelativeNerve.isCocartesianFibration_relativeNerveProjection (quasicategory_fObj C)

/-- The projection `ActObj C ⟶ nerve LeftModuleOperators` obtained by transporting `ActObjProj C`
along `lmNerveIso`. -/
def actObjLeftModProj (C : SSet.{u}) : ActObj C ⟶ nerve LeftModuleOperators.{u} :=
  ActObjProj C ≫ lmNerveIso.hom

theorem isCocartesianFibration_actObjLeftModProj (C : SSet.{u}) [C.Quasicategory] :
    IsCocartesianFibration (actObjLeftModProj C) := by
  have hpb : IsPullback (𝟙 (ActObj C)) (actObjLeftModProj C) (ActObjProj C) lmNerveIso.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, actObjLeftModProj, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]⟩
  exact isCocartesianFibration_of_isPullback hpb (isCocartesianFibration_actObjProj C)

private abbrev lmColorObj (b : Bool) : LMObj.{u} :=
  ⟨FinitePointed.obj 1, fun _ ↦ b⟩

private def lmLeg (X : LMObj.{u}) (i : ULift.{u} (Fin X.base.arity)) :
    X ⟶ lmColorObj (X.isModule i) := by
  refine ⟨⟨(FinitePointed.ρ X.base i, fun _ ↦ [i]),
    ⟨fun _ ↦ by simp, fun j k ↦ by
      have hj : j = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
      subst hj
      change k ∈ [i] ↔ (FinitePointed.ρ X.base i).toFun (some k) = some ⟨0⟩
      simp [FinitePointed.ρ]⟩⟩,
    ⟨fun k j hk hkj ↦ ?_, fun j hj ↦ ?_⟩⟩
  · have hki : k = i := by
      change (FinitePointed.ρ X.base i).toFun (some k) = some j at hkj
      simp [FinitePointed.ρ] at hkj
      exact hkj.1
    subst hki
    exact hk
  · refine ⟨[], i, rfl, ?_, hj⟩
    intro _ h; cases h

theorem isInfinityOperad_actObjLeftModProj (C : SSet.{u}) [C.Quasicategory] :
    let : (ActObj C).Quasicategory := quasicategory_actObj C
    IsInfinityOperad (actObjLeftModProj C ≫ leftModuleOperad) := by
  let : (ActObj C).Quasicategory := quasicategory_actObj C
  have hq := isCocartesianFibration_actObjProj C
  have hLM : IsInfinityOperad lmMap.{u} :=
    (IsInfinityOperad.of_isIso isInfinityOperad_leftModule lmNerveIso.hom
      lmNerveIso_hom_comp_leftModuleOperad).choose_spec
  change IsInfinityOperad ((ActObjProj C ≫ lmNerveIso.hom) ≫ leftModuleOperad)
  rw [Category.assoc, lmNerveIso_hom_comp_leftModuleOperad]
  refine hLM.comp_of_categoricalEquivalences hq fun N T hT ↦ ?_
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective T
  obtain rfl : X.base = N := by
    have h : ComposableArrows.mk₀ X.base = ComposableArrows.mk₀ N :=
      (ComposableArrows.ext₀ rfl).symm.trans hT
    exact congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0) h
  have hInert (i : ULift.{u} (Fin X.base.arity)) :
      IsCocartesianEdge lmMap (SSet.yonedaEquiv.symm (nerve.edgeMk (lmLeg X i)).edge) := by
    have := LeftModuleOperators.isStronglyCocartesian_of_isInert (lmObjToLeftMod.map (lmLeg X i))
      (FinitePointed.isInert_ρ X.base i)
    have hCoc := Quasicategory.isCocartesianEdge_nerveMap LeftModuleOperators.projection
      (lmObjToLeftMod.map (lmLeg X i))
    have hEdge : SSet.yonedaEquiv.symm (nerve.edgeMk (lmObjToLeftMod.map (lmLeg X i))).edge =
        SSet.yonedaEquiv.symm (nerve.edgeMk (lmLeg X i)).edge ≫ lmNerveIso.hom := by
      rw [SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ lmObjToLeftMod (lmLeg X i)).symm
    change IsCocartesianEdge leftModuleOperad
      (SSet.yonedaEquiv.symm (nerve.edgeMk (lmObjToLeftMod.map (lmLeg X i))).edge) at hCoc
    rw [hEdge] at hCoc
    have hpb : IsPullback lmNerveIso.{u}.hom lmMap leftModuleOperad (𝟙 FinitePointed.nerve.{u}) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, lmNerveIso_hom_comp_leftModuleOperad]⟩
    exact isCocartesianEdge_of_isPullback hpb _ hCoc
  refine ⟨fun i ↦ nerveEquiv.symm (lmColorObj (X.isModule i)),
    fun i ↦ nerve.edgeMk (lmLeg X i),
    fun i ↦ (relativeNerveFiberIso (FObj C) X).hom ≫ (FObj C).map (lmLeg X i) ≫
      (relativeNerveFiberIso (FObj C) (lmColorObj (X.isModule i))).inv,
    ⟨hT, fun i ↦ ⟨nerveMap_app_mk₁ lmForget (lmLeg X i), hInert i⟩⟩,
    fun i ↦ ⟨_, isEdgeTransport_relativeNerveProjection (FObj C) (lmLeg X i) (quasicategory_fObj C)⟩,
    ?_⟩
  have hIsoLeg : IsIso (Pi.lift fun i : ULift.{u} (Fin X.base.arity) ↦ (FObj C).map (lmLeg X i)) := by
    let G (i : ULift.{u} (Fin X.base.arity)) : SSet.{u} :=
      (FObj C).obj (lmColorObj (X.isModule i))
    let invHom : (∏ᶜ G) ⟶ (FObj C).obj X :=
      { app := fun d ↦ ↾fun p ↦
          ⟨fun i ↦ (((Pi.π G i).app d p).1 ⟨0⟩), fun i ↦ ((Pi.π G i).app d p).2 ⟨0⟩⟩
        naturality := fun d₁ d₂ θ ↦ by
          apply ConcreteCategory.hom_ext; intro p
          apply Subtype.ext; funext i
          have hnat : (Pi.π G i).app d₂ ((∏ᶜ G).map θ p) = (G i).map θ ((Pi.π G i).app d₁ p) :=
            ConcreteCategory.congr_hom ((Pi.π G i).naturality θ) p
          exact congrArg (fun z : (G i).obj d₂ ↦ z.1 ⟨0⟩) hnat }
    refine ⟨invHom, ?_, ?_⟩
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      apply Subtype.ext; funext i
      let liftLeg : (FObj C).obj X ⟶ ∏ᶜ G := Pi.lift fun j ↦ (FObj C).map (lmLeg X j)
      have hπ : (Pi.π G i).app d (liftLeg.app d x) = ((FObj C).map (lmLeg X i)).app d x := by
        change ((liftLeg ≫ Pi.π G i).app d) x = _
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (Pi.lift_comp_π (fun j ↦ (FObj C).map (lmLeg X j)) i) d) x
      change (((Pi.π G i).app d (liftLeg.app d x)).1 ⟨0⟩) = x.1 i
      rw [hπ]
      change actionCombine (@actOnObj C) (x.1 i) (Sum.inl (eOne d)) = x.1 i
      cases x.1 i with
      | inl f => exact congrArg Sum.inl (eMul_one f)
      | inr _ => rfl
    · apply Pi.hom_ext; intro i
      rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro p
      apply Subtype.ext; funext j
      obtain rfl : j = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
      change actionCombine (@actOnObj C) (((Pi.π G i).app d p).1 ⟨0⟩) (Sum.inl (eOne d)) =
        ((Pi.π G i).app d p).1 ⟨0⟩
      cases ((Pi.π G i).app d p).1 ⟨0⟩ with
      | inl f => exact congrArg Sum.inl (eMul_one f)
      | inr _ => rfl
  let E := Pi.mapIso fun i : ULift.{u} (Fin X.base.arity) ↦
    (relativeNerveFiberIso (FObj C) (lmColorObj (X.isModule i))).symm
  have hFactor : Pi.lift (fun i ↦ (relativeNerveFiberIso (FObj C) X).hom ≫
      (FObj C).map (lmLeg X i) ≫
      (relativeNerveFiberIso (FObj C) (lmColorObj (X.isModule i))).inv) =
        (relativeNerveFiberIso (FObj C) X).hom ≫
          (Pi.lift fun i ↦ (FObj C).map (lmLeg X i)) ≫ E.hom :=
    Pi.hom_ext _ _ fun i ↦ by simp [E]
  rw [hFactor]
  exact MorphismProperty.of_isIso _ _

/-! ### Part 3: Basic equivalences on `overMap`, `ModuleFiber`, and `inducedRaw` -/

theorem overMap_eq_vertexEquiv {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S}
    (F : (FunOver a p) _⦋0⦌) :
    overMap F = (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left := by
  have h1 : fst P Δ[0] ≫ overMap F =
      fst P Δ[0] ≫ (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left := by
    rw [fst_comp_overMap]
    have hV := overMappingSpaceVertexEquiv_symm_apply (Over.mk a) (Over.mk p)
      (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F)
    rw [Equiv.symm_apply_apply] at hV
    exact hV
  have hsec : lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P) ≫ fst P Δ[0] = 𝟙 P :=
    lift_fst _ _
  have := congrArg (lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P) ≫ ·) h1
  simpa only [← Category.assoc, hsec, Category.id_comp] using this

theorem barrBeck_isOperadMap_iff {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) :
    HASpec.BarrBeck.isOperadMap p q F ↔ HigherAlgebra.Operad.IsOperadMap p q F :=
  Iff.rfl

/-- The strict isomorphism from `ModuleFiber (actObjLeftModProj C)` to `C`. -/
def moduleFiberIsoC (C : SSet.{u}) : ModuleFiber (actObjLeftModProj C) ≅ C := by
  let pt : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
  have hpt : pt ≫ lmNerveIso.hom = SSet.const moduleVertex :=
    (SSet.const_comp _ _).trans (congrArg SSet.const lmNerveIso_hom_objM)
  let hPB : IsPullback (relativeNerveFiberInclusion (FObj C) objM)
      (stdSimplex.isTerminalObj₀.from _) (actObjLeftModProj C)
      (SSet.const moduleVertex : (Δ[0] : SSet.{u}) ⟶ _) := by
    have h1 := isPullback_relativeNerveFiber (FObj C) objM
    have h2 : IsPullback (relativeNerveFiberInclusion (FObj C) objM)
        (stdSimplex.isTerminalObj₀.from _) (ActObjProj C ≫ lmNerveIso.hom) (pt ≫ lmNerveIso.hom) :=
      ⟨⟨by rw [← Category.assoc, h1.w, Category.assoc]⟩,
        ⟨PullbackCone.isLimitOfCompMono _ _ lmNerveIso.hom _ h1.isLimit⟩⟩
    rwa [hpt] at h2
  let projMIso : (FObj C).obj objM ≅ C :=
    { hom := projM (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C)
      inv :=
        { app := fun d ↦ ↾fun c ↦ ⟨fun _ ↦ Sum.inr c, fun _ ↦ rfl⟩
          naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
      hom_inv_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; funext i
        obtain rfl : i = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
        have hgr : ∀ (u : ((ihom C).obj C).obj d ⊕ C.obj d) (hu : u.isRight = true),
            Sum.inr (getRight u hu) = u := by
          rintro (_ | v) hu
          · cases hu
          · rfl
        exact hgr (x.1 ⟨0⟩) (x.2 ⟨0⟩)
      inv_hom_id := rfl }
  exact hPB.isoPullback.symm ≪≫ projMIso

theorem inducedRaw_over_vertex {C D : SSet.{u}}
    (Gbar : (LModFun C D : SSet.{u}) _⦋0⦌) (y : D _⦋0⦌) :
    overMap ((inducedRaw Gbar).app (op ⦋0⦌) y) =
      lift (SSet.const y) (overMap ((LModFun C D).ι.app (op ⦋0⦌) Gbar)) ≫ evalActFun C D := by
  let g : LM ⟶ ActFun C D := overMap ((LModFun C D).ι.app (op ⦋0⦌) Gbar)
  have hraw : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) D (inducedRaw Gbar)).val =
      (β_ LM D).hom ≫ (D ◁ g) ≫ evalActFun C D :=
    congrArg Subtype.val
      ((overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk (ActObjProj C)) D).apply_symm_apply _)
  have h1 : fst LM Δ[0] ≫ overMap ((inducedRaw Gbar).app (op ⦋0⦌) y) =
      (LM ◁ SSet.const y) ≫ (β_ LM D).hom ≫ (D ◁ g) ≫ evalActFun C D := by
    rw [fst_comp_overMap, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
      sectionSpaceHomEquiv_comp_parameter, hraw]
  have h2 : lift (𝟙 LM) (stdSimplex.isTerminalObj₀.from LM) ≫ (LM ◁ SSet.const y) ≫
      (β_ LM D).hom ≫ (D ◁ g) = lift (SSet.const y) g := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · simp
  have h3 := congrArg (lift (𝟙 LM) (stdSimplex.isTerminalObj₀.from LM) ≫ ·) h1
  rw [← Category.assoc, lift_fst, Category.id_comp, ← Category.assoc, ← Category.assoc,
    ← Category.assoc] at h3
  simpa only [Category.assoc] using h3.trans (congrArg (· ≫ evalActFun C D) h2)

/-! ### Part 4: Identification of `LModObjOfMonad C T` with `LeftModulesOver` -/

/-- Strict natural isomorphism `FEnd C ≅ assocToLM ⋙ FObj C`. -/
def fEndIsoAssocFObj (C : SSet.{u}) : FEnd C ≅ assocToLM ⋙ FObj C where
  hom :=
    { app := fun X ↦
        { app := fun d ↦ ↾fun x ↦
            ⟨fun i ↦ Sum.inl (getLeft (x.1 i) (x.2 i)), fun _ ↦ rfl⟩
          naturality := fun {d₁ d₂} θ ↦ by
            apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
            have hu : ∀ (u : ((ihom C).obj C).obj d₁ ⊕ PEmpty.{u + 1}) (hu : u.isRight = false)
                (hu' : (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u).isRight = false),
                (Sum.inl (getLeft (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u) hu') :
                  ((ihom C).obj C).obj d₂ ⊕ C.obj d₂) =
                Sum.map (((ihom C).obj C).map θ) (C.map θ) (Sum.inl (getLeft u hu)) := by
              rintro (f | e) _ _
              · rfl
              · exact e.elim
            exact hu (x.1 i) (x.2 i) _ }
      naturality := fun {X Y} α ↦ by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; funext j
        have hstep : ∀ (L : List (ULift.{u} (Fin X.base.arity)))
            (hL : ((L.map x.1).foldr (actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim))
              (Sum.inl (eOne d))).isRight = false),
            (Sum.inl (getLeft ((L.map x.1).foldr
              (actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim))
              (Sum.inl (eOne d))) hL) : ((ihom C).obj C).obj d ⊕ C.obj d) =
            (L.map fun i ↦ Sum.inl (getLeft (x.1 i) (x.2 i))).foldr
              (actionCombine (@actOnObj C)) (Sum.inl (eOne d)) := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons a t ih =>
            intro hL
            have htf : ((t.map x.1).foldr
                (actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim))
                (Sum.inl (eOne d))).isRight = false := by
              cases ht : (t.map x.1).foldr
                  (actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim))
                  (Sum.inl (eOne d)) with
              | inl _ => rfl
              | inr e => exact e.elim
            have hcomb : ∀ (u v : ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1})
                (hu : u.isRight = false) (hv : v.isRight = false)
                (huv : (actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim) u v).isRight = false),
                (Sum.inl (getLeft (actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim) u v) huv) :
                  ((ihom C).obj C).obj d ⊕ C.obj d) =
                actionCombine (@actOnObj C) (Sum.inl (getLeft u hu)) (Sum.inl (getLeft v hv)) := by
              rintro (f | e) (g | e') _ _ _
              · rfl
              · exact e'.elim
              · exact e.elim
              · exact e.elim
            simp only [List.map_cons, List.foldr_cons]
            exact (hcomb _ _ (x.2 a) htf hL).trans (congrArg _ (ih htf))
        exact hstep (α.1.2 j) _ }
  inv :=
    { app := fun X ↦
        { app := fun d ↦ ↾fun x ↦
            ⟨fun i ↦ Sum.inl (getLeft (x.1 i) (x.2 i)), fun _ ↦ rfl⟩
          naturality := fun {d₁ d₂} θ ↦ by
            apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
            have hu : ∀ (u : ((ihom C).obj C).obj d₁ ⊕ C.obj d₁) (hu : u.isRight = false)
                (hu' : (Sum.map (((ihom C).obj C).map θ) (C.map θ) u).isRight = false),
                (Sum.inl (getLeft (Sum.map (((ihom C).obj C).map θ) (C.map θ) u) hu') :
                  ((ihom C).obj C).obj d₂ ⊕ PEmpty.{u + 1}) =
                Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) (Sum.inl (getLeft u hu)) := by
              rintro (f | _) hu _
              · rfl
              · cases hu
            exact hu (x.1 i) (x.2 i) _ }
      naturality := fun {X Y} α ↦ by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; funext j
        have hstep : ∀ (L : List (ULift.{u} (Fin X.base.arity)))
            (hL : ((L.map x.1).foldr (actionCombine (@actOnObj C))
              (Sum.inl (eOne d))).isRight = false),
            (Sum.inl (getLeft ((L.map x.1).foldr (actionCombine (@actOnObj C))
              (Sum.inl (eOne d))) hL) : ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) =
            (L.map fun i ↦ Sum.inl (getLeft (x.1 i) (x.2 i))).foldr
              (actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim)) (Sum.inl (eOne d)) := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons a t ih =>
            intro hL
            have ha0 := x.2 a
            have htf : ((t.map x.1).foldr (actionCombine (@actOnObj C))
                (Sum.inl (eOne d))).isRight = false := by
              cases ha : x.1 a with
              | inr _ => simp [ha] at ha0
              | inl _ =>
                cases ht : (t.map x.1).foldr (actionCombine (@actOnObj C))
                    (Sum.inl (eOne d)) with
                | inl _ => rfl
                | inr _ => simp [List.map_cons, List.foldr_cons, ha, ht, actionCombine] at hL
            have hcomb : ∀ (u v : ((ihom C).obj C).obj d ⊕ C.obj d)
                (hu : u.isRight = false) (hv : v.isRight = false)
                (huv : (actionCombine (@actOnObj C) u v).isRight = false),
                (Sum.inl (getLeft (actionCombine (@actOnObj C) u v) huv) :
                  ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) =
                actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim)
                  (Sum.inl (getLeft u hu)) (Sum.inl (getLeft v hv)) := by
              rintro (f | _) (g | _) hu hv _
              · rfl
              · cases hv
              · cases hu
              · cases hu
            simp only [List.map_cons, List.foldr_cons]
            exact (hcomb _ _ (x.2 a) htf hL).trans (congrArg _ (ih htf))
        exact hstep (α.1.2 j) _ }
  hom_inv_id := by
    apply NatTrans.ext; funext X; apply NatTrans.ext; funext d
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
    have hgl : ∀ (u : ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) (hu : u.isRight = false),
        Sum.inl (getLeft u hu) = u := by
      rintro (_ | e) _
      · rfl
      · exact e.elim
    exact hgl (x.1 i) (x.2 i)
  inv_hom_id := by
    apply NatTrans.ext; funext X; apply NatTrans.ext; funext d
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
    have hgl : ∀ (u : ((ihom C).obj C).obj d ⊕ C.obj d) (hu : u.isRight = false),
        Sum.inl (getLeft u hu) = u := by
      rintro (_ | _) hu
      · rfl
      · cases hu
    exact hgl (x.1 i) (x.2 i)

/-- Canonical map `EndOp C ⟶ ActObj C` exhibiting `EndOp C` as the pullback of `ActObj C`
along `assocIncl`. -/
def endOpToActObj (C : SSet.{u}) : EndOp C ⟶ ActObj C :=
  relativeNerveMap (fEndIsoAssocFObj C).hom ≫ relativeNerveReindex assocToLM (FObj C)

theorem isPullback_endOpToActObj (C : SSet.{u}) :
    IsPullback (endOpToActObj C) (EndProj C) (ActObjProj C) assocIncl := by
  have h1 := isPullback_relativeNerveReindex assocToLM (FObj C)
  let e : EndOp C ≅ relativeNerve (assocToLM ⋙ FObj C) :=
    { hom := relativeNerveMap (fEndIsoAssocFObj C).hom
      inv := relativeNerveMap (fEndIsoAssocFObj C).inv
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
        change (s.value j ≫ (fEndIsoAssocFObj C).hom.app _) ≫ (fEndIsoAssocFObj C).inv.app _ =
          s.value j
        rw [Category.assoc, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app, Category.comp_id]
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
        change (s.value j ≫ (fEndIsoAssocFObj C).inv.app _) ≫ (fEndIsoAssocFObj C).hom.app _ =
          s.value j
        rw [Category.assoc, ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app, Category.comp_id] }
  refine h1.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · dsimp only [e, Iso.symm, Iso.refl, endOpToActObj]
    rw [Category.comp_id, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  · change relativeNerveMap (fEndIsoAssocFObj C).inv ≫ relativeNerveProjection (FEnd C) =
      relativeNerveProjection (assocToLM ⋙ FObj C) ≫ 𝟙 _
    rw [HigherToposTheory.relativeNerveMap_projection, Category.comp_id]
  · simp
  · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl

/-- Isomorphism `FunOver (𝟙 Assoc) (EndProj C) ≅ FunOver associativeInclusion (actObjLeftModProj C)`. -/
def funOverEndIso (C : SSet.{u}) :
    FunOver (𝟙 Assoc.{u}) (EndProj C) ≅
      overMappingSpace (Over.mk associativeInclusion.{u}) (Over.mk (actObjLeftModProj C)) := by
  let pb := isPullback_endOpToActObj C
  let A1 := FunOver (𝟙 Assoc.{u}) (EndProj C)
  let A2 := overMappingSpace (Over.mk associativeInclusion.{u}) (Over.mk (actObjLeftModProj C))
  let toA2 : A1 ⟶ A2 :=
    (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u} A1).symm
      ⟨(assocNerveIso.inv ▷ A1) ≫
          (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (𝟙 A1)).val ≫
          endOpToActObj C, by
        have hfam := (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (𝟙 A1)).property
        change (assocNerveIso.inv ▷ A1 ≫
            (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (𝟙 A1)).val ≫
            endOpToActObj C) ≫ ActObjProj C ≫ lmNerveIso.hom =
          fst _ A1 ≫ associativeInclusion
        rw [Category.assoc, Category.assoc, ← Category.assoc (endOpToActObj C), pb.w,
          Category.assoc, ← Category.assoc _ (EndProj C), hfam, Category.comp_id,
          ← Category.assoc, whiskerRight_fst, Category.assoc, assocIncl_comp_lmNerveIso_hom,
          Iso.inv_hom_id_assoc]⟩
  let toA1 : A2 ⟶ A1 :=
    (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A2).symm
      ⟨pb.lift
          ((assocNerveIso.hom ▷ A2) ≫
            (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u} A2 (𝟙 A2)).val)
          (fst Assoc A2)
          (by
            have hfam := (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u}
              A2 (𝟙 A2)).property
            apply (cancel_mono lmNerveIso.hom).1
            rw [Category.assoc, Category.assoc]
            change (assocNerveIso.hom ▷ A2) ≫ _ ≫ actObjLeftModProj C =
              (fst Assoc A2 ≫ assocIncl) ≫ lmNerveIso.hom
            rw [hfam, whiskerRight_fst_assoc, Category.assoc, assocIncl_comp_lmNerveIso_hom]),
        by
          rw [pb.lift_snd, Category.comp_id]⟩
  refine ⟨toA2, toA1, ?_, ?_⟩
  · apply (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1).injective
    apply Subtype.ext
    apply pb.hom_ext
    · rw [sectionSpaceHomEquiv_comp_parameter]
      have h1 : (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A2 toA1).val = pb.lift _ _ _ :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [h1, Category.assoc, pb.lift_fst, ← Category.assoc, whisker_exchange, Category.assoc]
      have h2 : (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u} A1 toA2).val =
          (assocNerveIso.inv ▷ A1) ≫
            (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (𝟙 A1)).val ≫
            endOpToActObj C :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have h3 : (nerve FiberOrderedOperators ◁ toA2) ≫
            (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u} A2 (𝟙 A2)).val =
          (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u} A1 toA2).val := by
        simpa only [Category.comp_id] using
          (sectionSpaceHomEquiv_comp_parameter (actObjLeftModProj C) associativeInclusion
            (𝟙 A2) toA2).symm
      rw [h3, h2, ← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
        Category.id_comp]
    · rw [(sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (toA2 ≫ toA1)).property,
        (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (𝟙 A1)).property]
  · apply (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u} A2).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    have h2 : (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u} A1 toA2).val =
        (assocNerveIso.inv ▷ A1) ≫
          (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (𝟙 A1)).val ≫
          endOpToActObj C :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [h2, ← Category.assoc, whisker_exchange, Category.assoc]
    have h3 : (Assoc ◁ toA1) ≫
          (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (𝟙 A1)).val =
        (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A2 toA1).val := by
      simpa only [Category.comp_id] using
        (sectionSpaceHomEquiv_comp_parameter (EndProj C) (𝟙 Assoc.{u}) (𝟙 A1) toA1).symm
    rw [← Category.assoc _ _ (endOpToActObj C), h3]
    have h1 : (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A2 toA1).val = pb.lift _ _ _ :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [h1, pb.lift_fst, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]

/-- Isomorphism `FunOver (𝟙 LM) (ActObjProj C) ≅ FunOver (𝟙 _) (actObjLeftModProj C)`. -/
def funOverLMIso (C : SSet.{u}) :
    FunOver (𝟙 LM.{u}) (ActObjProj C) ≅
      overMappingSpace (Over.mk (𝟙 (nerve LeftModuleOperators.{u})))
        (Over.mk (actObjLeftModProj C)) := by
  let M1 := FunOver (𝟙 LM.{u}) (ActObjProj C)
  let M2 := overMappingSpace (Over.mk (𝟙 (nerve LeftModuleOperators.{u})))
    (Over.mk (actObjLeftModProj C))
  let toM2 : M1 ⟶ M2 :=
    (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M1).symm
      ⟨(lmNerveIso.inv ▷ M1) ≫
          (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M1 (𝟙 M1)).val,
        by
          have hfam := (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M1 (𝟙 M1)).property
          change (lmNerveIso.inv ▷ M1 ≫ _) ≫ ActObjProj C ≫ lmNerveIso.hom = fst _ M1 ≫ 𝟙 _
          rw [Category.assoc, ← Category.assoc _ (ActObjProj C), hfam, Category.comp_id,
            whiskerRight_fst_assoc, Iso.inv_hom_id, Category.comp_id]⟩
  let toM1 : M2 ⟶ M1 :=
    (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M2).symm
      ⟨(lmNerveIso.hom ▷ M2) ≫
          (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M2 (𝟙 M2)).val,
        by
          have hfam := (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M2 (𝟙 M2)).property
          apply (cancel_mono lmNerveIso.hom).1
          rw [Category.assoc, Category.assoc]
          change (lmNerveIso.hom ▷ M2) ≫ _ ≫ actObjLeftModProj C = (fst LM M2 ≫ 𝟙 LM) ≫ lmNerveIso.hom
          rw [hfam, Category.comp_id, whiskerRight_fst, Category.comp_id]⟩
  refine ⟨toM2, toM1, ?_, ?_⟩
  · apply (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M1).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    have h1 : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M2 toM1).val =
        (lmNerveIso.hom ▷ M2) ≫ (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M2 (𝟙 M2)).val :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [h1, ← Category.assoc, whisker_exchange, Category.assoc]
    have h3 : (nerve LeftModuleOperators ◁ toM2) ≫
          (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M2 (𝟙 M2)).val =
        (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M1 toM2).val := by
      simpa only [Category.comp_id] using
        (sectionSpaceHomEquiv_comp_parameter (actObjLeftModProj C) (𝟙 _) (𝟙 M2) toM2).symm
    rw [h3]
    have h2 : (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M1 toM2).val =
        (lmNerveIso.inv ▷ M1) ≫ (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M1 (𝟙 M1)).val :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [h2, ← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
  · apply (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M2).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    have h2 : (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M1 toM2).val =
        (lmNerveIso.inv ▷ M1) ≫ (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M1 (𝟙 M1)).val :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [h2, ← Category.assoc, whisker_exchange, Category.assoc]
    have h3 : (LM ◁ toM1) ≫ (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M1 (𝟙 M1)).val =
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M2 toM1).val := by
      simpa only [Category.comp_id] using
        (sectionSpaceHomEquiv_comp_parameter (ActObjProj C) (𝟙 LM.{u}) (𝟙 M1) toM1).symm
    rw [h3]
    have h1 : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M2 toM1).val =
        (lmNerveIso.hom ▷ M2) ≫ (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M2 (𝟙 M2)).val :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [h1, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]

theorem isOperadMap_iff_precomp_iso {X Y Z : SSet.{u}}
    (pX : X ⟶ FinitePointed.nerve.{u}) (pY : Y ⟶ FinitePointed.nerve.{u})
    (pZ : Z ⟶ FinitePointed.nerve.{u}) (e : X ≅ Y) (he : e.hom ≫ pY = pX) (f : Y ⟶ Z) :
    IsOperadMap pX pZ (e.hom ≫ f) ↔ IsOperadMap pY pZ f := by
  have hpb : IsPullback e.hom pX pY (𝟙 FinitePointed.nerve.{u}) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, he]⟩
  have heInv : e.inv ≫ pX = pY := by rw [← he, Iso.inv_hom_id_assoc]
  have hpbInv : IsPullback e.inv pY pX (𝟙 FinitePointed.nerve.{u}) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, heInv]⟩
  constructor
  · rintro ⟨hw, hin⟩
    refine ⟨by rw [← heInv, ← hw, Category.assoc, Iso.inv_hom_id_assoc], fun a ha ↦ ?_⟩
    have ha' : HASpec.BarrBeck.inertEdge pX (a ≫ e.inv) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨M, N, g, hg, hgi⟩ := ha.1
        exact ⟨M, N, g, by rw [Category.assoc, heInv, hg], hgi⟩
      · have h1 := isCocartesianEdge_of_isPullback hpb (a ≫ e.inv)
          (by simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using ha.2)
        exact h1
    have h := hin (a ≫ e.inv) ha'
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h
  · rintro ⟨hw, hin⟩
    refine ⟨by rw [Category.assoc, hw, he], fun a ha ↦ ?_⟩
    have ha' : HASpec.BarrBeck.inertEdge pY (a ≫ e.hom) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨M, N, g, hg, hgi⟩ := ha.1
        exact ⟨M, N, g, by rw [Category.assoc, he, hg], hgi⟩
      · exact isCocartesianEdge_of_isPullback hpbInv (a ≫ e.hom)
          (by simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using ha.2)
    simpa only [Category.assoc] using hin (a ≫ e.hom) ha'

theorem funOverLMIso_vertex (C : SSet.{u}) (x : (FunOver (𝟙 LM.{u}) (ActObjProj C)) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk (𝟙 (nerve LeftModuleOperators.{u})))
      (Over.mk (actObjLeftModProj C)) ((funOverLMIso C).hom.app (op ⦋0⦌) x)).left =
      lmNerveIso.inv ≫ overMap x := by
  have h1 := overMap_eq_vertexEquiv ((funOverLMIso C).hom.app (op ⦋0⦌) x)
  rw [← h1]
  have h2 : fst (nerve LeftModuleOperators) Δ[0] ≫ overMap ((funOverLMIso C).hom.app (op ⦋0⦌) x) =
      fst (nerve LeftModuleOperators) Δ[0] ≫ lmNerveIso.inv ≫ overMap x := by
    rw [fst_comp_overMap, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
      sectionSpaceHomEquiv_comp_parameter]
    have hhom : (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) _ (funOverLMIso C).hom).val =
        (lmNerveIso.inv ▷ _) ≫ (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _ (𝟙 _)).val :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hwc : (nerve LeftModuleOperators ◁ SSet.const x) ≫
          (lmNerveIso.inv ▷ FunOver (𝟙 LM.{u}) (ActObjProj C)) =
        (lmNerveIso.inv ▷ Δ[0]) ≫ (LM ◁ SSet.const x) :=
      (MonoidalCategory.whisker_exchange lmNerveIso.inv (SSet.const x)).symm
    have h3 : (LM ◁ SSet.const x) ≫
          (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _ (𝟙 _)).val =
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) Δ[0] (SSet.const x)).val := by
      simpa only [Category.comp_id] using
        (sectionSpaceHomEquiv_comp_parameter (ActObjProj C) (𝟙 LM.{u})
          (𝟙 (LeanFormalizations.Quasicategories.sectionSpace (ActObjProj C) (𝟙 LM.{u})))
          (SSet.const x)).symm
    rw [hhom, ← Category.assoc]
    erw [hwc]
    rw [Category.assoc]
    erw [h3]
    rw [← SSet.yonedaEquiv_symm_zero, ← fst_comp_overMap, whiskerRight_fst_assoc]
  have hsec : lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
      fst (nerve LeftModuleOperators) Δ[0] = 𝟙 _ := lift_fst _ _
  have := congrArg (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ ·) h2
  rw [← Category.assoc, hsec, Category.id_comp, ← Category.assoc, hsec, Category.id_comp] at this
  exact this

theorem funOverEndIso_vertex (C : SSet.{u}) (x : (FunOver (𝟙 Assoc.{u}) (EndProj C)) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk associativeInclusion.{u})
      (Over.mk (actObjLeftModProj C)) ((funOverEndIso C).hom.app (op ⦋0⦌) x)).left =
      assocNerveIso.inv ≫ overMap x ≫ endOpToActObj C := by
  have h1 := overMap_eq_vertexEquiv ((funOverEndIso C).hom.app (op ⦋0⦌) x)
  rw [← h1]
  have h2 : fst (nerve FiberOrderedOperators) Δ[0] ≫ overMap ((funOverEndIso C).hom.app (op ⦋0⦌) x) =
      fst (nerve FiberOrderedOperators) Δ[0] ≫ assocNerveIso.inv ≫ overMap x ≫ endOpToActObj C := by
    rw [fst_comp_overMap, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
      sectionSpaceHomEquiv_comp_parameter]
    have hhom : (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion _
          (funOverEndIso C).hom).val =
        (assocNerveIso.inv ▷ _) ≫ (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) _ (𝟙 _)).val ≫
          endOpToActObj C :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hwc : (nerve FiberOrderedOperators ◁ SSet.const x) ≫
          (assocNerveIso.inv ▷ FunOver (𝟙 Assoc.{u}) (EndProj C)) =
        (assocNerveIso.inv ▷ Δ[0]) ≫ (Assoc ◁ SSet.const x) :=
      (MonoidalCategory.whisker_exchange assocNerveIso.inv (SSet.const x)).symm
    have h3 : (Assoc ◁ SSet.const x) ≫
          (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) _ (𝟙 _)).val =
        (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) Δ[0] (SSet.const x)).val := by
      simpa only [Category.comp_id] using
        (sectionSpaceHomEquiv_comp_parameter (EndProj C) (𝟙 Assoc.{u})
          (𝟙 (LeanFormalizations.Quasicategories.sectionSpace (EndProj C) (𝟙 Assoc.{u})))
          (SSet.const x)).symm
    rw [hhom, ← Category.assoc, ← Category.assoc]
    erw [hwc]
    simp only [Category.assoc]
    rw [← Category.assoc (Assoc ◁ _)]
    erw [h3]
    rw [← SSet.yonedaEquiv_symm_zero, ← fst_comp_overMap, Category.assoc,
      whiskerRight_fst_assoc]
  have hsec : lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
      fst (nerve FiberOrderedOperators) Δ[0] = 𝟙 _ := lift_fst _ _
  have := congrArg (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ ·) h2
  rw [← Category.assoc, hsec, Category.id_comp, ← Category.assoc, hsec, Category.id_comp] at this
  exact this

/-- Isomorphism `(LModObj C : SSet) ≅ LeftModules (actObjLeftModProj C)`. -/
def lModObjIsoLeftModules (C : SSet.{u}) :
    (LModObj C : SSet.{u}) ≅ LeftModules (actObjLeftModProj C) := by
  have hPred : ∀ x : (FunOver (𝟙 LM.{u}) (ActObjProj C)) _⦋0⦌,
      x ∈ (LModObj C).obj (op ⦋0⦌) ↔
        (funOverLMIso C).hom.app (op ⦋0⦌) x ∈
          (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).obj (op ⦋0⦌) := by
    intro x
    dsimp only [LModObj, AlgOver, relativeAlgebraSubcomplex, mapsOverSubcomplex]
    rw [mem_fullSubcategory_obj_zero, mem_fullSubcategory_obj_zero]
    change HASpec.BarrBeck.isOperadMap (𝟙 LM ≫ lmMap) (ActObjProj C ≫ lmMap) (overMap x) ↔
      IsOperadMap (𝟙 _ ≫ leftModuleOperad) (actObjLeftModProj C ≫ leftModuleOperad)
        (overMappingSpaceVertexEquiv _ _ ((funOverLMIso C).hom.app (op ⦋0⦌) x)).left
    rw [funOverLMIso_vertex, Category.id_comp, Category.id_comp, actObjLeftModProj, Category.assoc,
      lmNerveIso_hom_comp_leftModuleOperad]
    have he : lmNerveIso.inv ≫ lmMap = leftModuleOperad := by
      rw [← lmNerveIso_hom_comp_leftModuleOperad, Iso.inv_hom_id_assoc]
    exact (isOperadMap_iff_precomp_iso leftModuleOperad lmMap (ActObjProj C ≫ lmMap)
      lmNerveIso.symm he (overMap x)).symm
  let toLM : (LModObj C : SSet.{u}) ⟶ LeftModules (actObjLeftModProj C) :=
    Subcomplex.lift ((LModObj C).ι ≫ (funOverLMIso C).hom)
      (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
        have hx := (hPred x.1).1 x.2
        dsimp only [relativeAlgebraSubcomplex, mapsOverSubcomplex] at hx
        exact (mem_fullSubcategory_obj_zero _ _).1 hx)
  let fromLM : LeftModules (actObjLeftModProj C) ⟶ (LModObj C : SSet.{u}) :=
    Subcomplex.lift ((relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι ≫
        (funOverLMIso C).inv)
      (range_le_fullSubcategory_of_vertices _ _ fun y ↦ by
        have hy : (funOverLMIso C).hom.app (op ⦋0⦌) ((funOverLMIso C).inv.app (op ⦋0⦌) y.1) = y.1 :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (funOverLMIso C).inv_hom_id (op ⦋0⦌)) y.1
        have hx := (hPred _).2 (hy.symm ▸ y.2)
        dsimp only [LModObj, AlgOver] at hx
        exact (mem_fullSubcategory_obj_zero _ _).1 hx)
  refine ⟨toLM, fromLM, ?_, ?_⟩
  · apply (cancel_mono (LModObj C).ι).1
    have h1 : fromLM ≫ (LModObj C).ι =
        (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι ≫
          (funOverLMIso C).inv := Subcomplex.lift_ι _ _
    have h2 : toLM ≫ (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι =
        (LModObj C).ι ≫ (funOverLMIso C).hom := Subcomplex.lift_ι _ _
    rw [Category.assoc, h1, ← Category.assoc, h2, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  · apply (cancel_mono (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι).1
    have h1 : fromLM ≫ (LModObj C).ι =
        (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι ≫
          (funOverLMIso C).inv := Subcomplex.lift_ι _ _
    have h2 : toLM ≫ (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι =
        (LModObj C).ι ≫ (funOverLMIso C).hom := Subcomplex.lift_ι _ _
    rw [Category.assoc, h2, ← Category.assoc, h1, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.id_comp]

theorem quasicategory_fEnd (C : SSet.{u}) [C.Quasicategory] (X : AssocObj.{u}) :
    ((FEnd C).obj X).Quasicategory := by
  let : ((assocToLM ⋙ FObj C).obj X).Quasicategory := quasicategory_fObj C (assocToLM.obj X)
  let : InnerFibration ((fEndIsoAssocFObj C).hom.app X) :=
    (innerFibration_iff _).2 (MorphismProperty.of_isIso _ _)
  exact quasicategory_of_innerFibration ((fEndIsoAssocFObj C).hom.app X)

theorem quasicategory_fFun (C D : SSet.{u}) [C.Quasicategory] (X : LMObj.{u}) :
    ((FFun C D).obj X).Quasicategory := by
  let fiber (b : Bool) : SSet.{u} := match b with
    | false => (ihom C).obj C
    | true => (ihom D).obj C
  let F (i : ULift.{u} (Fin X.base.arity)) : SSet.{u} := fiber (X.isModule i)
  have hF : ∀ i : ULift.{u} (Fin X.base.arity), (F i).Quasicategory := by
    intro i; dsimp only [F]; cases X.isModule i <;> exact functorSimplicialSet_quasicategory _ C
  have : (∏ᶜ F).Quasicategory := HigherToposTheory.quasicategory_pi_of_factors hF
  let extB (b : Bool) {d : SimplexCategoryᵒᵖ}
      (u : ((ihom C).obj C).obj d ⊕ ((ihom D).obj C).obj d) (hu : u.isRight = b) :
      (fiber b).obj d :=
    match b, u, hu with
    | false, Sum.inl f, _ => f
    | true, Sum.inr x, _ => x
  let embB (b : Bool) {d : SimplexCategoryᵒᵖ} (y : (fiber b).obj d) :
      ((ihom C).obj C).obj d ⊕ ((ihom D).obj C).obj d :=
    match b, y with
    | false, f => Sum.inl f
    | true, x => Sum.inr x
  have hemb_right : ∀ (b : Bool) {d : SimplexCategoryᵒᵖ} (y : (fiber b).obj d),
      (embB b y).isRight = b := by
    rintro (_ | _) _ _ <;> rfl
  have hemb_ext : ∀ (b : Bool) {d : SimplexCategoryᵒᵖ}
      (u : ((ihom C).obj C).obj d ⊕ ((ihom D).obj C).obj d) (hu : u.isRight = b),
      embB b (extB b u hu) = u := by
    rintro (_ | _) _ (_ | _) hu <;> first | rfl | cases hu
  have hext_emb : ∀ (b : Bool) {d : SimplexCategoryᵒᵖ} (y : (fiber b).obj d)
      (h : (embB b y).isRight = b), extB b (embB b y) h = y := by
    rintro (_ | _) _ _ _ <;> rfl
  have hext_map : ∀ (b : Bool) {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
      (u : ((ihom C).obj C).obj d₁ ⊕ ((ihom D).obj C).obj d₁) (hu : u.isRight = b)
      (hu' : (Sum.map (((ihom C).obj C).map θ) (((ihom D).obj C).map θ) u).isRight = b),
      (fiber b).map θ (extB b u hu) =
        extB b (Sum.map (((ihom C).obj C).map θ) (((ihom D).obj C).map θ) u) hu' := by
    rintro (_ | _) _ _ _ (_ | _) hu _ <;> first | rfl | cases hu
  have hemb_map : ∀ (b : Bool) {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂) (y : (fiber b).obj d₁),
      embB b ((fiber b).map θ y) =
        Sum.map (((ihom C).obj C).map θ) (((ihom D).obj C).map θ) (embB b y) := by
    rintro (_ | _) _ _ _ _ <;> rfl
  let proj (i : ULift.{u} (Fin X.base.arity)) : (FFun C D).obj X ⟶ F i :=
    { app := fun _ ↦ ↾fun x ↦ extB (X.isModule i) (x.1 i) (x.2 i)
      naturality := fun _ _ θ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        exact (hext_map (X.isModule i) θ (x.1 i) (x.2 i) _).symm }
  let mkHom : (∏ᶜ F) ⟶ (FFun C D).obj X :=
    { app := fun d ↦ ↾fun p ↦
        ⟨fun i ↦ embB (X.isModule i) ((Pi.π F i).app d p),
          fun i ↦ hemb_right (X.isModule i) ((Pi.π F i).app d p)⟩
      naturality := fun {d₁ d₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext; funext i
        have hnat : (Pi.π F i).app d₂ ((∏ᶜ F).map θ p) = (F i).map θ ((Pi.π F i).app d₁ p) :=
          ConcreteCategory.congr_hom ((Pi.π F i).naturality θ) p
        change embB (X.isModule i) ((Pi.π F i).app d₂ ((∏ᶜ F).map θ p)) = _
        rw [hnat, hemb_map]; rfl }
  let iso : (FFun C D).obj X ≅ ∏ᶜ F :=
    ⟨Pi.lift proj, mkHom,
      by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; funext i
        have hπ : (Pi.π F i).app d ((Pi.lift proj).app d x) = (proj i).app d x := by
          change ((Pi.lift proj ≫ Pi.π F i).app d) x = _
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_comp_π proj i) d) x
        change embB (X.isModule i) ((Pi.π F i).app d ((Pi.lift proj).app d x)) = x.1 i
        erw [hπ]
        exact hemb_ext (X.isModule i) (x.1 i) (x.2 i),
      by
        apply Pi.hom_ext; intro i
        rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro p
        exact hext_emb (X.isModule i) ((Pi.π F i).app d p) _⟩
  have : IsIso iso.hom := Iso.isIso_hom iso
  let : InnerFibration iso.hom := (innerFibration_iff _).2 (MorphismProperty.of_isIso _ _)
  exact quasicategory_of_innerFibration iso.hom

/-- Natural transformations between quasicategory-valued functors preserve coCartesian edges
of the relative nerve projection. -/
theorem isCocartesianEdge_relativeNerveMap {A : Type u} [SmallCategory A]
    {F G : A ⥤ SSet.{u}} (hF : ∀ a, (F.obj a).Quasicategory) (hG : ∀ a, (G.obj a).Quasicategory)
    (η : F ⟶ G) (e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F)
    (he : IsCocartesianEdge (relativeNerveProjection F) e) :
    IsCocartesianEdge (relativeNerveProjection G) (e ≫ relativeNerveMap η) := by
  have heq := (RelativeNerve.isCocartesianEdge_iff_isEquivalenceInTarget hF e).1 he
  apply RelativeNerve.isCocartesianEdge_of_isEquivalenceInTarget hG
  let a := (SSet.yonedaEquiv e).base.obj 1
  have : (F.obj a).Quasicategory := hF a
  have : (G.obj a).Quasicategory := hG a
  have hIso : IsIso (SSet.HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (RelativeNerve.edgeTargetValue e)))) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 heq
  have hMap : IsIso (SSet.HomotopyCategory.homMk
      ((Edge.mk' (SSet.yonedaEquiv (RelativeNerve.edgeTargetValue e))).map (η.app a))) :=
    Functor.map_isIso (SSet.mapHomotopyCategory (η.app a))
      (SSet.HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv (RelativeNerve.edgeTargetValue e))))
  have hInv : Nonempty (Edge.InvStruct
      ((Edge.mk' (SSet.yonedaEquiv (RelativeNerve.edgeTargetValue e))).map (η.app a))) :=
    (isIso_homMk_iff_nonempty_invStruct _).1 hMap
  obtain ⟨inv⟩ := hInv
  refine ⟨inv.ofEq ?_⟩
  change SSet.yonedaEquiv (RelativeNerve.edgeTargetValue e ≫ η.app a) = _
  rw [SSet.yonedaEquiv_comp]
  rfl

/-- Reindexing a relative nerve preserves and reflects coCartesian edges. -/
theorem isCocartesianEdge_relativeNerveReindex {A B : Type u} [SmallCategory A] [SmallCategory B]
    (Q : A ⥤ B) {F : B ⥤ SSet.{u}} (hF : ∀ b, (F.obj b).Quasicategory)
    (e : (Δ[1] : SSet.{u}) ⟶ relativeNerve (Q ⋙ F)) :
    IsCocartesianEdge (relativeNerveProjection (Q ⋙ F)) e ↔
      IsCocartesianEdge (relativeNerveProjection F) (e ≫ relativeNerveReindex Q F) := by
  rw [RelativeNerve.isCocartesianEdge_iff_isEquivalenceInTarget (fun a ↦ hF (Q.obj a)),
    RelativeNerve.isCocartesianEdge_iff_isEquivalenceInTarget hF]
  exact (RelativeNerve.isEquivalenceInTarget_reindex_iff Q e).symm

/-- Natural transformation `FFun C D ⟶ FObj C` given by evaluating at a vertex `y : D _⦋0⦌`. -/
def evalActFunAtVertexNat (C D : SSet.{u}) (y : D _⦋0⦌) : FFun C D ⟶ FObj C where
  app X := lift (SSet.const y) (𝟙 ((FFun C D).obj X)) ≫ evalActionObj C D X
  naturality {X Y} α := by
    rw [Category.assoc, ← evalActionObj_naturality, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ evalActionObj C D Y) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
      · simp)

theorem evalActFun_at_vertex_eq_relativeNerveMap (C D : SSet.{u}) (y : D _⦋0⦌)
    {K : SSet.{u}} (g : K ⟶ ActFun C D) :
    lift (SSet.const y) g ≫ evalActFun C D =
      g ≫ relativeNerveMap (evalActFunAtVertexNat C D y) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro k
  let s : RelativeNerve.Simplex (FFun C D) d.unop.len := g.app d k
  have hfst : (fst D (ActFun C D)).app d ((lift (SSet.const y) g).app d k) =
      (SSet.const y : K ⟶ D).app d k :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (lift_fst (SSet.const y) g) d) k
  have hsnd : (snd D (ActFun C D)).app d ((lift (SSet.const y) g).app d k) = s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (lift_snd (SSet.const y) g) d) k
  change evalActFunSimplex C D ((fst D (ActFun C D)).app d ((lift (SSet.const y) g).app d k))
      ((snd D (ActFun C D)).app d ((lift (SSet.const y) g).app d k)) =
    (relativeNerveMap (evalActFunAtVertexNat C D y)).app d s
  rw [hfst, hsnd]
  refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  have hval : lift (stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
        SSet.yonedaEquiv.symm ((SSet.const y : K ⟶ D).app d k)) (s.value j) =
      s.value j ≫ lift (SSet.const y) (𝟙 ((FFun C D).obj (s.base.obj j))) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, lift_fst]
      have hconst : SSet.yonedaEquiv.symm ((SSet.const y : K ⟶ D).app d k) = SSet.const y := by
        change SSet.yonedaEquiv.symm (D.map (SimplexCategory.const d.unop ⦋0⦌ 0).op y) =
          SSet.const y
        rw [HASpec.BarrBeck.yonedaEquiv_symm_map, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      rw [hconst, SSet.comp_const, SSet.comp_const]
    · rw [lift_snd, Category.assoc, lift_snd, Category.comp_id]
  change lift (stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
      SSet.yonedaEquiv.symm ((SSet.const y : K ⟶ D).app d k)) (s.value j) ≫
      evalActionObj C D (s.base.obj j) =
    s.value j ≫ (evalActFunAtVertexNat C D y).app (s.base.obj j)
  dsimp only [evalActFunAtVertexNat]
  rw [← Category.assoc, hval]

theorem algOfMonad_mem (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (funOverEndIso C).hom.app (op ⦋0⦌) ((AlgEnd C).ι.app (op ⦋0⦌) T) ∈
      (relativeAlgebraSubcomplex leftModuleOperad associativeInclusion (actObjLeftModProj C)).obj
        (op ⦋0⦌) := by
  dsimp only [relativeAlgebraSubcomplex, mapsOverSubcomplex]
  rw [mem_fullSubcategory_obj_zero]
  change IsOperadMap (associativeInclusion ≫ leftModuleOperad)
    (actObjLeftModProj C ≫ leftModuleOperad)
    (overMappingSpaceVertexEquiv _ _ ((funOverEndIso C).hom.app (op ⦋0⦌)
      ((AlgEnd C).ι.app (op ⦋0⦌) T))).left
  rw [funOverEndIso_vertex]
  have hT : IsOperadMap (𝟙 Assoc ≫ assocMap) (EndProj C ≫ assocMap)
      (overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) :=
    (mem_fullSubcategory_obj_zero _ _).1 T.2
  rw [Category.id_comp] at hT
  have he : assocNerveIso.inv ≫ assocMap = associativeInclusion ≫ leftModuleOperad := by
    apply (cancel_epi assocNerveIso.hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← assocIncl_comp_lmNerveIso_hom, Category.assoc,
      lmNerveIso_hom_comp_leftModuleOperad]
    rfl
  rw [← Category.assoc]
  have hEndInner : InnerFibration (EndProj C) :=
    RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fEnd C)
  have hActInner : InnerFibration (ActObjProj C) :=
    RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fObj C)
  have hAssocOp : IsOperadMap (associativeInclusion ≫ leftModuleOperad) leftModuleOperad
      associativeInclusion :=
    (LeftModuleOperators.exists_isOperadicReflection.{u}).choose_spec.1.isOperadMap
  refine (isOperadMap_iff_precomp_iso (associativeInclusion ≫ leftModuleOperad) assocMap
    (actObjLeftModProj C ≫ leftModuleOperad) assocNerveIso.symm he
    (overMap ((AlgEnd C).ι.app (op ⦋0⦌) T) ≫ endOpToActObj C)).2 ?_
  refine ⟨?_, fun e hInert ↦ ?_⟩
  · have hpb := isPullback_endOpToActObj C
    rw [Category.assoc, actObjLeftModProj, ← Category.assoc (endOpToActObj C),
      ← Category.assoc (endOpToActObj C), hpb.w, Category.assoc, Category.assoc,
      lmNerveIso_hom_comp_leftModuleOperad]
    change overMap _ ≫ EndProj C ≫ assocMap = assocMap
    rw [← Category.assoc, overMap_over, Category.id_comp]
  · have heEnd : IsCocartesianEdge (EndProj C ≫ assocMap)
        (e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) :=
      (hT.2 e hInert).2
    have hProjEq : (e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ EndProj C = e := by
      rw [Category.assoc, overMap_over, Category.comp_id]
    have heCocEnd : IsCocartesianEdge (EndProj C)
        (e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) :=
      (isCocartesianEdge_comp_iff_of_image (EndProj C) assocMap _
        (by rw [hProjEq]; exact hInert.2)).1 heEnd
    have heCocAct : IsCocartesianEdge (ActObjProj C)
        ((e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ endOpToActObj C) := by
      rw [endOpToActObj, ← Category.assoc]
      exact (isCocartesianEdge_relativeNerveReindex assocToLM (quasicategory_fObj C) _).1
        (isCocartesianEdge_relativeNerveMap (quasicategory_fEnd C)
          (fun X ↦ quasicategory_fObj C (assocToLM.obj X)) (fEndIsoAssocFObj C).hom _ heCocEnd)
    have hImgInert : IsCocartesianEdge leftModuleOperad
        (((e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ endOpToActObj C) ≫
          actObjLeftModProj C) := by
      have h1 : ((e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ endOpToActObj C) ≫
          actObjLeftModProj C = (e ≫ assocNerveIso.hom) ≫ associativeInclusion := by
        rw [actObjLeftModProj, ← Category.assoc _ (ActObjProj C),
          Category.assoc _ (endOpToActObj C), (isPullback_endOpToActObj C).w,
          ← Category.assoc _ (EndProj C), hProjEq, Category.assoc, assocIncl_comp_lmNerveIso_hom,
          Category.assoc]
      rw [h1]
      apply (hAssocOp.2 (e ≫ assocNerveIso.hom) _).2
      have hpbAssoc : IsPullback assocNerveIso.inv (associativeInclusion ≫ leftModuleOperad)
          assocMap (𝟙 FinitePointed.nerve.{u}) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, he]⟩
      refine ⟨?_, isCocartesianEdge_of_isPullback hpbAssoc (e ≫ assocNerveIso.hom) ?_⟩
      · obtain ⟨M, N, f, hf, hfi⟩ := hInert.1
        refine ⟨M, N, f, ?_, hfi⟩
        rw [Category.assoc, ← he, Iso.hom_inv_id_assoc, hf]
      · simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hInert.2
    have heCocLM : IsCocartesianEdge (actObjLeftModProj C)
        ((e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ endOpToActObj C) := by
      have hpbLM : IsPullback (𝟙 (ActObj C)) (actObjLeftModProj C) (ActObjProj C) lmNerveIso.inv :=
        IsPullback.of_horiz_isIso ⟨by
          rw [Category.id_comp, actObjLeftModProj, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
      exact isCocartesianEdge_of_isPullback hpbLM _ (by simpa only [Category.comp_id] using heCocAct)
    let : (ActObj C).Quasicategory := quasicategory_actObj C
    have : InnerFibration (actObjLeftModProj C) :=
      HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration
        (isOperadFibration_leftModule (isCocartesianFibration_actObjLeftModProj C)).2
    refine ⟨?_, ?_⟩
    · obtain ⟨M, N, f, hf, hfi⟩ := hInert.1
      refine ⟨M, N, f, ?_, hfi⟩
      calc
        (e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T) ≫ endOpToActObj C) ≫
            actObjLeftModProj C ≫ leftModuleOperad
          = (e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ (endOpToActObj C ≫ ActObjProj C) ≫
              (lmNerveIso.hom ≫ leftModuleOperad) := by
            simp only [actObjLeftModProj, Category.assoc]
        _ = (e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ (EndProj C ≫ assocIncl) ≫ lmMap := by
            rw [(isPullback_endOpToActObj C).w, lmNerveIso_hom_comp_leftModuleOperad]
        _ = e ≫ assocMap := by
            rw [← Category.assoc, ← Category.assoc _ (EndProj C), hProjEq, Category.assoc]
            rfl
        _ = nerveEdge f := hf
    · simpa only [Category.assoc] using
        (isCocartesianEdge_comp_iff_of_image (actObjLeftModProj C) leftModuleOperad _ hImgInert).2
          heCocLM

/-- The algebra vertex in `LeftModuleAlgebras (actObjLeftModProj C)` corresponding to `T : AlgEnd C`. -/
def algOfMonad (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (LeftModuleAlgebras (actObjLeftModProj C)) _⦋0⦌ :=
  ⟨(funOverEndIso C).hom.app (op ⦋0⦌) ((AlgEnd C).ι.app (op ⦋0⦌) T), algOfMonad_mem C T⟩

private theorem sectionSpaceHomEquiv_restrictObj_comp_endOpToActObj (C : SSet.{u}) :
    (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (LModObj C : SSet.{u})
      (restrictObj C)).val ≫ endOpToActObj C =
    (assocIncl ▷ (LModObj C : SSet.{u})) ≫
      (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val := by
  have hcond : ((assocIncl ▷ (LModObj C : SSet.{u})) ≫
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val) ≫
        relativeNerveProjection (FObj C) =
      fst Assoc (LModObj C : SSet.{u}) ≫ nerveMap assocToLM := by
    have hfam : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u})
          (LModObj C).ι).val ≫ ActObjProj C = fst LM (LModObj C : SSet.{u}) := by
      simpa using (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u})
        (LModObj C).ι).property
    rw [Category.assoc, hfam, whiskerRight_fst]; rfl
  let reind := (isPullback_relativeNerveReindex assocToLM (FObj C)).lift
    ((assocIncl ▷ (LModObj C : SSet.{u})) ≫
      (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val)
    (fst Assoc (LModObj C : SSet.{u})) hcond
  have hres0 : (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (LModObj C : SSet.{u})
        (restrictObj C)).val = reind ≫ relativeNerveMap _ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hinv : (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (LModObj C : SSet.{u})
        (restrictObj C)).val ≫ relativeNerveMap (fEndIsoAssocFObj C).hom = reind := by
    rw [hres0, Category.assoc]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
    refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
    apply SSet.hom_ext; intro e; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; funext i
    let lhs := reind.app d p
    have hgl : ∀ (u : ((ihom C).obj C).obj e ⊕ C.obj e) (hu : u.isRight = false),
        (Sum.inl (getLeft (Sum.inl (getLeft u hu) :
          ((ihom C).obj C).obj e ⊕ PEmpty.{u + 1}) rfl) : ((ihom C).obj C).obj e ⊕ C.obj e) = u := by
      rintro (_ | _) hu
      · rfl
      · cases hu
    exact hgl ((lhs.value j).app e s |>.1 i) ((lhs.value j).app e s |>.2 i)
  rw [endOpToActObj, ← Category.assoc, hinv]
  exact IsPullback.lift_fst _ _ _ _

/-- `lModObjIsoLeftModules` intertwines `HigherAlgebra.forgetModule` with `restrictObj`. -/
theorem lModObjIsoLeftModules_comp_forgetModule (C : SSet.{u}) :
    (lModObjIsoLeftModules C).hom ≫ HigherAlgebra.forgetModule (actObjLeftModProj C) ≫
      (relativeAlgebraSubcomplex leftModuleOperad associativeInclusion (actObjLeftModProj C)).ι =
    restrictObj C ≫ (funOverEndIso C).hom := by
  let AlgSub := relativeAlgebraSubcomplex leftModuleOperad associativeInclusion (actObjLeftModProj C)
  have hMonoFst : Mono (pullback.fst ((ihom (nerve FiberOrderedOperators.{u})).map
      (actObjLeftModProj C))
      (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint associativeInclusion.{u})) := by
    have hSplit : SplitMono (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint
        associativeInclusion.{u}) :=
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have : Mono (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint
        associativeInclusion.{u}) := hSplit.mono
    exact pullback.fst_of_mono
  apply (cancel_mono (pullback.fst ((ihom (nerve FiberOrderedOperators.{u})).map
    (actObjLeftModProj C))
    (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint associativeInclusion.{u}))).1
  have h1 : AlgSub.ι ≫ pullback.fst ((ihom (nerve FiberOrderedOperators.{u})).map
      (actObjLeftModProj C))
      (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint associativeInclusion.{u}) =
      relativeAlgebraInclusion leftModuleOperad associativeInclusion (actObjLeftModProj C) := rfl
  rw [Category.assoc, Category.assoc]
  erw [h1]
  rw [forgetModule_comp_inclusion]
  apply uncurry_injective
  have huncurry_lmod : uncurry ((lModObjIsoLeftModules C).hom ≫
        relativeAlgebraInclusion leftModuleOperad (𝟙 _) (actObjLeftModProj C)) =
      (lmNerveIso.inv ▷ (LModObj C : SSet.{u})) ≫
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val := by
    have hL0 : (lModObjIsoLeftModules C).hom ≫
        (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι =
        (LModObj C).ι ≫ (funOverLMIso C).hom := by
      dsimp only [lModObjIsoLeftModules]
      exact Subcomplex.lift_ι _ _
    have hL : (lModObjIsoLeftModules C).hom ≫
        relativeAlgebraInclusion leftModuleOperad (𝟙 _) (actObjLeftModProj C) =
        ((LModObj C).ι ≫ (funOverLMIso C).hom) ≫ pullback.fst _ _ := by
      change ((lModObjIsoLeftModules C).hom ≫
          (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι) ≫
        pullback.fst _ _ = _
      rw [hL0]
    rw [hL, Category.assoc]
    change (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) (LModObj C : SSet.{u})
      ((LModObj C).ι ≫ (funOverLMIso C).hom)).val = _
    rw [sectionSpaceHomEquiv_comp_parameter]
    have hhom : (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) _ (funOverLMIso C).hom).val =
        (lmNerveIso.inv ▷ _) ≫ (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _ (𝟙 _)).val :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hwc : (nerve LeftModuleOperators ◁ (LModObj C).ι) ≫
          (lmNerveIso.inv ▷ FunOver (𝟙 LM.{u}) (ActObjProj C)) =
        (lmNerveIso.inv ▷ (LModObj C : SSet.{u})) ≫ (LM ◁ (LModObj C).ι) :=
      (MonoidalCategory.whisker_exchange lmNerveIso.inv (LModObj C).ι).symm
    have h3 : (LM ◁ (LModObj C).ι) ≫
          (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _ (𝟙 _)).val =
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val := by
      simpa only [Category.comp_id] using
        (sectionSpaceHomEquiv_comp_parameter (ActObjProj C) (𝟙 LM.{u})
          (𝟙 (LeanFormalizations.Quasicategories.sectionSpace (ActObjProj C) (𝟙 LM.{u})))
          (LModObj C).ι).symm
    rw [hhom, ← Category.assoc]
    erw [hwc]
    rw [Category.assoc]
    erw [h3]
  have hLHS : uncurry ((lModObjIsoLeftModules C).hom ≫
        relativeAlgebraInclusion leftModuleOperad (𝟙 _) (actObjLeftModProj C) ≫
        (pre associativeInclusion).app (ActObj C)) =
      (associativeInclusion ▷ (LModObj C : SSet.{u})) ≫
        (lmNerveIso.inv ▷ (LModObj C : SSet.{u})) ≫
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val := by
    rw [← Category.assoc, ← curry_uncurry ((lModObjIsoLeftModules C).hom ≫ _),
      curry_pre_app, uncurry_curry, huncurry_lmod]
  have hRHS : uncurry ((restrictObj C ≫ (funOverEndIso C).hom) ≫ pullback.fst _ _) =
      (assocNerveIso.inv ▷ (LModObj C : SSet.{u})) ≫
        (assocIncl ▷ (LModObj C : SSet.{u})) ≫
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val := by
    change (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion (LModObj C : SSet.{u})
      (restrictObj C ≫ (funOverEndIso C).hom)).val = _
    rw [sectionSpaceHomEquiv_comp_parameter]
    have hhom : (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion _
          (funOverEndIso C).hom).val =
        (assocNerveIso.inv ▷ _) ≫ (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) _ (𝟙 _)).val ≫
          endOpToActObj C :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hwc : (nerve FiberOrderedOperators ◁ restrictObj C) ≫
          (assocNerveIso.inv ▷ FunOver (𝟙 Assoc.{u}) (EndProj C)) =
        (assocNerveIso.inv ▷ (LModObj C : SSet.{u})) ≫ (Assoc ◁ restrictObj C) :=
      (MonoidalCategory.whisker_exchange assocNerveIso.inv (restrictObj C)).symm
    have h3 : (Assoc ◁ restrictObj C) ≫
          (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) _ (𝟙 _)).val =
        (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (LModObj C : SSet.{u}) (restrictObj C)).val := by
      simpa only [Category.comp_id] using
        (sectionSpaceHomEquiv_comp_parameter (EndProj C) (𝟙 Assoc.{u})
          (𝟙 (LeanFormalizations.Quasicategories.sectionSpace (EndProj C) (𝟙 Assoc.{u})))
          (restrictObj C)).symm
    rw [hhom, ← Category.assoc, ← Category.assoc]
    erw [hwc]
    simp only [Category.assoc]
    rw [← Category.assoc (Assoc ◁ _)]
    erw [h3]
    rw [sectionSpaceHomEquiv_restrictObj_comp_endOpToActObj]
  rw [Category.assoc, hLHS]
  erw [hRHS]
  rw [← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight]
  congr 2
  apply (cancel_mono lmNerveIso.hom).1
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, assocIncl_comp_lmNerveIso_hom,
    Iso.inv_hom_id_assoc]

/-- `lModObjIsoLeftModules` intertwines `HigherAlgebra.underlyingModule` with `forgetObj`. -/
theorem lModObjIsoLeftModules_comp_underlyingModule (C : SSet.{u}) :
    (lModObjIsoLeftModules C).hom ≫ HigherAlgebra.underlyingModule (actObjLeftModProj C) ≫
      (moduleFiberIsoC C).hom = forgetObj C := by
  let pt : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
  let fam : LM ⊗ (LModObj C : SSet.{u}) ⟶ ActObj C :=
    (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val
  let e0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  let liftM : (LModObj C : SSet.{u}) ⟶ (FObj C).obj objM :=
    (isPullback_relativeNerveFiber (FObj C) objM).lift
      ((λ_ (LModObj C : SSet.{u})).inv ≫ (e0.inv ▷ _) ≫ (pt ▷ _) ≫ fam)
      (stdSimplex.isTerminalObj₀.from _)
      (by
        have hfam : fam ≫ ActObjProj C = fst LM _ := by
          simpa using (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u})
            (LModObj C).ι).property
        rw [Category.assoc, Category.assoc, Category.assoc, hfam]
        simp only [← Category.assoc, whiskerRight_fst]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _; rfl)
  change _ = liftM ≫ projM (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C)
  have hModIso : ∃ φ : ModuleFiber (actObjLeftModProj C) ⟶ (FObj C).obj objM,
      φ ≫ relativeNerveFiberInclusion (FObj C) objM = pullback.fst (actObjLeftModProj C) _ ∧
      (moduleFiberIsoC C).hom =
        φ ≫ projM (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C) := by
    have hpt : pt ≫ lmNerveIso.hom = SSet.const moduleVertex :=
      (SSet.const_comp _ _).trans (congrArg SSet.const lmNerveIso_hom_objM)
    let hPB : IsPullback (relativeNerveFiberInclusion (FObj C) objM)
        (stdSimplex.isTerminalObj₀.from _) (actObjLeftModProj C)
        (SSet.const moduleVertex : (Δ[0] : SSet.{u}) ⟶ _) := by
      have h1 := isPullback_relativeNerveFiber (FObj C) objM
      have h2 : IsPullback (relativeNerveFiberInclusion (FObj C) objM)
          (stdSimplex.isTerminalObj₀.from _) (ActObjProj C ≫ lmNerveIso.hom) (pt ≫ lmNerveIso.hom) :=
        ⟨⟨by rw [← Category.assoc, h1.w, Category.assoc]⟩,
          ⟨PullbackCone.isLimitOfCompMono _ _ lmNerveIso.hom _ h1.isLimit⟩⟩
      rwa [hpt] at h2
    refine ⟨hPB.isoPullback.inv, hPB.isoPullback_inv_fst, rfl⟩
  obtain ⟨φ, hφ, hmod⟩ := hModIso
  rw [hmod, ← Category.assoc (HigherAlgebra.underlyingModule _), ← Category.assoc]
  congr 1
  apply (isPullback_relativeNerveFiber (FObj C) objM).hom_ext
  · rw [Category.assoc, Category.assoc, hφ, underlyingModule_fst, IsPullback.lift_fst]
    rw [← Category.assoc, HigherToposTheory.comp_evalAtVertex]
    have huncurry : uncurry ((lModObjIsoLeftModules C).hom ≫
          relativeAlgebraInclusion leftModuleOperad (𝟙 _) (actObjLeftModProj C)) =
        (lmNerveIso.inv ▷ (LModObj C : SSet.{u})) ≫ fam := by
      have hL0 : (lModObjIsoLeftModules C).hom ≫
          (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι =
          (LModObj C).ι ≫ (funOverLMIso C).hom := by
        dsimp only [lModObjIsoLeftModules]
        exact Subcomplex.lift_ι _ _
      have hL : (lModObjIsoLeftModules C).hom ≫
          relativeAlgebraInclusion leftModuleOperad (𝟙 _) (actObjLeftModProj C) =
          ((LModObj C).ι ≫ (funOverLMIso C).hom) ≫ pullback.fst _ _ := by
        change ((lModObjIsoLeftModules C).hom ≫
            (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι) ≫
          pullback.fst _ _ = _
        rw [hL0]
      rw [hL, Category.assoc]
      change (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) (LModObj C : SSet.{u})
        ((LModObj C).ι ≫ (funOverLMIso C).hom)).val = _
      rw [sectionSpaceHomEquiv_comp_parameter]
      have hhom : (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) _ (funOverLMIso C).hom).val =
          (lmNerveIso.inv ▷ _) ≫ (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _ (𝟙 _)).val :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hwc : (nerve LeftModuleOperators ◁ (LModObj C).ι) ≫
            (lmNerveIso.inv ▷ FunOver (𝟙 LM.{u}) (ActObjProj C)) =
          (lmNerveIso.inv ▷ (LModObj C : SSet.{u})) ≫ (LM ◁ (LModObj C).ι) :=
        (MonoidalCategory.whisker_exchange lmNerveIso.inv (LModObj C).ι).symm
      have h3 : (LM ◁ (LModObj C).ι) ≫
            (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _ (𝟙 _)).val = fam := by
        simpa only [Category.comp_id] using
          (sectionSpaceHomEquiv_comp_parameter (ActObjProj C) (𝟙 LM.{u})
            (𝟙 (LeanFormalizations.Quasicategories.sectionSpace (ActObjProj C) (𝟙 LM.{u})))
            (LModObj C).ι).symm
      rw [hhom, ← Category.assoc]
      erw [hwc]
      rw [Category.assoc]
      erw [h3]
    rw [huncurry]
    simp only [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst]
      rw [← Category.assoc, lift_fst, SSet.const_comp]
      have hinv : lmNerveIso.inv.app (op ⦋0⦌) moduleVertex = nerveEquiv.symm objM := by
        rw [← lmNerveIso_hom_objM]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app lmNerveIso.hom_inv_id (op ⦋0⦌)) _
      rw [hinv]
      have hterm : ((λ_ (LModObj C : SSet.{u})).inv ≫ fst (𝟙_ SSet.{u}) _) ≫ e0.inv =
          stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc (e0.inv ▷ _), whiskerRight_fst, ← Category.assoc, ← Category.assoc,
        hterm]
      exact (SSet.comp_const _ _).symm
    · simp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Strict isomorphism `LModObjOfMonad C T ≅ LeftModulesOver (actObjLeftModProj C) (algOfMonad C T)`. -/
def lModObjOfMonadIsoLeftModulesOver (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    LModObjOfMonad C T ≅ LeftModulesOver (actObjLeftModProj C) (algOfMonad C T) := by
  let q := actObjLeftModProj C
  let A := algOfMonad C T
  let AlgSub := relativeAlgebraSubcomplex leftModuleOperad associativeInclusion q
  let tEnd : (Δ[0] : SSet.{u}) ⟶ FunOver (𝟙 Assoc.{u}) (EndProj C) :=
    SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T)
  have hConst : SSet.const A ≫ AlgSub.ι = tEnd ≫ (funOverEndIso C).hom := by
    rw [SSet.const_comp, SSet.const_comp]; rfl
  let toOver : LModObjOfMonad C T ⟶ LeftModulesOver q A :=
    pullback.lift (pullback.fst (restrictObj C) tEnd ≫ (lModObjIsoLeftModules C).hom)
      (pullback.snd (restrictObj C) tEnd)
      (by
        apply (cancel_mono AlgSub.ι).1
        rw [Category.assoc, Category.assoc, lModObjIsoLeftModules_comp_forgetModule,
          Category.assoc, hConst, ← Category.assoc (pullback.fst _ _), pullback.condition,
          Category.assoc])
  let fromOver : LeftModulesOver q A ⟶ LModObjOfMonad C T :=
    pullback.lift (pullback.fst (HigherAlgebra.forgetModule q) (SSet.const A) ≫
        (lModObjIsoLeftModules C).inv)
      (pullback.snd (HigherAlgebra.forgetModule q) (SSet.const A))
      (by
        apply (cancel_mono (funOverEndIso C).hom).1
        rw [Category.assoc, Category.assoc, ← lModObjIsoLeftModules_comp_forgetModule,
          ← Category.assoc ((lModObjIsoLeftModules C).inv), Iso.inv_hom_id, Category.id_comp,
          ← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc, hConst,
          Category.assoc])
  refine ⟨toOver, fromOver, ?_, ?_⟩
  · apply pullback.hom_ext
    · dsimp only [toOver, fromOver, tEnd]; simp
    · dsimp only [toOver, fromOver, tEnd]; simp
  · apply pullback.hom_ext
    · dsimp only [toOver, fromOver, q, A, tEnd]; simp
    · dsimp only [toOver, fromOver, q, A, tEnd]; simp

theorem lModObjOfMonadIsoLeftModulesOver_comp_underlying (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (lModObjOfMonadIsoLeftModulesOver C T).hom ≫
      underlyingModuleOver (actObjLeftModProj C) (algOfMonad C T) ≫ (moduleFiberIsoC C).hom =
    forgetModObj C T := by
  dsimp only [lModObjOfMonadIsoLeftModulesOver, underlyingModuleOver, forgetModObj]
  rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc,
    lModObjIsoLeftModules_comp_underlyingModule]

/-- `LModObjOfMonad C T` is a quasicategory. -/
theorem quasicategory_lModObjOfMonad (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) : (LModObjOfMonad C T).Quasicategory := by
  let : (ActObj C).Quasicategory := quasicategory_actObj C
  have hq := isCocartesianFibration_actObjLeftModProj C
  have := innerFibration_forgetModule hq
  have : (LeftModulesOver (actObjLeftModProj C) (algOfMonad C T)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (HigherAlgebra.forgetModule _) _)
  let : InnerFibration (lModObjOfMonadIsoLeftModulesOver C T).hom :=
    (innerFibration_iff _).2 (MorphismProperty.of_isIso _ _)
  exact quasicategory_of_innerFibration (lModObjOfMonadIsoLeftModulesOver C T).hom

/-- Conservativity of `forgetModObj C T`: an edge of `LModObjOfMonad C T` is an equivalence
if its underlying edge in `C` is an equivalence. -/
theorem isEquivalenceEdge_of_forgetModObj (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ LModObjOfMonad C T)
    (hf : IsEquivalenceEdge (f ≫ forgetModObj C T)) : IsEquivalenceEdge f := by
  let q := actObjLeftModProj C
  let A := algOfMonad C T
  let : (ActObj C).Quasicategory := quasicategory_actObj C
  have hq := isCocartesianFibration_actObjLeftModProj C
  have hX := isInfinityOperad_actObjLeftModProj C
  have := quasicategory_moduleFiber hq
  have := innerFibration_forgetModule hq
  have : (LeftModulesOver q A).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (HigherAlgebra.forgetModule q) (SSet.const A))
  have : (LModObjOfMonad C T).Quasicategory := quasicategory_lModObjOfMonad C T
  let e := lModObjOfMonadIsoLeftModulesOver C T
  have hf' : IsEquivalenceEdge ((f ≫ e.hom) ≫ underlyingModuleOver q A) := by
    have h1 : ((f ≫ e.hom) ≫ underlyingModuleOver q A) ≫ (moduleFiberIsoC C).hom =
        f ≫ forgetModObj C T := by
      rw [Category.assoc, Category.assoc, lModObjOfMonadIsoLeftModulesOver_comp_underlying]
    have h2 : ((f ≫ e.hom) ≫ underlyingModuleOver q A) =
        (f ≫ forgetModObj C T) ≫ (moduleFiberIsoC C).inv := by
      simp only [← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ forgetModObj C T)))) := hf
    have hMap : IsIso (SSet.HomotopyCategory.homMk
        ((Edge.mk' (SSet.yonedaEquiv (f ≫ forgetModObj C T))).map (moduleFiberIsoC C).inv)) :=
      Functor.map_isIso (SSet.mapHomotopyCategory (moduleFiberIsoC C).inv)
        (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ forgetModObj C T))))
    have hEq : ((Edge.mk' (SSet.yonedaEquiv (f ≫ forgetModObj C T))).map (moduleFiberIsoC C).inv).edge =
        SSet.yonedaEquiv ((f ≫ e.hom) ≫ underlyingModuleOver q A) := by
      rw [h2, SSet.yonedaEquiv_comp]; rfl
    exact HigherToposTheory.isIso_homMk_of_edge_eq _ _ hEq hMap
  have hCart : IsCartesianEdge (HigherAlgebra.forgetModule q) ((f ≫ e.hom) ≫ pullback.fst _ _) :=
    (isCartesianEdge_forgetModule_iff hq hX _).2
      ((congrArg IsEquivalenceEdge (Category.assoc _ _ _)).mpr hf')
  have hEqOver : IsEquivalenceEdge (f ≫ e.hom) :=
    (isCartesianEdge_iff_isIso_homMk_of_isTerminal (pullback.snd _ _) stdSimplex.isTerminalObj₀
      (Edge.mk' (SSet.yonedaEquiv (f ≫ e.hom)))).1
      ((congrArg _ (Equiv.symm_apply_apply _ _)).mpr
        (isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) (f ≫ e.hom) hCart))
  have : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ e.hom)))) := hEqOver
  have hfEq : ((Edge.mk' (SSet.yonedaEquiv (f ≫ e.hom))).map e.inv).edge = SSet.yonedaEquiv f := by
    have : f = (f ≫ e.hom) ≫ e.inv := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    conv_rhs => rw [this]
    rw [SSet.yonedaEquiv_comp]; rfl
  exact HigherToposTheory.isIso_homMk_of_edge_eq _ _ hfEq
    (Functor.map_isIso (SSet.mapHomotopyCategory e.inv)
      (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ e.hom)))))

/-- Absolute colimits lift along `forgetModObj C T` and are preserved by it. -/
theorem exists_isColimitDiagram_lModObjOfMonad_of_absolute (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) {K : SSet.{u}}
    (p : K ⟶ LModObjOfMonad C T) {p₀ : simplicialRightCone K ⟶ C}
    (hp : simplicialRightConeDiagram.app K ≫ p₀ = p ≫ forgetModObj C T)
    (hp₀ : IsColimitDiagram p₀) (hpres : ∀ F : C ⟶ C, IsColimitDiagram (p₀ ≫ F)) :
    ∃ c : simplicialRightCone K ⟶ LModObjOfMonad C T,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ forgetModObj C T) := by
  let q := actObjLeftModProj C
  let A := algOfMonad C T
  let : (ActObj C).Quasicategory := quasicategory_actObj C
  have hq := isCocartesianFibration_actObjLeftModProj C
  have hX := isInfinityOperad_actObjLeftModProj C
  have := quasicategory_moduleFiber hq
  have := innerFibration_forgetModule hq
  have : (LeftModulesOver q A).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (HigherAlgebra.forgetModule q) (SSet.const A))
  have : (LModObjOfMonad C T).Quasicategory := quasicategory_lModObjOfMonad C T
  let e := lModObjOfMonadIsoLeftModulesOver C T
  let m := moduleFiberIsoC C
  have hp' : simplicialRightConeDiagram.app K ≫ (p₀ ≫ m.inv) =
      (p ≫ e.hom) ≫ underlyingModuleOver q A := by
    rw [← Category.assoc, hp, ← lModObjOfMonadIsoLeftModulesOver_comp_underlying,
      Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.assoc]
  have hp₀' : IsColimitDiagram (p₀ ≫ m.inv) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso m.inv) p₀).2 hp₀
  have hpres' : ∀ F : ModuleFiber q ⟶ ModuleFiber q, IsColimitDiagram ((p₀ ≫ m.inv) ≫ F) := by
    intro F
    have h1 : (p₀ ≫ m.inv) ≫ F = (p₀ ≫ (m.inv ≫ F ≫ m.hom)) ≫ m.inv := by
      simp [Category.assoc]
    exact (congrArg IsColimitDiagram h1).mpr
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso m.inv) _).2 (hpres (m.inv ≫ F ≫ m.hom)))
  obtain ⟨c', hc'd, hc'col, hc'und⟩ :=
    exists_isColimitDiagram_leftModulesOver_of_absolute hq hX (p ≫ e.hom) hp' hp₀' hpres'
  refine ⟨c' ≫ e.inv, ?_,
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.inv) c').2 hc'col, ?_⟩
  · rw [← Category.assoc, hc'd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · have hEq : (c' ≫ e.inv) ≫ forgetModObj C T = (c' ≫ underlyingModuleOver q A) ≫ m.hom := by
      rw [← lModObjOfMonadIsoLeftModulesOver_comp_underlying, Category.assoc,
        ← Category.assoc e.inv, Iso.inv_hom_id, Category.id_comp, Category.assoc]
      simp only [Category.assoc, q, A, m, underlyingModuleOver]
    exact (congrArg IsColimitDiagram hEq).mpr
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso m.hom) _).2 hc'und)

/-- For a diagram whose underlying diagram admits an absolute colimit in `C`, a cone in
`LModObjOfMonad C T` is a colimit iff its image under `forgetModObj C T` is a colimit. -/
theorem isColimitDiagram_lModObjOfMonad_iff_of_absolute (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) {K : SSet.{u}}
    (c : simplicialRightCone K ⟶ LModObjOfMonad C T) {p₀ : simplicialRightCone K ⟶ C}
    (hp : simplicialRightConeDiagram.app K ≫ p₀ =
      simplicialRightConeDiagram.app K ≫ c ≫ forgetModObj C T)
    (hp₀ : IsColimitDiagram p₀) (hpres : ∀ F : C ⟶ C, IsColimitDiagram (p₀ ≫ F)) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ forgetModObj C T) := by
  let q := actObjLeftModProj C
  let A := algOfMonad C T
  let : (ActObj C).Quasicategory := quasicategory_actObj C
  have hq := isCocartesianFibration_actObjLeftModProj C
  have hX := isInfinityOperad_actObjLeftModProj C
  have := quasicategory_moduleFiber hq
  have := innerFibration_forgetModule hq
  have : (LeftModulesOver q A).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (HigherAlgebra.forgetModule q) (SSet.const A))
  have : (LModObjOfMonad C T).Quasicategory := quasicategory_lModObjOfMonad C T
  let e := lModObjOfMonadIsoLeftModulesOver C T
  let m := moduleFiberIsoC C
  have hp' : simplicialRightConeDiagram.app K ≫ (p₀ ≫ m.inv) =
      simplicialRightConeDiagram.app K ≫ (c ≫ e.hom) ≫ underlyingModuleOver q A := by
    rw [← Category.assoc, hp, ← lModObjOfMonadIsoLeftModulesOver_comp_underlying,
      Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.assoc]
  have hp₀' : IsColimitDiagram (p₀ ≫ m.inv) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso m.inv) p₀).2 hp₀
  have hpres' : ∀ F : ModuleFiber q ⟶ ModuleFiber q, IsColimitDiagram ((p₀ ≫ m.inv) ≫ F) := by
    intro F
    have h1 : (p₀ ≫ m.inv) ≫ F = (p₀ ≫ (m.inv ≫ F ≫ m.hom)) ≫ m.inv := by
      simp [Category.assoc]
    exact (congrArg IsColimitDiagram h1).mpr
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso m.inv) _).2 (hpres (m.inv ≫ F ≫ m.hom)))
  have hiff := isColimitDiagram_leftModulesOver_iff_of_absolute hq hX (c ≫ e.hom) hp' hp₀' hpres'
  have hEq : c ≫ forgetModObj C T = ((c ≫ e.hom) ≫ underlyingModuleOver q A) ≫ m.hom := by
    rw [← lModObjOfMonadIsoLeftModulesOver_comp_underlying]
    simp only [Category.assoc, e, q, A, m, underlyingModuleOver]
  calc
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ e.hom) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso e.hom) c).symm
    _ ↔ IsColimitDiagram ((c ≫ e.hom) ≫ underlyingModuleOver q A) := hiff
    _ ↔ IsColimitDiagram (((c ≫ e.hom) ≫ underlyingModuleOver q A) ≫ m.hom) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso m.hom) _).symm
    _ ↔ IsColimitDiagram (c ≫ forgetModObj C T) := (congrArg IsColimitDiagram hEq).to_iff.symm

/-! ### Part 5: Existence and underlying functor of `inducedModFunctor` -/

/-- Every `Hbar ∈ LMod_T(Fun(D, C))` induces a unique functor `G' : D ⟶ LModObjOfMonad C T`
factoring `inducedRaw (fst Hbar)`. -/
theorem exists_inducedModFunctor {C D : SSet.{u}} [C.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (Hbar : (LModFunOfMonad C D T) _⦋0⦌) :
    ∃! G' : D ⟶ LModObjOfMonad C T, IsInducedModFunctor Hbar G' := by
  let tEnd : (Δ[0] : SSet.{u}) ⟶ FunOver (𝟙 Assoc.{u}) (EndProj C) :=
    SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let hfun : (LModFun C D : SSet.{u}) _⦋0⦌ :=
    (pullback.fst (restrictFun C D) tEnd).app (op ⦋0⦌) Hbar
  let g : LM ⟶ ActFun C D := overMap ((LModFun C D).ι.app (op ⦋0⦌) hfun)
  have hgOp : IsOperadMap (𝟙 LM ≫ lmMap) (ActFunProj C D ≫ lmMap) g :=
    (mem_fullSubcategory_obj_zero _ _).1 hfun.2
  rw [Category.id_comp] at hgOp
  have hFunInner : InnerFibration (ActFunProj C D) :=
    RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fFun C D)
  have hObjInner : InnerFibration (ActObjProj C) :=
    RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fObj C)
  have hVert : ∀ y : D _⦋0⦌,
      (inducedRaw hfun).app (op ⦋0⦌) y ∈ (LModObj C).obj (op ⦋0⦌) := by
    intro y
    dsimp only [LModObj, AlgOver]
    rw [mem_fullSubcategory_obj_zero]
    change IsOperadMap (𝟙 LM ≫ lmMap) (ActObjProj C ≫ lmMap)
      (overMap ((inducedRaw hfun).app (op ⦋0⦌) y))
    rw [Category.id_comp, inducedRaw_over_vertex, evalActFun_at_vertex_eq_relativeNerveMap]
    refine ⟨?_, fun e hInert ↦ ?_⟩
    · rw [Category.assoc, ← Category.assoc (relativeNerveMap _),
        HigherToposTheory.relativeNerveMap_projection, ← Category.assoc, overMap_over,
        Category.id_comp]
    · have heFun : IsCocartesianEdge (ActFunProj C D ≫ lmMap) (e ≫ g) := (hgOp.2 e hInert).2
      have hProj : (e ≫ g) ≫ ActFunProj C D = e := by
        rw [Category.assoc, overMap_over, Category.comp_id]
      have heCocFun : IsCocartesianEdge (ActFunProj C D) (e ≫ g) :=
        (isCocartesianEdge_comp_iff_of_image (ActFunProj C D) lmMap _
          (by rw [hProj]; exact hInert.2)).1 heFun
      have heCocObj : IsCocartesianEdge (ActObjProj C)
          ((e ≫ g) ≫ relativeNerveMap (evalActFunAtVertexNat C D y)) :=
        isCocartesianEdge_relativeNerveMap (quasicategory_fFun C D) (quasicategory_fObj C)
          (evalActFunAtVertexNat C D y) (e ≫ g) heCocFun
      have hProjObj : ((e ≫ g) ≫ relativeNerveMap (evalActFunAtVertexNat C D y)) ≫ ActObjProj C =
          e := by
        rw [Category.assoc, HigherToposTheory.relativeNerveMap_projection, hProj]
      refine ⟨?_, ?_⟩
      · obtain ⟨M, N, f, hf, hfi⟩ := hInert.1
        refine ⟨M, N, f, ?_, hfi⟩
        rw [← Category.assoc, ← Category.assoc]
        exact (congrArg (· ≫ lmMap) hProjObj).trans hf
      · simpa only [Category.assoc] using
          (isCocartesianEdge_comp_iff_of_image (ActObjProj C) lmMap _
            (by rw [hProjObj]; exact hInert.2)).2 heCocObj
  let liftLMod : D ⟶ (LModObj C : SSet.{u}) :=
    Subcomplex.lift (inducedRaw hfun)
      (range_le_fullSubcategory_of_vertices _ _ fun y ↦
        (mem_fullSubcategory_obj_zero _ _).1 (hVert y))
  have hLift : liftLMod ≫ (LModObj C).ι = inducedRaw hfun := Subcomplex.lift_ι _ _
  have hRestr : liftLMod ≫ restrictObj C = stdSimplex.isTerminalObj₀.from D ≫ tEnd := by
    apply (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) D).injective
    apply Subtype.ext
    have hTcond : (restrictFun C D).app (op ⦋0⦌) hfun = (AlgEnd C).ι.app (op ⦋0⦌) T := by
      have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := restrictFun C D) (g := tEnd)) (op ⦋0⦌)) Hbar
      change (restrictFun C D).app (op ⦋0⦌) hfun =
        tEnd.app (op ⦋0⦌) ((pullback.snd (restrictFun C D) tEnd).app (op ⦋0⦌) Hbar) at hc
      rw [hc]
      simp [tEnd, SSet.const_app]
    have hConstEq : stdSimplex.isTerminalObj₀.from D ≫ tEnd =
        (stdSimplex.isTerminalObj₀.from D ≫ SSet.yonedaEquiv.symm hfun) ≫ restrictFun C D := by
      have hsec : SSet.yonedaEquiv.symm hfun ≫ restrictFun C D = tEnd := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hTcond, SSet.yonedaEquiv_const]
      rw [Category.assoc, hsec]
    rw [hConstEq, sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_parameter]
    apply (isPullback_endOpToActObj C).hom_ext
    · rw [Category.assoc, sectionSpaceHomEquiv_restrictObj_comp_endOpToActObj, ← Category.assoc,
        whisker_exchange, Category.assoc, ← sectionSpaceHomEquiv_comp_parameter, hLift]
      have hind : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) D (inducedRaw hfun)).val =
          (β_ LM D).hom ≫ (D ◁ g) ≫ evalActFun C D :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [hind, ← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_left,
        Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
      have hcondFun : ((assocIncl ▷ (LModFun C D : SSet.{u})) ≫
            (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) _ (LModFun C D).ι).val) ≫
            relativeNerveProjection (FFun C D) =
          fst Assoc (LModFun C D : SSet.{u}) ≫ nerveMap assocToLM := by
        have hfam : (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) _ (LModFun C D).ι).val ≫
              ActFunProj C D = fst LM (LModFun C D : SSet.{u}) := by
          simpa using (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) _
            (LModFun C D).ι).property
        rw [Category.assoc, hfam, whiskerRight_fst]; rfl
      let reindFun := (isPullback_relativeNerveReindex assocToLM (FFun C D)).lift
        ((assocIncl ▷ _) ≫ (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) _
          (LModFun C D).ι).val)
        (fst Assoc _) hcondFun
      have hFunVal : (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (LModFun C D : SSet.{u})
            (restrictFun C D)).val = reindFun ≫ relativeNerveMap _ :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hRHS_fam : (Assoc ◁ (stdSimplex.isTerminalObj₀.from D ≫ SSet.yonedaEquiv.symm hfun)) ≫
          reindFun ≫ relativeNerveReindex assocToLM (FFun C D) =
          fst Assoc D ≫ assocIncl ≫ g := by
        dsimp only [reindFun]
        rw [IsPullback.lift_fst, ← Category.assoc, whisker_exchange, Category.assoc,
          ← sectionSpaceHomEquiv_comp_parameter]
        have hfamH : (LM ◁ SSet.yonedaEquiv.symm hfun) ≫
            (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) _ (LModFun C D).ι).val =
            fst LM Δ[0] ≫ g := by
          rw [← sectionSpaceHomEquiv_comp_parameter]
          have hcomp : SSet.yonedaEquiv.symm hfun ≫ (LModFun C D).ι =
              SSet.yonedaEquiv.symm ((LModFun C D).ι.app (op ⦋0⦌) hfun) := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rw [hcomp]
          exact (fst_comp_overMap _).symm
        rw [Category.assoc _ (SSet.yonedaEquiv.symm hfun), sectionSpaceHomEquiv_comp_parameter,
          sectionSpaceHomEquiv_comp_parameter, hfamH, ← Category.assoc,
          Category.assoc (assocIncl ▷ D), whiskerLeft_fst_assoc, whiskerRight_fst_assoc]
      rw [Category.assoc, hFunVal, ← Category.assoc (Assoc ◁ _)]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
      let lhsS := ((Assoc ◁ (stdSimplex.isTerminalObj₀.from D ≫ SSet.yonedaEquiv.symm hfun)) ≫
        reindFun).app d p
      have hpR : (relativeNerveReindex assocToLM (FFun C D)).app d lhsS =
          (assocIncl ≫ g).app d ((fst Assoc D).app d p) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hRHS_fam d) p
      have hLHS_app : ((β_ Assoc D).hom ≫ (D ◁ (assocIncl ≫ g)) ≫ evalActFun C D).app d p =
          evalActFunSimplex C D ((snd Assoc D).app d p)
            ((assocIncl ≫ g).app d ((fst Assoc D).app d p)) := rfl
      rw [hLHS_app, ← hpR]
      refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
      apply SSet.hom_ext; intro e; apply ConcreteCategory.hom_ext; intro s
      apply Subtype.ext; funext i
      have hgl : ∀ (y : D.obj e) (u : ((ihom C).obj C).obj e ⊕ ((ihom D).obj C).obj e)
          (hu : u.isRight = false),
          Sum.map id (evalFunObj y) u =
            (Sum.inl (getLeft (Sum.inl (getLeft u hu) :
              ((ihom C).obj C).obj e ⊕ PEmpty.{u + 1}) rfl) : ((ihom C).obj C).obj e ⊕ C.obj e) := by
        rintro _ (_ | _) hu
        · rfl
        · cases hu
      exact hgl _ ((lhsS.value j).app e s |>.1 i) ((lhsS.value j).app e s |>.2 i)
    · rw [← sectionSpaceHomEquiv_comp_parameter, ← sectionSpaceHomEquiv_comp_parameter,
        (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) D (liftLMod ≫ restrictObj C)).property,
        (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) D
          ((stdSimplex.isTerminalObj₀.from D ≫ SSet.yonedaEquiv.symm hfun) ≫
            restrictFun C D)).property]
  refine ⟨pullback.lift liftLMod (stdSimplex.isTerminalObj₀.from D) hRestr, ?_, fun G' hG' ↦ ?_⟩
  · change pullback.lift liftLMod (stdSimplex.isTerminalObj₀.from D) hRestr ≫
      pullback.fst (restrictObj C) tEnd ≫ (LModObj C).ι = inducedRaw hfun
    rw [← Category.assoc, pullback.lift_fst, hLift]
  · apply pullback.hom_ext
    · apply (cancel_mono (LModObj C).ι).1
      rw [pullback.lift_fst, hLift, Category.assoc]
      exact hG'
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The canonical induced functor `D ⟶ LModObjOfMonad C T` of a module `Hbar ∈ LMod_T(Fun(D, C))`. -/
def inducedModFunctor {C D : SSet.{u}} [C.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (Hbar : (LModFunOfMonad C D T) _⦋0⦌) :
    D ⟶ LModObjOfMonad C T :=
  (exists_inducedModFunctor Hbar).choose

theorem isInducedModFunctor_inducedModFunctor {C D : SSet.{u}} [C.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (Hbar : (LModFunOfMonad C D T) _⦋0⦌) :
    IsInducedModFunctor Hbar (inducedModFunctor Hbar) :=
  (exists_inducedModFunctor Hbar).choose_spec.1

theorem inducedModFunctor_unique {C D : SSet.{u}} [C.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (Hbar : (LModFunOfMonad C D T) _⦋0⦌)
    {G' : D ⟶ LModObjOfMonad C T} (hG' : IsInducedModFunctor Hbar G') :
    G' = inducedModFunctor Hbar :=
  (exists_inducedModFunctor Hbar).choose_spec.2 G' hG'

/-- Any induced module functor `G'` satisfies `G' ≫ forgetModObj C T = G`, where `G` is the
underlying functor of `Hbar`. -/
theorem inducedModFunctor_comp_forgetModObj {C D : SSet.{u}}
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (Hbar : (LModFunOfMonad C D T) _⦋0⦌)
    {G' : D ⟶ LModObjOfMonad C T} (hG' : IsInducedModFunctor Hbar G') :
    G' ≫ forgetModObj C T =
      (SSet.functionSpaceVertexEquiv D C).symm
        ((forgetFun C D).app (op ⦋0⦌)
          ((pullback.fst (restrictFun C D)
            (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app
              (op ⦋0⦌) Hbar)) := by
  let tEnd : (Δ[0] : SSet.{u}) ⟶ FunOver (𝟙 Assoc.{u}) (EndProj C) :=
    SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let hfun : (LModFun C D : SSet.{u}) _⦋0⦌ :=
    (pullback.fst (restrictFun C D) tEnd).app (op ⦋0⦌) Hbar
  let g : LM ⟶ ActFun C D := overMap ((LModFun C D).ι.app (op ⦋0⦌) hfun)
  let pt : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
  let e0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  let famObj : LM ⊗ (LModObj C : SSet.{u}) ⟶ ActObj C :=
    (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val
  let famFun : LM ⊗ (LModFun C D : SSet.{u}) ⟶ ActFun C D :=
    (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) (LModFun C D : SSet.{u}) (LModFun C D).ι).val
  -- Pull back `G' ≫ pullback.fst` along `isPullback_relativeNerveFiber (FObj C) objM`
  let liftObj : (LModObj C : SSet.{u}) ⟶ (FObj C).obj objM :=
    (isPullback_relativeNerveFiber (FObj C) objM).lift
      ((λ_ (LModObj C : SSet.{u})).inv ≫ (e0.inv ▷ _) ≫ (pt ▷ _) ≫ famObj)
      (stdSimplex.isTerminalObj₀.from _)
      (by
        have hfam : famObj ≫ ActObjProj C = fst LM _ := by
          simpa using (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u})
            (LModObj C).ι).property
        rw [Category.assoc, Category.assoc, Category.assoc, hfam]
        simp only [← Category.assoc, whiskerRight_fst]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _; rfl)
  let liftFun : (LModFun C D : SSet.{u}) ⟶ (FFun C D).obj objM :=
    (isPullback_relativeNerveFiber (FFun C D) objM).lift
      ((λ_ (LModFun C D : SSet.{u})).inv ≫ (e0.inv ▷ _) ≫ (pt ▷ _) ≫ famFun)
      (stdSimplex.isTerminalObj₀.from _)
      (by
        have hfam : famFun ≫ ActFunProj C D = fst LM _ := by
          simpa using (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) (LModFun C D : SSet.{u})
            (LModFun C D).ι).property
        rw [Category.assoc, Category.assoc, Category.assoc, hfam]
        simp only [← Category.assoc, whiskerRight_fst]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _; rfl)
  have h1 : G' ≫ pullback.fst (restrictObj C) tEnd ≫ liftObj =
      lift (𝟙 D) (SSet.const (liftFun.app (op ⦋0⦌) hfun)) ≫ evalActionObj C D objM := by
    apply (isPullback_relativeNerveFiber (FObj C) objM).hom_ext
    · rw [Category.assoc, Category.assoc, IsPullback.lift_fst]
      have hLHS : G' ≫ pullback.fst (restrictObj C) tEnd ≫ (λ_ _).inv ≫ (e0.inv ▷ _) ≫
          (pt ▷ _) ≫ famObj = lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D ≫ pt ≫ g) ≫
          evalActFun C D := by
        rw [← Category.assoc G', ← Category.assoc _ (λ_ _).inv, leftUnitor_inv_naturality,
          Category.assoc, ← Category.assoc _ (e0.inv ▷ _), MonoidalCategory.whisker_exchange,
          Category.assoc, ← Category.assoc _ (pt ▷ _), MonoidalCategory.whisker_exchange,
          Category.assoc, ← sectionSpaceHomEquiv_comp_parameter]
        have hG'eq : G' ≫ pullback.fst (restrictObj C) tEnd ≫ (LModObj C).ι = inducedRaw hfun :=
          hG'
        have hcomp : (G' ≫ pullback.fst (restrictObj C) tEnd) ≫ (LModObj C).ι =
            inducedRaw hfun := (Category.assoc _ _ _).trans hG'eq
        rw [hcomp]
        have hind : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) D (inducedRaw hfun)).val =
            (β_ LM D).hom ≫ (D ◁ g) ≫ evalActFun C D :=
          congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        rw [hind]
        simp only [← Category.assoc]
        congr 1
      have hFunPt : SSet.const (liftFun.app (op ⦋0⦌) hfun) ≫
          relativeNerveFiberInclusion (FFun C D) objM = stdSimplex.isTerminalObj₀.from D ≫ pt ≫ g := by
        have hpt0 : SSet.yonedaEquiv.symm (liftFun.app (op ⦋0⦌) hfun) ≫
            relativeNerveFiberInclusion (FFun C D) objM = pt ≫ g := by
          have hval : SSet.yonedaEquiv.symm (liftFun.app (op ⦋0⦌) hfun) =
              SSet.yonedaEquiv.symm hfun ≫ liftFun := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rw [hval, Category.assoc, IsPullback.lift_fst, ← Category.assoc _ (λ_ _).inv,
            leftUnitor_inv_naturality, Category.assoc, ← Category.assoc _ (e0.inv ▷ _),
            MonoidalCategory.whisker_exchange, Category.assoc, ← Category.assoc _ (pt ▷ _),
            MonoidalCategory.whisker_exchange, Category.assoc,
            ← sectionSpaceHomEquiv_comp_parameter]
          have hfam : (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) Δ[0]
              (SSet.yonedaEquiv.symm hfun ≫ (LModFun C D).ι)).val = fst LM Δ[0] ≫ g := by
            have hcomp : SSet.yonedaEquiv.symm hfun ≫ (LModFun C D).ι =
                SSet.yonedaEquiv.symm ((LModFun C D).ι.app (op ⦋0⦌) hfun) := by
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            rw [hcomp]
            exact (fst_comp_overMap _).symm
          rw [hfam]
          have hterm : ((λ_ (Δ[0] : SSet.{u})).inv ≫ fst (𝟙_ SSet.{u}) Δ[0]) ≫ e0.inv = 𝟙 Δ[0] :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← Category.assoc, ← Category.assoc,
            ← Category.assoc, hterm, Category.id_comp]
        have hconst0 : SSet.yonedaEquiv.symm (liftFun.app (op ⦋0⦌) hfun) =
            SSet.const (liftFun.app (op ⦋0⦌) hfun) := SSet.yonedaEquiv_symm_zero _
        rw [hconst0] at hpt0
        have := congrArg (stdSimplex.isTerminalObj₀.from D ≫ ·) hpt0
        simpa only [← Category.assoc, SSet.comp_const] using this
      rw [hLHS, ← hFunPt]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
      let φL := lift (𝟙 D) (SSet.const (liftFun.app (op ⦋0⦌) hfun) ≫
        relativeNerveFiberInclusion (FFun C D) objM)
      have hfstL : (fst D (ActFun C D)).app d (φL.app d y) = y :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (lift_fst (𝟙 D) _) d) y
      have hsndL : (snd D (ActFun C D)).app d (φL.app d y) =
          (relativeNerveFiberInclusion (FFun C D) objM).app d
            ((SSet.const (liftFun.app (op ⦋0⦌) hfun) : D ⟶ _).app d y) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (lift_snd (𝟙 D) _) d) y
      change evalActFunSimplex C D ((fst D (ActFun C D)).app d (φL.app d y))
          ((snd D (ActFun C D)).app d (φL.app d y)) = _
      rw [hfstL, hsndL]
      refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
      change lift (stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
            SSet.yonedaEquiv.symm y)
          (stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
            SSet.yonedaEquiv.symm ((SSet.const (liftFun.app (op ⦋0⦌) hfun) : D ⟶ _).app d y)) ≫
          evalActionObj C D objM =
        stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
          SSet.yonedaEquiv.symm ((evalActionObj C D objM).app d
            (y, (SSet.const (liftFun.app (op ⦋0⦌) hfun) : D ⟶ _).app d y))
      rw [← comp_lift, Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      congr 1
      let pairHom := lift (SSet.yonedaEquiv.symm y)
        (SSet.yonedaEquiv.symm ((SSet.const (liftFun.app (op ⦋0⦌) hfun) : D ⟶ _).app d y))
      apply Prod.ext
      · exact (SSet.yonedaEquiv_comp pairHom (fst D ((FFun C D).obj objM))).symm.trans
          (by dsimp only [pairHom]; rw [lift_fst, Equiv.apply_symm_apply])
      · exact (SSet.yonedaEquiv_comp pairHom (snd D ((FFun C D).obj objM))).symm.trans
          (by dsimp only [pairHom]; rw [lift_snd, Equiv.apply_symm_apply])
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  change (G' ≫ pullback.fst (restrictObj C) tEnd ≫ liftObj) ≫
      projM (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C) = _
  rw [h1]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
  have hRHS : ((SSet.functionSpaceVertexEquiv D C).symm
      ((forgetFun C D).app (op ⦋0⦌) hfun)).app d y =
      evalFunObj y (((ihom D).obj C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        ((projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)).app
          (op ⦋0⦌) (liftFun.app (op ⦋0⦌) hfun))) := by
    let f0 : ((ihom D).obj C) _⦋0⦌ := (forgetFun C D).app (op ⦋0⦌) hfun
    change ((SSet.functionSpaceVertexEquiv D C).symm f0).app d y =
      evalFunObj y (((ihom D).obj C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op f0)
    dsimp only [evalFunObj]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, HASpec.BarrBeck.yonedaEquiv_symm_map, uncurry_natural_left,
      ← Category.assoc]
    have hL : lift (SSet.yonedaEquiv.symm y) (𝟙 _) ≫
          (D ◁ stdSimplex.map (SimplexCategory.const d.unop ⦋0⦌ 0)) =
        SSet.yonedaEquiv.symm y ≫ lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    erw [hL]
    rw [Category.assoc]
    have hF0 : lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D) ≫ uncurry (SSet.yonedaEquiv.symm f0) =
        (SSet.functionSpaceVertexEquiv D C).symm f0 := by
      let R : (Δ[0] : SSet.{u}) ⊗ D ⟶ C :=
        (β_ (Δ[0] : SSet.{u}) D).hom ≫ uncurry (SSet.yonedaEquiv.symm f0)
      have htr : HigherAlgebra.Limits.transpose R = SSet.yonedaEquiv.symm f0 := by
        rw [HigherAlgebra.Limits.transpose, SymmetricCategory.symmetry_assoc, curry_uncurry]
      have hval := HigherAlgebra.Limits.functionSpaceVertexEquiv_symm_transpose_app R
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
      rw [htr] at hval
      have happ : (SSet.yonedaEquiv.symm f0).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) =
          f0 := by
        rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
      rw [happ] at hval
      rw [hval]
      dsimp only [HigherToposTheory.ColimitPreservingBifunctors.sliceRight, R]
      rw [← Category.assoc]
      congr 1
    rw [hF0, ← SSet.yonedaEquiv_symm_comp]
  rw [hRHS]
  have hnat : ((ihom D).obj C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      ((projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)).app
        (op ⦋0⦌) (liftFun.app (op ⦋0⦌) hfun)) =
      (projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)).app d
        (((FFun C D).obj objM).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (liftFun.app (op ⦋0⦌) hfun)) := by
    have hn := ConcreteCategory.congr_hom
      ((projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)).naturality
        (SimplexCategory.const d.unop ⦋0⦌ 0).op) (liftFun.app (op ⦋0⦌) hfun)
    exact hn.symm
  rw [hnat]
  have hgr : ∀ (u : ((ihom C).obj C).obj d ⊕ ((ihom D).obj C).obj d) (hu : u.isRight = true)
      (hu' : (Sum.map id (evalFunObj y) u).isRight = true),
      getRight (Sum.map id (evalFunObj y) u) hu' = evalFunObj y (getRight u hu) := by
    rintro (_ | _) hu _
    · cases hu
    · rfl
  exact hgr _ _ _

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

