module

public import HigherAlgebra.BarrBeck.SimplicialMonoidAction
public import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.NerveCartesianFibrations

/-!
# Planar simplex categories and cut functors for left modules

This module defines the planar simplex categories `DeltaOp`, `LMPlanar`, the cut functor
`cutLM : LMPlanar ⥤ LMObj`, and the interval categories `PoOp` and `Po0Op` of Higher Algebra
Section 4.7.1, together with their Cartesian fibration structures over `DeltaOp`.
-/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u

@[expose] public section

namespace HigherAlgebra.BarrBeck

noncomputable section

/-! ### Planar simplex categories and enriched strings -/

section PlanarStrings

/-- Universe-lifted opposite simplex category `Δᵒᵖ`: objects are `ULift ℕ` representing `[n]`,
and morphisms `[m] ⟶ [n]` are order-preserving maps `Fin (n + 1) →o Fin (m + 1)`. -/
structure DeltaOp : Type u where
  len : ULift.{u} ℕ
  deriving DecidableEq

structure DeltaOpHom (m n : DeltaOp.{u}) : Type u where
  down : Fin (n.len.down + 1) →o Fin (m.len.down + 1)

noncomputable instance : SmallCategory DeltaOp.{u} where
  Hom := DeltaOpHom
  id _ := ⟨OrderHom.id⟩
  comp f g := ⟨f.down.comp g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev deltaObj (n : ℕ) : DeltaOp.{u} := ⟨⟨n⟩⟩

/-- The planar left-module category `LMPlanar`: objects are `(isMod, [n])`. -/
structure LMPlanar : Type u where
  isMod : Bool
  simplex : DeltaOp.{u}
  deriving DecidableEq

structure LMPlanarHom (X Y : LMPlanar.{u}) : Type u where
  colorLe : PLift (Y.isMod = true → X.isMod = true)
  hom : DeltaOpHom X.simplex Y.simplex

noncomputable instance : SmallCategory LMPlanar.{u} where
  Hom := LMPlanarHom
  id _ := ⟨⟨fun h ↦ h⟩, ⟨OrderHom.id⟩⟩
  comp f g := ⟨⟨fun h ↦ f.colorLe.down (g.colorLe.down h)⟩, ⟨f.hom.down.comp g.hom.down⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def inclTrue : DeltaOp.{u} ⥤ LMPlanar.{u} where
  obj n := ⟨true, n⟩
  map f := ⟨⟨fun _ ↦ rfl⟩, f⟩

def inclFalse : DeltaOp.{u} ⥤ LMPlanar.{u} where
  obj n := ⟨false, n⟩
  map f := ⟨⟨fun h ↦ nomatch h⟩, f⟩

def dropModNat : inclTrue.{u} ⟶ inclFalse.{u} where
  app n := ⟨⟨fun h ↦ nomatch h⟩, 𝟙 n⟩
  naturality _ _ _ := rfl

/-- List of indices `k : Fin m` in `[a, b)`, in increasing order. -/
def finRangeIco (m a b : ℕ) (hb : b ≤ m) : List (ULift.{u} (Fin m)) :=
  (List.range (b - a)).pmap
    (fun t ht ↦ ULift.up ⟨a + t, by
      have hlt : t < b - a := List.mem_range.1 ht
      omega⟩)
    (fun _ ht ↦ ht)

theorem length_finRangeIco (m a b : ℕ) (hb : b ≤ m) :
    (finRangeIco.{u} m a b hb).length = b - a := by
  simp [finRangeIco]

theorem getElem_finRangeIco {m a b : ℕ} (hb : b ≤ m) (k : ℕ)
    (hk : k < (finRangeIco.{u} m a b hb).length) :
    ((finRangeIco.{u} m a b hb)[k]).down.val = a + k := by
  simp [finRangeIco]

theorem mem_finRangeIco {m a b : ℕ} (hb : b ≤ m) (x : ULift.{u} (Fin m)) :
    x ∈ finRangeIco.{u} m a b hb ↔ a ≤ x.down.val ∧ x.down.val < b := by
  simp only [finRangeIco, List.mem_pmap, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    dsimp; omega
  · rintro ⟨h1, h2⟩
    refine ⟨x.down.val - a, by omega, ?_⟩
    apply ULift.ext; apply Fin.ext; dsimp; omega

theorem nodup_finRangeIco (m a b : ℕ) (hb : b ≤ m) :
    (finRangeIco.{u} m a b hb).Nodup := by
  unfold finRangeIco
  refine List.Nodup.pmap ?_ List.nodup_range
  intro t₁ _ t₂ _ h
  have hval : a + t₁ = a + t₂ := congrArg (fun u : ULift.{u} (Fin m) ↦ u.down.val) h
  omega

theorem finRangeIco_append (m a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ m) :
    finRangeIco.{u} m a b (hbc.trans hc) ++ finRangeIco.{u} m b c hc = finRangeIco.{u} m a c hc := by
  refine List.ext_getElem ?_ fun k h1 h2 ↦ ?_
  · simp only [List.length_append, length_finRangeIco]; omega
  · apply ULift.ext; apply Fin.ext
    rw [getElem_finRangeIco]
    by_cases hk : k < (finRangeIco.{u} m a b (hbc.trans hc)).length
    · rw [List.getElem_append_left hk, getElem_finRangeIco]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hk), getElem_finRangeIco]
      rw [length_finRangeIco] at hk ⊢; omega

theorem finRangeIco_singleton (m a : ℕ) (ha : a < m) :
    finRangeIco.{u} m a (a + 1) ha = [⟨⟨a, ha⟩⟩] := by
  refine List.ext_getElem ?_ fun k h1 h2 ↦ ?_
  · simp only [length_finRangeIco, List.length_singleton]; omega
  · have hk : k = 0 := by simp only [List.length_singleton] at h2; omega
    subst hk
    apply ULift.ext; apply Fin.ext
    rw [getElem_finRangeIco]; simp

theorem finRangeIco_self (m a : ℕ) (ha : a ≤ m) :
    finRangeIco.{u} m a a ha = [] := by
  unfold finRangeIco; simp

/-- Cut-map on a single gap index `k < m` for `α : Fin (n + 1) →o Fin (m + 1)`. -/
def cutGap {m n : ℕ} (α : Fin (n + 1) →o Fin (m + 1)) (k : Fin m) :
    Option (ULift.{u} (Fin n)) :=
  (List.finRange n).find? (fun l ↦ decide ((α l.castSucc).val ≤ k.val ∧ k.val < (α l.succ).val))
    |>.map ULift.up

theorem cutGap_eq_some_iff {m n : ℕ} (α : Fin (n + 1) →o Fin (m + 1)) (k : Fin m)
    (l : ULift.{u} (Fin n)) :
    cutGap.{u} α k = some l ↔ (α l.down.castSucc).val ≤ k.val ∧ k.val < (α l.down.succ).val := by
  unfold cutGap
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨l', hl', rfl⟩
    simpa using List.find?_some hl'
  · rintro ⟨h1, h2⟩
    refine ⟨l.down, ?_, rfl⟩
    have hex : ∃ l' ∈ List.finRange n,
        decide ((α l'.castSucc).val ≤ k.val ∧ k.val < (α l'.succ).val) = true :=
      ⟨l.down, List.mem_finRange _, by simp [h1, h2]⟩
    obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
    have hsat : (α l'.castSucc).val ≤ k.val ∧ k.val < (α l'.succ).val := by
      simpa using List.find?_some hl'
    have heq : l' = l.down := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : l'.succ ≤ l.down.castSucc := Fin.succ_le_castSucc_iff.2 hlt
        exact absurd (lt_of_lt_of_le hsat.2 (le_trans (α.monotone hle) h1)) (lt_irrefl _)
      · have hle : l.down.succ ≤ l'.castSucc := Fin.succ_le_castSucc_iff.2 hgt
        exact absurd (lt_of_lt_of_le h2 (le_trans (α.monotone hle) hsat.1)) (lt_irrefl _)
    subst heq; exact hl'

/-- Object map of `cutLM : LMPlanar ⥤ LMObj`. -/
abbrev cutLMObj (X : LMPlanar.{u}) : LMObj.{u} :=
  match X with
  | LMPlanar.mk false m => ⟨FinitePointed.obj m.len.down, fun _ ↦ false⟩
  | LMPlanar.mk true m => ⟨FinitePointed.obj (m.len.down + 1), fun k ↦ decide (k.down.val = m.len.down)⟩

def cutLMFinHom {X Y : LMPlanar.{u}} (f : X ⟶ Y) :
    (cutLMObj X).base ⟶ (cutLMObj Y).base :=
  match X, Y, f with
  | LMPlanar.mk false _, LMPlanar.mk false _, f =>
    { toFun := fun o ↦ o.bind fun k ↦ cutGap.{u} f.hom.down k.down
      map_point := rfl }
  | LMPlanar.mk true m, LMPlanar.mk false _, f =>
    { toFun := fun o ↦ o.bind fun k ↦
        if hk : k.down.val < m.len.down then
          cutGap.{u} f.hom.down ⟨k.down.val, hk⟩
        else none
      map_point := rfl }
  | LMPlanar.mk true m, LMPlanar.mk true n, f =>
    { toFun := fun o ↦ o.bind fun k ↦
        if hk : k.down.val < m.len.down then
          match cutGap.{u} f.hom.down ⟨k.down.val, hk⟩ with
          | some l => some ⟨⟨l.down.val, Nat.lt_succ_of_lt l.down.isLt⟩⟩
          | none =>
            if (f.hom.down (Fin.last n.len.down)).val ≤ k.down.val then
              some ⟨Fin.last n.len.down⟩
            else none
        else
          some ⟨Fin.last n.len.down⟩
      map_point := rfl }
  | LMPlanar.mk false _, LMPlanar.mk true _, f => Bool.noConfusion (f.colorLe.down rfl)

def cutLMList {X Y : LMPlanar.{u}} (f : X ⟶ Y) :
    ULift.{u} (Fin (cutLMObj Y).base.arity) → List (ULift.{u} (Fin (cutLMObj X).base.arity)) :=
  match X, Y, f with
  | LMPlanar.mk false m, LMPlanar.mk false _, f => fun l ↦
    finRangeIco m.len.down
      (f.hom.down l.down.castSucc).val
      (f.hom.down l.down.succ).val
      (Nat.lt_succ_iff.1 (f.hom.down l.down.succ).isLt)
  | LMPlanar.mk true m, LMPlanar.mk false _, f => fun l ↦
    finRangeIco (m.len.down + 1)
      (f.hom.down l.down.castSucc).val
      (f.hom.down l.down.succ).val
      (Nat.le_succ_of_le (Nat.lt_succ_iff.1 (f.hom.down l.down.succ).isLt))
  | LMPlanar.mk true m, LMPlanar.mk true n, f => fun l ↦
    if hl : l.down.val < n.len.down then
      let l' : Fin n.len.down := ⟨l.down.val, hl⟩
      finRangeIco (m.len.down + 1)
        (f.hom.down l'.castSucc).val
        (f.hom.down l'.succ).val
        (Nat.le_succ_of_le (Nat.lt_succ_iff.1 (f.hom.down l'.succ).isLt))
    else
      finRangeIco (m.len.down + 1)
        (f.hom.down (Fin.last n.len.down)).val
        (m.len.down + 1)
        (le_refl _)
  | LMPlanar.mk false _, LMPlanar.mk true _, f => fun _ ↦ Bool.noConfusion (f.colorLe.down rfl)

theorem cutLMList_mem_iff {X Y : LMPlanar.{u}} (f : X ⟶ Y)
    (j : ULift.{u} (Fin (cutLMObj Y).base.arity))
    (x : ULift.{u} (Fin (cutLMObj X).base.arity)) :
    x ∈ cutLMList f j ↔ (cutLMFinHom f).toFun (some x) = some j := by
  rcases X with ⟨bX, m⟩
  rcases Y with ⟨bY, n⟩
  cases bX <;> cases bY
  · simp only [cutLMList, cutLMFinHom, mem_finRangeIco, Option.bind_some, cutGap_eq_some_iff]
  · exact Bool.noConfusion (f.colorLe.down rfl)
  · simp only [cutLMList, cutLMFinHom, mem_finRangeIco, Option.bind_some]
    by_cases hx : x.down.val < m.len.down
    · simp only [hx, ↓reduceDIte]
      exact (cutGap_eq_some_iff f.hom.down ⟨x.down.val, hx⟩ j).symm
    · simp only [hx, ↓reduceDIte, reduceCtorEq, iff_false]
      have hle : (f.hom.down j.down.succ).val ≤ m.len.down :=
        Nat.lt_succ_iff.1 (f.hom.down j.down.succ).isLt
      omega
  · simp only [cutLMList, cutLMFinHom, Option.bind_some]
    by_cases hj : j.down.val < n.len.down
    · simp only [hj, ↓reduceDIte, mem_finRangeIco]
      by_cases hx : x.down.val < m.len.down
      · simp only [hx, ↓reduceDIte]
        cases hcg : cutGap.{u} f.hom.down ⟨x.down.val, hx⟩ with
        | none =>
          constructor
          · intro h
            have hc := (cutGap_eq_some_iff f.hom.down ⟨x.down.val, hx⟩ ⟨⟨j.down.val, hj⟩⟩).2 h
            rw [hcg] at hc; cases hc
          · intro h
            split_ifs at h with hle
            · have hjeq := congrArg (fun u : ULift.{u} (Fin (n.len.down + 1)) ↦ u.down.val)
                (Option.some.inj h)
              change n.len.down = j.down.val at hjeq
              omega
        | some l =>
          rw [cutGap_eq_some_iff] at hcg
          dsimp at hcg
          simp only [Option.some.injEq]
          constructor
          · intro h
            have hle : l.down.val = j.down.val := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have h1 : l.down.succ ≤ (⟨j.down.val, hj⟩ : Fin n.len.down).castSucc :=
                  Fin.succ_le_castSucc_iff.2 hlt
                have hmon : (f.hom.down l.down.succ).val ≤
                    (f.hom.down (⟨j.down.val, hj⟩ : Fin n.len.down).castSucc).val :=
                  f.hom.down.monotone h1
                omega
              · have h1 : (⟨j.down.val, hj⟩ : Fin n.len.down).succ ≤ l.down.castSucc :=
                  Fin.succ_le_castSucc_iff.2 hgt
                have hmon : (f.hom.down (⟨j.down.val, hj⟩ : Fin n.len.down).succ).val ≤
                    (f.hom.down l.down.castSucc).val :=
                  f.hom.down.monotone h1
                omega
            apply ULift.ext; apply Fin.ext; exact hle
          · intro hl
            have hle : l.down.val = j.down.val :=
              congrArg (fun u : ULift.{u} (Fin (n.len.down + 1)) ↦ u.down.val) hl
            have hfin : l.down = ⟨j.down.val, hj⟩ := Fin.ext hle
            simpa [hfin] using hcg
      · simp only [hx, ↓reduceDIte, Option.some.injEq]
        constructor
        · intro h
          have hle : (f.hom.down (⟨j.down.val, hj⟩ : Fin n.len.down).succ).val ≤ m.len.down :=
            Nat.lt_succ_iff.1 (f.hom.down (⟨j.down.val, hj⟩ : Fin n.len.down).succ).isLt
          omega
        · intro h
          have hjeq := congrArg (fun u : ULift.{u} (Fin (n.len.down + 1)) ↦ u.down.val) h
          change n.len.down = j.down.val at hjeq
          omega
    · simp only [hj, ↓reduceDIte, mem_finRangeIco]
      have hjlt : j.down.val < n.len.down + 1 := j.down.isLt
      have hjlast : j.down = Fin.last n.len.down := by
        apply Fin.ext; change j.down.val = n.len.down; omega
      by_cases hx : x.down.val < m.len.down
      · simp only [hx, ↓reduceDIte]
        cases hcg : cutGap.{u} f.hom.down ⟨x.down.val, hx⟩ with
        | none =>
          constructor
          · intro ⟨h1, _⟩
            simp only [h1, ↓reduceIte]
            rw [← hjlast]
          · intro h
            split_ifs at h with h1
            · exact ⟨h1, Nat.lt_succ_of_lt hx⟩
        | some l =>
          rw [cutGap_eq_some_iff] at hcg
          dsimp at hcg
          have hmon : (f.hom.down l.down.succ).val ≤ (f.hom.down (Fin.last n.len.down)).val :=
            f.hom.down.monotone (Fin.le_last _)
          have hllt : l.down.val < n.len.down := l.down.isLt
          constructor
          · intro ⟨h1, _⟩; omega
          · intro h
            have hjeq := congrArg (fun u : ULift.{u} (Fin (n.len.down + 1)) ↦ u.down.val)
              (Option.some.inj h)
            change l.down.val = j.down.val at hjeq
            omega
      · simp only [hx, ↓reduceDIte, Option.some.injEq]
        have hxlt : x.down.val < m.len.down + 1 := x.down.isLt
        have hfl : (f.hom.down (Fin.last n.len.down)).val ≤ m.len.down :=
          Nat.lt_succ_iff.1 (f.hom.down (Fin.last n.len.down)).isLt
        constructor
        · intro _; apply ULift.ext; exact hjlast.symm
        · intro _; omega

def cutLMMap {X Y : LMPlanar.{u}} (f : X ⟶ Y) : cutLMObj X ⟶ cutLMObj Y :=
  ⟨⟨(cutLMFinHom f, cutLMList f),
    ⟨fun j ↦ by
      rcases X with ⟨bX, m⟩
      rcases Y with ⟨bY, n⟩
      cases bX <;> cases bY
      · exact nodup_finRangeIco _ _ _ (Nat.lt_succ_iff.1 (f.hom.down j.down.succ).isLt)
      · exact Bool.noConfusion (f.colorLe.down rfl)
      · exact nodup_finRangeIco _ _ _ (Nat.le_succ_of_le (Nat.lt_succ_iff.1 (f.hom.down j.down.succ).isLt))
      · change List.Nodup (if hl : j.down.val < n.len.down then _ else _)
        split_ifs
        · exact nodup_finRangeIco _ _ _ _
        · exact nodup_finRangeIco _ _ _ _,
     fun j x ↦ cutLMList_mem_iff f j x⟩⟩,
   ⟨fun i j hi hij ↦ by
      rcases X with ⟨bX, m⟩
      rcases Y with ⟨bY, n⟩
      cases bX <;> cases bY
      · simp at hi
      · exact Bool.noConfusion (f.colorLe.down rfl)
      · simp only [decide_eq_true_eq] at hi
        have hmem := (cutLMList_mem_iff f j i).2 hij
        rw [cutLMList, mem_finRangeIco] at hmem
        have hle : (f.hom.down j.down.succ).val ≤ m.len.down :=
          Nat.lt_succ_iff.1 (f.hom.down j.down.succ).isLt
        omega
      · simp only [decide_eq_true_eq] at hi ⊢
        have hmem := (cutLMList_mem_iff f j i).2 hij
        dsimp only [cutLMList] at hmem
        split_ifs at hmem with hj
        · rw [mem_finRangeIco] at hmem
          have hle : (f.hom.down (⟨j.down.val, hj⟩ : Fin n.len.down).succ).val ≤ m.len.down :=
            Nat.lt_succ_iff.1 (f.hom.down (⟨j.down.val, hj⟩ : Fin n.len.down).succ).isLt
          omega
        · have hjlt : j.down.val < n.len.down + 1 := j.down.isLt
          omega,
    fun j hj ↦ by
      rcases X with ⟨bX, m⟩
      rcases Y with ⟨bY, n⟩
      cases bX <;> cases bY
      · simp at hj
      · exact Bool.noConfusion (f.colorLe.down rfl)
      · simp at hj
      · simp only [decide_eq_true_eq] at hj
        have hnotlt : ¬ j.down.val < n.len.down := by omega
        have hfl : (f.hom.down (Fin.last n.len.down)).val ≤ m.len.down :=
          Nat.lt_succ_iff.1 (f.hom.down (Fin.last n.len.down)).isLt
        refine ⟨finRangeIco (m.len.down + 1) (f.hom.down (Fin.last n.len.down)).val m.len.down
          (Nat.le_succ _), ⟨Fin.last m.len.down⟩, ?_, ?_, by simp⟩
        · change cutLMList f j = _
          dsimp only [cutLMList]
          simp only [hnotlt, ↓reduceDIte]
          have h1 := finRangeIco_append.{u} (m.len.down + 1)
            (f.hom.down (Fin.last n.len.down)).val m.len.down (m.len.down + 1)
            hfl (Nat.le_succ _) (le_refl _)
          rw [← h1, finRangeIco_singleton (m.len.down + 1) m.len.down (Nat.lt_succ_self _)]
          rfl
        · intro e he
          have he' : (f.hom.down (Fin.last n.len.down)).val ≤ e.down.val ∧
              e.down.val < m.len.down := (mem_finRangeIco _ e).1 he
          simp only [decide_eq_false_iff_not]
          omega⟩⟩

theorem finRangeIco_flatMap (m n : ℕ) (g : Fin (n + 1) →o Fin (m + 1))
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) (m' : ℕ) (hm : m ≤ m')
    (f : ULift.{u} (Fin n) → List (ULift.{u} (Fin m')))
    (hf : ∀ k : ULift.{u} (Fin n),
      f k = finRangeIco.{u} m' (g k.down.castSucc).val (g k.down.succ).val
        (le_trans (Nat.lt_succ_iff.1 (g k.down.succ).isLt) hm)) :
    (finRangeIco.{u} n a b hb).flatMap f =
      finRangeIco.{u} m' (g ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩).val
        (g ⟨b, Nat.lt_succ_of_le hb⟩).val
        (le_trans (Nat.lt_succ_iff.1 (g ⟨b, Nat.lt_succ_of_le hb⟩).isLt) hm) := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    rw [finRangeIco_self, List.flatMap_nil, finRangeIco_self]
  | succ b ih =>
    by_cases h : a ≤ b
    · have hb' : b ≤ n := Nat.le_of_succ_le hb
      rw [← finRangeIco_append n a b (b + 1) h (Nat.le_succ b) hb,
        List.flatMap_append, ih h hb', finRangeIco_singleton n b hb,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, hf ⟨⟨b, hb⟩⟩]
      exact finRangeIco_append m' _ _ _
        (g.monotone (Fin.mk_le_mk.2 h))
        (g.monotone (Fin.mk_le_mk.2 (Nat.le_succ b)))
        (le_trans (Nat.lt_succ_iff.1 (g ⟨b + 1, Nat.lt_succ_of_le hb⟩).isLt) hm)
    · have ha : a = b + 1 := by omega
      subst ha
      rw [finRangeIco_self, List.flatMap_nil, finRangeIco_self]

theorem finRangeIco_succ_map_castSucc (n a b : ℕ) (hb : b ≤ n) :
    finRangeIco.{u} (n + 1) a b (Nat.le_succ_of_le hb) =
      (finRangeIco.{u} n a b hb).map (fun k ↦ ⟨k.down.castSucc⟩) := by
  refine List.ext_getElem ?_ fun k h1 h2 ↦ ?_
  · simp [length_finRangeIco]
  · apply ULift.ext; apply Fin.ext
    rw [List.getElem_map, getElem_finRangeIco]
    exact (getElem_finRangeIco hb k _).symm

def cutLM : LMPlanar.{u} ⥤ LMObj.{u} where
  obj := cutLMObj
  map := cutLMMap
  map_id X := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext o
      cases o with
      | none =>
        rcases X with ⟨bX, m⟩; cases bX <;> rfl
      | some x =>
        rcases X with ⟨bX, m⟩
        cases bX
        · change cutGap.{u} OrderHom.id x.down = some x
          rw [cutGap_eq_some_iff]; exact ⟨le_refl _, Nat.lt_succ_self _⟩
        · change (if hx : x.down.val < m.len.down then _ else _) = some x
          by_cases hx : x.down.val < m.len.down
          · simp only [hx, ↓reduceDIte]
            have hcg : cutGap.{u} OrderHom.id ⟨x.down.val, hx⟩ = some ⟨⟨x.down.val, hx⟩⟩ := by
              rw [cutGap_eq_some_iff]; exact ⟨le_refl _, Nat.lt_succ_self _⟩
            change (match cutGap.{u} OrderHom.id ⟨x.down.val, hx⟩ with
              | some l => some ⟨⟨l.down.val, Nat.lt_succ_of_lt l.down.isLt⟩⟩
              | none => _) = some x
            rw [hcg]
          · simp only [hx, ↓reduceDIte]; congr 1; apply ULift.ext; apply Fin.ext
            have hxlt : x.down.val < m.len.down + 1 := x.down.isLt
            change m.len.down = x.down.val; omega
    · funext j
      rcases X with ⟨bX, m⟩
      cases bX
      · exact finRangeIco_singleton m.len.down j.down.val j.down.isLt
      · change cutLMList (𝟙 (LMPlanar.mk true m)) j = [j]
        simp only [cutLMList]
        by_cases hj : j.down.val < m.len.down
        · simp only [hj, ↓reduceDIte]
          exact finRangeIco_singleton (m.len.down + 1) j.down.val j.down.isLt
        · simp only [hj, ↓reduceDIte]
          have hjlt : j.down.val < m.len.down + 1 := j.down.isLt
          have hjeq : j.down.val = m.len.down := by omega
          have hsing := finRangeIco_singleton (m.len.down + 1) m.len.down (Nat.lt_succ_self _)
          change finRangeIco.{u} (m.len.down + 1) m.len.down (m.len.down + 1) (le_refl _) = [j]
          rw [hsing]; congr 1
          apply ULift.ext; apply Fin.ext; exact hjeq.symm
  map_comp {X Y Z} f g := by
    have hlist : ∀ j, cutLMList (f ≫ g) j = (cutLMList g j).flatMap (cutLMList f) := by
      intro j
      rcases X with ⟨bX, m⟩
      rcases Y with ⟨bY, n⟩
      rcases Z with ⟨bZ, r⟩
      cases bX <;> cases bY <;> cases bZ
      · exact (finRangeIco_flatMap m.len.down n.len.down f.hom.down
          (g.hom.down j.down.castSucc).val (g.hom.down j.down.succ).val
          (g.hom.down.monotone (Fin.castSucc_le_succ _))
          (Nat.lt_succ_iff.1 (g.hom.down j.down.succ).isLt)
          m.len.down (le_refl _) (cutLMList f) (fun _ ↦ rfl)).symm
      · exact Bool.noConfusion (g.colorLe.down rfl)
      · exact Bool.noConfusion (f.colorLe.down rfl)
      · exact Bool.noConfusion (f.colorLe.down rfl)
      · exact (finRangeIco_flatMap m.len.down n.len.down f.hom.down
          (g.hom.down j.down.castSucc).val (g.hom.down j.down.succ).val
          (g.hom.down.monotone (Fin.castSucc_le_succ _))
          (Nat.lt_succ_iff.1 (g.hom.down j.down.succ).isLt)
          (m.len.down + 1) (Nat.le_succ _) (cutLMList f) (fun _ ↦ rfl)).symm
      · exact Bool.noConfusion (g.colorLe.down rfl)
      · have hflat : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n.len.down),
            (finRangeIco.{u} (n.len.down + 1) a b (Nat.le_succ_of_le hb)).flatMap (cutLMList f) =
              finRangeIco.{u} (m.len.down + 1)
                (f.hom.down ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩).val
                (f.hom.down ⟨b, Nat.lt_succ_of_le hb⟩).val
                (Nat.le_succ_of_le (Nat.lt_succ_iff.1 (f.hom.down ⟨b, Nat.lt_succ_of_le hb⟩).isLt)) := by
          intro a b hab hb
          rw [finRangeIco_succ_map_castSucc n.len.down a b hb, List.flatMap_map]
          exact finRangeIco_flatMap m.len.down n.len.down f.hom.down a b hab hb
            (m.len.down + 1) (Nat.le_succ _) _ fun k ↦ by
              change cutLMList f ⟨k.down.castSucc⟩ = _
              simp only [cutLMList, Fin.val_castSucc, k.down.isLt, dite_true]
        exact (hflat _ _ (g.hom.down.monotone (Fin.castSucc_le_succ _))
          (Nat.lt_succ_iff.1 (g.hom.down j.down.succ).isLt)).symm
      · have hflat : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n.len.down),
            (finRangeIco.{u} (n.len.down + 1) a b (Nat.le_succ_of_le hb)).flatMap (cutLMList f) =
              finRangeIco.{u} (m.len.down + 1)
                (f.hom.down ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩).val
                (f.hom.down ⟨b, Nat.lt_succ_of_le hb⟩).val
                (Nat.le_succ_of_le (Nat.lt_succ_iff.1 (f.hom.down ⟨b, Nat.lt_succ_of_le hb⟩).isLt)) := by
          intro a b hab hb
          rw [finRangeIco_succ_map_castSucc n.len.down a b hb, List.flatMap_map]
          exact finRangeIco_flatMap m.len.down n.len.down f.hom.down a b hab hb
            (m.len.down + 1) (Nat.le_succ _) _ fun k ↦ by
              change cutLMList f ⟨k.down.castSucc⟩ = _
              simp only [cutLMList, Fin.val_castSucc, k.down.isLt, dite_true]
        by_cases hj : j.down.val < r.len.down
        · have hl1 : cutLMList (f ≫ g) j = finRangeIco (m.len.down + 1)
              ((f ≫ g).hom.down (⟨j.down.val, hj⟩ : Fin r.len.down).castSucc).val
              ((f ≫ g).hom.down (⟨j.down.val, hj⟩ : Fin r.len.down).succ).val
              (Nat.le_succ_of_le (Nat.lt_succ_iff.1 ((f ≫ g).hom.down (⟨j.down.val, hj⟩ : Fin r.len.down).succ).isLt)) := by
            simp only [cutLMList, hj, ↓reduceDIte]
          have hl2 : cutLMList g j = finRangeIco (n.len.down + 1)
              (g.hom.down (⟨j.down.val, hj⟩ : Fin r.len.down).castSucc).val
              (g.hom.down (⟨j.down.val, hj⟩ : Fin r.len.down).succ).val
              (Nat.le_succ_of_le (Nat.lt_succ_iff.1 (g.hom.down (⟨j.down.val, hj⟩ : Fin r.len.down).succ).isLt)) := by
            simp only [cutLMList, hj, ↓reduceDIte]
          rw [hl1, hl2]
          exact (hflat _ _ (g.hom.down.monotone (Fin.castSucc_le_succ _))
            (Nat.lt_succ_iff.1 (g.hom.down (⟨j.down.val, hj⟩ : Fin r.len.down).succ).isLt)).symm
        · have hl1 : cutLMList (f ≫ g) j = finRangeIco (m.len.down + 1)
              ((f ≫ g).hom.down (Fin.last r.len.down)).val (m.len.down + 1) (le_refl _) := by
            simp only [cutLMList, hj, ↓reduceDIte]
          have hl2 : cutLMList g j = finRangeIco (n.len.down + 1)
              (g.hom.down (Fin.last r.len.down)).val (n.len.down + 1) (le_refl _) := by
            simp only [cutLMList, hj, ↓reduceDIte]
          rw [hl1, hl2]
          have hgl : (g.hom.down (Fin.last r.len.down)).val ≤ n.len.down :=
            Nat.lt_succ_iff.1 (g.hom.down (Fin.last r.len.down)).isLt
          rw [← finRangeIco_append (n.len.down + 1) (g.hom.down (Fin.last r.len.down)).val
              n.len.down (n.len.down + 1) hgl (Nat.le_succ _) (le_refl _),
            List.flatMap_append, hflat _ _ hgl (le_refl _),
            finRangeIco_singleton (n.len.down + 1) n.len.down (Nat.lt_succ_self _),
            List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hlast : cutLMList f ⟨⟨n.len.down, Nat.lt_succ_self _⟩⟩ =
              finRangeIco (m.len.down + 1) (f.hom.down (Fin.last n.len.down)).val
                (m.len.down + 1) (le_refl _) := by
            simp only [cutLMList, lt_irrefl n.len.down, ↓reduceDIte]
          rw [hlast]
          exact (finRangeIco_append (m.len.down + 1)
            (f.hom.down (g.hom.down (Fin.last r.len.down))).val
            (f.hom.down (Fin.last n.len.down)).val
            (m.len.down + 1)
            (f.hom.down.monotone (Fin.le_last _))
            (Nat.le_succ_of_le (Nat.lt_succ_iff.1 (f.hom.down (Fin.last n.len.down)).isLt))
            (le_refl _)).symm
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext o
      cases o with
      | none =>
        change (cutLMFinHom (f ≫ g)).toFun none = (cutLMFinHom g).toFun ((cutLMFinHom f).toFun none)
        rw [(cutLMFinHom (f ≫ g)).map_point, (cutLMFinHom f).map_point, (cutLMFinHom g).map_point]
      | some x =>
        apply Option.ext; intro j
        change (cutLMFinHom (f ≫ g)).toFun (some x) = some j ↔
          (cutLMFinHom g).toFun ((cutLMFinHom f).toFun (some x)) = some j
        rw [← cutLMList_mem_iff (f ≫ g) j x, hlist j, List.mem_flatMap]
        constructor
        · rintro ⟨y, hy, hxy⟩
          rw [cutLMList_mem_iff] at hy hxy
          rw [hxy, hy]
        · intro h
          cases hfx : (cutLMFinHom f).toFun (some x) with
          | none =>
            rw [hfx, (cutLMFinHom g).map_point] at h; cases h
          | some y =>
            rw [hfx] at h
            exact ⟨y, (cutLMList_mem_iff g j y).2 h, (cutLMList_mem_iff f y x).2 hfx⟩
    · funext j; exact hlist j

abbrev cutTrue : DeltaOp.{u} ⥤ LMObj.{u} := inclTrue ⋙ cutLM

abbrev cutFalse : DeltaOp.{u} ⥤ LMObj.{u} := inclFalse ⋙ cutLM

abbrev cutDropMod : cutTrue.{u} ⟶ cutFalse.{u} :=
  CategoryTheory.Functor.whiskerRight dropModNat cutLM

/-- The category `PoOp` = `Poᵒᵖ` of HA Notation 4.7.1.14. -/
structure PoOp : Type u where
  simplex : DeltaOp.{u}
  lo : Fin (simplex.len.down + 1)
  hi : Fin (simplex.len.down + 1)
  le : lo ≤ hi
  deriving DecidableEq

noncomputable instance : SmallCategory PoOp.{u} where
  Hom X Y := { α : X.simplex ⟶ Y.simplex // X.lo ≤ α.down Y.lo ∧ α.down Y.hi ≤ X.hi }
  id X := ⟨𝟙 X.simplex, le_refl _, le_refl _⟩
  comp f g := ⟨f.1 ≫ g.1,
    le_trans f.2.1 (f.1.down.monotone g.2.1),
    le_trans (f.1.down.monotone g.2.2) f.2.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The category `Po0Op` = `(Po⁰)ᵒᵖ` of degenerate intervals `([n], i, i)`. -/
structure Po0Op : Type u where
  simplex : DeltaOp.{u}
  pt : Fin (simplex.len.down + 1)
  deriving DecidableEq

noncomputable instance : SmallCategory Po0Op.{u} where
  Hom X Y := { α : X.simplex ⟶ Y.simplex // α.down Y.pt = X.pt }
  id X := ⟨𝟙 X.simplex, rfl⟩
  comp f g := ⟨f.1 ≫ g.1, by
    change f.1.down (g.1.down _) = _
    rw [g.2, f.2]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def πPo : PoOp.{u} ⥤ DeltaOp.{u} where
  obj X := X.simplex
  map f := f.1

def πPo0 : Po0Op.{u} ⥤ DeltaOp.{u} where
  obj X := X.simplex
  map f := f.1

def inclPo0 : Po0Op.{u} ⥤ PoOp.{u} where
  obj X := ⟨X.simplex, X.pt, X.pt, le_refl _⟩
  map f := ⟨f.1, le_of_eq f.2.symm, le_of_eq f.2⟩

def jPo : PoOp.{u} ⥤ DeltaOp.{u} where
  obj X := deltaObj (X.hi.val - X.lo.val)
  map {X Y} f := ⟨{
    toFun := fun t ↦ ⟨(f.1.down ⟨Y.lo.val + t.val, by
        have ht : t.val ≤ Y.hi.val - Y.lo.val := Nat.lt_succ_iff.1 t.isLt
        have hhi : Y.hi.val ≤ Y.simplex.len.down := Nat.lt_succ_iff.1 Y.hi.isLt
        have hle : Y.lo.val ≤ Y.hi.val := Y.le
        omega⟩).val - X.lo.val, by
      have ht : t.val ≤ Y.hi.val - Y.lo.val := Nat.lt_succ_iff.1 t.isLt
      have hhi : Y.hi.val ≤ Y.simplex.len.down := Nat.lt_succ_iff.1 Y.hi.isLt
      have hle : Y.lo.val ≤ Y.hi.val := Y.le
      have h1 : (⟨Y.lo.val + t.val, by omega⟩ : Fin (Y.simplex.len.down + 1)) ≤ Y.hi := by
        show Y.lo.val + t.val ≤ Y.hi.val
        omega
      have h2 : (f.1.down ⟨Y.lo.val + t.val, by omega⟩).val ≤ X.hi.val :=
        le_trans (f.1.down.monotone h1) f.2.2
      have h3 : X.lo.val ≤ X.hi.val := X.le
      dsimp only [deltaObj]
      omega⟩
    monotone' := fun a b hab ↦ by
      apply Fin.mk_le_mk.2
      apply Nat.sub_le_sub_right
      exact f.1.down.monotone (Fin.mk_le_mk.2 (Nat.add_le_add_left hab Y.lo.val)) }⟩
  map_id X := by
    cases X with | mk n lo hi le =>
    change DeltaOpHom.mk _ = DeltaOpHom.mk _
    congr 1; ext t
    change (lo.val + t.val) - lo.val = t.val
    omega
  map_comp {X Y Z} f g := by
    change DeltaOpHom.mk _ = DeltaOpHom.mk _
    congr 1; ext t
    have ht : t.val ≤ Z.hi.val - Z.lo.val := Nat.lt_succ_iff.1 t.isLt
    have hhi : Z.hi.val ≤ Z.simplex.len.down := Nat.lt_succ_iff.1 Z.hi.isLt
    have hle : Z.lo.val ≤ Z.hi.val := Z.le
    have hge : Y.lo.val ≤ (g.1.down ⟨Z.lo.val + t.val, by omega⟩).val :=
      le_trans g.2.1 (g.1.down.monotone (Fin.mk_le_mk.2 (Nat.le_add_right _ _)))
    change (f.1.down (g.1.down ⟨Z.lo.val + t.val, by omega⟩)).val - X.lo.val =
      (f.1.down ⟨Y.lo.val + ((g.1.down ⟨Z.lo.val + t.val, by omega⟩).val - Y.lo.val), _⟩).val - X.lo.val
    congr 1; congr 1; congr 1; apply Fin.ext; dsimp; omega

def sPo : DeltaOp.{u} ⥤ PoOp.{u} where
  obj n := ⟨n, ⟨0, Nat.zero_lt_succ _⟩, Fin.last n.len.down, Fin.zero_le _⟩
  map f := ⟨f, Fin.zero_le _, Fin.le_last _⟩

abbrev jPo0 : Po0Op.{u} ⥤ DeltaOp.{u} := inclPo0 ⋙ jPo

theorem jPo0_obj (X : Po0Op.{u}) : jPo0.obj X = deltaObj 0 := by
  dsimp [jPo0, inclPo0, jPo]
  rw [Nat.sub_self]

theorem inclPo0_comp_πPo : inclPo0.{u} ⋙ πPo = πPo0 := rfl

def poCartObj {m : DeltaOp.{u}} (Y : PoOp.{u}) (α : m ⟶ Y.simplex) : PoOp.{u} :=
  ⟨m, α.down Y.lo, α.down Y.hi, α.down.monotone Y.le⟩

def poCartLift {m : DeltaOp.{u}} (Y : PoOp.{u}) (α : m ⟶ Y.simplex) : poCartObj Y α ⟶ Y :=
  ⟨α, le_refl _, le_refl _⟩

theorem poCartLift_isStronglyCartesian {m : DeltaOp.{u}} (Y : PoOp.{u}) (α : m ⟶ Y.simplex) :
    πPo.IsStronglyCartesian α (poCartLift Y α) where
  toIsHomLift := .map (poCartLift Y α)
  universal_property' := by
    intro Z β ψ hψ
    have heq : β ≫ α = ψ.1 := @IsHomLift.eq_of_isHomLift _ _ _ _ πPo Z Y (β ≫ α) ψ hψ
    let χ : Z ⟶ poCartObj Y α := ⟨β, by
      have h1 := ψ.2.1; have h2 := ψ.2.2
      rw [← heq] at h1 h2
      exact ⟨h1, h2⟩⟩
    refine ⟨χ, ⟨.map χ, Subtype.ext heq⟩, fun δ hδ ↦ Subtype.ext
      (@IsHomLift.eq_of_isHomLift _ _ _ _ πPo Z (poCartObj Y α) β δ hδ.1).symm⟩

theorem isFibered_πPo : πPo.{u}.IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun Y _ α ↦
    ⟨poCartObj Y α, poCartLift Y α, poCartLift_isStronglyCartesian Y α⟩

theorem isCartesianFibration_nerveMap_πPo :
    HigherToposTheory.IsCartesianFibration (nerveMap πPo.{u}) :=
  (HigherToposTheory.isCartesianFibration_nerveMap_iff_isFibered πPo).2 isFibered_πPo

def po0CartObj {m : DeltaOp.{u}} (Y : Po0Op.{u}) (α : m ⟶ Y.simplex) : Po0Op.{u} :=
  ⟨m, α.down Y.pt⟩

def po0CartLift {m : DeltaOp.{u}} (Y : Po0Op.{u}) (α : m ⟶ Y.simplex) : po0CartObj Y α ⟶ Y :=
  ⟨α, rfl⟩

theorem po0CartLift_isStronglyCartesian {m : DeltaOp.{u}} (Y : Po0Op.{u}) (α : m ⟶ Y.simplex) :
    πPo0.IsStronglyCartesian α (po0CartLift Y α) where
  toIsHomLift := .map (po0CartLift Y α)
  universal_property' := by
    intro Z β ψ hψ
    have heq : β ≫ α = ψ.1 := @IsHomLift.eq_of_isHomLift _ _ _ _ πPo0 Z Y (β ≫ α) ψ hψ
    let χ : Z ⟶ po0CartObj Y α := ⟨β, by
      have h1 := ψ.2; rw [← heq] at h1; exact h1⟩
    refine ⟨χ, ⟨.map χ, Subtype.ext heq⟩, fun δ hδ ↦ Subtype.ext
      (@IsHomLift.eq_of_isHomLift _ _ _ _ πPo0 Z (po0CartObj Y α) β δ hδ.1).symm⟩

theorem isFibered_πPo0 : πPo0.{u}.IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun Y _ α ↦
    ⟨po0CartObj Y α, po0CartLift Y α, po0CartLift_isStronglyCartesian Y α⟩

theorem isCartesianFibration_nerveMap_πPo0 :
    HigherToposTheory.IsCartesianFibration (nerveMap πPo0.{u}) :=
  (HigherToposTheory.isCartesianFibration_nerveMap_iff_isFibered πPo0).2 isFibered_πPo0

def poFiberHom (n : DeltaOp.{u}) {i i' j' j : Fin (n.len.down + 1)}
    (hi : i ≤ i') (hij' : i' ≤ j') (hj : j' ≤ j) :
    (⟨n, i, j, le_trans hi (le_trans hij' hj)⟩ : PoOp.{u}) ⟶ ⟨n, i', j', hij'⟩ :=
  ⟨𝟙 n, hi, hj⟩

end PlanarStrings

end

end HigherAlgebra.BarrBeck
