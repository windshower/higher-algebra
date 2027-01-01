module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.Defs
public import HigherAlgebra.Monoidal.RelativeTensorFunctor.SiftedDiagonal
public import HigherAlgebra.Monoidal.RelativeTensorFunctor.TensSuccModel
public import HigherAlgebra.Nerve.CostructuredArrowCones

/-!
# Comma functor `phiFunctor` for fiber-1 objects of `Tens^⊗_≻`

Constructs the explicit functor `phiFunctor Y hY : (MCoords Y hY → AsSmall SimplexCategoryᵒᵖ) ⥤ CostructuredArrow tensTwoIncl Y`
for every object `Y` in the fiber over `1` (`Tens^⊗_[1]`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open HigherAlgebra.Nerve (objectsOf)
open scoped Simplicial

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

variable {Tens : Type u} [SmallCategory Tens]
  {eObj : Tens ≃ TensObj.{u}}
  {eHom : ∀ x y : Tens, (x ⟶ y) ≃ TensHom (eObj x) (eObj y)}
  {hid : ∀ x : Tens, (eHom x x (𝟙 x)).1 = ((𝟙 (eObj x).1, fun a b ↦ a = b), 𝟙 ⦋(eObj x).2.1⦌)}
  {hcomp : ∀ {x y z : Tens} (f : x ⟶ y) (g : y ⟶ z),
    (eHom x z (f ≫ g)).1 =
      (((eHom x y f).1.1.1 ≫ (eHom y z g).1.1.1,
        fun a b ↦ ∃ p q, (eHom x y f).1.1.1.toFun (some a) = some p ∧
          (eHom x y f).1.1.1.toFun (some b) = some q ∧
          (eHom y z g).1.1.2 p q ∧ (p = q → (eHom x y f).1.1.2 a b)),
       (eHom y z g).1.2 ≫ (eHom x y f).1.2)}



abbrev TensTwoCat :=
  (objectsOf (tensZeroObjProp Tens eObj eHom hid hcomp)).FullSubcategory

abbrev tensTwoIncl :
    TensTwoCat (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) ⥤
      TensSuccCat Tens eObj eHom hid hcomp :=
  (objectsOf (tensZeroObjProp Tens eObj eHom hid hcomp)).ι

def yC₁ (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) : Fin 2 :=
  Fin.cast (by have h := Y.deg_nat; simp [hY] at h; omega) ((eObj Y.obj).2.2.1.1 j)

def yC₂ (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) : Fin 2 :=
  Fin.cast (by have h := Y.deg_nat; simp [hY] at h; omega) ((eObj Y.obj).2.2.1.2 j)

theorem yC_le (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) : yC₁ Y hY j ≤ yC₂ Y hY j :=
  Fin.le_def.2 (Fin.le_def.1 ((eObj Y.obj).2.2.2 j).1)

abbrev MCoords (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩) : Type u :=
  { j : ULift.{u} (Fin (eObj Y.obj).1.arity) // yC₁ Y hY j ≠ yC₂ Y hY j }

instance (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩) :
    Finite (MCoords Y hY) := Subtype.finite

def blockLen (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) (j : Fin (eObj Y.obj).1.arity) : ℕ :=
  if h : yC₁ Y hY ⟨j⟩ ≠ yC₂ Y hY ⟨j⟩ then
    (AsSmall.down.obj (q ⟨⟨j⟩, h⟩)).unop.len + 2
  else 1

def blockC₁ (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) (j : Fin (eObj Y.obj).1.arity)
    (t : Fin (blockLen Y hY q j)) : Fin 3 :=
  if _ : yC₁ Y hY ⟨j⟩ ≠ yC₂ Y hY ⟨j⟩ then
    if t.val = 0 then 0 else 1
  else d1Map.toOrderHom (yC₁ Y hY ⟨j⟩)

def blockC₂ (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) (j : Fin (eObj Y.obj).1.arity)
    (t : Fin (blockLen Y hY q j)) : Fin 3 :=
  if h : yC₁ Y hY ⟨j⟩ ≠ yC₂ Y hY ⟨j⟩ then
    if t.val = (AsSmall.down.obj (q ⟨⟨j⟩, h⟩)).unop.len + 1 then 2 else 1
  else d1Map.toOrderHom (yC₂ Y hY ⟨j⟩)

theorem blockC_valid (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) (j : Fin (eObj Y.obj).1.arity)
    (t : Fin (blockLen Y hY q j)) :
    blockC₁ Y hY q j t ≤ blockC₂ Y hY q j t ∧
      (blockC₂ Y hY q j t).val ≤ (blockC₁ Y hY q j t).val + 1 := by
  dsimp only [blockC₁, blockC₂]
  split_ifs with h h0 h1 h2
  · omega
  · decide
  · decide
  · decide
  · have hEq : yC₁ Y hY ⟨j⟩ = yC₂ Y hY ⟨j⟩ := Classical.not_not.1 h
    rw [hEq]
    exact ⟨le_rfl, Nat.le_succ _⟩

abbrev phiObjTens (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) : TensObj.{u} :=
  ⟨FinitePointed.obj (∑ j : Fin (eObj Y.obj).1.arity, blockLen Y hY q j), 2,
    ⟨(fun i ↦ blockC₁ Y hY q (finSigmaFinEquiv.symm i.down).1 (finSigmaFinEquiv.symm i.down).2,
      fun i ↦ blockC₂ Y hY q (finSigmaFinEquiv.symm i.down).1 (finSigmaFinEquiv.symm i.down).2),
     fun _ ↦ blockC_valid Y hY q _ _⟩⟩

def phiObj (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :
    TensTwoCat (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) :=
  ⟨⟨eObj.symm (phiObjTens Y hY q), ⟨0⟩, by
    have hk : (eObj (eObj.symm (phiObjTens Y hY q))).2.1 = 2 :=
      congrArg (fun t ↦ t.2.1) (eObj.apply_symm_apply _)
    exact congrArg (fun m ↦ AsSmall.up.obj (op ⦋m⦌)) hk⟩, rfl⟩

def tensHomCastLeft {x x' y : TensObj.{u}} (hx : x = x') (f : TensHom x' y) : TensHom x y :=
  hx ▸ f

def tensHomCastBoth {x x' y y' : TensObj.{u}} (hx : x = x') (hy : y = y')
    (f : TensHom x' y') : TensHom x y :=
  hx ▸ hy ▸ f

theorem tensHomCastBoth_lam {x x' y y' : TensObj.{u}} (hx : x = x') (hy : y = y')
    (f : TensHom x' y') :
    AsSmall.up.map (tensHomCastBoth hx hy f).1.2.op ≫
      eqToHom (congrArg (fun t : TensObj.{u} ↦ AsSmall.up.obj (op ⦋t.2.1⦌)) hy) =
    eqToHom (congrArg (fun t : TensObj.{u} ↦ AsSmall.up.obj (op ⦋t.2.1⦌)) hx) ≫
      AsSmall.up.map f.1.2.op := by
  subst hx hy
  simp [tensHomCastBoth]

/-- The active structure morphism `phiObj Y hY q ⟶ Y`. -/
theorem eqToHom_comp_d1Map_toOrderHom {m : ℕ} (h : m = 1) (z : Fin (m + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h) ≫ d1Map).toOrderHom) z =
      d1Map.toOrderHom (Fin.cast (by rw [h]) z) := by
  subst h; rfl

theorem up_map_eqToHom_d1Map {m : ℕ} (h : m = 1) :
    AsSmall.up.map (eqToHom (congrArg SimplexCategory.mk h) ≫ d1Map).op =
      AsSmall.up.map d1Map.op ≫
        eqToHom (congrArg (fun k : ℕ ↦ AsSmall.up.obj (op ⦋k⦌)) h.symm) := by
  subst h; simp

def phiHomTens (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :
    TensHom (phiObjTens Y hY q) (eObj Y.obj) := by
  let x := phiObjTens Y hY q
  let y := eObj Y.obj
  have hyk : y.2.1 = 1 := by have := Y.deg_nat; simp [hY] at this; exact this
  let α : x.1 ⟶ y.1 :=
    ⟨fun a ↦ a.map fun k ↦ ⟨(finSigmaFinEquiv.symm k.down).1⟩, rfl⟩
  let le : ULift.{u} (Fin x.1.arity) → ULift.{u} (Fin x.1.arity) → Prop :=
    fun a b ↦ (finSigmaFinEquiv.symm a.down).1 = (finSigmaFinEquiv.symm b.down).1 ∧
      (finSigmaFinEquiv.symm a.down).2.val ≤ (finSigmaFinEquiv.symm b.down).2.val
  let lam : (⦋y.2.1⦌ : SimplexCategory) ⟶ ⦋x.2.1⦌ :=
    eqToHom (congrArg SimplexCategory.mk hyk) ≫ d1Map
  refine ⟨((α, le), lam), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b ⟨h1, _⟩
      exact ⟨⟨(finSigmaFinEquiv.symm a.down).1⟩, rfl, by simp [α, h1]⟩
    · intro a j _; exact ⟨rfl, le_rfl⟩
    · intro a b c ⟨h1, h2⟩ ⟨h3, h4⟩; exact ⟨h1.trans h3, le_trans h2 h4⟩
    · intro a b ⟨h1, h2⟩ ⟨_, h4⟩
      apply ULift.ext; apply finSigmaFinEquiv.symm.injective
      rcases ha : finSigmaFinEquiv.symm a.down with ⟨ja, ta⟩
      rcases hb : finSigmaFinEquiv.symm b.down with ⟨jb, tb⟩
      rw [ha, hb] at h1 h2 h4
      dsimp only at h1 h2 h4
      subst h1
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (le_antisymm h2 h4)))
    · intro a b j ha hb
      have h1 : (finSigmaFinEquiv.symm a.down).1 = (finSigmaFinEquiv.symm b.down).1 := by
        have ha' : (finSigmaFinEquiv.symm a.down).1 = j.down :=
          congrArg ULift.down (Option.some.inj ha)
        have hb' : (finSigmaFinEquiv.symm b.down).1 = j.down :=
          congrArg ULift.down (Option.some.inj hb)
        exact ha'.trans hb'.symm
      rcases le_total (finSigmaFinEquiv.symm a.down).2.val (finSigmaFinEquiv.symm b.down).2.val with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1.symm, h⟩
  · intro j
    have hlam : ∀ z : Fin (y.2.1 + 1),
        lam.toOrderHom z = d1Map.toOrderHom (Fin.cast (by rw [hyk]) z) :=
      eqToHom_comp_d1Map_toOrderHom hyk
    have hne : ∃ i, α.toFun (some i) = some j := by
      have hpos : 0 < blockLen Y hY q j.down := by dsimp only [blockLen]; split_ifs <;> omega
      exact ⟨⟨finSigmaFinEquiv ⟨j.down, ⟨0, hpos⟩⟩⟩, by simp [α]; cases j; rfl⟩
    refine ⟨fun hemp ↦ let ⟨i, hi⟩ := hne; (hemp i hi).elim, ?_, ?_, ?_⟩
    · intro i₀ hi₀ hmin
      rcases hi₀_eq : finSigmaFinEquiv.symm i₀.down with ⟨j₀, t₀⟩
      have hj0 : j₀ = j.down := by
        have h := congrArg ULift.down (Option.some.inj hi₀)
        dsimp only [α] at h
        rw [hi₀_eq] at h; exact h
      rcases hj0 with rfl
      have hpos : 0 < blockLen Y hY q j.down := by dsimp only [blockLen]; split_ifs <;> omega
      let iMin : ULift.{u} (Fin x.1.arity) := ⟨finSigmaFinEquiv ⟨j.down, ⟨0, hpos⟩⟩⟩
      have hle0 := (hmin iMin (by simp [α, iMin]; cases j; rfl)).2
      rw [hi₀_eq] at hle0
      dsimp only [iMin] at hle0
      rw [Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q))] at hle0
      have ht0 : t₀.val = 0 := Nat.eq_zero_of_le_zero hle0
      rw [hlam]
      change d1Map.toOrderHom (yC₁ Y hY j) =
        blockC₁ Y hY q (finSigmaFinEquiv.symm i₀.down).1 (finSigmaFinEquiv.symm i₀.down).2
      rw [hi₀_eq]; dsimp only [blockC₁]
      by_cases hm : yC₁ Y hY ⟨j.down⟩ ≠ yC₂ Y hY ⟨j.down⟩
      · rw [dite_eq_left hm, ite_eq_left ht0]
        have h0 : yC₁ Y hY j = 0 := by
          have := yC_le Y hY j
          have hm' : yC₁ Y hY j ≠ yC₂ Y hY j := by cases j; exact hm
          generalize ha : yC₁ Y hY j = a at hm' this
          generalize hb : yC₂ Y hY j = b at hm' this
          fin_cases a <;> fin_cases b <;> simp_all
        rw [h0]; rfl
      · rw [dite_eq_right hm]
    · intro i₁ hi₁ hmax
      rcases hi₁_eq : finSigmaFinEquiv.symm i₁.down with ⟨j₁, t₁⟩
      have hj1 : j₁ = j.down := by
        have h := congrArg ULift.down (Option.some.inj hi₁)
        dsimp only [α] at h
        rw [hi₁_eq] at h; exact h
      rcases hj1 with rfl
      have hpos : 0 < blockLen Y hY q j.down := by dsimp only [blockLen]; split_ifs <;> omega
      let iMax : ULift.{u} (Fin x.1.arity) :=
        ⟨finSigmaFinEquiv ⟨j.down, ⟨blockLen Y hY q j.down - 1, by omega⟩⟩⟩
      have hle1 := (hmax iMax (by simp [α, iMax]; cases j; rfl)).2
      rw [hi₁_eq] at hle1
      dsimp only [iMax] at hle1
      rw [Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q))] at hle1
      have ht1 : t₁.val = blockLen Y hY q j.down - 1 := by
        have hlt := t₁.isLt; dsimp only at hle1; omega
      rw [hlam]
      change d1Map.toOrderHom (yC₂ Y hY j) =
        blockC₂ Y hY q (finSigmaFinEquiv.symm i₁.down).1 (finSigmaFinEquiv.symm i₁.down).2
      rw [hi₁_eq]; dsimp only [blockC₂]
      by_cases hm : yC₁ Y hY ⟨j.down⟩ ≠ yC₂ Y hY ⟨j.down⟩
      · have htop : t₁.val = (AsSmall.down.obj (q ⟨⟨j.down⟩, hm⟩)).unop.len + 1 := by
          rw [ht1]; simp [blockLen, hm]
        rw [dite_eq_left hm, ite_eq_left htop]
        have h1 : yC₂ Y hY j = 1 := by
          have := yC_le Y hY j
          have hm' : yC₁ Y hY j ≠ yC₂ Y hY j := by cases j; exact hm
          generalize ha : yC₁ Y hY j = a at hm' this
          generalize hb : yC₂ Y hY j = b at hm' this
          fin_cases a <;> fin_cases b <;> simp_all
        rw [h1]; rfl
      · rw [dite_eq_right hm]
    · intro i i' hi hi' hle hne' _
      rcases ha : finSigmaFinEquiv.symm i.down with ⟨ja, ta⟩
      rcases hb : finSigmaFinEquiv.symm i'.down with ⟨jb, tb⟩
      have hj : ja = j.down := by
        have h := congrArg ULift.down (Option.some.inj hi)
        dsimp only [α] at h
        rw [ha] at h; exact h
      have hj' : jb = j.down := by
        have h := congrArg ULift.down (Option.some.inj hi')
        dsimp only [α] at h
        rw [hb] at h; exact h
      rcases hj with rfl; rcases hj' with rfl
      have hlt : ta.val < tb.val := by
        have hle' : ta.val ≤ tb.val := by have := hle.2; rw [ha, hb] at this; exact this
        refine lt_of_le_of_ne hle' fun heq ↦ hne' ?_
        apply ULift.ext; apply finSigmaFinEquiv.symm.injective
        rw [ha, hb]; exact Sigma.ext rfl (heq_of_eq (Fin.ext heq))
      have hm : yC₁ Y hY ⟨j.down⟩ ≠ yC₂ Y hY ⟨j.down⟩ := by
        intro hEq
        have h1 : blockLen Y hY q j.down = 1 := by simp [blockLen, hEq]
        have htb : tb.val < 1 := Nat.lt_of_lt_of_eq tb.isLt h1
        omega
      change blockC₂ Y hY q (finSigmaFinEquiv.symm i.down).1 (finSigmaFinEquiv.symm i.down).2 =
        blockC₁ Y hY q (finSigmaFinEquiv.symm i'.down).1 (finSigmaFinEquiv.symm i'.down).2
      rw [ha, hb]; dsimp only [blockC₂, blockC₁]
      rw [dite_eq_left hm, dite_eq_left hm]
      have hnotLast : ta.val ≠ (AsSmall.down.obj (q ⟨⟨j.down⟩, hm⟩)).unop.len + 1 := by
        have h1 : blockLen Y hY q j.down = (AsSmall.down.obj (q ⟨⟨j.down⟩, hm⟩)).unop.len + 2 := by
          simp [blockLen, hm]
        have htb := Nat.lt_of_lt_of_eq tb.isLt h1; omega
      have hnotZero : tb.val ≠ 0 := by omega
      rw [ite_eq_right hnotLast, ite_eq_right hnotZero]

def phiHom (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :
    (phiObj Y hY q).obj ⟶ Y :=
  let h0 : eObj (phiObj Y hY q).obj.obj = phiObjTens Y hY q := eObj.apply_symm_apply _
  let t := tensHomCastLeft h0 (phiHomTens Y hY q)
  ⟨((eHom _ _).symm t, homOfLE (by rw [hY]; exact Fin.zero_le 1)), by
    have hdegQ : AsSmall.up.obj (op ⦋(eObj (phiObj Y hY q).obj.obj).2.1⦌) =
        delta1ToDeltaOp.obj (phiObj Y hY q).obj.fiber := (phiObj Y hY q).obj.deg
    have hdegY' : AsSmall.up.obj (op ⦋(eObj Y.obj).2.1⦌) = delta1ToDeltaOp.obj Y.fiber := Y.deg
    change AsSmall.up.map ((eHom _ _ ((eHom _ _).symm t)).1.2).op ≫ eqToHom hdegY' =
      eqToHom hdegQ ≫ delta1ToDeltaOp.map _
    rw [Equiv.apply_symm_apply]
    have h1 := tensHomCastBoth_lam h0 rfl (phiHomTens Y hY q)
    simp only [eqToHom_refl, Category.comp_id] at h1
    have hdegY : (eObj Y.obj).2.1 = 1 := by have := Y.deg_nat; simp [hY] at this; exact this
    have hcast : AsSmall.up.map t.1.2.op =
        eqToHom (congrArg (fun z : TensObj.{u} ↦ AsSmall.up.obj (op ⦋z.2.1⦌)) h0) ≫
          AsSmall.up.map (phiHomTens Y hY q).1.2.op := h1
    rw [hcast, Category.assoc]
    change eqToHom _ ≫ AsSmall.up.map (eqToHom (congrArg SimplexCategory.mk hdegY) ≫ d1Map).op ≫
      eqToHom hdegY' = _
    rw [up_map_eqToHom_d1Map hdegY, Category.assoc, eqToHom_trans]
    have hfin : (phiObj Y hY q).obj.fiber.down = 0 := rfl
    have hfin1 : Y.fiber.down ≠ 0 := by rw [hY]; decide
    have hd : delta1ToDeltaOp.map (homOfLE (by rw [hY]; exact Fin.zero_le 1) :
        (phiObj Y hY q).obj.fiber ⟶ Y.fiber) =
        eqToHom (by simp [delta1ToDeltaOp, hfin]) ≫ AsSmall.up.map d1Map.op ≫
          eqToHom (by simp [delta1ToDeltaOp, hfin1]) := by
      simp [delta1ToDeltaOp, hfin, hfin1]
    rw [hd, ← Category.assoc (eqToHom hdegQ), eqToHom_trans]⟩

def phiMapIdx (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    {q q' : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ} (θ : q ⟶ q')
    (j : Fin (eObj Y.obj).1.arity) (t : Fin (blockLen Y hY q j)) :
    Fin (blockLen Y hY q' j) :=
  if h : yC₁ Y hY ⟨j⟩ ≠ yC₂ Y hY ⟨j⟩ then
    Fin.cast (by simp [blockLen, h])
      (cutMap (AsSmall.down.map (θ ⟨⟨j⟩, h⟩)).unop
        (Fin.cast (by simp [blockLen, h]) t))
  else ⟨0, by simp [blockLen, h]⟩

private theorem phiMapIdx_mono (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    {q q' : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ} (θ : q ⟶ q')
    {j : Fin (eObj Y.obj).1.arity} {t₁ t₂ : Fin (blockLen Y hY q j)}
    (hle : t₁.val ≤ t₂.val) :
    (phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) Y hY θ j t₁).val ≤
      (phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) Y hY θ j t₂).val := by
  dsimp only [phiMapIdx]
  split_ifs with hm
  · exact Fin.le_def.1 (cutMap_mono _ (Fin.le_def.2 (by simpa using hle)))
  · exact le_rfl

private theorem phiMapIdx_id (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ)
    (j : Fin (eObj Y.obj).1.arity) (t : Fin (blockLen Y hY q j)) :
    phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) Y hY (𝟙 q) j t = t := by
  ext; dsimp only [phiMapIdx]; split_ifs with hm
  · change (cutMap (𝟙 _) (Fin.cast _ t)).val = t.val
    rw [cutMap_id]; rfl
  · have := t.isLt; simp only [blockLen, hm, ↓reduceDIte] at this; dsimp; omega

private theorem phiMapIdx_comp (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    {q₁ q₂ q₃ : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ} (θ₁ : q₁ ⟶ q₂) (θ₂ : q₂ ⟶ q₃)
    (j : Fin (eObj Y.obj).1.arity) (t : Fin (blockLen Y hY q₁ j)) :
    phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) Y hY (θ₁ ≫ θ₂) j t =
      phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) Y hY θ₂ j
        (phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) Y hY θ₁ j t) := by
  ext; dsimp only [phiMapIdx]; split_ifs with hm
  · change (cutMap ((AsSmall.down.map (θ₂ ⟨⟨j⟩, hm⟩)).unop ≫ (AsSmall.down.map (θ₁ ⟨⟨j⟩, hm⟩)).unop)
      (Fin.cast _ t)).val =
      (cutMap (AsSmall.down.map (θ₂ ⟨⟨j⟩, hm⟩)).unop
        (cutMap (AsSmall.down.map (θ₁ ⟨⟨j⟩, hm⟩)).unop (Fin.cast _ t))).val
    rw [cutMap_comp]
  · rfl

def phiMapTens (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    {q q' : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ} (θ : q ⟶ q') :
    TensHom (phiObjTens Y hY q) (phiObjTens Y hY q') := by
  let x := phiObjTens Y hY q
  let y := phiObjTens Y hY q'
  let mapIdx := phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) Y hY θ
  let α : x.1 ⟶ y.1 :=
    ⟨fun a ↦ a.map fun k ↦
      let p := finSigmaFinEquiv.symm k.down
      ⟨finSigmaFinEquiv ⟨p.1, mapIdx p.1 p.2⟩⟩, rfl⟩
  let le : ULift.{u} (Fin x.1.arity) → ULift.{u} (Fin x.1.arity) → Prop :=
    fun a b ↦ α.toFun (some a) = α.toFun (some b) ∧
      (finSigmaFinEquiv.symm a.down).2.val ≤ (finSigmaFinEquiv.symm b.down).2.val
  refine ⟨((α, le), 𝟙 ⦋2⦌), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b ⟨h1, _⟩
      exact ⟨⟨finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm a.down).1,
        mapIdx (finSigmaFinEquiv.symm a.down).1 (finSigmaFinEquiv.symm a.down).2⟩⟩, rfl, h1.symm⟩
    · intro a j _; exact ⟨rfl, le_rfl⟩
    · intro a b c ⟨h1, h2⟩ ⟨h3, h4⟩; exact ⟨h1.trans h3, le_trans h2 h4⟩
    · intro a b ⟨h1, h2⟩ ⟨_, h4⟩
      have hfst : (finSigmaFinEquiv.symm a.down).1 = (finSigmaFinEquiv.symm b.down).1 := by
        have h1' : (@finSigmaFinEquiv _ (blockLen Y hY q'))
            ⟨(finSigmaFinEquiv.symm a.down).1, mapIdx _ (finSigmaFinEquiv.symm a.down).2⟩ =
            (@finSigmaFinEquiv _ (blockLen Y hY q'))
            ⟨(finSigmaFinEquiv.symm b.down).1, mapIdx _ (finSigmaFinEquiv.symm b.down).2⟩ :=
          congrArg ULift.down (Option.some.inj h1)
        exact congrArg (Sigma.fst (β := fun j ↦ Fin (blockLen Y hY q' j)))
          (Equiv.injective (@finSigmaFinEquiv _ (blockLen Y hY q')) h1')
      apply ULift.ext; apply finSigmaFinEquiv.symm.injective
      rcases ha : finSigmaFinEquiv.symm a.down with ⟨ja, ta⟩
      rcases hb : finSigmaFinEquiv.symm b.down with ⟨jb, tb⟩
      rw [ha, hb] at hfst h2 h4
      dsimp only at hfst h2 h4
      subst hfst
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (le_antisymm h2 h4)))
    · intro a b j ha hb
      rcases le_total (finSigmaFinEquiv.symm a.down).2.val (finSigmaFinEquiv.symm b.down).2.val with h | h
      · exact Or.inl ⟨ha.trans hb.symm, h⟩
      · exact Or.inr ⟨hb.trans ha.symm, h⟩
  · intro u
    rcases hu : finSigmaFinEquiv.symm u.down with ⟨j, s⟩
    have hu' : u = ⟨finSigmaFinEquiv ⟨j, s⟩⟩ := by
      apply ULift.ext; exact (finSigmaFinEquiv.apply_symm_apply u.down).symm.trans (congrArg _ hu)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hemp
      change blockC₁ Y hY q' (finSigmaFinEquiv.symm u.down).1 (finSigmaFinEquiv.symm u.down).2 =
        blockC₂ Y hY q' (finSigmaFinEquiv.symm u.down).1 (finSigmaFinEquiv.symm u.down).2
      rw [hu]; dsimp only [blockC₁, blockC₂]
      by_cases hm : yC₁ Y hY ⟨j⟩ ≠ yC₂ Y hY ⟨j⟩
      · rw [dite_eq_left hm, dite_eq_left hm]
        by_cases hs0 : s.val = 0
        · exfalso
          have h0 : 0 < blockLen Y hY q j := by simp [blockLen, hm]
          apply hemp ⟨finSigmaFinEquiv ⟨j, ⟨0, h0⟩⟩⟩
          have hmap0 : mapIdx j ⟨0, h0⟩ = s := by ext; simp [mapIdx, phiMapIdx, hm, cutMap_zero, hs0]
          have : α.toFun (some ⟨finSigmaFinEquiv ⟨j, ⟨0, h0⟩⟩⟩) =
              some ⟨finSigmaFinEquiv ⟨j, mapIdx j ⟨0, h0⟩⟩⟩ := by
            dsimp only [α]; rw [Option.map_some, Equiv.symm_apply_apply]
          rw [this, hmap0, ← hu']
        · by_cases hslast : s.val = (AsSmall.down.obj (q' ⟨⟨j⟩, hm⟩)).unop.len + 1
          · exfalso
            let lastIdx : Fin (blockLen Y hY q j) :=
              ⟨(AsSmall.down.obj (q ⟨⟨j⟩, hm⟩)).unop.len + 1, by simp [blockLen, hm]⟩
            apply hemp ⟨finSigmaFinEquiv ⟨j, lastIdx⟩⟩
            have hmapL : mapIdx j lastIdx = s := by
              ext
              dsimp only [mapIdx, phiMapIdx]
              rw [dite_eq_left hm, Fin.val_cast]
              have hlast : Fin.cast (by simp [blockLen, hm]) lastIdx =
                  Fin.last ((AsSmall.down.obj (q ⟨⟨j⟩, hm⟩)).unop.len + 1) := rfl
              rw [hlast, cutMap_last, Fin.val_last, hslast]
            have : α.toFun (some ⟨finSigmaFinEquiv ⟨j, lastIdx⟩⟩) =
                some ⟨finSigmaFinEquiv ⟨j, mapIdx j lastIdx⟩⟩ := by
              dsimp only [α]; rw [Option.map_some, Equiv.symm_apply_apply]
            rw [this, hmapL, ← hu']
          · rw [ite_eq_right hs0, ite_eq_right hslast]
      · rw [dite_eq_right hm, dite_eq_right hm]
        have hEq : yC₁ Y hY ⟨j⟩ = yC₂ Y hY ⟨j⟩ := Classical.not_not.1 hm; rw [hEq]
    · intro i₀ hi₀ hmin
      rcases hi : finSigmaFinEquiv.symm i₀.down with ⟨j₀, t₀⟩
      have h1 : (@finSigmaFinEquiv _ (blockLen Y hY q')) ⟨j₀, mapIdx j₀ t₀⟩ =
          (@finSigmaFinEquiv _ (blockLen Y hY q')) ⟨j, s⟩ := by
        have h := congrArg ULift.down (Option.some.inj hi₀)
        dsimp only [α] at h
        rw [hi, hu'] at h
        exact h
      have hj0 : j₀ = j := congrArg (Sigma.fst (β := fun j ↦ Fin (blockLen Y hY q' j)))
        (Equiv.injective (@finSigmaFinEquiv _ (blockLen Y hY q')) h1)
      subst hj0
      have hs0 : mapIdx j₀ t₀ = s :=
        eq_of_heq (Sigma.ext_iff.1 (Equiv.injective (@finSigmaFinEquiv _ (blockLen Y hY q')) h1)).2
      change blockC₁ Y hY q' (finSigmaFinEquiv.symm u.down).1 (finSigmaFinEquiv.symm u.down).2 =
        blockC₁ Y hY q (finSigmaFinEquiv.symm i₀.down).1 (finSigmaFinEquiv.symm i₀.down).2
      rw [hu, hi]; dsimp only [blockC₁]
      by_cases hm : yC₁ Y hY ⟨j₀⟩ ≠ yC₂ Y hY ⟨j₀⟩
      · rw [dite_eq_left hm, dite_eq_left hm]
        by_cases hsZero : s.val = 0
        · by_cases htZero : t₀.val = 0
          · rw [ite_eq_left hsZero, ite_eq_left htZero]
          · exfalso
            have hpos : 0 < blockLen Y hY q j₀ := by simp [blockLen, hm]
            let z : ULift.{u} (Fin x.1.arity) := ⟨finSigmaFinEquiv ⟨j₀, ⟨0, hpos⟩⟩⟩
            have hz : α.toFun (some z) = some u := by
              have hmap0 : mapIdx j₀ ⟨0, hpos⟩ = s := by ext; simp [mapIdx, phiMapIdx, hm, cutMap_zero, hsZero]
              have : α.toFun (some z) = some ⟨finSigmaFinEquiv ⟨j₀, mapIdx j₀ ⟨0, hpos⟩⟩⟩ := by
                dsimp only [α, z]; rw [Option.map_some, Equiv.symm_apply_apply]
              rw [this, hmap0, ← hu']
            have hle0 := (hmin z hz).2
            rw [hi] at hle0
            dsimp only [z] at hle0
            rw [Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q))] at hle0
            exact htZero (Nat.eq_zero_of_le_zero hle0)
        · by_cases htZero : t₀.val = 0
          · exfalso
            have hmap0 : (mapIdx j₀ t₀).val = 0 := by
              dsimp only [mapIdx, phiMapIdx]
              rw [dite_eq_left hm, Fin.val_cast]
              have ht : Fin.cast (by simp [blockLen, hm]) t₀ =
                  (0 : Fin ((AsSmall.down.obj (q ⟨⟨j₀⟩, hm⟩)).unop.len + 2)) :=
                Fin.ext (by simpa using htZero)
              rw [ht, cutMap_zero]; rfl
            rw [hs0] at hmap0; exact hsZero hmap0
          · rw [ite_eq_right hsZero, ite_eq_right htZero]
      · rw [dite_eq_right hm, dite_eq_right hm]
    · intro i₁ hi₁ hmax
      rcases hi : finSigmaFinEquiv.symm i₁.down with ⟨j₁, t₁⟩
      have h1 : (@finSigmaFinEquiv _ (blockLen Y hY q')) ⟨j₁, mapIdx j₁ t₁⟩ =
          (@finSigmaFinEquiv _ (blockLen Y hY q')) ⟨j, s⟩ := by
        have h := congrArg ULift.down (Option.some.inj hi₁)
        dsimp only [α] at h
        rw [hi, hu'] at h
        exact h
      have hj1 : j₁ = j := congrArg (Sigma.fst (β := fun j ↦ Fin (blockLen Y hY q' j)))
        (Equiv.injective (@finSigmaFinEquiv _ (blockLen Y hY q')) h1)
      subst hj1
      have hs1 : mapIdx j₁ t₁ = s :=
        eq_of_heq (Sigma.ext_iff.1 (Equiv.injective (@finSigmaFinEquiv _ (blockLen Y hY q')) h1)).2
      change blockC₂ Y hY q' (finSigmaFinEquiv.symm u.down).1 (finSigmaFinEquiv.symm u.down).2 =
        blockC₂ Y hY q (finSigmaFinEquiv.symm i₁.down).1 (finSigmaFinEquiv.symm i₁.down).2
      rw [hu, hi]; dsimp only [blockC₂]
      by_cases hm : yC₁ Y hY ⟨j₁⟩ ≠ yC₂ Y hY ⟨j₁⟩
      · rw [dite_eq_left hm, dite_eq_left hm]
        by_cases hsLast : s.val = (AsSmall.down.obj (q' ⟨⟨j₁⟩, hm⟩)).unop.len + 1
        · by_cases htLast : t₁.val = (AsSmall.down.obj (q ⟨⟨j₁⟩, hm⟩)).unop.len + 1
          · rw [ite_eq_left hsLast, ite_eq_left htLast]
          · exfalso
            let lastIdx : Fin (blockLen Y hY q j₁) :=
              ⟨(AsSmall.down.obj (q ⟨⟨j₁⟩, hm⟩)).unop.len + 1, by simp [blockLen, hm]⟩
            let z : ULift.{u} (Fin x.1.arity) := ⟨finSigmaFinEquiv ⟨j₁, lastIdx⟩⟩
            have hz : α.toFun (some z) = some u := by
              have hmapL : mapIdx j₁ lastIdx = s := by
                ext
                dsimp only [mapIdx, phiMapIdx]
                rw [dite_eq_left hm, Fin.val_cast]
                have hlast : Fin.cast (by simp [blockLen, hm]) lastIdx =
                    Fin.last ((AsSmall.down.obj (q ⟨⟨j₁⟩, hm⟩)).unop.len + 1) := rfl
                rw [hlast, cutMap_last, Fin.val_last, hsLast]
              have : α.toFun (some z) = some ⟨finSigmaFinEquiv ⟨j₁, mapIdx j₁ lastIdx⟩⟩ := by
                dsimp only [α, z]; rw [Option.map_some, Equiv.symm_apply_apply]
              rw [this, hmapL, ← hu']
            have hle1 := (hmax z hz).2
            rw [hi] at hle1
            dsimp only [z] at hle1
            rw [Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q))] at hle1
            dsimp only [lastIdx] at hle1
            have hlt : t₁.val < (AsSmall.down.obj (q ⟨⟨j₁⟩, hm⟩)).unop.len + 2 :=
              Nat.lt_of_lt_of_eq t₁.isLt (by simp [blockLen, hm])
            omega
        · by_cases htLast : t₁.val = (AsSmall.down.obj (q ⟨⟨j₁⟩, hm⟩)).unop.len + 1
          · exfalso
            have hmapL : (mapIdx j₁ t₁).val = (AsSmall.down.obj (q' ⟨⟨j₁⟩, hm⟩)).unop.len + 1 := by
              dsimp only [mapIdx, phiMapIdx]
              rw [dite_eq_left hm, Fin.val_cast]
              have ht : Fin.cast (by simp [blockLen, hm]) t₁ =
                  Fin.last ((AsSmall.down.obj (q ⟨⟨j₁⟩, hm⟩)).unop.len + 1) :=
                Fin.ext (by simpa using htLast)
              rw [ht, cutMap_last, Fin.val_last]
            rw [hs1] at hmapL; exact hsLast hmapL
          · rw [ite_eq_right hsLast, ite_eq_right htLast]
      · rw [dite_eq_right hm, dite_eq_right hm]
    · intro i i' hi hi' hle hne' _
      rcases ha : finSigmaFinEquiv.symm i.down with ⟨ji, ti⟩
      rcases hb : finSigmaFinEquiv.symm i'.down with ⟨ji', ti'⟩
      have h1 : (@finSigmaFinEquiv _ (blockLen Y hY q')) ⟨ji, mapIdx ji ti⟩ =
          (@finSigmaFinEquiv _ (blockLen Y hY q')) ⟨j, s⟩ := by
        have h := congrArg ULift.down (Option.some.inj hi)
        dsimp only [α] at h
        rw [ha, hu'] at h
        exact h
      have hji : ji = j := congrArg (Sigma.fst (β := fun j ↦ Fin (blockLen Y hY q' j)))
        (Equiv.injective (@finSigmaFinEquiv _ (blockLen Y hY q')) h1)
      have h1' : (@finSigmaFinEquiv _ (blockLen Y hY q')) ⟨ji', mapIdx ji' ti'⟩ =
          (@finSigmaFinEquiv _ (blockLen Y hY q')) ⟨j, s⟩ := by
        have h := congrArg ULift.down (Option.some.inj hi')
        dsimp only [α] at h
        rw [hb, hu'] at h
        exact h
      have hji' : ji' = j := congrArg (Sigma.fst (β := fun j ↦ Fin (blockLen Y hY q' j)))
        (Equiv.injective (@finSigmaFinEquiv _ (blockLen Y hY q')) h1')
      rcases hji.symm with rfl; rcases hji'.symm with rfl
      have hlt : ti.val < ti'.val := by
        have hle' : ti.val ≤ ti'.val := by
          have := hle.2; rw [ha, hb] at this; exact this
        refine lt_of_le_of_ne hle' fun heq ↦ hne' ?_
        apply ULift.ext; apply finSigmaFinEquiv.symm.injective
        rw [ha, hb]; exact Sigma.ext rfl (heq_of_eq (Fin.ext heq))
      have hm : yC₁ Y hY ⟨j⟩ ≠ yC₂ Y hY ⟨j⟩ := by
        intro hEq
        have h1 : blockLen Y hY q j = 1 := by simp [blockLen, hEq]
        have hti' : ti'.val < 1 := Nat.lt_of_lt_of_eq ti'.isLt h1
        omega
      change blockC₂ Y hY q (finSigmaFinEquiv.symm i.down).1 (finSigmaFinEquiv.symm i.down).2 =
        blockC₁ Y hY q (finSigmaFinEquiv.symm i'.down).1 (finSigmaFinEquiv.symm i'.down).2
      rw [ha, hb]; dsimp only [blockC₂, blockC₁]; rw [dite_eq_left hm, dite_eq_left hm]
      have hnotLast : ti.val ≠ (AsSmall.down.obj (q ⟨⟨j⟩, hm⟩)).unop.len + 1 := by
        have h1 : ti'.val < (AsSmall.down.obj (q ⟨⟨j⟩, hm⟩)).unop.len + 2 :=
          Nat.lt_of_lt_of_eq ti'.isLt (by simp [blockLen, hm])
        omega
      have hnotZero : ti'.val ≠ 0 := by omega
      rw [ite_eq_right hnotLast, ite_eq_right hnotZero]

def phiMap (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    {q q' : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ} (θ : q ⟶ q') :
    phiObj Y hY q ⟶ phiObj Y hY q' :=
  let h0 : eObj (phiObj Y hY q).obj.obj = phiObjTens Y hY q := eObj.apply_symm_apply _
  let h1 : eObj (phiObj Y hY q').obj.obj = phiObjTens Y hY q' := eObj.apply_symm_apply _
  let t := tensHomCastBoth h0 h1 (phiMapTens Y hY θ)
  ObjectProperty.homMk (⟨((eHom _ _).symm t, 𝟙 (⟨0⟩ : ULift.{u} (Fin 2))), by
    have hdegQ : AsSmall.up.obj (op ⦋(eObj (phiObj Y hY q).obj.obj).2.1⦌) =
        delta1ToDeltaOp.obj (⟨0⟩ : ULift.{u} (Fin 2)) := (phiObj Y hY q).obj.deg
    have hdegQ' : AsSmall.up.obj (op ⦋(eObj (phiObj Y hY q').obj.obj).2.1⦌) =
        delta1ToDeltaOp.obj (⟨0⟩ : ULift.{u} (Fin 2)) := (phiObj Y hY q').obj.deg
    change AsSmall.up.map ((eHom _ _ ((eHom _ _).symm t)).1.2).op ≫ eqToHom hdegQ' =
      eqToHom hdegQ ≫ delta1ToDeltaOp.map (𝟙 (⟨0⟩ : ULift.{u} (Fin 2)))
    rw [Equiv.apply_symm_apply]
    have hc := tensHomCastBoth_lam h0 h1 (phiMapTens Y hY θ)
    change AsSmall.up.map t.1.2.op ≫ eqToHom _ = eqToHom _ ≫ AsSmall.up.map (𝟙 ⦋2⦌).op at hc
    rw [op_id, CategoryTheory.Functor.map_id, Category.comp_id] at hc
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact hc⟩ : (phiObj Y hY q).obj ⟶ (phiObj Y hY q').obj)

private theorem tensHomCast_comp_eq {x y z x' y' : TensObj.{u}}
    (hx : x = x') (hy : y = y') (f : TensHom x' y') (g : TensHom y' z) (h : TensHom x' z)
    (heq : ((f.1.1.1 ≫ g.1.1.1,
      fun a b ↦ ∃ p q, f.1.1.1.toFun (some a) = some p ∧ f.1.1.1.toFun (some b) = some q ∧
        g.1.1.2 p q ∧ (p = q → f.1.1.2 a b)), g.1.2 ≫ f.1.2) = h.1) :
    (((tensHomCastBoth hx hy f).1.1.1 ≫ (tensHomCastLeft hy g).1.1.1,
      fun a b ↦ ∃ p q, (tensHomCastBoth hx hy f).1.1.1.toFun (some a) = some p ∧
        (tensHomCastBoth hx hy f).1.1.1.toFun (some b) = some q ∧
        (tensHomCastLeft hy g).1.1.2 p q ∧ (p = q → (tensHomCastBoth hx hy f).1.1.2 a b)),
     (tensHomCastLeft hy g).1.2 ≫ (tensHomCastBoth hx hy f).1.2) = (tensHomCastLeft hx h).1 := by
  subst hx hy; exact heq

private theorem tensHomCastBoth_id_eq {x x' : TensObj.{u}} (hx : x = x') (f : TensHom x' x')
    (heq : f.1 = ((𝟙 x'.1, fun a b ↦ a = b), 𝟙 ⦋x'.2.1⦌)) :
    (tensHomCastBoth hx hx f).1 = ((𝟙 x.1, fun a b ↦ a = b), 𝟙 ⦋x.2.1⦌) := by
  subst hx; exact heq

private theorem tensHomCastBoth_comp_both_eq {x y z x' y' z' : TensObj.{u}}
    (hx : x = x') (hy : y = y') (hz : z = z')
    (f : TensHom x' y') (g : TensHom y' z') (h : TensHom x' z')
    (heq : h.1 = ((f.1.1.1 ≫ g.1.1.1,
      fun a b ↦ ∃ p q, f.1.1.1.toFun (some a) = some p ∧ f.1.1.1.toFun (some b) = some q ∧
        g.1.1.2 p q ∧ (p = q → f.1.1.2 a b)), g.1.2 ≫ f.1.2)) :
    (tensHomCastBoth hx hz h).1 =
    (((tensHomCastBoth hx hy f).1.1.1 ≫ (tensHomCastBoth hy hz g).1.1.1,
      fun a b ↦ ∃ p q, (tensHomCastBoth hx hy f).1.1.1.toFun (some a) = some p ∧
        (tensHomCastBoth hx hy f).1.1.1.toFun (some b) = some q ∧
        (tensHomCastBoth hy hz g).1.1.2 p q ∧ (p = q → (tensHomCastBoth hx hy f).1.1.2 a b)),
     (tensHomCastBoth hy hz g).1.2 ≫ (tensHomCastBoth hx hy f).1.2) := by
  subst hx hy hz; exact heq

theorem phiMap_comp_phiHom (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    {q q' : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ} (θ : q ⟶ q') :
    (tensTwoIncl.map (phiMap Y hY θ)) ≫ phiHom Y hY q' = phiHom Y hY q := by
  apply Subtype.ext; refine Prod.ext ?_ (Subsingleton.elim _ _)
  apply (eHom _ _).injective; apply Subtype.ext
  change (eHom _ _ ((phiMap Y hY θ).hom.1.1 ≫ (phiHom Y hY q').1.1)).1 = _
  rw [hcomp]
  dsimp only [phiMap, phiHom, tensTwoIncl]
  simp only [ObjectProperty.homMk_hom]
  change _ = (eHom (phiObj Y hY q).obj.obj Y.obj ((eHom (phiObj Y hY q).obj.obj Y.obj).symm _)).1
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine tensHomCast_comp_eq _ _ _ _ _ ?_
  refine Prod.ext (Prod.ext ?_ ?_) (Category.comp_id _)
  · apply Pointed.Hom.ext; funext a; cases a with
    | none => rfl
    | some k =>
      change Option.map _ (some _) = some _
      simp only [Option.map_some, Equiv.symm_apply_apply]
  · funext a b; apply propext; constructor
    · rintro ⟨p, p', hp, hp', hle', himp⟩
      have hp1 : p = ⟨finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm a.down).1,
          phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
            Y hY θ (finSigmaFinEquiv.symm a.down).1 (finSigmaFinEquiv.symm a.down).2⟩⟩ :=
        (Option.some.inj hp).symm
      have hp2 : p' = ⟨finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm b.down).1,
          phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
            Y hY θ (finSigmaFinEquiv.symm b.down).1 (finSigmaFinEquiv.symm b.down).2⟩⟩ :=
        (Option.some.inj hp').symm
      have hfst : (finSigmaFinEquiv.symm a.down).1 = (finSigmaFinEquiv.symm b.down).1 := by
        have h1 := hle'.1
        rw [hp1, hp2] at h1
        simpa only [Equiv.symm_apply_apply] using h1
      refine ⟨hfst, ?_⟩
      by_cases heq : p = p'
      · exact (himp heq).2
      · by_contra hgt
        have hba : (finSigmaFinEquiv.symm p'.down).2.val ≤ (finSigmaFinEquiv.symm p.down).2.val := by
          rw [hp1, hp2, Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q')),
            Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q'))]
          rcases ha : finSigmaFinEquiv.symm a.down with ⟨ja, ta⟩
          rcases hb : finSigmaFinEquiv.symm b.down with ⟨jb, tb⟩
          rw [ha, hb] at hfst hgt
          dsimp only at hfst hgt; subst hfst
          exact phiMapIdx_mono Y hY θ (by dsimp; omega)
        apply heq; apply ULift.ext; apply finSigmaFinEquiv.symm.injective
        rw [hp1, hp2, Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q')),
          Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q'))]
        have h2 : (finSigmaFinEquiv.symm p.down).2.val = (finSigmaFinEquiv.symm p'.down).2.val :=
          le_antisymm hle'.2 hba
        rw [hp1, hp2, Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q')),
          Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q'))] at h2
        rcases ha : finSigmaFinEquiv.symm a.down with ⟨ja, ta⟩
        rcases hb : finSigmaFinEquiv.symm b.down with ⟨jb, tb⟩
        rw [ha, hb] at hfst h2
        dsimp only at hfst h2; subst hfst
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
    · intro ⟨hfst, hle⟩
      refine ⟨_, _, rfl, rfl, ⟨?_, ?_⟩, fun heq ↦ ⟨congrArg some heq, hle⟩⟩
      · rw [Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q')),
          Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q'))]; exact hfst
      · rw [Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q')),
          Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q'))]
        rcases ha : finSigmaFinEquiv.symm a.down with ⟨ja, ta⟩
        rcases hb : finSigmaFinEquiv.symm b.down with ⟨jb, tb⟩
        rw [ha, hb] at hfst hle
        dsimp only at hfst hle; subst hfst
        exact phiMapIdx_mono Y hY θ hle

def phiFunctor (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩) :
    (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) ⥤
      CostructuredArrow (tensTwoIncl (Tens := Tens) (eObj := eObj) (eHom := eHom)
        (hid := hid) (hcomp := hcomp)) Y where
  obj q := CostructuredArrow.mk (Y := phiObj Y hY q) (phiHom Y hY q)
  map θ := CostructuredArrow.homMk (phiMap Y hY θ) (phiMap_comp_phiHom Y hY θ)
  map_id q := by
    apply CostructuredArrow.hom_ext; apply ObjectProperty.hom_ext; apply Subtype.ext
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    apply (eHom _ _).injective; apply Subtype.ext
    change (eHom _ _ (phiMap Y hY (𝟙 q)).hom.1.1).1 = (eHom _ _ (𝟙 _)).1
    rw [hid]
    dsimp only [phiMap]; simp only [ObjectProperty.homMk_hom]; rw [Equiv.apply_symm_apply]
    refine tensHomCastBoth_id_eq _ _ ?_
    have hα : ∀ z : ULift.{u} (Fin (phiObjTens Y hY q).1.arity),
        (phiMapTens Y hY (𝟙 q)).1.1.1.toFun (some z) = some z := by
      intro z
      change some ⟨finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm z.down).1,
        phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
          Y hY (𝟙 q) (finSigmaFinEquiv.symm z.down).1 (finSigmaFinEquiv.symm z.down).2⟩⟩ = some z
      rw [phiMapIdx_id, Sigma.eta, finSigmaFinEquiv.apply_symm_apply]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · apply Pointed.Hom.ext; funext a; cases a with
      | none => rfl
      | some z => exact hα z
    · funext a b; apply propext; constructor
      · intro ⟨h1, _⟩
        change (phiMapTens Y hY (𝟙 q)).1.1.1.toFun (some a) =
          (phiMapTens Y hY (𝟙 q)).1.1.1.toFun (some b) at h1
        rw [hα a, hα b] at h1; exact Option.some.inj h1
      · rintro rfl; exact ⟨rfl, le_rfl⟩
  map_comp {q₁ q₂ q₃} θ₁ θ₂ := by
    apply CostructuredArrow.hom_ext; apply ObjectProperty.hom_ext; apply Subtype.ext
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    apply (eHom _ _).injective; apply Subtype.ext
    change (eHom _ _ (phiMap Y hY (θ₁ ≫ θ₂)).hom.1.1).1 =
      (eHom _ _ ((phiMap Y hY θ₁).hom.1.1 ≫ (phiMap Y hY θ₂).hom.1.1)).1
    rw [hcomp]
    dsimp only [phiMap]
    simp only [ObjectProperty.homMk_hom]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine tensHomCastBoth_comp_both_eq _ _ _ _ _ _ ?_
    have hαcomp : (phiMapTens Y hY (θ₁ ≫ θ₂)).1.1.1 =
        (phiMapTens Y hY θ₁).1.1.1 ≫ (phiMapTens Y hY θ₂).1.1.1 := by
      apply Pointed.Hom.ext; funext a; cases a with
      | none => rfl
      | some k =>
        let p := finSigmaFinEquiv.symm k.down
        let w : Fin (phiObjTens Y hY q₂).1.arity :=
          finSigmaFinEquiv ⟨p.1,
            phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
              Y hY θ₁ p.1 p.2⟩
        change some (ULift.up (finSigmaFinEquiv ⟨p.1,
          phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
            Y hY (θ₁ ≫ θ₂) p.1 p.2⟩)) =
          some (ULift.up (finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm w).1,
            phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
              Y hY θ₂ (finSigmaFinEquiv.symm w).1 (finSigmaFinEquiv.symm w).2⟩))
        dsimp only [w]
        rw [Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₂)), phiMapIdx_comp]
    refine Prod.ext (Prod.ext hαcomp ?_) (Category.comp_id _).symm
    funext a b; apply propext; constructor
    · intro ⟨h1, h2⟩
      refine ⟨_, _, rfl, rfl, ⟨?_, ?_⟩, fun heq ↦ ⟨congrArg some heq, h2⟩⟩
      · have ha' := congrArg (fun f : (phiObjTens Y hY q₁).1 ⟶ (phiObjTens Y hY q₃).1 ↦ f.toFun (some a)) hαcomp
        have hb' := congrArg (fun f : (phiObjTens Y hY q₁).1 ⟶ (phiObjTens Y hY q₃).1 ↦ f.toFun (some b)) hαcomp
        exact ha'.symm.trans (h1.trans hb')
      · rw [Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₂)),
          Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₂))]
        have hfst : (finSigmaFinEquiv.symm a.down).1 = (finSigmaFinEquiv.symm b.down).1 := by
          have h1' : (@finSigmaFinEquiv _ (blockLen Y hY q₃))
              ⟨(finSigmaFinEquiv.symm a.down).1,
                phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
                  Y hY (θ₁ ≫ θ₂) (finSigmaFinEquiv.symm a.down).1 (finSigmaFinEquiv.symm a.down).2⟩ =
              (@finSigmaFinEquiv _ (blockLen Y hY q₃))
              ⟨(finSigmaFinEquiv.symm b.down).1,
                phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
                  Y hY (θ₁ ≫ θ₂) (finSigmaFinEquiv.symm b.down).1 (finSigmaFinEquiv.symm b.down).2⟩ :=
            congrArg ULift.down (Option.some.inj h1)
          exact congrArg (Sigma.fst (β := fun j ↦ Fin (blockLen Y hY q₃ j)))
            (Equiv.injective (@finSigmaFinEquiv _ (blockLen Y hY q₃)) h1')
        rcases ha : finSigmaFinEquiv.symm a.down with ⟨ja, ta⟩
        rcases hb : finSigmaFinEquiv.symm b.down with ⟨jb, tb⟩
        rw [ha, hb] at hfst h2
        dsimp only at hfst h2; subst hfst
        exact phiMapIdx_mono Y hY θ₁ h2
    · rintro ⟨p, p', hp, hp', ⟨h1, h2⟩, himp⟩
      have hαeq : (phiMapTens Y hY (θ₁ ≫ θ₂)).1.1.1.toFun (some a) =
          (phiMapTens Y hY (θ₁ ≫ θ₂)).1.1.1.toFun (some b) := by
        rw [hαcomp]
        change (phiMapTens Y hY θ₂).1.1.1.toFun ((phiMapTens Y hY θ₁).1.1.1.toFun (some a)) =
          (phiMapTens Y hY θ₂).1.1.1.toFun ((phiMapTens Y hY θ₁).1.1.1.toFun (some b))
        rw [hp, hp']; exact h1
      refine ⟨hαeq, ?_⟩
      by_cases heq : p = p'
      · exact (himp heq).2
      · by_contra hgt
        have hfst : (finSigmaFinEquiv.symm a.down).1 = (finSigmaFinEquiv.symm b.down).1 := by
          have h1' : (@finSigmaFinEquiv _ (blockLen Y hY q₃))
              ⟨(finSigmaFinEquiv.symm a.down).1,
                phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
                  Y hY (θ₁ ≫ θ₂) (finSigmaFinEquiv.symm a.down).1 (finSigmaFinEquiv.symm a.down).2⟩ =
              (@finSigmaFinEquiv _ (blockLen Y hY q₃))
              ⟨(finSigmaFinEquiv.symm b.down).1,
                phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
                  Y hY (θ₁ ≫ θ₂) (finSigmaFinEquiv.symm b.down).1 (finSigmaFinEquiv.symm b.down).2⟩ :=
            congrArg ULift.down (Option.some.inj hαeq)
          exact congrArg (Sigma.fst (β := fun j ↦ Fin (blockLen Y hY q₃ j)))
            (Equiv.injective (@finSigmaFinEquiv _ (blockLen Y hY q₃)) h1')
        have hp1 : p = ⟨finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm a.down).1,
            phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
              Y hY θ₁ (finSigmaFinEquiv.symm a.down).1 (finSigmaFinEquiv.symm a.down).2⟩⟩ :=
          (Option.some.inj hp).symm
        have hp2 : p' = ⟨finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm b.down).1,
            phiMapIdx (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
              Y hY θ₁ (finSigmaFinEquiv.symm b.down).1 (finSigmaFinEquiv.symm b.down).2⟩⟩ :=
          (Option.some.inj hp').symm
        have hba : (finSigmaFinEquiv.symm p'.down).2.val ≤ (finSigmaFinEquiv.symm p.down).2.val := by
          rw [hp1, hp2, Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₂)),
            Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₂))]
          rcases ha : finSigmaFinEquiv.symm a.down with ⟨ja, ta⟩
          rcases hb : finSigmaFinEquiv.symm b.down with ⟨jb, tb⟩
          rw [ha, hb] at hfst hgt
          dsimp only at hfst hgt; subst hfst
          exact phiMapIdx_mono Y hY θ₁ (by dsimp; omega)
        apply heq; apply ULift.ext; apply finSigmaFinEquiv.symm.injective
        rw [hp1, hp2, Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₂)),
          Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₂))]
        have h2' : (finSigmaFinEquiv.symm p.down).2.val = (finSigmaFinEquiv.symm p'.down).2.val :=
          le_antisymm h2 hba
        rw [hp1, hp2, Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₂)),
          Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₂))] at h2'
        rcases ha : finSigmaFinEquiv.symm a.down with ⟨ja, ta⟩
        rcases hb : finSigmaFinEquiv.symm b.down with ⟨jb, tb⟩
        rw [ha, hb] at hfst h2'
        dsimp only at hfst h2'; subst hfst
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h2'))

end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
