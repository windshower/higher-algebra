module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter1.MappingSpaces

/-!
# Strict 1-categorical model of `Tens^⊗_≻`

Constructs `TensSuccCat`, identifies its nerve with `pullback tensToDelta d1Edge`,
and identifies the fiber over `0` (`Tens^⊗_[2]`) with the full subcategory `tensZeroObjProp`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

variable (Tens : Type u) [SmallCategory Tens]
  (eObj : Tens ≃ TensObj.{u})
  (eHom : ∀ x y : Tens, (x ⟶ y) ≃ TensHom (eObj x) (eObj y))
  (hid : ∀ x : Tens, (eHom x x (𝟙 x)).1 = ((𝟙 (eObj x).1, fun a b ↦ a = b), 𝟙 ⦋(eObj x).2.1⦌))
  (hcomp : ∀ {x y z : Tens} (f : x ⟶ y) (g : y ⟶ z),
    (eHom x z (f ≫ g)).1 =
      (((eHom x y f).1.1.1 ≫ (eHom y z g).1.1.1,
        fun a b ↦ ∃ p q, (eHom x y f).1.1.1.toFun (some a) = some p ∧
          (eHom x y f).1.1.1.toFun (some b) = some q ∧
          (eHom y z g).1.1.2 p q ∧ (p = q → (eHom x y f).1.1.2 a b)),
       (eHom y z g).1.2 ≫ (eHom x y f).1.2))

/-- The functor `Tens ⥤ FinitePointed`. -/
def tensProjFin : Tens ⥤ FinitePointed.{u} where
  obj x := (eObj x).1
  map f := (eHom _ _ f).1.1.1
  map_id x := congrArg (fun t ↦ t.1.1) (hid x)
  map_comp f g := congrArg (fun t ↦ t.1.1) (hcomp f g)

/-- The functor `Tens ⥤ SimplexCategoryᵒᵖ`. -/
def tensProjDelta : Tens ⥤ SimplexCategoryᵒᵖ where
  obj x := op ⦋(eObj x).2.1⦌
  map f := (eHom _ _ f).1.2.op
  map_id x := congrArg (fun t ↦ t.2.op) (hid x)
  map_comp f g := congrArg (fun t ↦ t.2.op) (hcomp f g)

/-- The functor `ULift (Fin 2) ⥤ AsSmall SimplexCategoryᵒᵖ` picking out `d¹ : [1] ⟶ [2]`. -/
def delta1ToDeltaOp : ULift.{u} (Fin 2) ⥤ AsSmall.{u} SimplexCategoryᵒᵖ where
  obj v := AsSmall.up.obj (op ⦋if v.down = 0 then 2 else 1⦌)
  map {v w} h :=
    if hv : v.down = 0 then
      if hw : w.down = 0 then eqToHom (by simp [hv, hw])
      else eqToHom (by simp [hv]) ≫ AsSmall.up.map d1Map.op ≫ eqToHom (by simp [hw])
    else
      have hw : w.down ≠ 0 := by
        have hle : v.down.val ≤ w.down.val := h.down.down
        intro h0; exact hv (Fin.ext (by omega))
      eqToHom (by simp [hv, hw])
  map_id v := by
    by_cases hv : v.down = 0 <;> simp [hv]
  map_comp {a b c} f g := by
    by_cases ha : a.down = 0 <;> by_cases hb : b.down = 0 <;> by_cases hc : c.down = 0
    · simp [ha, hb, hc]
    · simp [ha, hb, hc]
    · exfalso
      have hle : b.down.val ≤ c.down.val := g.down.down
      exact hb (Fin.ext (by simp [hc] at hle; omega))
    · simp [ha, hb, hc]
    · exfalso
      have hle : a.down.val ≤ b.down.val := f.down.down
      exact ha (Fin.ext (by simp [hb] at hle; omega))
    · exfalso
      have hle : a.down.val ≤ b.down.val := f.down.down
      exact ha (Fin.ext (by simp [hb] at hle; omega))
    · exfalso
      have hle : b.down.val ≤ c.down.val := g.down.down
      exact hb (Fin.ext (by simp [hc] at hle; omega))
    · simp [ha, hb, hc]

theorem stdSimplex_isoNerve_one_delta1ToDeltaOp :
    (stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap delta1ToDeltaOp =
      nerveEdge (AsSmall.up.map d1Map.op) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp,
    show SSet.yonedaEquiv (nerveEdge (AsSmall.up.map d1Map.op)) =
      ComposableArrows.mk₁ (AsSmall.up.map d1Map.op) from Equiv.apply_symm_apply _ _]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
  · fin_cases i <;> rfl
  · have hi0 : i = 0 := by dsimp at hi; omega
    subst hi0
    change delta1ToDeltaOp.map (homOfLE (by decide : (ULift.up (0 : Fin 2)) ≤ ULift.up 1)) =
      eqToHom _ ≫ AsSmall.up.map d1Map.op ≫ eqToHom _
    simp [delta1ToDeltaOp]
    exact (Category.id_comp _).symm

private theorem eqToHom_comp_cancel {C : Type*} [Category C] {X Y Z W : C}
    {f : X ⟶ Y} {g : Z ⟶ W} (h1 : X = Z) (h2 : Y = W)
    (h : f = eqToHom h1 ≫ g ≫ eqToHom h2.symm) :
    f ≫ eqToHom h2 = eqToHom h1 ≫ g := by
  subst h1 h2; simpa using h

/-- Strict 1-categorical model of `Tens^⊗_≻ = Tens^⊗ ×_{N(Δ)^op} Δ¹`. -/
structure TensSuccCat where
  obj : Tens
  fiber : ULift.{u} (Fin 2)
  deg : (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up).obj obj =
    delta1ToDeltaOp.obj fiber

theorem TensSuccCat.deg_nat {X : TensSuccCat Tens eObj eHom hid hcomp} :
    (eObj X.obj).2.1 = if X.fiber.down = 0 then 2 else 1 := by
  have h := congrArg (fun z : AsSmall.{u} SimplexCategoryᵒᵖ ↦ (AsSmall.down.obj z).unop.len) X.deg
  simpa [tensProjDelta, delta1ToDeltaOp] using h

instance instSmallCategoryTensSuccCat :
    SmallCategory (TensSuccCat Tens eObj eHom hid hcomp) where
  Hom X Y :=
    { p : (X.obj ⟶ Y.obj) × (X.fiber ⟶ Y.fiber) //
      (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up).map p.1 ≫ eqToHom Y.deg =
        eqToHom X.deg ≫ delta1ToDeltaOp.map p.2 }
  id X := ⟨(𝟙 X.obj, 𝟙 X.fiber), by simp⟩
  comp f g := ⟨(f.1.1 ≫ g.1.1, f.1.2 ≫ g.1.2), by
    rw [Functor.map_comp, Category.assoc, g.2, ← Category.assoc, f.2, Category.assoc,
      Functor.map_comp]⟩
  id_comp f := Subtype.ext (Prod.ext (Category.id_comp _) (Category.id_comp _))
  comp_id f := Subtype.ext (Prod.ext (Category.comp_id _) (Category.comp_id _))
  assoc f g h := Subtype.ext (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _))

def tensSuccCatFst : TensSuccCat Tens eObj eHom hid hcomp ⥤ Tens where
  obj X := X.obj
  map f := f.1.1

def tensSuccCatSnd : TensSuccCat Tens eObj eHom hid hcomp ⥤ ULift.{u} (Fin 2) where
  obj X := X.fiber
  map f := f.1.2

def tensSuccCatToFin : TensSuccCat Tens eObj eHom hid hcomp ⥤ FinitePointed.{u} :=
  tensSuccCatFst Tens eObj eHom hid hcomp ⋙ tensProjFin Tens eObj eHom hid hcomp

private theorem tensSuccCat_eqToHom_fst {X Y : TensSuccCat Tens eObj eHom hid hcomp} (h : X = Y) :
    (eqToHom h : X ⟶ Y).1.1 = eqToHom (congrArg TensSuccCat.obj h) := by
  subst h; rfl

private theorem tensSuccCatFunctor_ext {J : Type*} [Category J]
    {F G : J ⥤ TensSuccCat Tens eObj eHom hid hcomp}
    (h1 : F ⋙ tensSuccCatFst Tens eObj eHom hid hcomp = G ⋙ tensSuccCatFst Tens eObj eHom hid hcomp)
    (h2 : F ⋙ tensSuccCatSnd Tens eObj eHom hid hcomp = G ⋙ tensSuccCatSnd Tens eObj eHom hid hcomp) :
    F = G := by
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun k l f ↦ ?_)
  · have ho1 : (F.obj k).obj = (G.obj k).obj := congrArg (fun H ↦ H.obj k) h1
    have ho2 : (F.obj k).fiber = (G.obj k).fiber := congrArg (fun H ↦ H.obj k) h2
    cases hFk : F.obj k; cases hGk : G.obj k
    simp only [hFk, hGk] at ho1 ho2
    subst ho1 ho2; rfl
  · apply Subtype.ext
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    change (F ⋙ tensSuccCatFst Tens eObj eHom hid hcomp).map f =
      (eqToHom _ : F.obj k ⟶ G.obj k).1.1 ≫
        (G ⋙ tensSuccCatFst Tens eObj eHom hid hcomp).map f ≫
        (eqToHom _ : G.obj l ⟶ F.obj l).1.1
    rw [tensSuccCat_eqToHom_fst, tensSuccCat_eqToHom_fst]
    exact CategoryTheory.Functor.congr_hom h1 f

/-- Canonical isomorphism `nerve TensSuccCat ≅ pullback tensToDelta d1Edge`. -/
def tensSuccIsoNerve :
    nerve (TensSuccCat Tens eObj eHom hid hcomp) ≅
      pullback (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
        (nerveEdge (AsSmall.up.map d1Map.op)) := by
  let tensToDelta := nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up)
  let d1Edge : (Δ[1] : SSet.{u}) ⟶ deltaOpU := nerveEdge (AsSmall.up.map d1Map.op)
  let e1 := stdSimplex.isoNerve.{u} 1
  have hsq : nerveMap (tensSuccCatFst Tens eObj eHom hid hcomp) ≫ tensToDelta =
      (nerveMap (tensSuccCatSnd Tens eObj eHom hid hcomp) ≫ e1.inv) ≫ d1Edge := by
    dsimp only [d1Edge, e1]
    rw [Category.assoc, ← stdSimplex_isoNerve_one_delta1ToDeltaOp, Iso.inv_hom_id_assoc]
    ext n x
    refine ComposableArrows.ext (fun i ↦ (x.obj i).deg) fun i hi ↦ ?_
    let f : (⟨i, by omega⟩ : Fin (n.unop.len + 1)) ⟶ ⟨i + 1, by omega⟩ :=
      homOfLE (by simp [Fin.le_def])
    have h2 := (x.map f).2
    calc (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up).map (x.map f).1.1
        = ((tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up).map (x.map f).1.1 ≫
            eqToHom (x.obj ⟨i + 1, by omega⟩).deg) ≫
            eqToHom (x.obj ⟨i + 1, by omega⟩).deg.symm := by simp [Category.assoc]
      _ = eqToHom (x.obj ⟨i, by omega⟩).deg ≫ delta1ToDeltaOp.map (x.map f).1.2 ≫
            eqToHom (x.obj ⟨i + 1, by omega⟩).deg.symm := by rw [h2, Category.assoc]
  let hom : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ pullback tensToDelta d1Edge :=
    pullback.lift (nerveMap (tensSuccCatFst Tens eObj eHom hid hcomp))
      (nerveMap (tensSuccCatSnd Tens eObj eHom hid hcomp) ≫ e1.inv) hsq
  have hcond_nerve : pullback.fst tensToDelta d1Edge ≫ tensToDelta =
      (pullback.snd tensToDelta d1Edge ≫ e1.hom) ≫ nerveMap delta1ToDeltaOp := by
    rw [pullback.condition, Category.assoc]
    congr 1
    exact (stdSimplex_isoNerve_one_delta1ToDeltaOp).symm
  let inv : pullback tensToDelta d1Edge ⟶ nerve (TensSuccCat Tens eObj eHom hid hcomp) :=
    { app n := TypeCat.ofHom fun z ↦
        let a : ComposableArrows Tens n.unop.len := (pullback.fst tensToDelta d1Edge).app n z
        let b : ComposableArrows (ULift.{u} (Fin 2)) n.unop.len :=
          (pullback.snd tensToDelta d1Edge ≫ e1.hom).app n z
        have hab : (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up)).app n a =
            (nerveMap delta1ToDeltaOp).app n b :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hcond_nerve n) z
        { obj i := ⟨a.obj i, b.obj i, congrArg (fun F ↦ F.obj i) hab⟩
          map {i j} f := ⟨(a.map f, b.map f), by
            have h := Functor.congr_hom hab f
            exact eqToHom_comp_cancel (congrArg (fun F ↦ F.obj i) hab)
              (congrArg (fun F ↦ F.obj j) hab) h⟩
          map_id i := Subtype.ext (Prod.ext (a.map_id i) (b.map_id i))
          map_comp f g := Subtype.ext (Prod.ext (a.map_comp f g) (b.map_comp f g)) }
      naturality {n m} g := by
        ext z
        apply tensSuccCatFunctor_ext
        · exact ConcreteCategory.congr_hom ((pullback.fst tensToDelta d1Edge).naturality g) z
        · exact ConcreteCategory.congr_hom
            ((pullback.snd tensToDelta d1Edge ≫ e1.hom).naturality g) z }
  refine
    { hom := hom
      inv := inv
      hom_inv_id := by
        ext n x
        apply tensSuccCatFunctor_ext
        · exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.lift_fst _ _ hsq) n) x
        · exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (show hom ≫ pullback.snd tensToDelta d1Edge ≫ e1.hom =
              nerveMap (tensSuccCatSnd Tens eObj eHom hid hcomp) from by
                simp [hom, Category.assoc]) n) x
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          ext n z; rfl
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
          apply (cancel_mono e1.hom).1
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          ext n z; rfl }

theorem tensSuccIsoNerve_hom_fst :
    (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom ≫
      pullback.fst (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
        (nerveEdge (AsSmall.up.map d1Map.op)) =
      nerveMap (tensSuccCatFst Tens eObj eHom hid hcomp) := by
  simp [tensSuccIsoNerve]

theorem tensSuccIsoNerve_hom_snd :
    (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom ≫
      pullback.snd (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
        (nerveEdge (AsSmall.up.map d1Map.op)) =
      nerveMap (tensSuccCatSnd Tens eObj eHom hid hcomp) ≫ (stdSimplex.isoNerve.{u} 1).inv := by
  simp [tensSuccIsoNerve]

/-- The object property on `nerve TensSuccCat` selecting fiber `0` (`Tens_[2]`). -/
def tensZeroObjProp :
    ObjectProperty (nerve (TensSuccCat Tens eObj eHom hid hcomp)).HomotopyCategory :=
  fun w ↦ ((HomotopyCategory.objEquiv w).obj 0).fiber = ⟨0⟩

/-- Canonical isomorphism between `tensFiber 0` and the full subcategory on `tensZeroObjProp`. -/
def tensFiberZeroIso :
    let tensToDelta := nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up)
    let d1Edge : (Δ[1] : SSet.{u}) ⟶ deltaOpU := nerveEdge (AsSmall.up.map d1Map.op)
    let tensSuccToDelta1 := pullback.snd tensToDelta d1Edge
    let delta1Vertex0 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.objMk (OrderHom.const _ (0 : Fin 2))
    pullback tensSuccToDelta1 (SSet.const delta1Vertex0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≅
      (fullSubcategory (nerve (TensSuccCat Tens eObj eHom hid hcomp))
        (tensZeroObjProp Tens eObj eHom hid hcomp) : SSet.{u}) := by
  intro tensToDelta d1Edge tensSuccToDelta1 delta1Vertex0
  let e := tensSuccIsoNerve Tens eObj eHom hid hcomp
  let P := tensZeroObjProp Tens eObj eHom hid hcomp
  let F := fullSubcategory (nerve (TensSuccCat Tens eObj eHom hid hcomp)) P
  have hzero : (stdSimplex.isoNerve.{u} 1).hom.app (op ⦋0⦌) delta1Vertex0 =
      ComposableArrows.mk₀ (ULift.up (0 : Fin 2)) := ComposableArrows.ext₀ rfl
  have hrange : Subcomplex.range
      (pullback.fst tensSuccToDelta1 (SSet.const delta1Vertex0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e.inv) ≤ F := by
    rintro n _ ⟨x, rfl⟩
    refine (mem_fullSubcategory_obj _ _).2 fun v ↦ ?_
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := tensSuccToDelta1)
        (g := SSet.const delta1Vertex0)) (op ⦋0⦌))
      ((pullback tensSuccToDelta1 (SSet.const delta1Vertex0)).map v.op x)
    let p0 := pullback.fst tensSuccToDelta1 (SSet.const delta1Vertex0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    have hfst : tensSuccToDelta1.app (op ⦋0⦌) (p0.app (op ⦋0⦌)
        ((pullback tensSuccToDelta1 (SSet.const delta1Vertex0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).map v.op x)) =
        delta1Vertex0 := by
      simpa [p0] using hcond
    have he : tensSuccToDelta1 =
        e.inv ≫ nerveMap (tensSuccCatSnd Tens eObj eHom hid hcomp) ≫ (stdSimplex.isoNerve.{u} 1).inv := by
      rw [← tensSuccIsoNerve_hom_snd, Iso.inv_hom_id_assoc]
    have hval := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (· ≫ (stdSimplex.isoNerve.{u} 1).hom) he) (op ⦋0⦌))
      (p0.app (op ⦋0⦌) ((pullback tensSuccToDelta1 (SSet.const delta1Vertex0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).map v.op x))
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, NatTrans.comp_app,
      types_comp_apply] at hval
    rw [hfst, hzero] at hval
    have hnat := ConcreteCategory.congr_hom ((p0 ≫ e.inv).naturality v.op) x
    simp only [types_comp_apply] at hnat
    change (((nerve (TensSuccCat Tens eObj eHom hid hcomp)).map v.op
      ((p0 ≫ e.inv).app n x)).obj 0).fiber = ⟨0⟩
    rw [← hnat]
    exact congrArg (fun z : ComposableArrows (ULift.{u} (Fin 2)) 0 ↦ z.obj 0) hval.symm
  let toF : pullback tensSuccToDelta1 (SSet.const delta1Vertex0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶ (F : SSet.{u}) :=
    Subcomplex.lift (pullback.fst _ _ ≫ e.inv) hrange
  let fromF : (F : SSet.{u}) ⟶ pullback tensSuccToDelta1 (SSet.const delta1Vertex0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    pullback.lift (F.ι ≫ e.hom) (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, tensSuccIsoNerve_hom_snd]
      apply (cancel_mono (stdSimplex.isoNerve.{u} 1).hom).1
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, SSet.comp_const,
        SSet.const_comp, hzero]
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s
      refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
      exact (mem_fullSubcategory_obj _ _).1 s.property (SimplexCategory.const ⦋0⦌ n.unop i))
  refine
    { hom := toF
      inv := fromF
      hom_inv_id := by
        apply pullback.hom_ext
        · dsimp only [toF, fromF]
          rw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι_assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        apply (cancel_mono F.ι).1
        dsimp only [toF, fromF]
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, pullback.lift_fst, Category.assoc,
          Iso.hom_inv_id, Category.comp_id, Category.id_comp] }

theorem tensFiberZeroIso_inv_ι :
    let tensToDelta := nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up)
    let d1Edge : (Δ[1] : SSet.{u}) ⟶ deltaOpU := nerveEdge (AsSmall.up.map d1Map.op)
    let tensSuccToDelta1 := pullback.snd tensToDelta d1Edge
    let delta1Vertex0 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.objMk (OrderHom.const _ (0 : Fin 2))
    (tensFiberZeroIso Tens eObj eHom hid hcomp).inv ≫
      pullback.fst tensSuccToDelta1 (SSet.const delta1Vertex0) =
      (fullSubcategory (nerve (TensSuccCat Tens eObj eHom hid hcomp))
        (tensZeroObjProp Tens eObj eHom hid hcomp)).ι ≫
        (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom := by
  simp [tensFiberZeroIso]

end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
