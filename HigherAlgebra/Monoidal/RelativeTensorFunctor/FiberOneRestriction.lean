module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.FiberOneCofinality
public import HigherToposTheory.Chapter2.CartesianFibrations

/-!
# Inert projections `rhoTensSucc`, `etaJ`, and `rhoConeHomotopy`

For every fiber-1 object `Y` and coordinate `j : Fin (eObj Y.obj).1.arity`, constructs the unary
object `tensOneCatObj`, the inert projection `rhoTensSucc Y hY j`, the coordinate restriction
`restrictQFunctor`, the natural inert projection `etaJ`, and the cone homotopy `rhoConeHomotopy`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Simplicial CategoryTheory.Prod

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

/-- Unary object of `TensSuccCat` in fiber `1` corresponding to `(c₀, c₁)`. -/
def tensOneCatObj (c₀ c₁ : Fin 2) (h : c₀ ≤ c₁) :
    TensSuccCat Tens eObj eHom hid hcomp :=
  ⟨eObj.symm (mkTensOneObj c₀ c₁ h), ⟨1⟩, by
    have hk : (eObj (eObj.symm (mkTensOneObj c₀ c₁ h))).2.1 = 1 :=
      congrArg (fun t ↦ t.2.1) (eObj.apply_symm_apply _)
    exact congrArg (fun m ↦ AsSmall.up.obj (op ⦋m⦌)) hk⟩

/-- The inert projection `ρ_j : Y ⟶ tensOneCatObj (yC₁ Y hY j) (yC₂ Y hY j)` in `TensSuccCat`. -/
def rhoTensSucc (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :
    Y ⟶ tensOneCatObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j) := by
  let Yj := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
    (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)
  have hYj : eObj Yj.obj = mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j) :=
    eObj.apply_symm_apply _
  have hyk : (eObj Y.obj).2.1 = 1 := by have := Y.deg_nat; simp [hY] at this; exact this
  let α : (eObj Y.obj).1 ⟶ (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)).1 :=
    ρ (eObj Y.obj).1 j
  let le : ULift.{u} (Fin (eObj Y.obj).1.arity) → ULift.{u} (Fin (eObj Y.obj).1.arity) → Prop :=
    fun a b ↦ a = j ∧ b = j
  let lam : (⦋1⦌ : SimplexCategory) ⟶ ⦋(eObj Y.obj).2.1⦌ :=
    eqToHom (congrArg SimplexCategory.mk hyk.symm)
  have hprop : tensHomProp (x := eObj Y.obj) (y := mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))
      α le lam := by
    refine ⟨⟨fun a b ⟨ha, hb⟩ ↦ ⟨⟨0⟩, by simp [α, ρ, ha], by simp [α, ρ, hb]⟩,
      fun a _ ha ↦ by
        have : a = j := by dsimp [α, ρ] at ha; split_ifs at ha with h; exact Option.some.inj h; cases ha
        exact ⟨this, this⟩,
      fun _ _ _ ⟨h1, _⟩ ⟨_, h2⟩ ↦ ⟨h1, h2⟩,
      fun _ _ ⟨h1, h2⟩ _ ↦ h1.trans h2.symm,
      fun a b _ ha hb ↦ by
        have h1 : a = j := by dsimp [α, ρ] at ha; split_ifs at ha with h; exact Option.some.inj h; cases ha
        have h2 : b = j := by dsimp [α, ρ] at hb; split_ifs at hb with h; exact Option.some.inj h; cases hb
        exact Or.inl ⟨h1, h2⟩⟩, fun k ↦ ?_⟩
    have hk0 : k = ⟨0⟩ := ULift.ext (Fin.eq_zero _)
    subst hk0
    refine ⟨fun hemp ↦ (hemp j (by simp [α, ρ])).elim, ?_, ?_, ?_⟩
    · intro i₀ hi₀ _
      have hi : i₀ = j := by dsimp [α, ρ] at hi₀; split_ifs at hi₀ with h; exact Option.some.inj h; cases hi₀
      subst hi; ext; dsimp only [lam, yC₁, mkTensOneObj]; cases hyk; rfl
    · intro i₁ hi₁ _
      have hi : i₁ = j := by dsimp [α, ρ] at hi₁; split_ifs at hi₁ with h; exact Option.some.inj h; cases hi₁
      subst hi; ext; dsimp only [lam, yC₂, mkTensOneObj]; cases hyk; rfl
    · intro i i' _ _ ⟨h1, h2⟩ hne _; exact (hne (h1.trans h2.symm)).elim
  let t : TensHom (eObj Y.obj) (eObj Yj.obj) := tensHomCastBoth rfl hYj.symm ⟨((α, le), lam), hprop⟩
  exact ⟨((eHom _ _).symm t, homOfLE (by rw [hY]; exact le_rfl)), by
    have hdegY : AsSmall.up.obj (op ⦋(eObj Y.obj).2.1⦌) = delta1ToDeltaOp.obj Y.fiber := Y.deg
    have hdegYj : AsSmall.up.obj (op ⦋(eObj Yj.obj).2.1⦌) =
        delta1ToDeltaOp.obj (⟨1⟩ : ULift.{u} (Fin 2)) := Yj.deg
    change AsSmall.up.map ((eHom _ _ ((eHom _ _).symm t)).1.2).op ≫ eqToHom hdegYj =
      eqToHom hdegY ≫ delta1ToDeltaOp.map _
    rw [Equiv.apply_symm_apply]
    have hc := tensHomCastBoth_lam rfl hYj.symm ⟨((α, le), lam), hprop⟩
    simp only [eqToHom_refl, Category.id_comp] at hc
    have h1 : AsSmall.up.map t.1.2.op =
        AsSmall.up.map lam.op ≫
          eqToHom (congrArg (fun z : TensObj.{u} ↦ AsSmall.up.obj (op ⦋z.2.1⦌)) hYj) := by
      rw [← hc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [h1, Category.assoc, eqToHom_trans]
    have hY' : Y.fiber = ⟨1⟩ := hY
    cases hY'
    rw [show (homOfLE _ : (⟨1⟩ : ULift.{u} (Fin 2)) ⟶ ⟨1⟩) = 𝟙 _ from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id, Category.comp_id]
    dsimp only [lam]; cases hyk; simp⟩

theorem rhoTensSucc_fin (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :
    (tensSuccCatToFin Tens eObj eHom hid hcomp).map (rhoTensSucc Y hY j) =
      ρ (eObj Y.obj).1 j ≫ eqToHom (congrArg (fun t : TensObj.{u} ↦ t.1)
        (eObj.apply_symm_apply (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))).symm) := by
  dsimp only [tensSuccCatToFin, tensSuccCatFst, tensProjFin, rhoTensSucc]
  simp only [Functor.comp_map, Equiv.apply_symm_apply]
  generalize hZ : eObj (tensOneCatObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)).obj = Z
  have hYj : Z = mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j) := hZ ▸ eObj.apply_symm_apply _
  subst hYj; simp [tensHomCastBoth]

/-- Coordinate restriction of `q : MCoords Y hY → AsSmall SimplexCategoryᵒᵖ` to the unary factor `j`. -/
def restrictQ (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :
    MCoords (tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
      (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)) rfl → AsSmall.{u} SimplexCategoryᵒᵖ :=
  fun k ↦
    have hm : yC₁ Y hY j ≠ yC₂ Y hY j := by
      have hk := k.2
      have hYj := eObj.apply_symm_apply (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))
      have h1 : yC₁ (tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
          (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)) rfl k.1 = yC₁ Y hY j := by
        dsimp only [yC₁, tensOneCatObj]
        generalize hZ : eObj (eObj.symm (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))) = Z at hYj ⊢
        subst hYj; rfl
      have h2 : yC₂ (tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
          (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)) rfl k.1 = yC₂ Y hY j := by
        dsimp only [yC₂, tensOneCatObj]
        generalize hZ : eObj (eObj.symm (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))) = Z at hYj ⊢
        subst hYj; rfl
      rw [h1, h2] at hk; exact hk
    q ⟨j, hm⟩

def restrictQFunctor (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :
    (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) ⥤
      (MCoords (tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
        (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)) rfl → AsSmall.{u} SimplexCategoryᵒᵖ) where
  obj q := restrictQ Y hY j q
  map θ k := θ ⟨j, by
    have hk := k.2
    have hYj := eObj.apply_symm_apply (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))
    dsimp only [yC₁, yC₂, tensOneCatObj] at hk
    generalize hZ : eObj (eObj.symm (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))) = Z at hYj hk
    subst hYj; exact hk⟩

/-- The inert projection `phiObj Y hY q ⟶ phiObj Yj rfl (restrictQ Y hY j q)`. -/
def etaJ (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :
    (phiObj Y hY q).obj ⟶ (phiObj (tensOneCatObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))
      rfl (restrictQ Y hY j q)).obj := by
  let Yj := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
    (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)
  have hYj : eObj Yj.obj = mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j) :=
    eObj.apply_symm_apply _
  have hYj_arity : (eObj Yj.obj).1.arity = 1 := congrArg (fun t : TensObj.{u} ↦ t.1.arity) hYj
  let zero1 : Fin (eObj Yj.obj).1.arity := ⟨0, by omega⟩
  have hlen : blockLen Y hY q j.down = blockLen Yj rfl (restrictQ Y hY j q) zero1 := by
    dsimp only [blockLen, restrictQ]
    have h1 : yC₁ Yj rfl ⟨zero1⟩ = yC₁ Y hY j := by
      dsimp only [yC₁, Yj, tensOneCatObj]
      generalize hZ : eObj (eObj.symm (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))) = Z at hYj ⊢
      subst hYj; rfl
    have h2 : yC₂ Yj rfl ⟨zero1⟩ = yC₂ Y hY j := by
      dsimp only [yC₂, Yj, tensOneCatObj]
      generalize hZ : eObj (eObj.symm (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))) = Z at hYj ⊢
      subst hYj; rfl
    simp only [h1, h2]
    split_ifs <;> rfl
  let x := phiObjTens Y hY q
  let y := phiObjTens Yj rfl (restrictQ Y hY j q)
  let α : x.1 ⟶ y.1 :=
    ⟨fun a ↦ a.bind fun k ↦
      let p := finSigmaFinEquiv.symm k.down
      if hp : p.1 = j.down then
        some ⟨finSigmaFinEquiv ⟨zero1, Fin.cast hlen (hp ▸ p.2)⟩⟩
      else none, rfl⟩
  let le : ULift.{u} (Fin x.1.arity) → ULift.{u} (Fin x.1.arity) → Prop :=
    fun a b ↦ a = b ∧ (finSigmaFinEquiv.symm a.down).1 = j.down
  have hprop : tensHomProp (x := x) (y := y) α le (𝟙 ⦋2⦌) := by
    refine ⟨⟨fun a b ⟨hab, h1⟩ ↦ hab ▸ ⟨_, by simp [α, h1], by simp [α, h1]⟩,
      fun a u ha ↦ by
        dsimp only [α] at ha; split_ifs at ha with hp
        · exact ⟨rfl, hp⟩
        · cases ha,
      fun _ _ _ ⟨h1, h2⟩ ⟨h3, _⟩ ↦ ⟨h1.trans h3, h2⟩,
      fun _ _ ⟨h1, _⟩ _ ↦ h1,
      fun a b u ha hb ↦ by
        dsimp only [α] at ha hb; split_ifs at ha with hpa <;> split_ifs at hb with hpb
        · have heq := congrArg ULift.down (Option.some.inj (ha.trans hb.symm))
          have hsig := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective heq)).2
          have hval : (finSigmaFinEquiv.symm a.down).2.val = (finSigmaFinEquiv.symm b.down).2.val := by
            have := congrArg Fin.val hsig; simpa using this
          have hab : a = b := by
            apply ULift.ext; apply finSigmaFinEquiv.symm.injective
            cases h1 : finSigmaFinEquiv.symm a.down; cases h2 : finSigmaFinEquiv.symm b.down
            simp only [h1, h2] at hpa hpb hval; subst hpa hpb
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
          exact Or.inl ⟨hab, hpa⟩
        · cases hb
        · cases ha
        · cases ha⟩, fun u ↦ ?_⟩
    rcases hu : finSigmaFinEquiv.symm u.down with ⟨z, t⟩
    have hz : z = zero1 := Fin.ext (by have := z.isLt; omega)
    subst hz
    have hu' : u = ⟨finSigmaFinEquiv ⟨zero1, t⟩⟩ := by
      apply ULift.ext; exact (finSigmaFinEquiv.apply_symm_apply u.down).symm.trans (congrArg _ hu)
    let i₀ : ULift.{u} (Fin x.1.arity) := ⟨finSigmaFinEquiv ⟨j.down, Fin.cast hlen.symm t⟩⟩
    have hi0 : α.toFun (some i₀) = some u := by
      simp [α, i₀, hu']
    have huniq : ∀ i, α.toFun (some i) = some u → i = i₀ := by
      intro i hi
      dsimp only [α] at hi; split_ifs at hi with hp
      · have heq := congrArg ULift.down (Option.some.inj hi)
        rw [hu'] at heq
        have hsig := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective heq)).2
        have hval : (finSigmaFinEquiv.symm i.down).2.val = t.val := by
          have := congrArg Fin.val hsig; simpa using this
        apply ULift.ext; apply finSigmaFinEquiv.symm.injective
        cases h1 : finSigmaFinEquiv.symm i.down
        simp only [h1] at hp hval; subst hp
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa [i₀] using hval)))
      · cases hi
    have h1 : yC₁ Yj rfl ⟨zero1⟩ = yC₁ Y hY j := by
      dsimp only [yC₁, Yj, tensOneCatObj]
      generalize hZ : eObj (eObj.symm (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))) = Z at hYj ⊢
      subst hYj; rfl
    have h2 : yC₂ Yj rfl ⟨zero1⟩ = yC₂ Y hY j := by
      dsimp only [yC₂, Yj, tensOneCatObj]
      generalize hZ : eObj (eObj.symm (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))) = Z at hYj ⊢
      subst hYj; rfl
    refine ⟨fun hemp ↦ (hemp i₀ hi0).elim, ?_, ?_, fun i i' _ _ ⟨heq, _⟩ hne _ ↦ (hne heq).elim⟩
    · intro i hi _
      obtain rfl := huniq i hi
      change blockC₁ Yj rfl (restrictQ Y hY j q) (finSigmaFinEquiv.symm u.down).1
          (finSigmaFinEquiv.symm u.down).2 =
        blockC₁ Y hY q (finSigmaFinEquiv.symm i₀.down).1 (finSigmaFinEquiv.symm i₀.down).2
      rw [hu]; simp [i₀, blockC₁, h1, h2]
    · intro i hi _
      obtain rfl := huniq i hi
      change blockC₂ Yj rfl (restrictQ Y hY j q) (finSigmaFinEquiv.symm u.down).1
          (finSigmaFinEquiv.symm u.down).2 =
        blockC₂ Y hY q (finSigmaFinEquiv.symm i₀.down).1 (finSigmaFinEquiv.symm i₀.down).2
      rw [hu]; simp [i₀, blockC₂, h1, h2, restrictQ]
  let h0 : eObj (phiObj Y hY q).obj.obj = x := eObj.apply_symm_apply _
  let h1 : eObj (phiObj Yj rfl (restrictQ Y hY j q)).obj.obj = y := eObj.apply_symm_apply _
  let t := tensHomCastBoth h0 h1 ⟨((α, le), 𝟙 ⦋2⦌), hprop⟩
  exact ⟨((eHom _ _).symm t, 𝟙 (⟨0⟩ : ULift.{u} (Fin 2))), by
    have hdegQ : AsSmall.up.obj (op ⦋(eObj (phiObj Y hY q).obj.obj).2.1⦌) =
        delta1ToDeltaOp.obj (⟨0⟩ : ULift.{u} (Fin 2)) := (phiObj Y hY q).obj.deg
    have hdegQj : AsSmall.up.obj (op ⦋(eObj (phiObj Yj rfl (restrictQ Y hY j q)).obj.obj).2.1⦌) =
        delta1ToDeltaOp.obj (⟨0⟩ : ULift.{u} (Fin 2)) := (phiObj Yj rfl (restrictQ Y hY j q)).obj.deg
    change AsSmall.up.map ((eHom _ _ ((eHom _ _).symm t)).1.2).op ≫ eqToHom hdegQj =
      eqToHom hdegQ ≫ delta1ToDeltaOp.map (𝟙 (⟨0⟩ : ULift.{u} (Fin 2)))
    rw [Equiv.apply_symm_apply]
    have hc := tensHomCastBoth_lam h0 h1 ⟨((α, le), 𝟙 ⦋2⦌), hprop⟩
    change AsSmall.up.map t.1.2.op ≫ eqToHom _ = eqToHom _ ≫ AsSmall.up.map (𝟙 ⦋2⦌).op at hc
    rw [op_id, CategoryTheory.Functor.map_id, Category.comp_id] at hc
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact hc⟩

theorem etaJ_isInert (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :
    IsInert ((tensSuccCatToFin Tens eObj eHom hid hcomp).map (etaJ Y hY j q)) := by
  let Yj := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
    (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)
  dsimp only [tensSuccCatToFin, tensSuccCatFst, tensProjFin, etaJ]
  simp only [Functor.comp_map, Equiv.apply_symm_apply]
  have h0 := eObj.apply_symm_apply (phiObjTens Y hY q)
  have h1 := eObj.apply_symm_apply (phiObjTens Yj rfl (restrictQ Y hY j q))
  generalize hX : eObj (phiObj Y hY q).obj.obj = X at h0
  generalize hZ : eObj (phiObj Yj rfl (restrictQ Y hY j q)).obj.obj = Z at h1
  subst h0 h1; simp only [tensHomCastBoth]
  have hYj : eObj Yj.obj = mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j) :=
    eObj.apply_symm_apply _
  have hYj_arity : (eObj Yj.obj).1.arity = 1 := congrArg (fun t : TensObj.{u} ↦ t.1.arity) hYj
  intro u
  rcases hu : finSigmaFinEquiv.symm u.down with ⟨z, t⟩
  have hz : z.val = 0 := by omega
  have hu' : u = ⟨finSigmaFinEquiv ⟨⟨0, by omega⟩, (Fin.ext hz : z = ⟨0, by omega⟩) ▸ t⟩⟩ := by
    apply ULift.ext; exact (finSigmaFinEquiv.apply_symm_apply u.down).symm.trans (by
      rw [hu]; congr 1; cases Fin.ext hz; rfl)
  refine ⟨some ⟨finSigmaFinEquiv ⟨j.down, Fin.cast _ ((Fin.ext hz : z = ⟨0, by omega⟩) ▸ t)⟩⟩,
    by simp [hu'], ?_⟩
  rintro (_ | i) hi
  · cases hi
  · dsimp only at hi; split_ifs at hi with hp
    · have heq := congrArg ULift.down (Option.some.inj hi)
      rw [hu'] at heq
      have hsig := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective heq)).2
      have hval : (finSigmaFinEquiv.symm i.down).2.val = t.val := by
        have := congrArg Fin.val hsig; simpa using this
      congr 1; apply ULift.ext; apply finSigmaFinEquiv.symm.injective
      cases h2 : finSigmaFinEquiv.symm i.down
      simp only [h2] at hp hval; subst hp
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using hval)))
    · cases hi

theorem etaJ_natural (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    {q q' : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ} (θ : q ⟶ q') :
    tensTwoIncl.map (phiMap Y hY θ) ≫ etaJ Y hY j q' =
      etaJ Y hY j q ≫ tensTwoIncl.map (phiMap _ rfl ((restrictQFunctor Y hY j).map θ)) := by
  let Yj := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
    (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)
  apply Subtype.ext; refine Prod.ext ?_ (Subsingleton.elim _ _)
  apply (eHom _ _).injective; apply Subtype.ext; rw [hcomp, hcomp]
  dsimp only [phiMap, etaJ, tensTwoIncl]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h0 := eObj.apply_symm_apply (phiObjTens Y hY q)
  have h1 := eObj.apply_symm_apply (phiObjTens Y hY q')
  have h2 := eObj.apply_symm_apply (phiObjTens Yj rfl (restrictQ Y hY j q))
  have h3 := eObj.apply_symm_apply (phiObjTens Yj rfl (restrictQ Y hY j q'))
  generalize eObj (phiObj Y hY q).obj.obj = X0 at h0
  generalize eObj (phiObj Y hY q').obj.obj = X1 at h1
  generalize eObj (phiObj Yj rfl (restrictQ Y hY j q)).obj.obj = X2 at h2
  generalize eObj (phiObj Yj rfl (restrictQ Y hY j q')).obj.obj = X3 at h3
  subst h0 h1 h2 h3; simp only [tensHomCastBoth]
  have hYj : eObj Yj.obj = mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j) :=
    eObj.apply_symm_apply _
  have hYj_arity : (eObj Yj.obj).1.arity = 1 := congrArg (fun t : TensObj.{u} ↦ t.1.arity) hYj
  let zero1 : Fin (eObj Yj.obj).1.arity := ⟨0, by omega⟩
  have h1c : yC₁ Yj rfl ⟨zero1⟩ = yC₁ Y hY j := by
    dsimp only [yC₁, Yj, tensOneCatObj]
    generalize eObj (eObj.symm (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))) = Z at hYj ⊢
    subst hYj; rfl
  have h2c : yC₂ Yj rfl ⟨zero1⟩ = yC₂ Y hY j := by
    dsimp only [yC₂, Yj, tensOneCatObj]
    generalize eObj (eObj.symm (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))) = Z at hYj ⊢
    subst hYj; rfl
  have hα : (phiMapTens Y hY θ).1.1.1 ≫ _ = _ ≫ (phiMapTens Yj rfl ((restrictQFunctor Y hY j).map θ)).1.1.1 := by
    apply Pointed.Hom.ext; funext a; cases a with
    | none => rfl
    | some k =>
      change Option.bind (some _) _ = Option.bind _ _
      simp only [Option.bind_some, phiMapTens, Equiv.symm_apply_apply]
      split_ifs with hp
      · simp only [Option.bind_some, Option.map_some, Equiv.symm_apply_apply]
        congr 2; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        simp only [h1c, h2c, hp]
        split_ifs with hm
        · rfl
        · rfl
      · rfl
  refine Prod.ext (Prod.ext hα ?_) (by simp)
  funext a b; apply propext
  constructor
  · rintro ⟨p, p', hp, hp', ⟨rfl, hpf⟩, himp⟩
    have haf : (finSigmaFinEquiv.symm a.down).1 = j.down := by
      have h1' : (finSigmaFinEquiv.symm p.down).1 = (finSigmaFinEquiv.symm a.down).1 := by
        simpa [phiMapTens] using congrArg (fun z : Option (ULift.{u} (Fin _)) ↦
          z.map fun w ↦ (finSigmaFinEquiv.symm w.down).1) hp.symm
      exact h1'.symm.trans hpf
    have hbf : (finSigmaFinEquiv.symm b.down).1 = j.down := by
      have h1' : (finSigmaFinEquiv.symm p.down).1 = (finSigmaFinEquiv.symm b.down).1 := by
        simpa [phiMapTens] using congrArg (fun z : Option (ULift.{u} (Fin _)) ↦
          z.map fun w ↦ (finSigmaFinEquiv.symm w.down).1) hp'.symm
      exact h1'.symm.trans hpf
    refine ⟨_, _, by simp [haf], by simp [hbf], ⟨?_, ?_⟩, fun heq ↦ ?_⟩
    · have ha' := congrArg (fun f : (phiObjTens Y hY q).1 ⟶ (phiObjTens Yj rfl (restrictQ Y hY j q')).1 ↦
        f.toFun (some a)) hα
      have hb' := congrArg (fun f : (phiObjTens Y hY q).1 ⟶ (phiObjTens Yj rfl (restrictQ Y hY j q')).1 ↦
        f.toFun (some b)) hα
      dsimp only [CategoryStruct.comp, Pointed.Hom.comp_toFun, Function.comp_apply] at ha' hb'
      rw [hp] at ha'; rw [hp'] at hb'
      simp only [haf, hbf, ↓reduceDIte] at ha' hb'
      exact ha'.symm.trans hb'
    · simp only [Equiv.symm_apply_apply]; exact (himp rfl).2
    · have hv : (finSigmaFinEquiv.symm a.down).2.val = (finSigmaFinEquiv.symm b.down).2.val := by
        have := congrArg (fun z : ULift.{u} (Fin _) ↦ (finSigmaFinEquiv.symm z.down).2.val) heq
        simpa using this
      refine ⟨?_, haf⟩
      apply ULift.ext; apply finSigmaFinEquiv.symm.injective
      cases h1' : finSigmaFinEquiv.symm a.down; cases h2' : finSigmaFinEquiv.symm b.down
      simp only [h1', h2'] at haf hbf hv; subst haf hbf
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
  · rintro ⟨q₁, q₂, hq1, hq2, ⟨heq, hle⟩, himp⟩
    have haf : (finSigmaFinEquiv.symm a.down).1 = j.down := by
      dsimp only at hq1; split_ifs at hq1 with h; exact h; cases hq1
    have hbf : (finSigmaFinEquiv.symm b.down).1 = j.down := by
      dsimp only at hq2; split_ifs at hq2 with h; exact h; cases hq2
    have hpa : (phiMapTens Y hY θ).1.1.1.toFun (some a) = (phiMapTens Y hY θ).1.1.1.toFun (some b) := by
      have ha' := congrArg (fun f : (phiObjTens Y hY q).1 ⟶ (phiObjTens Yj rfl (restrictQ Y hY j q')).1 ↦
        f.toFun (some a)) hα
      have hb' := congrArg (fun f : (phiObjTens Y hY q).1 ⟶ (phiObjTens Yj rfl (restrictQ Y hY j q')).1 ↦
        f.toFun (some b)) hα
      dsimp only [CategoryStruct.comp, Pointed.Hom.comp_toFun, Function.comp_apply] at ha' hb'
      rw [hq1] at ha'; rw [hq2] at hb'
      have htot := ha'.trans (heq.trans hb'.symm)
      simp only [phiMapTens, Option.map_some, Equiv.symm_apply_apply, haf, hbf, ↓reduceDIte] at htot ⊢
      have := congrArg ULift.down (Option.some.inj htot)
      have hsig := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective this)).2
      have hval : (if h : yC₁ Y hY ⟨j.down⟩ ≠ yC₂ Y hY ⟨j.down⟩ then
          (Fin.cast _ (cutMap (AsSmall.down.map (θ ⟨⟨j.down⟩, h⟩)).unop (Fin.cast _ (finSigmaFinEquiv.symm a.down).2))).val else 0) =
          (if h : yC₁ Y hY ⟨j.down⟩ ≠ yC₂ Y hY ⟨j.down⟩ then
          (Fin.cast _ (cutMap (AsSmall.down.map (θ ⟨⟨j.down⟩, h⟩)).unop (Fin.cast _ (finSigmaFinEquiv.symm b.down).2))).val else 0) := by
        simpa using congrArg Fin.val hsig
      congr 2
      cases h1' : finSigmaFinEquiv.symm a.down; cases h2' : finSigmaFinEquiv.symm b.down
      simp only [h1', h2'] at haf hbf hval; subst haf hbf
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      split_ifs at hval ⊢ with hm
      · exact hval
      · exact hval
    refine ⟨_, _, rfl, hpa.symm, ⟨rfl, by simp [phiMapTens, haf]⟩, fun _ ↦ ⟨hpa, ?_⟩⟩
    have hq1' := Option.some.inj (by simpa [haf] using hq1)
    have hq2' := Option.some.inj (by simpa [hbf] using hq2)
    rw [← hq1', ← hq2'] at hle
    simpa using hle

theorem etaJ_comp_phiHom (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :
    etaJ Y hY j q ≫ phiHom _ rfl (restrictQ Y hY j q) = phiHom Y hY q ≫ rhoTensSucc Y hY j := by
  let Yj := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
    (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)
  apply Subtype.ext; refine Prod.ext ?_ (Subsingleton.elim _ _)
  apply (eHom _ _).injective; apply Subtype.ext; rw [hcomp, hcomp]
  dsimp only [etaJ, phiHom, rhoTensSucc]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h0 := eObj.apply_symm_apply (phiObjTens Y hY q)
  have h1 := eObj.apply_symm_apply (phiObjTens Yj rfl (restrictQ Y hY j q))
  have hYj := eObj.apply_symm_apply (mkTensOneObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j))
  generalize eObj (phiObj Y hY q).obj.obj = X0 at h0
  generalize eObj (phiObj Yj rfl (restrictQ Y hY j q)).obj.obj = X1 at h1
  generalize eObj Yj.obj = Z at hYj
  subst h0 h1 hYj; simp only [tensHomCastBoth, tensHomCastLeft]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · apply Pointed.Hom.ext; funext a; cases a with
    | none => rfl
    | some k =>
      change Option.map _ _ = _
      dsimp only [phiHomTens, ρ]
      split_ifs with hp hq
      · simp [Option.map_some]
      · exfalso; exact hq (congrArg (fun d ↦ some (ULift.up d)) hp)
      · exfalso; exact hp (congrArg ULift.down (Option.some.inj hq))
      · rfl
  · funext a b; apply propext; constructor
    · rintro ⟨p, p', hp, hp', ⟨_, hle⟩, _⟩
      have haf : (finSigmaFinEquiv.symm a.down).1 = j.down := by
        dsimp only at hp; split_ifs at hp with h; exact h; cases hp
      have hbf : (finSigmaFinEquiv.symm b.down).1 = j.down := by
        dsimp only at hp'; split_ifs at hp' with h; exact h; cases hp'
      have hp1 := Option.some.inj (by simpa [haf] using hp)
      have hp2 := Option.some.inj (by simpa [hbf] using hp')
      rw [← hp1, ← hp2] at hle; simp only [Equiv.symm_apply_apply] at hle
      exact ⟨_, _, rfl, rfl, ⟨by simp [haf], by simp [hbf]⟩, fun _ ↦ ⟨haf.trans hbf.symm, hle⟩⟩
    · rintro ⟨p, p', hp, hp', ⟨hpa, hpb⟩, himp⟩
      have haf : (finSigmaFinEquiv.symm a.down).1 = j.down := by
        have := congrArg ULift.down (Option.some.inj hp); simpa [phiHomTens, hpa] using this.symm
      have hbf : (finSigmaFinEquiv.symm b.down).1 = j.down := by
        have := congrArg ULift.down (Option.some.inj hp'); simpa [phiHomTens, hpb] using this.symm
      have hle := (himp (hpa.trans hpb.symm)).2
      refine ⟨_, _, by simp [haf], by simp [hbf], ⟨rfl, by simpa using hle⟩, fun heq ↦ ?_⟩
      have hv : (finSigmaFinEquiv.symm a.down).2.val = (finSigmaFinEquiv.symm b.down).2.val := by
        have := congrArg (fun z : ULift.{u} (Fin _) ↦ (finSigmaFinEquiv.symm z.down).2.val) heq
        simpa using this
      refine ⟨?_, haf⟩
      apply ULift.ext; apply finSigmaFinEquiv.symm.injective
      cases h1' : finSigmaFinEquiv.symm a.down; cases h2' : finSigmaFinEquiv.symm b.down
      simp only [h1', h2'] at haf hbf hv; subst haf hbf
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
  · have hyk : (eObj Y.obj).2.1 = 1 := by have := Y.deg_nat; simp [hY] at this; exact this
    cases hyk; simp [phiHomTens]

/-- The functor on `Join T RelPt × ULift (Fin 2)` realizing the natural transformation `etaJ` /
`rhoTensSucc` from `phiFunctor Y hY` to `restrictQFunctor Y hY j ⋙ phiFunctor Y_j rfl`. -/
def rhoConeJoinFunctor (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :
    Join (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) RelPt.{u} × ULift.{u} (Fin 2) ⥤
      TensSuccCat Tens eObj eHom hid hcomp :=
  let Yj := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
    (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)
  let L₁ := phiFunctor Y hY
  let L₂ := restrictQFunctor Y hY j ⋙ phiFunctor Yj rfl
  let τ : relJoinFunctor L₁ ⟶ relJoinFunctor L₂ :=
    { app := fun
        | .left q => etaJ Y hY j q
        | .right _ => rhoTensSucc Y hY j
      naturality := by
        rintro (q₁ | ⟨⟨⟩⟩) (q₂ | ⟨⟨⟩⟩) f
        · exact etaJ_natural Y hY j f.down
        · exact etaJ_comp_phiHom Y hY j q₁
        · exact PEmpty.elim f
        · simp }
  { obj p := if p.2.down = 0 then (relJoinFunctor L₁).obj p.1 else (relJoinFunctor L₂).obj p.1
    map {p q} f :=
      if hp : p.2.down = 0 then
        if hq : q.2.down = 0 then
          eqToHom (by simp [hp]) ≫ (relJoinFunctor L₁).map f.1 ≫ eqToHom (by simp [hq])
        else
          eqToHom (by simp [hp]) ≫ (relJoinFunctor L₁).map f.1 ≫ τ.app q.1 ≫ eqToHom (by simp [hq])
      else
        have hq : q.2.down ≠ 0 := by
          have hle : p.2.down.val ≤ q.2.down.val := f.2.down.down
          intro h0; exact hp (Fin.ext (by omega))
        eqToHom (by simp [hp]) ≫ (relJoinFunctor L₂).map f.1 ≫ eqToHom (by simp [hq])
    map_id p := by
      by_cases hp : p.2.down = 0 <;> simp [hp]
    map_comp {p q r} f g := by
      by_cases hp : p.2.down = 0 <;> by_cases hq : q.2.down = 0 <;> by_cases hr : r.2.down = 0
      · simp [hp, hq, hr]
      · simp [hp, hq, hr, Category.assoc]
      · have hle : q.2.down.val ≤ r.2.down.val := g.2.down.down
        exact (hq (Fin.ext (by omega))).elim
      · simp [hp, hq, hr, Category.assoc, τ.naturality]
      · have hle : p.2.down.val ≤ q.2.down.val := f.2.down.down
        exact (hp (Fin.ext (by omega))).elim
      · have hle : p.2.down.val ≤ q.2.down.val := f.2.down.down
        exact (hp (Fin.ext (by omega))).elim
      · have hle : p.2.down.val ≤ r.2.down.val := (f.2 ≫ g.2).down.down
        exact (hp (Fin.ext (by omega))).elim
      · simp [hp, hq, hr] }

/-- The cone homotopy `(K_Y ⋆ Δ[0]) ⊗ Δ[1] ⟶ C` projecting `Y` to `Y_j` via `etaJ` on the base
and `rhoTensSucc Y hY j` at the apex, postcomposed with `F' : nerve TensSuccCat ⟶ C`. -/
def rhoConeHomotopy (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    {C : SSet.{u}} (F' : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ C) :
    SSet.Homotopy
      (relCostructuredCone (phiFunctor Y hY) ≫ F')
      (simplicialJoinBifunctor.map (nerveMap (restrictQFunctor Y hY j) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        relCostructuredCone (phiFunctor (tensOneCatObj (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)) rfl) ≫ F') := by
  let T := MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ
  let Yj := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
    (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)
  let eProd : nerve (Join T RelPt.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
      nerve (Join T RelPt.{u} × ULift.{u} (Fin 2)) :=
    (𝟙 _ ⊗ₘ (stdSimplex.isoNerve.{u} 1).hom) ≫ (nerveProdComparison _ _).inv
  let hBase : simplicialJoin (nerve T) (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
      nerve (TensSuccCat Tens eObj eHom hid hcomp) :=
    (relJoinPt T ▷ (Δ[1] : SSet.{u})) ≫ eProd ≫ nerveMap (rhoConeJoinFunctor Y hY j)
  refine
    { h := hBase ≫ F'
      h₀ := by
        rw [← Category.assoc]; congr 1
        dsimp only [hBase, eProd, relCostructuredCone]
        rw [SSet.ι₀_comp_assoc]
        congr 1
        ext n x
        refine ComposableArrows.ext (fun _ ↦ by simp [rhoConeJoinFunctor, nerveProdComparison])
          (fun _ _ ↦ by simp [rhoConeJoinFunctor, nerveProdComparison])
      h₁ := by
        rw [← Category.assoc, ← Category.assoc, map_relCostructuredCone]; congr 1
        dsimp only [hBase, eProd, relCostructuredCone]
        rw [SSet.ι₁_comp_assoc]
        congr 1
        ext n x
        refine ComposableArrows.ext (fun _ ↦ by simp [rhoConeJoinFunctor, nerveProdComparison])
          (fun _ _ ↦ by simp [rhoConeJoinFunctor, nerveProdComparison])
      rel := by ext _ ⟨x, _⟩; exact x.property.elim }

private theorem lift_const_eProd_rhoConeJoinFunctor
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    (w : Join (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) RelPt.{u}) :
    lift (SSet.const (nerveVertex w)) (𝟙 (Δ[1] : SSet.{u})) ≫
      ((𝟙 _ ⊗ₘ (stdSimplex.isoNerve.{u} 1).hom) ≫ (nerveProdComparison _ _).inv) ≫
      nerveMap (rhoConeJoinFunctor Y hY j) =
      nerveEdge (match w with
        | .left q => etaJ Y hY j q
        | .right _ => rhoTensSucc Y hY j) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply SSet.yonedaEquiv]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
  · fin_cases i
    · cases w <;> simp [rhoConeJoinFunctor, nerveProdComparison]
    · cases w <;> simp [rhoConeJoinFunctor, nerveProdComparison]
  · cases i with
    | zero =>
      cases w <;> simp [rhoConeJoinFunctor, nerveProdComparison, relJoinFunctor]
    | succ m => dsimp at hi; omega

theorem rhoConeHomotopy_inl (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    {C : SSet.{u}} (F' : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ C)
    (qx : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :
    SSet.yonedaEquiv.symm
      (homEdge (rhoConeHomotopy Y hY j F')
        ((simplicialJoinInl _ (Δ[0] : SSet.{u})).app (op ⦋0⦌) (nerveVertex qx))).edge =
      nerveEdge (etaJ Y hY j qx) ≫ F' := by
  rw [homEdge_yoneda]
  dsimp only [rhoConeHomotopy]
  rw [← Category.assoc]; congr 1
  rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight]
  have hconst : SSet.const ((simplicialJoinInl _ (Δ[0] : SSet.{u})).app (op ⦋0⦌) (nerveVertex qx)) ≫
      relJoinPt (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) =
      SSet.const (nerveVertex (Join.left qx : Join _ RelPt.{u})) := by
    rw [SSet.const_comp]
    congr 1
    have h1 := congrFun (congrArg (fun m ↦ m.hom)
      (congrArg (fun f ↦ f.app (op ⦋0⦌)) (inl_relJoinPt (T := MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ))))
      (nerveVertex qx)
    exact h1.trans (ComposableArrows.ext₀ rfl)
  rw [hconst, Category.assoc]
  exact lift_const_eProd_rhoConeJoinFunctor Y hY j (Join.left qx)

theorem rhoConeHomotopy_apex (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
    {C : SSet.{u}} (F' : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ C) :
    SSet.yonedaEquiv.symm
      (homEdge (rhoConeHomotopy Y hY j F') (simplicialRightConeVertex _)).edge =
      nerveEdge (rhoTensSucc Y hY j) ≫ F' := by
  rw [homEdge_yoneda]
  dsimp only [rhoConeHomotopy]
  rw [← Category.assoc]; congr 1
  rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight]
  have hconst : SSet.const (simplicialRightConeVertex (nerve (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ))) ≫
      relJoinPt (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) =
      SSet.const (nerveVertex (Join.right relPt : Join _ RelPt.{u})) := by
    have h0 : SSet.const (simplicialRightConeVertex (nerve (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ))) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
          simplicialJoinInr (nerve (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ)) (Δ[0] : SSet.{u}) := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply SSet.yonedaEquiv]
      rfl
    rw [h0, Category.assoc, inr_relJoinPt, SSet.comp_const]
  rw [hconst, Category.assoc]
  exact lift_const_eProd_rhoConeJoinFunctor Y hY j (Join.right relPt)

end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
