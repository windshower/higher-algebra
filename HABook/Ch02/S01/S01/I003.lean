module

public import HASpec.Ch02.S01.S01.I003
import HigherAlgebra.SimplicialSet.ProductSimplices

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherAlgebra.ProductSimplices
open CartesianMonoidalCategory (fst lift snd)
open scoped Simplicial

universe u v w

namespace HABook

private theorem eval_lift {J : Type w} [Finite J] {A : J → SSet.{v}} {B C D : SSet.{v}}
    (f : ∀ j, B ⟶ A j) (g : B ⟶ C) (k : (∏ᶜ A) ⊗ C ⟶ D)
    {n : SimplexCategoryᵒᵖ} (z : B.obj n) :
    (lift (Pi.lift f) g ≫ k).app n z =
      k.app n ((toFamilyEquiv A n).symm (fun j => (f j).app n z), g.app n z) := by
  rw [pack_lift]
  rfl

private theorem eval_first {J : Type w} [Finite J] (A : J → SSet.{v}) (B : SSet.{v}) (j : J)
    {n : SimplexCategoryᵒᵖ} (z : ((∏ᶜ A) ⊗ B).obj n) :
    (fst (∏ᶜ A) B ≫ Pi.π A j).app n z = (Pi.π A j).app n z.1 := rfl

private theorem eval_second {J : Type w} [Finite J] (A : J → SSet.{v}) (B C : SSet.{v}) (j : J)
    {n : SimplexCategoryᵒᵖ} (z : (B ⊗ (∏ᶜ A) ⊗ C).obj n) :
    (snd B ((∏ᶜ A) ⊗ C) ≫ fst (∏ᶜ A) C ≫ Pi.π A j).app n z =
      (Pi.π A j).app n z.2.1 := rfl

private theorem eval_third (A B C : SSet.{v}) {n : SimplexCategoryᵒᵖ} (z : (A ⊗ B ⊗ C).obj n) :
    (snd A (B ⊗ C) ≫ snd B C).app n z = z.2.2 := rfl

private theorem eval_right {A B C D : SSet.{v}} (g : B ⟶ C) (h : A ⊗ C ⟶ D)
    {n : SimplexCategoryᵒᵖ} (z : (A ⊗ B).obj n) :
    (A ◁ g ≫ h).app n z = h.app n (z.1, g.app n z.2) := rfl

-- Evaluate the inner substitutions in the associativity diagram. The fiber
-- over k selects the coordinates indexed by f ⟨k, a⟩ from the first product.
private theorem eval_nested {J K : Type w} [Finite J] [Finite K]
    (A : J → SSet.{v}) (B : K → SSet.{v}) (C : SSet.{v}) {D : K → SSet.{v}}
    {F : K → Type w} [∀ k, Finite (F k)] (f : (Σ k, F k) ≃ J)
    (d : ∀ k, (∏ᶜ fun a => A (f ⟨k, a⟩)) ⊗ B k ⟶ D k)
    {n : SimplexCategoryᵒᵖ} (φ : ∀ j, (A j).obj n) (ψ : ∀ k, (B k).obj n) (χ : C.obj n) :
    let P := ∏ᶜ A
    let Q := ∏ᶜ B
    let z : (P ⊗ Q ⊗ C).obj n := ((toFamilyEquiv A n).symm φ, (toFamilyEquiv B n).symm ψ, χ)
    (fun k => (lift (Pi.lift fun a => fst P (Q ⊗ C) ≫ Pi.π A (f ⟨k, a⟩))
      (snd P (Q ⊗ C) ≫ fst Q C ≫ Pi.π B k) ≫ d k).app n z) =
    fun k => (d k).app n
      ((toFamilyEquiv (fun a => A (f ⟨k, a⟩)) n).symm (fun a => φ (f ⟨k, a⟩)), ψ k) := by
  intro P Q z
  funext k
  rw [eval_lift, eval_second]
  apply congrArg ((d k).app n)
  refine Prod.ext (congrArg (toFamilyEquiv _ n).symm ?_) (proj_pack B ψ k)
  funext a
  rw [eval_first]
  exact proj_pack A φ _

set_option maxHeartbeats 600000 in
/-- Higher Algebra, Variant 2.1.1.3. Simplicial substitution and natural degreewise
substitution give equivalent operad structures, with the same units and colors. -/
theorem simplicialColoredOperad : HASpec.simplicialColoredOperad.{u,v,w} := by
  unfold HASpec.simplicialColoredOperad
  intro Comp Laws DComp DLaws O Mul one
  -- Evaluate a composition map on the simplex with prescribed coordinates.
  let read (c : Comp O Mul) : DComp O Mul :=
    fun {n I J} _ _ {F} _ e {X W Y Z} h φ ψ =>
      (c e h).app n ((toFamilyEquiv (fun j => Mul (F j) (W j) (Y j)) n).symm φ, ψ)
  have laws (c : Comp O Mul) : Laws O Mul one c ↔ DLaws O Mul one (read c) := by
    constructor
    · rintro ⟨hl, hright, ha⟩
      constructor
      · intro m n s I J _ _ F _ e X W Y Z h φ ψ
        let A := fun j => Mul (F j) (W j) (Y j)
        let z : ((∏ᶜ A) ⊗ Mul J Y Z).obj m := ((toFamilyEquiv A m).symm φ, ψ)
        have eq := ConcreteCategory.congr_hom ((c e (Y := Y) (Z := Z) h).naturality s) z
        change (Mul I X Z).map s ((c e h).app m z) = (c e h).app n
          ((toFamilyEquiv A n).symm (fun j => (A j).map s (φ j)), (Mul J Y Z).map s ψ)
        rw [← pack_naturality]
        exact eq.symm
      intro n
      refine ⟨?_, ?_, ?_⟩
      · intro I _ X Y φ
        have eq := ConcreteCategory.congr_hom (NatTrans.congr_app (@hl I _ X Y) n) φ
        rw [eval_lift] at eq
        exact eq
      · intro I _ X Y φ
        have eq := ConcreteCategory.congr_hom (NatTrans.congr_app (@hright I _ X Y) n) φ
        rw [eval_lift] at eq
        exact eq
      · intro I J K _ _ _ G F H _ _ _ g f h r hr W X Y Z φ ψ χ
        let A := fun j => Mul (G j) (fun x => W (g ⟨j, x⟩)) (X j)
        let B := fun k => Mul (F k) (fun a => X (f ⟨k, a⟩)) (Y k)
        let z : ((∏ᶜ A) ⊗ (∏ᶜ B) ⊗ Mul K Y Z).obj n :=
          ((toFamilyEquiv A n).symm φ, (toFamilyEquiv B n).symm ψ, χ)
        have eq := ConcreteCategory.congr_hom
          (NatTrans.congr_app (ha g f h r hr (W := W) (X := X) (Y := Y) (Z := Z)) n) z
        rw [eval_lift, eval_right, eval_third] at eq
        let D := fun k => Mul (H k) (fun x => W (h ⟨k, x⟩)) (Y k)
        have inner := eval_nested A B (Mul K Y Z) (D := D) f
          (fun k => c (r k) (fun a x => congrArg W (hr k a x))) φ ψ χ
        dsimp only at inner
        erw [inner] at eq
        exact eq
    · -- Every simplex is obtained from a family, so the degreewise equations
      -- imply the original diagrams by extensionality.
      rintro ⟨_, hd⟩
      refine ⟨?_, ?_, ?_⟩
      · intro I _ X Y
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        intro φ
        rw [eval_lift]
        exact (hd n).1 φ
      · intro I _ X Y
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        intro φ
        rw [eval_lift]
        exact (hd n).2.1 φ
      · intro I J K _ _ _ G F H _ _ _ g f h r hr W X Y Z
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        rintro ⟨a, b, χ⟩
        obtain ⟨φ, rfl⟩ := (toFamilyEquiv _ n).symm.surjective a
        obtain ⟨ψ, rfl⟩ := (toFamilyEquiv _ n).symm.surjective b
        let A := fun j => Mul (G j) (fun x => W (g ⟨j, x⟩)) (X j)
        let B := fun k => Mul (F k) (fun a => X (f ⟨k, a⟩)) (Y k)
        let D := fun k => Mul (H k) (fun x => W (h ⟨k, x⟩)) (Y k)
        have inner := eval_nested A B (Mul K Y Z) (D := D) f
          (fun k => c (r k) (fun a x => congrArg W (hr k a x))) φ ψ χ
        dsimp only at inner
        erw [eval_lift, eval_right, eval_third, inner]
        exact (hd n).2.2 g f h r hr φ ψ χ
  let Φ : {c : Comp O Mul // Laws O Mul one c} → {d : DComp O Mul // DLaws O Mul one d} :=
    fun c => ⟨read c.1, (laws c.1).mp c.2⟩
  have bij : Function.Bijective Φ := by
    constructor
    · intro c c' h
      have eq : Eq (α := DComp O Mul) (read c.val) (read c'.val) := congrArg Subtype.val h
      apply Subtype.ext
      funext I J _ _ F _ e X W Y Z a
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨x, y⟩
      obtain ⟨φ, rfl⟩ := (toFamilyEquiv _ n).symm.surjective x
      exact congrArg (fun d : DComp O Mul => d (n := n) e a φ y) eq
    · rintro ⟨d, hd⟩
      -- Naturality of the degreewise operation is precisely the condition for
      -- its values on the projections to assemble into a simplicial map.
      let c : Comp O Mul := fun {I J} _ _ {F} _ e {X W Y Z} h =>
        let A := fun j => Mul (F j) (W j) (Y j)
        { app := fun n => TypeCat.ofHom fun z =>
            d (Y := Y) (Z := Z) e h (fun j => (Pi.π A j).app n z.1) z.2
          naturality := by
            intro m n s
            apply ConcreteCategory.hom_ext
            intro z
            refine Eq.trans ?_ (hd.1 s (Y := Y) (Z := Z) e h
              (fun j => (Pi.π A j).app m z.1) z.2).symm
            change d (Y := Y) (Z := Z) e h
              (fun j => (Pi.π A j).app n ((∏ᶜ A).map s z.1)) _ = _
            apply congrArg (fun v => d e h v ((Mul J Y Z).map s z.2))
            funext j
            exact ConcreteCategory.congr_hom ((Pi.π A j).naturality s) z.1 }
      have eq : Eq (α := DComp O Mul) (read c) d := by
        funext n I J _ _ F _ e X W Y Z h φ ψ
        let A := fun j => Mul (F j) (W j) (Y j)
        change d (Y := Y) (Z := Z) e h
          (fun j => (Pi.π A j).app n ((toFamilyEquiv A n).symm φ)) ψ = _
        simp only [proj_pack]
      exact ⟨⟨c, (laws c).mpr (eq.symm ▸ hd)⟩, Subtype.ext eq⟩
  refine ⟨Equiv.ofBijective Φ bij, ?_⟩
  intro c n I J _ _ F _ e X W Y Z h s
  change (c.val e h).app n s = (c.val e h).app n
    ((toFamilyEquiv _ n).symm (fun j => (Pi.π (fun j => Mul (F j) (W j) (Y j)) j).app n s.1), s.2)
  rw [pack_proj]
  rfl

end HABook
