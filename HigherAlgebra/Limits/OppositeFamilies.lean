module

public import HigherAlgebra.Limits.ProductDiagrams
public import HigherAlgebra.Limits.SquareInvariance
public import HigherToposTheory.Chapter6.GeometricMorphismDuality

/-!
# Opposites of families of diagrams

Let `R : X ⊗ Y ⟶ C` be a family of diagrams of shape `Y`, and let `ρ : Y' ⟶ Y.op` be a map. The
opposite family `oppositeFamily ρ R : X.op ⊗ Y' ⟶ C.op` consists of the opposite diagrams, pulled
back along `ρ`. We use it for shapes that are isomorphic to their opposites, such as the interval
and the square.

We describe the restrictions of the opposite family to vertices of both factors
(`sliceRight_oppositeFamily`, `sliceLeft_oppositeFamily`) and its behaviour under maps of the
factors (`tensorHom_oppositeFamily`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

noncomputable section

variable {X Y Y' Z C : SSet.{u}}

/-- The opposite diagrams of a family, pulled back along a map `ρ : Y' ⟶ Y.op`. -/
@[expose] def oppositeFamily (ρ : Y' ⟶ Y.op) (R : X ⊗ Y ⟶ C) : X.op ⊗ Y' ⟶ C.op :=
  X.op ◁ ρ ≫ (opTensorIso X Y).inv ≫ opFunctor.map R

private theorem opTensorIso_hom_fst : (opTensorIso X Y).hom ≫ fst _ _ = opFunctor.map (fst X Y) :=
  CartesianMonoidalCategory.lift_fst _ _

private theorem opTensorIso_hom_snd : (opTensorIso X Y).hom ≫ snd _ _ = opFunctor.map (snd X Y) :=
  CartesianMonoidalCategory.lift_snd _ _

private theorem lift_opTensorIso_inv {Z' : SSet.{u}} (w : Z' ⟶ Z.op) (p : Z ⟶ X) (q : Z ⟶ Y) :
    lift (w ≫ opFunctor.map p) (w ≫ opFunctor.map q) ≫ (opTensorIso X Y).inv =
      w ≫ opFunctor.map (lift p q) := by
  rw [Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, opTensorIso_hom_fst, ← Functor.map_comp]
    simp
  · rw [Category.assoc, Category.assoc, opTensorIso_hom_snd, ← Functor.map_comp]
    simp

private theorem opFunctor_map_const (x : X _⦋0⦌) :
    opFunctor.map (SSet.const x : Y ⟶ X) = SSet.const (opObjEquiv.symm x) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro y
  change X.map _ x = X.map _ x
  congr 1

/-- The opposite family consists of the opposite diagrams. -/
theorem sliceRight_oppositeFamily (ρ : Y' ⟶ Y.op) (R : X ⊗ Y ⟶ C) (x : X.op _⦋0⦌) :
    sliceRight (oppositeFamily ρ R) x = ρ ≫ opFunctor.map (sliceRight R (opObjEquiv x)) := by
  rw [sliceRight, sliceRight, oppositeFamily, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerLeft,
    Category.id_comp, ← Category.assoc, Functor.map_comp, ← Category.assoc, ← lift_opTensorIso_inv,
    opFunctor_map_const, SSet.comp_const, Equiv.symm_apply_apply, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- The restriction of the opposite family to a vertex of the second factor. -/
theorem sliceLeft_oppositeFamily (ρ : Y' ⟶ Y.op) (R : X ⊗ Y ⟶ C) (y : Y' _⦋0⦌) :
    sliceLeft (oppositeFamily ρ R) y =
      opFunctor.map (sliceLeft R (opObjEquiv (ρ.app (op ⦋0⦌) y))) := by
  rw [sliceLeft, sliceLeft, oppositeFamily, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerLeft,
    ← Category.assoc, Functor.map_comp, ← Category.id_comp (opFunctor.map (lift _ _)),
    ← lift_opTensorIso_inv, opFunctor_map_const, SSet.const_comp, Category.id_comp,
    Category.id_comp, Equiv.symm_apply_apply, CategoryTheory.Functor.map_id]

/-- Opposite families are compatible with maps of both factors. -/
theorem tensorHom_oppositeFamily {X' W W' : SSet.{u}} (f : X' ⟶ X) (g : W ⟶ Y) (g' : W' ⟶ Y')
    (ρ : Y' ⟶ Y.op) (ρ' : W' ⟶ W.op) (h : g' ≫ ρ = ρ' ≫ opFunctor.map g) (R : X ⊗ Y ⟶ C) :
    (opFunctor.map f ⊗ₘ g') ≫ oppositeFamily ρ R = oppositeFamily ρ' ((f ⊗ₘ g) ≫ R) := by
  have key : (opFunctor.map f ⊗ₘ opFunctor.map g) ≫ (opTensorIso X Y).inv =
      (opTensorIso X' W).inv ≫ opFunctor.map (f ⊗ₘ g) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, opTensorIso_hom_fst, ← Functor.map_comp,
        CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.tensorHom_fst,
        ← Category.assoc, opTensorIso_hom_fst, Functor.map_comp]
    · rw [Category.assoc, Category.assoc, opTensorIso_hom_snd, ← Functor.map_comp,
        CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.tensorHom_snd,
        ← Category.assoc, opTensorIso_hom_snd, Functor.map_comp]
  have hρ : (opFunctor.map f ⊗ₘ g') ≫ X.op ◁ ρ =
      X'.op ◁ ρ' ≫ (opFunctor.map f ⊗ₘ opFunctor.map g) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [h]
  rw [oppositeFamily, oppositeFamily, Functor.map_comp, reassoc_of% hρ, reassoc_of% key]

/-! ### Families of squares -/

/-- The map from the square to its opposite in the definition of the opposite square. -/
@[expose] def squareOpposite : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]).op :=
  (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ squareOpIso.inv

/-- For a family of squares, the opposite family consists of the opposite squares. -/
theorem sliceRight_oppositeFamily_squareOpposite (R : X ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C)
    (x : X.op _⦋0⦌) : sliceRight (oppositeFamily squareOpposite R) x =
      oppositeSquare (sliceRight R (opObjEquiv x)) := by
  rw [sliceRight_oppositeFamily, squareOpposite, oppositeSquare, Category.assoc]

end

end HigherAlgebra.Limits
