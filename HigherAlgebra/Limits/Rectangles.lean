module

public import HigherAlgebra.Limits.SquareMaps
public import HigherAlgebra.Quasicategories.RepresentedMorphisms
public import HigherToposTheory.Chapter4.PushoutPasting
-- Reuse the private lemma `exists_edge_curry` on the edge of a curried homotopy.
import all HigherAlgebra.Pointed.SquareHomotopies
import HigherToposTheory.Chapter6.PresheafToposCotensors
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Rectangles of two squares

A rectangle in a quasicategory `C` is a map `Δ[2] ⊗ Δ[1] ⟶ C`. It contains a left square, a right
square and an outer square. Two squares with a common side are the left and the right square of a
rectangle. There is a map from the left square to the outer square which is the identity at 00, and
a map from the outer square to the right square which is the identity at 11.

We also describe maps of squares by homotopies whose values at the vertices represent given
morphisms of the homotopy category.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge)
open HigherAlgebra.Pointed (exists_edge_curry)
open HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom
  stdSimplex_hom_ext_on_vertices)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open HigherToposTheory.PresheafToposCotensors (curry_app_vertex)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C K : SSet.{u}}

/-! ### Maps of squares as homotopies -/

/-- The values of a homotopy `N` at the ends of an arrow `a` and the values of its two ends on `a`
form a commutative square. -/
theorem comp_eq_comp_of_homotopy (N : K ⊗ Δ[1] ⟶ C) (a : (Δ[1] : SSet.{u}) ⟶ K)
    {X Y X' Y' : C _⦋0⦌} {f : mk X ⟶ mk Y} {f' : mk X' ⟶ mk Y'} {φ : mk X ⟶ mk X'}
    {ψ : mk Y ⟶ mk Y'} (hf : Represents (a ≫ SSet.ι₀ ≫ N) f) (hf' : Represents (a ≫ SSet.ι₁ ≫ N) f')
    (hφ : Represents (lift (SSet.const (a.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫ N) φ)
    (hψ : Represents (lift (SSet.const (a.app _ (SSet.stdSimplex.obj₀Equiv.symm 1))) (𝟙 _) ≫ N)
      ψ) : f ≫ ψ = φ ≫ f' := by
  refine Represents.comp_eq_comp (A := a ▷ Δ[1] ≫ N) hf ?_ ?_ hf'
  · rw [squareRightEdge, CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
    exact hψ
  · rw [squareLeftEdge, CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
    exact hφ

private theorem represents_map_iff {x y : ((ihom K).obj C) _⦋0⦌} (e : SSet.Edge x y) (k : K _⦋0⦌)
    {X Y : C _⦋0⦌} (f : mk X ⟶ mk Y) :
    Represents (lift (SSet.const k) (𝟙 _) ≫ uncurry (SSet.yonedaEquiv.symm e.edge)) f ↔
      ∃ a : SSet.Edge X Y, (e.map (evalAtVertex k C)).edge = a.edge ∧ homMk a = f := by
  rw [← comp_evalAtVertex, SSet.yonedaEquiv_symm_comp]
  exact exists_congr fun a => and_congr_left fun _ =>
    SSet.yonedaEquiv.symm.injective.eq_iff.trans eq_comm

/-- There is a map from the square `σ` to the square `τ` with the values `φ` at 00 and `ψ` at 11
exactly when there is a homotopy from `σ` to `τ` whose restrictions to these vertices represent `φ`
and `ψ`. -/
theorem hasSquareMap_iff_exists_represents {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {X X' S S' : C _⦋0⦌} {φ : mk X ⟶ mk X'} {ψ : mk S ⟶ mk S'} :
    HasSquareMap (SSet.functionSpaceVertexEquiv _ C σ) (SSet.functionSpaceVertexEquiv _ C τ) φ ψ ↔
      ∃ N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ N = σ ∧ SSet.ι₁ ≫ N = τ ∧
        Represents (lift (SSet.const (squareShapeVertex 0 0)) (𝟙 _) ≫ N) φ ∧
          Represents (lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ N) ψ := by
  constructor
  · rintro ⟨e, a, b, ha, hb, hφ, hψ⟩
    have h (k) := curry_app_vertex (uncurry (SSet.yonedaEquiv.symm e.edge)) k
    simp only [curry_uncurry] at h
    exact ⟨uncurry (SSet.yonedaEquiv.symm e.edge),
      (SSet.functionSpaceVertexEquiv _ C).injective ((h _).symm.trans (edge_app_zero e)),
      (SSet.functionSpaceVertexEquiv _ C).injective ((h _).symm.trans (edge_app_one e)),
      (represents_map_iff e _ φ).2 ⟨a, ha, hφ⟩, (represents_map_iff e _ ψ).2 ⟨b, hb, hψ⟩⟩
  · rintro ⟨N, rfl, rfl, h₀, h₁⟩
    obtain ⟨e, he⟩ := exists_edge_curry N
    rw [← uncurry_curry N, ← he, represents_map_iff] at h₀ h₁
    obtain ⟨a, ha, hφ⟩ := h₀
    obtain ⟨b, hb, hψ⟩ := h₁
    exact ⟨e, a, b, ha, hb, hφ, hψ⟩

/-- A map of squares gives a map between the transposed squares. -/
theorem HasSquareMap.transpose {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {X X' S S' : C _⦋0⦌}
    {φ : mk X ⟶ mk X'} {ψ : mk S ⟶ mk S'} (h : HasSquareMap (SSet.functionSpaceVertexEquiv _ C σ)
      (SSet.functionSpaceVertexEquiv _ C τ) φ ψ) :
    HasSquareMap (SSet.functionSpaceVertexEquiv _ C ((β_ _ _).hom ≫ σ))
      (SSet.functionSpaceVertexEquiv _ C ((β_ _ _).hom ≫ τ)) φ ψ := by
  obtain ⟨N, rfl, rfl, h₀, h₁⟩ := hasSquareMap_iff_exists_represents.1 h
  exact hasSquareMap_iff_exists_represents.2 ⟨(β_ _ _).hom ▷ Δ[1] ≫ N, rfl, rfl, h₀, h₁⟩

/-! ### Rectangles -/

/-- Two squares with a common side are the left and the right square of a rectangle. -/
theorem exists_rectangle [C.Quasicategory] (A B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h : squareRightEdge A = squareLeftEdge B) :
    ∃ P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C, leftSquareInclusion ≫ P = A ∧
      rightSquareInclusion ≫ P = B := by
  have := quasicategory_ihom (Δ[1] : SSet.{u}) C
  let D : SSet.{u} := (ihom (Δ[1] : SSet.{u})).obj C
  have hs (i : Fin 2) (M : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
      (curry ((β_ _ _).hom ≫ M)).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
        SSet.functionSpaceVertexEquiv _ C
          (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ M) := by
    rw [curry_app_vertex, ← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
  obtain ⟨a, ha⟩ := exists_represents (C := D) (curry ((β_ _ _).hom ≫ A)) (hs 0 A) (hs 1 A)
  obtain ⟨b, hb⟩ := exists_represents (C := D) (curry ((β_ _ _).hom ≫ B))
    ((hs 0 B).trans (congrArg _ h.symm)) (hs 1 B)
  obtain ⟨T, h₂, h₀, -⟩ := ha.exists_triangle hb
  have key (i : Fin 3) (M : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
      (hM : SSet.stdSimplex.δ i ≫ T = curry ((β_ _ _).hom ≫ M)) :
      (SSet.stdSimplex.δ i ⊗ₘ 𝟙 Δ[1]) ≫ (β_ _ _).hom ≫ uncurry T = M := by
    rw [tensorHom_id, BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, hM,
      uncurry_curry, SymmetricCategory.symmetry_assoc]
  exact ⟨(β_ _ _).hom ≫ uncurry T, key 2 A h₂, key 0 B h₀⟩

/-- The map `(i, t) ↦ if i = 0 then 0 else t + 1`. -/
private def firstFixed : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] :=
  ordinalProductMap ⟨fun p => if p.1 = 0 then 0 else p.2.succ, by decide⟩

/-- The map `(i, t) ↦ if i = 0 then t else 2`. -/
private def lastFixed : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] :=
  ordinalProductMap ⟨fun p => if p.1 = 0 then p.2.castSucc else 2, by decide⟩

private theorem hom_ext_interval {f g : (Δ[1] : SSet.{u}) ⟶ Δ[2]}
    (h : ∀ i, f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
      g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)) : f = g :=
  stdSimplex_hom_ext_on_vertices (SSet.stdSimplex.obj₀Equiv.symm.surjective.forall.2 h)

private theorem represents_lift_const {A B : SSet.{u}} (P : A ⊗ B ⟶ C) {v : (A ⊗ B) _⦋0⦌}
    {X : C _⦋0⦌} (hX : P.app (op ⦋0⦌) v = X) :
    Represents (lift (SSet.const v.1) (SSet.const v.2) ≫ P) (𝟙 (mk X)) := by
  have h : lift (SSet.const v.1) (SSet.const v.2) = (SSet.const v : (Δ[1] : SSet.{u}) ⟶ _) := rfl
  rw [h, SSet.const_comp, hX]
  exact represents_const _

/-- The homotopy of rectangles that moves the first coordinate by `r`. -/
private abbrev move (r : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2]) :
    ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  lift (fst _ _ ▷ Δ[1] ≫ r) (fst _ _ ≫ snd _ _)

private theorem comp_move {r : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2]} {K : SSet.{u}}
    (e : K ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) {a : K ⟶ Δ[2]} {b : K ⟶ Δ[1]}
    (ha : (e ≫ fst _ _ ▷ Δ[1]) ≫ r = a) (hb : e ≫ fst _ _ ≫ snd _ _ = b)
    (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) : e ≫ move r ≫ P = lift a b ≫ P := by
  rw [← ha, ← hb, move, ← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.assoc]

variable {X Y Z W : C _⦋0⦌} (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C)

/-- The map from the left square of a rectangle to its outer square. It is the identity at 00 and
the lower right arrow of the rectangle at 11. -/
theorem hasSquareMap_left_outer {k : mk Z ⟶ mk W}
    (hX : (leftSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 0 0) = X)
    (hk : Represents (squareBottomEdge (rightSquareInclusion ≫ P)) k) :
    HasSquareMap (SSet.functionSpaceVertexEquiv _ C (leftSquareInclusion ≫ P))
      (SSet.functionSpaceVertexEquiv _ C (outerSquareInclusion ≫ P)) (𝟙 (mk X)) k := by
  have h₀ : SSet.ι₀ ≫ firstFixed.{u} = SSet.stdSimplex.δ 2 :=
    hom_ext_interval fun i => by fin_cases i <;> rfl
  have h₁ : SSet.ι₁ ≫ firstFixed.{u} = SSet.stdSimplex.δ 1 :=
    hom_ext_interval fun i => by fin_cases i <;> rfl
  have h₂ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ firstFixed.{u} =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :=
    hom_ext_interval fun i => by fin_cases i <;> rfl
  have h₃ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ firstFixed.{u} =
      SSet.stdSimplex.δ 0 :=
    hom_ext_interval fun i => by fin_cases i <;> rfl
  refine hasSquareMap_iff_exists_represents.2 ⟨move firstFixed ≫ P,
    comp_move _ (a := fst _ _ ≫ SSet.stdSimplex.δ 2) (b := snd _ _) ?_ rfl P,
    comp_move _ (a := fst _ _ ≫ SSet.stdSimplex.δ 1) (b := snd _ _) ?_ rfl P, ?_, ?_⟩
  · exact congrArg (fst _ _ ≫ ·) h₀
  · exact congrArg (fst _ _ ≫ ·) h₁
  · rw [comp_move _ h₂ (b := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) rfl]
    refine represents_lift_const P (v := (_, _)) (Eq.trans (congrArg (P.app (op ⦋0⦌)) ?_) hX)
    exact Prod.ext rfl rfl
  · rw [comp_move _ h₃ rfl]
    exact hk

/-- The map from the outer square of a rectangle to its right square. It is the upper left arrow of
the rectangle at 00 and the identity at 11. -/
theorem hasSquareMap_outer_right {f : mk X ⟶ mk Y}
    (hf : Represents (squareTopEdge (leftSquareInclusion ≫ P)) f)
    (hW : (rightSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 1 1) = W) :
    HasSquareMap (SSet.functionSpaceVertexEquiv _ C (outerSquareInclusion ≫ P))
      (SSet.functionSpaceVertexEquiv _ C (rightSquareInclusion ≫ P)) f (𝟙 (mk W)) := by
  have h₀ : SSet.ι₀ ≫ lastFixed.{u} = SSet.stdSimplex.δ 1 :=
    hom_ext_interval fun i => by fin_cases i <;> rfl
  have h₁ : SSet.ι₁ ≫ lastFixed.{u} = SSet.stdSimplex.δ 0 :=
    hom_ext_interval fun i => by fin_cases i <;> rfl
  have h₂ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ lastFixed.{u} =
      SSet.stdSimplex.δ 2 :=
    hom_ext_interval fun i => by fin_cases i <;> rfl
  have h₃ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ lastFixed.{u} =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 2) :=
    hom_ext_interval fun i => by fin_cases i <;> rfl
  refine hasSquareMap_iff_exists_represents.2 ⟨move lastFixed ≫ P,
    comp_move _ (a := fst _ _ ≫ SSet.stdSimplex.δ 1) (b := snd _ _) ?_ rfl P,
    comp_move _ (a := fst _ _ ≫ SSet.stdSimplex.δ 0) (b := snd _ _) ?_ rfl P, ?_, ?_⟩
  · exact congrArg (fst _ _ ≫ ·) h₀
  · exact congrArg (fst _ _ ≫ ·) h₁
  · rw [comp_move _ h₂ rfl]
    exact hf
  · rw [comp_move _ h₃ (b := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) rfl]
    refine represents_lift_const P (v := (_, _)) (Eq.trans (congrArg (P.app (op ⦋0⦌)) ?_) hW)
    exact Prod.ext rfl rfl

end HigherAlgebra.Limits
