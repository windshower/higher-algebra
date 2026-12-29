module

public import HigherAlgebra.Quasicategories.SimplexVertices
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceCounitSquares
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Morphisms of the homotopy category represented by arrows

An arrow in a quasicategory `C` is a map `Δ[1] ⟶ C`. It represents a morphism of the homotopy
category. The predicate `Represents a f` allows source and target of `f` to be given in advance. We
state the rules for triangles and squares with this predicate. A commutative square of the homotopy
category comes from a square in `C` whose four sides are given arrows.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

/-- The arrow `a` represents the morphism `f` of the homotopy category. -/
@[expose] def Represents {C : SSet.{u}} {X Y : C _⦋0⦌} (a : (Δ[1] : SSet.{u}) ⟶ C)
    (f : mk X ⟶ mk Y) : Prop :=
  ∃ e : SSet.Edge X Y, SSet.yonedaEquiv.symm e.edge = a ∧ homMk e = f

variable {C : SSet.{u}} {X Y Z W : C _⦋0⦌} {a : (Δ[1] : SSet.{u}) ⟶ C}

/-- Every arrow with source `X` and target `Y` represents a morphism from `X` to `Y`. -/
theorem exists_represents (a : (Δ[1] : SSet.{u}) ⟶ C)
    (hX : a.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = X)
    (hY : a.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = Y) :
    ∃ f : mk X ⟶ mk Y, Represents a f := by
  subst hX hY
  obtain ⟨e, he⟩ := exists_edge_eq a
  exact ⟨_, e, he, rfl⟩

/-- Every morphism of the homotopy category of a quasicategory is represented by an arrow. -/
theorem exists_arrow_represents [C.Quasicategory] (f : mk X ⟶ mk Y) :
    ∃ a : (Δ[1] : SSet.{u}) ⟶ C, Represents a f := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom f
  exact ⟨_, e, rfl, he⟩

/-- A constant arrow represents the identity. -/
theorem represents_const (X : C _⦋0⦌) : Represents (SSet.const X) (𝟙 (mk X)) :=
  ⟨.id X, yonedaEquiv_symm_id_edge X, SSet.HomotopyCategory.homMk_id X⟩

namespace Represents

/-- The source of the arrow. -/
theorem app_zero {f : mk X ⟶ mk Y} (h : Represents a f) :
    a.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = X := by
  obtain ⟨e, rfl, -⟩ := h
  exact edge_app_zero e

/-- The target of the arrow. -/
theorem app_one {f : mk X ⟶ mk Y} (h : Represents a f) :
    a.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = Y := by
  obtain ⟨e, rfl, -⟩ := h
  exact edge_app_one e

/-- An arrow represents at most one morphism between given objects. -/
theorem unique {f f' : mk X ⟶ mk Y} (h : Represents a f) (h' : Represents a f') : f = f' := by
  obtain ⟨e, rfl, rfl⟩ := h
  obtain ⟨e', he, rfl⟩ := h'
  exact congrArg _ (SSet.Edge.ext (SSet.yonedaEquiv.symm.injective he).symm)

/-- An arrow is an equivalence exactly when the morphism that it represents is an isomorphism. -/
theorem isEquivalenceEdge_iff [C.Quasicategory] {f : mk X ⟶ mk Y} (h : Represents a f) :
    IsEquivalenceEdge a ↔ IsIso f := by
  obtain ⟨e, rfl, rfl⟩ := h
  have he : (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))).edge = e.edge :=
    Equiv.apply_symm_apply _ _
  exact ⟨isIso_homMk_of_edge_eq _ _ he, isIso_homMk_of_edge_eq _ _ he.symm⟩

/-- The sides of a triangle. -/
theorem comp_eq {T : (Δ[2] : SSet.{u}) ⟶ C} {f : mk X ⟶ mk Y} {g : mk Y ⟶ mk Z} {h : mk X ⟶ mk Z}
    (hf : Represents (SSet.stdSimplex.δ 2 ≫ T) f) (hg : Represents (SSet.stdSimplex.δ 0 ≫ T) g)
    (hh : Represents (SSet.stdSimplex.δ 1 ≫ T) h) : f ≫ g = h := by
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨e', he', rfl⟩ := hg
  obtain ⟨e'', he'', rfl⟩ := hh
  rw [Equiv.symm_apply_eq, SSet.stdSimplex.yonedaEquiv_δ_comp] at he he' he''
  exact SSet.HomotopyCategory.homMk_comp_homMk
    (SSet.Edge.CompStruct.mk (SSet.yonedaEquiv T) he.symm he'.symm he''.symm)

/-- Two composable arrows are sides of a triangle. The third side represents the composite. -/
theorem exists_triangle [C.Quasicategory] {b : (Δ[1] : SSet.{u}) ⟶ C} {f : mk X ⟶ mk Y}
    {g : mk Y ⟶ mk Z} (hf : Represents a f) (hg : Represents b g) :
    ∃ T : (Δ[2] : SSet.{u}) ⟶ C, SSet.stdSimplex.δ 2 ≫ T = a ∧ SSet.stdSimplex.δ 0 ≫ T = b ∧
      Represents (SSet.stdSimplex.δ 1 ≫ T) (f ≫ g) := by
  obtain ⟨e, rfl, rfl⟩ := hf
  obtain ⟨e', rfl, rfl⟩ := hg
  obtain ⟨d, hd⟩ := exists_edge_of_homotopyCategory_hom (homMk e ≫ homMk e')
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hd.symm
  refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_, d, ?_, hd⟩ <;>
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  exacts [congrArg _ t.d₂, congrArg _ t.d₀, congrArg _ t.d₁.symm]

variable {A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {f : mk X ⟶ mk Y} {g : mk Y ⟶ mk Z} {l : mk X ⟶ mk W}
  {b : mk W ⟶ mk Z}

/-- A square gives a commutative square of the homotopy category. -/
theorem comp_eq_comp (hf : Represents (squareTopEdge A) f) (hg : Represents (squareRightEdge A) g)
    (hl : Represents (squareLeftEdge A) l) (hb : Represents (squareBottomEdge A) b) :
    f ≫ g = l ≫ b := by
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨e', he', rfl⟩ := hg
  obtain ⟨d, hd, rfl⟩ := hl
  obtain ⟨d', hd', rfl⟩ := hb
  exact IsSquareWithSides.homMk_comp_eq (s := A) ⟨he, hd, he', hd'⟩

/-- A commutative square of the homotopy category comes from a square with given sides. -/
theorem exists_square [C.Quasicategory] {a₀ a₁ b₀ b₁ : (Δ[1] : SSet.{u}) ⟶ C}
    (hf : Represents a₀ f) (hg : Represents b₁ g) (hl : Represents b₀ l) (hb : Represents a₁ b)
    (h : f ≫ g = l ≫ b) : ∃ A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, squareTopEdge A = a₀ ∧
      squareRightEdge A = b₁ ∧ squareLeftEdge A = b₀ ∧ squareBottomEdge A = a₁ := by
  obtain ⟨e, rfl, rfl⟩ := hf
  obtain ⟨e', rfl, rfl⟩ := hg
  obtain ⟨d, rfl, rfl⟩ := hl
  obtain ⟨d', rfl, rfl⟩ := hb
  obtain ⟨A, hA⟩ := SliceClassification.exists_square_of_comp_eq e d e' d' h
  exact ⟨A, hA.left.symm, hA.bottom.symm, hA.top.symm, hA.right.symm⟩

end Represents

end HigherAlgebra.Quasicategories
