module

public import HigherAlgebra.Quasicategories.CoherentIdempotents
public import Mathlib.CategoryTheory.Idempotents.Basic
import HigherToposTheory.Chapter5.FreeCocompletionIdempotent
import HigherToposTheory.Chapter5.IdempotentCompletionReflective

/-!
# Idempotent completeness and the homotopy category

A quasicategory `C` is idempotent complete if its homotopy category is. For the proof let `D` be an
idempotent completion of `C`. Every object of `D` is a retract of an object of `C`, and it gives an
idempotent of the homotopy category of `C`. As this idempotent splits, the object is equivalent to
an object of `C`. So `C` is equivalent to `D`. The converse holds if every idempotent of the
homotopy category is represented by a coherently idempotent loop.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {C : SSet.{u}} [C.Quasicategory]

/-- A quasicategory is idempotent complete if its homotopy category is idempotent complete. -/
theorem isIdempotentComplete_of_homotopyCategory
    (h : CategoryTheory.IsIdempotentComplete C.HomotopyCategory) :
    HigherToposTheory.IsIdempotentComplete C := by
  obtain ⟨D, _, j, hj⟩ := exists_sameUniverse_idempotentCompletion C
  obtain ⟨ff⟩ := hj.isFullyFaithful.ordinary
  let J := SSet.mapHomotopyCategory j
  have hJ : SimplicialMap.IsEssentiallySurjective j := by
    refine ⟨fun y => ?_⟩
    induction y using SSet.HomotopyCategory.rec with | _ y
    obtain ⟨x, ⟨r⟩⟩ := hj.retractDense y
    let a : J.obj (mk x) ⟶ mk y := r.r
    let b : mk y ⟶ J.obj (mk x) := r.i
    have hba : b ≫ a = 𝟙 _ := r.retract
    obtain ⟨e, he⟩ : ∃ e : mk x ⟶ mk x, J.map e = a ≫ b := ⟨_, ff.map_preimage _⟩
    obtain ⟨z, i, p, h₁, h₂⟩ := h.idempotents_split (mk x) e (ff.map_injective (by
      change J.map _ = J.map _
      rw [J.map_comp, he, Category.assoc, reassoc_of% hba]))
    have h₂' : J.map p ≫ J.map i = a ≫ b := by rw [← J.map_comp, h₂, he]
    have h₁' : J.map i ≫ J.map p = 𝟙 _ := by rw [← J.map_comp, h₁, J.map_id]
    refine ⟨z, ⟨⟨J.map i ≫ a, b ≫ J.map p, ?_, ?_⟩⟩⟩
    · calc (J.map i ≫ a) ≫ b ≫ J.map p = J.map i ≫ (a ≫ b) ≫ J.map p := by
            simp only [Category.assoc]
        _ = 𝟙 _ := by rw [← h₂', Category.assoc, h₁', Category.comp_id, h₁']
    · calc (b ≫ J.map p) ≫ J.map i ≫ a = b ≫ (J.map p ≫ J.map i) ≫ a := by
            simp only [Category.assoc]
        _ = 𝟙 _ := by rw [h₂', Category.assoc, hba, Category.comp_id, hba]
  exact (isIdempotentComplete_iff_of_categoricalEquivalence
    ((SimplicialMap.isGeometricEquivalence_iff j).2 ⟨hj.isFullyFaithful, hJ⟩)).2
      hj.isIdempotentComplete

/-- Suppose that every loop which is idempotent in the homotopy category is coherently idempotent.
Then `C` is idempotent complete exactly when its homotopy category is. -/
theorem isIdempotentComplete_iff_homotopyCategory
    (h : ∀ ⦃x : C _⦋0⦌⦄ (e : Edge x x), homMk e ≫ homMk e = homMk e → IsCoherentIdempotent e) :
    HigherToposTheory.IsIdempotentComplete C ↔
      CategoryTheory.IsIdempotentComplete C.HomotopyCategory := by
  refine ⟨fun hC => ⟨fun x e he => ?_⟩, isIdempotentComplete_of_homotopyCategory⟩
  induction x using SSet.HomotopyCategory.rec with | _ x
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom e
  obtain ⟨y, i, r, h'⟩ := (h e he).exists_splitting hC
  exact ⟨mk y, i, r, h'⟩

end HigherAlgebra.Quasicategories
