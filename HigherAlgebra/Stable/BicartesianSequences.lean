module

public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Pointed.FiberUniqueness

/-!
# Stability from sequences that are both fiber and cofiber sequences

Let `C` be a pointed quasicategory. Suppose that every arrow is homotopic to the right edge of a
square that is both a fiber sequence and a cofiber sequence, and also to the top edge of such a
square. Then `C` is stable.

The squares give fibers and cofibers of all arrows. A fiber sequence is determined up to homotopy
by its right edge, and a cofiber sequence by its top edge. So every fiber sequence is homotopic to
one of the given squares, and the same is true for every cofiber sequence.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed)
open HigherAlgebra.Limits HigherAlgebra.Pointed
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- A pointed quasicategory is stable if every arrow is homotopic to the right edge of a square that
is both a fiber sequence and a cofiber sequence, and also to the top edge of such a square. -/
theorem isStable_of_exists_areHomotopic (h : IsPointed C)
    (hright : ∀ f : Δ[1] ⟶ C, ∃ σ, IsFiberSequence σ ∧ IsCofiberSequence σ ∧
      AreHomotopic (squareRightEdge σ) f)
    (htop : ∀ f : Δ[1] ⟶ C, ∃ σ, IsFiberSequence σ ∧ IsCofiberSequence σ ∧
      AreHomotopic (squareTopEdge σ) f) : IsStable C := by
  have hr (f : Δ[1] ⟶ C) :
      ∃ σ, IsFiberSequence σ ∧ IsCofiberSequence σ ∧ squareRightEdge σ = f := by
    obtain ⟨σ, h₁, h₂, h₃⟩ := hright f
    obtain ⟨τ, h₄, h₅⟩ := exists_areHomotopic_squareRightEdge_eq σ h₃
    exact ⟨τ, (isFiberSequence_iff_of_areHomotopic h₅).1 h₁,
      (isCofiberSequence_iff_of_areHomotopic h₅).1 h₂, h₄⟩
  have ht (f : Δ[1] ⟶ C) :
      ∃ σ, IsFiberSequence σ ∧ IsCofiberSequence σ ∧ squareTopEdge σ = f := by
    obtain ⟨σ, h₁, h₂, h₃⟩ := htop f
    obtain ⟨τ, h₄, h₅⟩ := exists_areHomotopic_squareTopEdge_eq σ h₃
    exact ⟨τ, (isFiberSequence_iff_of_areHomotopic h₅).1 h₁,
      (isCofiberSequence_iff_of_areHomotopic h₅).1 h₂, h₄⟩
  refine ⟨h, fun f => ⟨?_, ?_⟩, fun σ _ => ⟨fun hσ => ?_, fun hσ => ?_⟩⟩
  · obtain ⟨σ, h₁, -, h₂⟩ := hr f
    exact ⟨σ, h₁, h₂⟩
  · obtain ⟨σ, -, h₁, h₂⟩ := ht f
    exact ⟨σ, h₁, h₂⟩
  · -- in the opposite quasicategory, `σ` is a cofiber sequence with a given top edge
    have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    obtain ⟨τ, h₁, h₂, h₃⟩ := hr (squareRightEdge σ)
    have H := ((isCofiberSequence_oppositeSquare_iff τ).2 h₁).areHomotopic
      ((isCofiberSequence_oppositeSquare_iff σ).2 hσ)
      (by rw [squareTopEdge_oppositeSquare, squareTopEdge_oppositeSquare, h₃])
    exact (isFiberSequence_oppositeSquare_iff σ).1 ((isFiberSequence_iff_of_areHomotopic H).1
      ((isFiberSequence_oppositeSquare_iff τ).2 h₂))
  · obtain ⟨τ, h₁, h₂, h₃⟩ := ht (squareTopEdge σ)
    exact (isFiberSequence_iff_of_areHomotopic (h₂.areHomotopic hσ h₃)).1 h₁

end HigherAlgebra.Stable
