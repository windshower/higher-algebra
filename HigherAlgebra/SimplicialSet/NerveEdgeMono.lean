module

public import HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Morphisms with different ends are embedded edges

The edge of the nerve of a category given by a morphism `f : a ⟶ b` with `a ≠ b` is a monomorphism
from `Δ[1]` to the nerve (`mono_nerveEdge`).
-/

public section

open CategoryTheory SSet
open HigherToposTheory (nerveEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- If the source and the target of `f` are different, then the edge of the nerve given by `f` is a
monomorphism. -/
theorem mono_nerveEdge {C : Type u} [SmallCategory C] {a b : C} (f : a ⟶ b) (h : a ≠ b) :
    Mono (nerveEdge f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y hxy
  have hE (s t : Fin 2) (hst : (ComposableArrows.mk₁ f).obj s = (ComposableArrows.mk₁ f).obj t) :
      s = t := by
    fin_cases s <;> fin_cases t
    · rfl
    · exact absurd hst h
    · exact absurd hst.symm h
    · rfl
  apply stdSimplex.ext
  intro i
  exact hE _ _ (congrArg (fun s : (nerve C).obj n ↦
    (show ComposableArrows C n.unop.len from s).obj i) hxy)

end HigherAlgebra
