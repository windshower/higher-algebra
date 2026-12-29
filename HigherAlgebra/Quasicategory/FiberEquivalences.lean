module

public import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

/-!
# Invertible edges in a fiber

Let `p : X ⟶ S` be an inner fibration of quasicategories and `Y` its fiber over a vertex of `S`. An
edge of `Y` is invertible if and only if its image in `X` is invertible. Indeed, an invertible edge
of `X` is coCartesian, so the edge of `Y` is coCartesian over the point.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X Y S : SSet.{u}} [X.Quasicategory] [S.Quasicategory] [Y.Quasicategory]

/-- An edge of the fiber of an inner fibration is invertible if its image in the total space is. -/
theorem isIso_homMk_of_isPullback_point {p : X ⟶ S} [InnerFibration p] {i : Y ⟶ X}
    {q : Y ⟶ (Δ[0] : SSet.{u})} {s : (Δ[0] : SSet.{u}) ⟶ S} (sq : IsPullback i q p s)
    {x y : Y _⦋0⦌} (e : Edge x y) [IsIso (homMk (e.map i))] : IsIso (homMk e) := by
  have : InnerFibration q :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback sq (mem_innerFibrations p))
  refine (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct e).2
    (nonempty_invStruct_of_isCocartesianEdge (p := q) e ?_ ?_)
  · refine HigherToposTheory.isCocartesianEdge_of_isPullback sq _ ?_
    rw [SSet.yonedaEquiv_symm_comp]
    exact isCocartesianEdge_of_isIso_homMk p (e.map i)
  · exact ⟨(Edge.InvStruct.invStructId (q.app (op ⦋0⦌) x)).ofEq
      (SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))⟩

end HigherAlgebra.Quasicategory
