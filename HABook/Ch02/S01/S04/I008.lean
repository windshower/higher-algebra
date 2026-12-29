module

public import HASpec.Ch02.S01.S04.I008
import HigherAlgebra.Operad.TrivialOperadFiber

public section

open CategoryTheory HigherAlgebra HigherAlgebra.MarkedOver HigherAlgebra.Operad HomotopicalAlgebra
open HigherToposTheory (MarkedSSet MarkedSSetOver)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Example 2.1.4.8. The general theorem says that the inclusion of `⟨1⟩` induces
weak homotopy equivalences on the mapping spaces into all ∞-operads. These are the weak equivalences
of the model structure. -/
theorem trivialOperadFibrantReplacement : HASpec.trivialOperadFibrantReplacement.{u} := by
  obtain ⟨M, hC, hW, -, -, -, hf, -⟩ := exists_modelCategory.{u}
  let := M
  have hC' ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y) :
      Cofibration f ↔ Mono f.hom.left.hom := by
    rw [cofibration_iff, hC]
    rfl
  have hT := isInfinityOperad_inert.{u}
  let i : (⟨MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0])
      (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))), by
        rintro _ ⟨x, rfl⟩
        exact const_mem_inertEdges _⟩ : MarkedOver inertEdges.{u}) ⟶
      naturalPreoperad trivialOperad.{u} :=
    ObjectProperty.homMk (Over.homMk
      ⟨SSet.const (ComposableArrows.mk₀ ⟨FinitePointed.obj 1⟩), by
        rintro _ ⟨x, rfl⟩
        exact Or.inr ⟨_, rfl⟩⟩ (MarkedSSet.hom_ext (SSet.const_comp _ _)))
  exact ⟨inferInstanceAs FinitePointed.inert.{u}.IsMultiplicative, hT, M,
    ⟨hC', fun X Y f ↦ (hW f).trans forall_isMarkedOperad_iff⟩, i, rfl,
    (hC' i).2 (SSet.stdSimplex.isTerminalObj₀.mono_from _), (hW i).2 fun Z hZ ↦
      simplicialGeometricWeakEquivalences_precomp_trivialOperad i (Iso.refl _) rfl hZ,
    (hf _).2 (isMarkedOperad_naturalPreoperad hT)⟩

end HABook
