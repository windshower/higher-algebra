module

public import HASpec.Ch03.S02.S01.I009
import HigherAlgebra.Operad.CommutativeAlgebraInitial

public section

open HigherAlgebra.Operad

universe u

namespace HABook

/-- Higher Algebra, Corollary 3.2.1.9. -/
theorem commutativeAlgebraInitial : HASpec.commutativeAlgebraInitial.{u} := by
  unfold HASpec.commutativeAlgebraInitial
  intro inert ρ β₀ isInfinityOperad isSymmetricMonoidal inertEdge isOperadMap X _ p
    ⟨hp, hOp⟩ C j FunOver mapOver CAlg isUnitMap
  exact HigherAlgebra.Operad.commutativeAlgebraInitial hp hOp

end HABook
