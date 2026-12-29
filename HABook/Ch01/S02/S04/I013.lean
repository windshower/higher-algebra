module

public import HASpec.Ch01.S02.S04.I013
import HigherAlgebra.Stable.Cubes

public section

open HigherAlgebra.SimplicialSet HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.2.4.13. A cube is a right cone and a left cone in exactly one way,
and a cube in a stable quasicategory is a colimit diagram exactly when it is a limit diagram. -/
theorem colimitCubeIffLimitCube : HASpec.colimitCubeIffLimitCube.{u} := fun n ↦
  ⟨(isRightConePoint_cubeVertex n).existsUnique_iso,
    (isLeftConePoint_cubeVertex n).existsUnique_iso,
    fun _ _ hC σ _ _ he he' ↦ isColimitDiagram_cube_iff_isLimitDiagram hC he.2 he'.2 σ⟩

end HABook
