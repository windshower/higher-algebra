module

public import HigherAlgebra.SimplicialSet.LeftConePoint

/-!
# Cubes

The cube of dimension `n` is the product of `n` copies of the interval `Δ[1]`. The vertex with all
coordinates equal to `1` is a right cone point, and the vertex with all coordinates equal to `0` is
a left cone point (`isRightConePoint_cubeVertex`, `isLeftConePoint_cubeVertex`). Both proofs go by
induction with the isomorphism `cubeSuccIso`, which splits off the first coordinate.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

noncomputable section

/-- The product of `n` copies of the interval. -/
abbrev cube (n : ℕ) : SSet.{u} := ∏ᶜ fun _ : Fin n ↦ (Δ[1] : SSet.{u})

/-- The vertex of the cube with all coordinates equal to `i`. -/
@[expose] def cubeVertex (n : ℕ) (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ cube n :=
  Pi.lift fun _ ↦ SSet.const (stdSimplex.obj₀Equiv.symm i)

/-- The cube of dimension `n + 1` is the product of the cube of dimension `n`, which contains the
last `n` coordinates, and the interval, which contains the first coordinate. -/
@[expose] def cubeSuccIso (n : ℕ) : cube.{u} n ⊗ (Δ[1] : SSet.{u}) ≅ cube (n + 1) where
  hom := Pi.lift (Fin.cases (snd _ _) fun j ↦ fst _ _ ≫ Pi.π _ j)
  inv := lift (Pi.lift fun j ↦ Pi.π _ j.succ) (Pi.π _ 0)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply Pi.hom_ext
      intro j
      simp
    · simp
  inv_hom_id := by
    apply Pi.hom_ext
    intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp

/-- The isomorphism `cubeSuccIso` preserves the vertices with constant coordinates. -/
theorem cubeVertex_cubeSuccIso_hom (n : ℕ) (i : Fin 2) :
    lift (cubeVertex n i) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ (cubeSuccIso.{u} n).hom =
      cubeVertex (n + 1) i := by
  apply Pi.hom_ext
  intro j
  refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [cubeSuccIso, cubeVertex]

/-- The cube of dimension zero is a point. -/
@[expose] def cubeZeroIso : (Δ[0] : SSet.{u}) ≅ cube 0 where
  hom := cubeVertex 0 0
  inv := stdSimplex.isTerminalObj₀.from _
  hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := Pi.hom_ext _ _ fun j ↦ j.elim0

/-- The vertex with all coordinates `1` is a right cone point of the cube. -/
theorem isRightConePoint_cubeVertex (n : ℕ) : IsRightConePoint (cubeVertex.{u} n 1) := by
  induction n with
  | zero =>
    convert isRightConePoint_id.comp_iso cubeZeroIso using 1
    exact Pi.hom_ext _ _ fun j ↦ j.elim0
  | succ n ih =>
    rw [← cubeVertex_cubeSuccIso_hom]
    exact (ih.prod isRightConePoint_const_one).comp_iso _

/-- The vertex with all coordinates `0` is a left cone point of the cube. -/
theorem isLeftConePoint_cubeVertex (n : ℕ) : IsLeftConePoint (cubeVertex.{u} n 0) := by
  induction n with
  | zero =>
    convert isLeftConePoint_id.comp_iso cubeZeroIso using 1
    exact Pi.hom_ext _ _ fun j ↦ j.elim0
  | succ n ih =>
    rw [← cubeVertex_cubeSuccIso_hom]
    exact (ih.prod isLeftConePoint_const_zero).comp_iso _

end

end HigherAlgebra.SimplicialSet
