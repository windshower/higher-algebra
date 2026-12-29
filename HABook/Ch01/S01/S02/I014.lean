module

public import HASpec.Ch01.S01.S02.I014
import HigherAlgebra.Pointed.TriangleHomotopies
import HigherAlgebra.Stable.Triangulated

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Stable
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Theorem 1.1.2.14. The axioms hold for the distinguished triangles of the
library, and these are the triangles of the source. -/
theorem homotopyCategoryTriangulated : HASpec.homotopyCategoryTriangulated.{u} := by
  intro C _ hC h Square vertex Represents Classifies Rectangle Distinguished SuspensionSection s hs
    he T Triangle
  have hc (f : (Δ[1] : SSet.{u}) ⟶ C) : HasCofiber f := by
    obtain ⟨ρ, h₁, h₂, h₃⟩ := h f
    exact ⟨ρ, ⟨h₁, h₂⟩, h₃⟩
  replace hs := isSuspensionSection_iff.2 hs
  have e : Triangle = IsTriangle s := by
    funext X Y Z f g h
    refine propext ((isDistinguishedTriangle_iff_exists_homotopy hc ?_).symm.trans ?_)
    · rw [Equiv.apply_symm_apply]
      exact hs.isSuspensionSquare _
    · rw [Equiv.apply_symm_apply]
      rfl
  obtain ⟨p, hp, hz, hT, ax⟩ := exists_triangulationAxioms hC hc hs he
  rw [e]
  exact ⟨p, hp, hz, hT, ax.exists_triangle, ax.of_iso, ax.contractible, ax.rotate_iff,
    ax.exists_map, ax.octahedron⟩

end HABook
