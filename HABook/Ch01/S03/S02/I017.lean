module

public import HASpec.Ch01.S03.S02.I017
import HigherAlgebra.DGCategory.Nerve.MappingCones

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory
open HigherAlgebra.DGNerve

universe v u

/-- Higher Algebra, Remark 1.3.2.17. Mapping cones exist, and the mapping cone of a chain map is its
cofiber in the ∞-category of chain complexes. -/
theorem HABook.mappingConeCofiber : HASpec.mappingConeCofiber.{v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op strict IsCone triangle M M' f
  let D := chainComplexDGCategory A
  have hE : ∀ {n : ℕ} (x : Fam n), D.IsCoherent x ↔ Eqn x := isCoherent_chainComplexDGCategory_iff
  have hop : ∀ {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : Fam n), D.pullback α x = op α x :=
    pullback_chainComplexDGCategory
  have := hasBinaryBiproducts_of_finite_biproducts A
  refine ⟨exists_isMappingCone f, fun E K i₀ j₀ i j h₀ h => ?_⟩
  obtain ⟨g, hg, sq, H⟩ := IsMappingCone.exists_isPushoutSquare h₀ h
  refine ⟨g, hg, sq, fun N e nat => ?_⟩
  obtain ⟨σ, h₁, h₂, h₃, h₄⟩ := H
    ⟨N, fun n => (e n).trans (Equiv.subtypeEquivRight fun x => (hE x).symm),
      fun m n α s => (nat m n α s).trans (hop _ _).symm⟩
  exact ⟨σ, h₁.trans (ofComposableArrows_chainMapEquivZeroCycles _),
    h₂.trans (ofComposableArrows_chainMapEquivZeroCycles _), h₃, h₄⟩
