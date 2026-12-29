module

public import HASpec.Ch01.S02.S04.I008
import HigherAlgebra.Quasicategories.IncoherentIdempotents
import HigherAlgebra.Stable.CoherentIdempotents

open HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)

universe u

/-- Higher Algebra, Warning 1.2.4.8. In a stable quasicategory every idempotent of the homotopy
category lifts to a coherent idempotent. For other quasicategories, such as the quasicategory of
spaces, this can fail. -/
public theorem HABook.stableIdempotentLifting : HASpec.stableIdempotentLifting.{u} := by
  refine ⟨fun C _ hC x e he => ?_, ?_, ?_⟩
  · obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom e
    obtain ⟨ρ, hρ⟩ := HigherAlgebra.Stable.IsStable.isCoherentIdempotent hC he
    exact ⟨ρ, f, rfl, hρ⟩
  · obtain ⟨C, hC, x, e, he, hn⟩ := exists_not_isCoherentIdempotent.{u}
    refine ⟨C, hC, fun h => hn ?_⟩
    obtain ⟨ρ, f, hf, hρ⟩ := h x _ he
    exact exists_isCoherentIdempotent_iff.1 ⟨f, hf, ρ, hρ⟩
  · obtain ⟨x, e, he, hn⟩ := exists_not_isCoherentIdempotent_spaces
    refine ⟨x, _, he, fun ⟨ρ, f, hf, hρ⟩ => hn ?_⟩
    exact exists_isCoherentIdempotent_iff.1 ⟨f, hf, ρ, hρ⟩
