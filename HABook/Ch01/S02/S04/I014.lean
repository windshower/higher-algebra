module

public import HASpec.Ch01.S02.S04.I014
import HigherAlgebra.Stable.ColimitsOfCofiberSequences
import HigherAlgebra.Stable.PointwiseSquares

public section

open HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Lemma 1.2.4.14. A map between two arrows in a stable quasicategory extends to a
map between their cofiber sequences. It is a pullback square exactly when the induced map between
the cofibers is an equivalence. -/
theorem pullbackIffCofiberEquivalence : HASpec.pullbackIffCofiberEquivalence.{u} := by
  intro C _ hC σ
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hσ, hR⟩ := IsStable.exists_family_isCofiberSequence hC σ
    exact ⟨R, fun _ ↦ hR _, hσ⟩
  · rintro R ⟨hR, rfl⟩
    refine isPullbackSquare_topEdges_iff hC R fun x ↦ ?_
    rw [← SSet.stdSimplex.obj₀Equiv.symm_apply_apply x]
    exact hR _

end HABook
