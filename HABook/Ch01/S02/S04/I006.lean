module

public import HASpec.Ch01.S02.S04.I006
import HigherAlgebra.Stable.CoherentIdempotents

universe u

/-- Higher Algebra, Lemma 1.2.4.6. A stable quasicategory is idempotent complete exactly when its
homotopy category is idempotent complete. -/
public theorem HABook.stableIdempotentCompleteIff : HASpec.stableIdempotentCompleteIff.{u} :=
  fun _ _ hC => HigherAlgebra.Stable.IsStable.isIdempotentComplete_iff hC
