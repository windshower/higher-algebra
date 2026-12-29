module

public import HASpec.Ch01.S02.S02.I002
import HigherAlgebra.GappedObjects.Basic
import HigherAlgebra.Stable.StableQuasicategory

public section

open HigherAlgebra HigherAlgebra.GappedObjects

universe u

namespace HABook

/-- Higher Algebra, Definition 1.2.2.2. Complexes are detected by their cofiber
squares and form a full quasicategory stable under change of index. -/
theorem gapComplexes : HASpec.gapComplexes.{u} := by
  intro C _ _ I _
  refine ⟨fun _ _ => Iff.rfl, fun F => ?_, isGapped_iff_of_lt,
    fun hC => isGapped_iff_isPullbackSquare (Stable.IsStable.of_isStableQuasicategory hC),
    fun _ _ e h => IsGapped.of_areHomotopic h e, fun _ H => range_le_gapped_iff H,
    quasicategory_gapped,
    fun _ _ f _ h => IsGapped.map h f⟩
  refine (isGapped_iff_isCofiberSequence F).trans ?_
  exact forall₅_congr fun i j k a b =>
    Pointed.isCofiberSequence_iff_isCofiberSquare (cornerSquare F a b)

end HABook
