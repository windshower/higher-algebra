module

public import HASpec.Ch01.S02.S01.I010
import HigherAlgebra.Stable.TruncationExchange
import HigherAlgebra.Stable.TruncationSequence

public section

open HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.2.1.10. The truncation functors `τ≤m` and `τ≥n` restrict to
functors with values in `C≤m ∩ C≥n`, and the exchange map from `τ≤m ∘ τ≥n` to `τ≥n ∘ τ≤m` is an
equivalence. -/
theorem truncationsCommute : HASpec.truncationsCommute.{u} := by
  intro C _ P Q (hC : IsStable C) (h : IsTStructure P Q) m n below above both τle τge i j hle hge
    hi hj
  have hn := h.isTruncationPair hC n
  have hm := h.isTruncationPair_add_one hC m
  have hmn : shift Q (n - 1) ≤ shift Q m ∨ shift Q m ≤ shift Q (n - 1) :=
    (le_total _ _).imp (fun k ↦ h.shift_right_mono hC k) fun k ↦ h.shift_right_mono hC k
  exact ⟨hn.existsUnique_restrict_leftAdjoint hC hmn hle hi,
    hn.exists_restrict_rightAdjoint hC hm hmn hge hi hj, fun _ _ hτ _ hη _ hη' ↦
      IsTruncationPair.exists_exchangeIso hC hn hm hmn hle hi hτ hη hη'⟩

end HABook
