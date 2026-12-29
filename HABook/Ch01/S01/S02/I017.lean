module

public import HASpec.Ch01.S01.S02.I017
import HigherAlgebra.Stable.ShiftHomotopyGroups

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Stable
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Notation 1.1.2.17. The mapping space out of a suspension is the loop space of
the mapping space, so maps from the shifts of `X` to `Y` are homotopy classes of the mapping spaces
from `X` and its negative shifts to `Y`. -/
theorem extGroups : HASpec.extGroups.{u} := by
  intro C _ Square ZeroCorners Stable Squares square SuspensionSection LoopSection power shift
    hC' ob Map inst Arr vertex restrict arrow cone h
  have hC : IsStable C := by
    refine ⟨h.1, fun f => ⟨?_, ?_⟩, fun σ hσ => and_congr_right fun _ => h.2.2 σ hσ⟩
    · obtain ⟨σ, h₁, h₂, h₃⟩ := (h.2.1 f).1
      exact ⟨σ, ⟨h₁, h₂⟩, h₃⟩
    · obtain ⟨σ, h₁, h₂, h₃⟩ := (h.2.1 f).2
      exact ⟨σ, ⟨h₁, h₂⟩, h₃⟩
  refine ⟨hC.hasFiniteProducts_and_nonempty_preadditive.2, fun s t hs ht => ?_⟩
  have hs : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨hs.1, fun x => ⟨(hs.2 x).1.1, (hs.2 x).1.2, (hs.2 x).2⟩⟩
  have ht : IsLoopSection t :=
    isLoopSection_iff.2 ⟨ht.1, fun x => ⟨(ht.2 x).1.1, (ht.2 x).1.2, (ht.2 x).2⟩⟩
  refine ⟨fun k => ?_, fun X Y o ho => ?_⟩
  · have hk : functorPow (suspension s) (k + 1) = shift s t (-(-(k + 1 : ℕ))) := by
      rw [neg_neg]
      exact (shiftFunctor_natCast s t (k + 1)).symm
    beta_reduce
    rw [← hk]
    exact ⟨fun X Y o ho => suspensionPowEquiv hC hs k ((isNullMap_iff hC).2 ho),
      fun F G O h₀ h₁ a => suspensionPowEquiv_symm_comp hC hs k _ _ a⟩
  · obtain ⟨φ, hφ, hφ', H⟩ :=
      exists_mulEquiv_shiftFunctor hC hs ht X Y fun m => (isNullMap_iff hC).2 (ho m)
    refine ⟨φ, hφ, hφ', fun n => ?_⟩
    obtain ⟨Ψ, hΨ⟩ := H n
    refine ⟨Ψ, fun m k w w' g β γ hγ hβ => ?_⟩
    exact (hΨ m k w w' g).symm.trans
      ((congrArg (pathGroupEquiv _ k) hβ).trans (pathGroupEquiv_constLoop_mk hγ))

end HABook
