module

public import HASpec.Ch02.S02.S01.I004
import HigherAlgebra.Operad.Associative
import HigherAlgebra.Operad.StableTensorFunctor

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad

universe u

namespace HABook

/-- Higher Algebra, Remark 2.2.1.4. -/
theorem connectiveTensorProducts : HASpec.connectiveTensorProducts.{u} := by
  refine ⟨isInfinityOperad_associative, ?_⟩
  intro X _ p ⟨hp, hq⟩ A B ⟨hAB, hex, hA⟩ c C above g f hg hf G hG m n x y hx hy
  have hT := @isDirectSum_associative (.obj 2) g hg
  let f' := nerve.edgeMk (C := AssociativeOperators) f
  have hf' := (nerveMap_app_mk₁ AssociativeOperators.projection f).trans
    (congrArg ComposableArrows.mk₁ hf)
  obtain ⟨hS, hAB⟩ := hAB
    (ComposableArrows.mk₀ (C := AssociativeOperators) (AssociativeOperators.of (.obj 1))) rfl
  obtain ⟨G₀, hG₀, hG₀'⟩ := hex _ _ _ _ _ f' hT hf'
  obtain ⟨G₁, hG₁, hG₁'⟩ := hA _ _ _ _ _ f' hT hf'
  rw [add_comm]
  exact (isTensorFunctor_iff.2 hG).shift_add isInfinityOperad_associative hp hq hT
    (fun _ ↦ hS) hS hAB.1 (isTensorFunctor_iff.2 hG₀) hG₀' (isTensorFunctor_iff.2 hG₁) hG₁' hx hy

end HABook
