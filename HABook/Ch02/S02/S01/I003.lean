module

public import HASpec.Ch02.S02.S01.I003
import HigherAlgebra.Operad.FiberwiseClass

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory Opposite SSet
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Example 2.2.1.3. -/
theorem connectiveSubcategoryOperad : HASpec.connectiveSubcategoryOperad.{u} := by
  intro O X _ _ r p hr ⟨hp, hq⟩ A B ⟨hAB, _, hA⟩ connective P
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have hs : IsFiberwiseStable r p A := fun N T' T U g f hT hf ↦
    (hA N T' T U g f hT hf).imp fun _ h ↦ ⟨isTensorFunctor_iff.2 h.1, h.2⟩
  have hP : (fiberwiseProperty r A).IsClosedUnderIsomorphisms :=
    hs.isClosedUnderIsomorphisms_fiberwiseProperty fun T hT ↦ (hAB T hT).2.1
  have hD := isRepleteClass_fiberClass (p := p ≫ r) (fiberwiseProperty r A)
  have h := hs.isStableUnderOperations hp
  have hc : connective = HigherToposTheory.fullSubcategory X
      (directSums (p ≫ r) (fiberClass (fiberwiseProperty r A))) :=
    congrArg (HigherToposTheory.fullSubcategory X) (funext fun x ↦ propext
      (directSums_fiberwiseProperty_iff (A := A) hq.1 (x := HomotopyCategory.objEquiv x)).symm)
  have hs' := (isStableUnderOperations_iff_exists hr hp hq hD).1 h
  simp only [isTensorFunctor_iff] at hs'
  refine ⟨?_, hP, hs', hc, fun T hT ↦ funext fun c ↦ propext
    (fiberClass_fiberwiseProperty_iff hT (HomotopyCategory.objEquiv c))⟩
  clear_value connective
  subst hc
  exact ⟨inferInstance, h.isCocartesianFibration hp hr.1 hD, hD.isInfinityOperad hq⟩

end HABook
