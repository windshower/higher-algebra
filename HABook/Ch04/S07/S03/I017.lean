module

public import HASpec.Ch04.S07.S03.I017
-- The inclusion of `N(Δ)ᵒᵖ` in the shape of split simplicial objects is a monomorphism.
import all HABook.Ch04.S07.S03.I013
import HABook.Ch04.S07.S03.I014
import HigherAlgebra.Adjunction.FreeResolutions
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

open HASpec.BarrBeck (negInfOrdinaryIncl)
open HigherAlgebra.Adjunction (exists_fullyFaithfulLeftAdjoint_of_free_resolutions)
open HigherAlgebra.BarrBeck.ComparisonLeftAdjoint (mono_negInfOrdinaryIncl)
open HigherAlgebra.Localization (isEquivalenceEdge_yonedaEquiv_symm_comp_iff)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation)

universe u

namespace HABook

/-- Higher Algebra, Remark 4.7.3.17. In 4.7.3.16 the condition that `U` sends free objects to free
objects can be tested after applying the functor to `D`, because this functor is conservative. The
library theorem behind 4.7.3.16 already assumes only this weaker condition. -/
public theorem monadicComparisonWeakerCondition :
    HASpec.monadicComparisonWeakerCondition.{u} := by
  intro C C' D _ _ _ U G G' θ F F' η η' θAt IsInduced hθ hη hη' hG hG' hc
  constructor
  · -- An edge of `C'` is an equivalence if and only if its image under `G'` is.
    refine forall_congr' fun d ↦ exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
    rw [← isEquivalenceEdge_edge_iff, hc, isEquivalenceEdge_yonedaEquiv_symm_comp_iff]
  intro hα
  have hF' := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F' G').2 ⟨η', hη'⟩
  have := mono_negInfOrdinaryIncl.{u}
  exact exists_fullyFaithfulLeftAdjoint_of_free_resolutions negInfOrdinaryIncl θ hθ hη hη'
    (fun V h ↦ let ⟨⟨q, hb, hq⟩, hpres⟩ := hG V h; ⟨q, hb, hq, hpres q hb hq⟩)
    (fun f ↦ (hc f).2) hα fun b ↦
      let ⟨p, hp, hb, hs, hf⟩ := splitFreeResolutionExistence D C' F' G' hF' hc hG' b
      ⟨p, hp, (hG' _ hs).2 p rfl hp, hb, hs, hf⟩

end HABook
