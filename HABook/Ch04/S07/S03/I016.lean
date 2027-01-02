module

public import HASpec.Ch04.S07.S03.I016
-- The inclusion of `N(Δ)ᵒᵖ` in the shape of split simplicial objects is a monomorphism.
import all HABook.Ch04.S07.S03.I013
import HABook.Ch04.S07.S03.I014
import HigherAlgebra.Adjunction.FreeResolutions

open HASpec.BarrBeck (negInfOrdinaryIncl)
open HigherAlgebra.Adjunction (exists_fullyFaithfulLeftAdjoint_of_free_resolutions)
open HigherAlgebra.BarrBeck.ComparisonLeftAdjoint (mono_negInfOrdinaryIncl)
open HigherToposTheory (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation)

universe u

namespace HABook

/-- Higher Algebra, Corollary 4.7.3.16. Let `U` be a functor from `C` to `C'` over `D`, up to a
natural equivalence. Both functors to `D` are right adjoints, the simplicial objects which they
split have colimits, and they preserve these colimits. The functor on `C'` is conservative. If `U`
sends free objects to free objects, through the arrows induced by the units, then `U` has a fully
faithful left adjoint, and `U` is an equivalence if and only if the functor on `C` is
conservative.

Every object of `C'` has a free resolution by 4.7.3.14, and these resolutions lift along `U`. -/
public theorem monadicComparisonFullyFaithful : HASpec.monadicComparisonFullyFaithful.{u} := by
  intro C C' D _ _ _ U G G' θ F F' η η' θAt IsInduced hθ hη hη' hG hG' hc hα
  have hF' := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F' G').2 ⟨η', hη'⟩
  have := mono_negInfOrdinaryIncl.{u}
  refine exists_fullyFaithfulLeftAdjoint_of_free_resolutions negInfOrdinaryIncl θ hθ hη hη'
    (fun V h ↦ let ⟨⟨q, hb, hq⟩, hpres⟩ := hG V h; ⟨q, hb, hq, hpres q hb hq⟩)
    (fun f ↦ (hc f).2) (fun d ↦ ?_) fun b ↦
      let ⟨p, hp, hb, hs, hf⟩ := splitFreeResolutionExistence D C' F' G' hF' hc hG' b
      ⟨p, hp, (hG' _ hs).2 p rfl hp, hb, hs, hf⟩
  obtain ⟨α, h, hi⟩ := hα d
  exact ⟨α, h, (SSet.mapHomotopyCategory G').map_isIso (SSet.HomotopyCategory.homMk α)⟩

end HABook
