module

public import HASpec.Ch04.S07.S03.I014
import HABook.Ch04.S07.S03.I005
-- The proof of 4.7.3.13 contains the free resolution of a module over a monad and its splitting.
import all HABook.Ch04.S07.S03.I013
import HigherAlgebra.Adjunction.FreeResolutions
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter5.SiftedPresheafGeneration

open CategoryTheory Opposite SSet
open HASpec.BarrBeck
open HigherAlgebra.Adjunction (exists_lift_of_free_resolution)
open HigherAlgebra.BarrBeck.ComparisonLeftAdjoint
open HigherToposTheory (AreHomotopic IsUniversalArrow)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Proposition 4.7.3.14. Let `G` be a right adjoint that satisfies the conditions
of the Barr–Beck theorem. Then every object is the colimit of a `G`-split simplicial object whose
terms lie in the essential image of the left adjoint.

By the theorem, `G` is the forgetful functor of the modules over a monad. A module has a free
resolution, and it lifts along the comparison functor, which is an equivalence. -/
public theorem splitFreeResolutionExistence : HASpec.splitFreeResolutionExistence.{u} := by
  intro C D _ _ F G hF hc hs d
  have hT := (barrBeckLurie C D G F hF).out 1 3
  obtain ⟨T, Gbar, U, hGbar, hU, hEq⟩ := hT.2 ⟨hc, hs⟩
  have hg : U ≫ forgetModObj C T = G := by
    rw [inducedModFunctor_comp_forgetModObj Gbar hU, hGbar.1, Equiv.symm_apply_apply]
  subst G
  let := quasicategory_lModObjOfMonad C T
  obtain ⟨η, hη⟩ :=
    (HigherToposTheory.isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hF
  have hu (c : C _⦋0⦌) : ∃ α : Edge ((freeModObj C T).app (op ⦋0⦌) c)
      (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) c)), IsUniversalArrow U _ _ α ∧ IsIso (homMk α) := by
    obtain ⟨α, hα, hu⟩ := exists_free_comparison U hη (freeModUnit_isUnit C T) c
    exact ⟨α, hu, isIso_free_comparison α (freeComparison_isIso Gbar U hU hGbar hη c α hα)⟩
  have := mono_negInfOrdinaryIncl.{u}
  let M := U.app (op ⦋0⦌) d
  obtain ⟨q, hq, hsplit, hfree, α, _, hα⟩ := exists_lift_of_free_resolution negInfOrdinaryIncl hu
    (AreHomotopic.refl _) (isEquivalenceEdge_of_forgetModObj C T)
    (fun V h ↦ let ⟨⟨q, hb, hq⟩, hpres⟩ := hs V h; ⟨q, hb, hq, hpres q hb hq⟩)
    (isColimitDiagram_barCone C T M)
    (isColimitDiagram_of_splitCone (forgetModObj C T) (barAugDiagram C T M) (barSplit C T M)
      (barSplit_restrict_aug C T M)).1
    ⟨barSplit C T M, by rw [barCone_base]; exact barSplit_restrict_ord C T M⟩
    (by rw [barCone_base]; exact barSimplicial_free C T M)
  -- The comparison functor reflects the equivalence between `U d` and the image of the cone point.
  have := hEq.isEquivalence_mapHomotopyCategory
  obtain ⟨q', hb, hq', hd⟩ := hq.exists_apex_eq ((mapHomotopyCategory U).preimageIso
    ((asIso (homMk α)).symm ≪≫ eqToIso (congrArg mk (barCone_apex C T M))))
  refine ⟨q', hq', hd, ?_, fun n ↦ ?_⟩
  · obtain ⟨W, hW⟩ := hsplit
    exact ⟨W, hW.trans (congrArg (· ≫ _) hb.symm)⟩
  · obtain ⟨c, hc⟩ := hfree n
    have h := congrArg (fun V ↦ mk (V.app (op ⦋0⦌) n)) hb
    exact ⟨mk c, ⟨eqToIso ((congrArg mk hc).trans h.symm)⟩⟩

end HABook
