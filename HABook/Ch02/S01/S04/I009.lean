module

public import HASpec.Ch02.S01.S04.I009
import HigherAlgebra.Operad.PointedOperadArrow
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.SimplicialSet.NerveEdgeMono

public section

open CategoryTheory HigherAlgebra HigherAlgebra.MarkedOver HigherAlgebra.Operad HomotopicalAlgebra
open HigherToposTheory (MarkedSSet MarkedSSetOver nerveEdge)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Example 2.1.4.9. The general theorem says that the inclusion of the arrow
`⟨0⟩ ⟶ ⟨1⟩` induces weak homotopy equivalences on the mapping spaces into all ∞-operads. These are
the weak equivalences of the model structure. -/
theorem pointedOperadFibrantReplacement : HASpec.pointedOperadFibrantReplacement.{u} := by
  obtain ⟨M, hC, hW, -, -, -, hf, -⟩ := exists_modelCategory.{u}
  let := M
  have hC' ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y) :
      Cofibration f ↔ Mono f.hom.left.hom := by
    rw [cofibration_iff, hC]
    rfl
  have hE := isInfinityOperad_atMostOnePreimage.{u}
  let zeroOne : FinitePointed.obj.{u} 0 ⟶ FinitePointed.obj 1 := ⟨fun _ ↦ none, rfl⟩
  have hz (f : FinitePointed.obj.{u} 0 ⟶ FinitePointed.obj 1) : f = zeroOne := by
    refine Pointed.Hom.ext (funext fun x ↦ ?_)
    obtain _ | ⟨⟨k⟩⟩ := x
    · exact f.map_point
    · exact k.elim0
  let α : (⟨FinitePointed.obj 0⟩ : WideSubcategory FinitePointed.atMostOnePreimage.{u}) ⟶
      ⟨FinitePointed.obj 1⟩ := ⟨zeroOne, fun _ _ _ h ↦ nomatch h⟩
  let i : (⟨MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) (nerveEdge zeroOne), by
        rintro _ ⟨x, rfl⟩
        exact SSet.const_comp x (nerveEdge zeroOne) ▸ const_mem_inertEdges _⟩ :
          MarkedOver inertEdges.{u}) ⟶
      naturalPreoperad (nerveMap.{u, u} (wideSubcategoryInclusion
        FinitePointed.atMostOnePreimage.{u})) :=
    ObjectProperty.homMk (Over.homMk ⟨nerveEdge α, by
      rintro _ ⟨x, rfl⟩
      exact Or.inr ⟨_, (SSet.const_comp _ _).symm⟩⟩ (MarkedSSet.hom_ext
        (HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap _ α)))
  refine ⟨inferInstanceAs FinitePointed.atMostOnePreimage.{u}.IsMultiplicative, hz, fun h ↦ ?_, hE,
    M, ⟨hC', fun X Y f ↦ (hW f).trans forall_isMarkedOperad_iff⟩, α, i, rfl, rfl,
    (hC' i).2 ?_, (hW i).2 fun Z hZ ↦
      simplicialGeometricWeakEquivalences_precomp_pointedArrow α i (Iso.refl _)
        (Category.id_comp _) hZ,
    (hf _).2 (isMarkedOperad_naturalPreoperad hE)⟩
  · obtain ⟨_, h, -⟩ := h ⟨0⟩
    exact nomatch h
  · exact mono_nerveEdge α fun h ↦ absurd (congrArg (·.obj.arity) h) zero_ne_one

end HABook
