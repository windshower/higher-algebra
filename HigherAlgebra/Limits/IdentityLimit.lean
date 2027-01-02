module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter5.PresentableRightLimits
import HigherToposTheory.Chapter6.GeneralizedHypercoverings
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Limits and colimits of the identity

A colimit of the identity functor of a quasicategory is a final object, and a limit of the
identity functor is an initial object.

Let `T` be a colimit cocone of the identity of `C`, with cone point `x`. The cocone is a
section of the projection `C_{/x} ⟶ C`. Its value at `x` is the component `x ⟶ x` of the
cocone. This component is an edge between the cone points of two colimit cocones of the same
diagram, both equal to `T`, so it is an equivalence. Hence the section sends `x` to a final
object of `C_{/x}`, and boundaries in `C` are filled by filling their images under the section.

## Main results

* `isFinal_of_isColimitDiagram_id`: a colimit of the identity is a final object.
* `isInitial_of_isLimitDiagram_id`: a limit of the identity is an initial object.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal IsInitial)
open HigherToposTheory.CechTruncation (apexEdge base baseEdge
  base_eq_overcategoryVertex isEquivalenceEdge_apexEdge_of_isColimitDiagram overDiagram
  overDiagram_projection)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u}} [C.Quasicategory]

private theorem isFinal_of_isColimitDiagram (T : simplicialJoin C (Δ[0] : SSet.{u}) ⟶ C)
    (hT : simplicialJoinInl C Δ[0] ≫ T = 𝟙 C) (hcolim : IsColimitDiagram T) :
    IsFinal C (SSet.yonedaEquiv (simplicialJoinInr C Δ[0] ≫ T)) := by
  -- The join of the cocone with a point. Its inner cone and its outer cone are both the cocone.
  let Φ : simplicialJoin (simplicialJoin C (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C :=
    simplicialJoinBifunctor.map (T ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ T
  have hΦ : simplicialJoinInl (simplicialJoin C Δ[0]) Δ[0] ≫ Φ = T := by
    rw [reassoc_of% (simplicialJoinInl_naturality), hT, Category.comp_id]
  have hiso : IsEquivalenceEdge (apexEdge Φ) := by
    refine isEquivalenceEdge_apexEdge_of_isColimitDiagram (hΦ.symm ▸ hcolim) ?_
    rwa [simplicialJoin_map_comp_map_assoc, hT, Category.comp_id, simplicialJoin_map_id,
      Category.id_comp]
  let x := SSet.yonedaEquiv (simplicialJoinInr C Δ[0] ≫ T)
  have hx : SSet.const x = simplicialJoinInr C Δ[0] ≫ T := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hedge : baseEdge Φ x = apexEdge Φ := by
    rw [baseEdge, apexEdge, simplicialJoin_map_comp_map_assoc, simplicialJoin_map_comp_map_assoc,
      Category.assoc, hT, Category.comp_id, hx]
  have hfin : IsFinal _ (base Φ x) := by
    rw [base_eq_overcategoryVertex, isFinal_overcategoryVertex_iff]
    exact isIso_homMk_of_edge_eq (Edge.mk' _) _ (congrArg SSet.yonedaEquiv hedge.symm) hiso
  intro n f hf
  obtain ⟨g, hg⟩ := hfin n (f ≫ simplicialJoinInl C Δ[0] ≫ overDiagram Φ)
    (congrArg ((simplicialJoinInl C Δ[0] ≫ overDiagram Φ).app (op ⦋0⦌)) hf)
  exact ⟨g ≫ simplicialOvercategoryProjection _, by
    rw [reassoc_of% hg, overDiagram_projection, hΦ, hT, Category.comp_id]⟩

/-- **A colimit of the identity functor is a final object.** -/
public theorem isFinal_of_isColimitDiagram_id (T : simplicialRightCone C ⟶ C)
    (hT : simplicialRightConeDiagram.app C ≫ T = 𝟙 C) (hcolim : IsColimitDiagram T) :
    IsFinal C (T.app (op ⦋0⦌) (simplicialRightConeVertex C)) :=
  isFinal_of_isColimitDiagram (C := C) T hT hcolim

/-- **A limit of the identity functor is an initial object.** -/
public theorem isInitial_of_isLimitDiagram_id (T : simplicialLeftCone C ⟶ C)
    (hT : simplicialLeftConeDiagram.app C ≫ T = 𝟙 C) (hlim : IsLimitDiagram T) :
    IsInitial C (T.app (op ⦋0⦌) (simplicialLeftConeVertex C)) := by
  have : C.op.Quasicategory := quasicategory_op
  have h := isFinal_of_isColimitDiagram_id (oppositeLimitConeDiagram T)
    (by rw [oppositeLimitConeDiagram_diagram, hT]; exact opFunctor.map_id C)
    ((isLimitDiagram_iff_isColimitDiagram_opposite T).1 hlim)
  rwa [oppositeLimitConeDiagram_app_vertex] at h

end HigherAlgebra.Limits
