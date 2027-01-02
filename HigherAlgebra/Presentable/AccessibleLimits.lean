module

public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.PresentableSectionLocalization
import HigherAlgebra.Limits.IdentityLimit
import HigherAlgebra.Quasicategory.DiscreteColimitCones
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.PresentableDiagramOvercategories
import HigherToposTheory.Chapter6.RTopSmallLimits
import HigherToposTheory.Chapter6.RepresentableToposSheaves
import HigherToposTheory.Chapter6.UndercategoryAccessibility
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Accessible quasicategories with small limits

An accessible quasicategory is presentable if and only if it has all small limits.

Let `C` be accessible with small limits and let `p` be a small diagram in `C`. The
undercategory `D` of `p` is again accessible and has small limits. For a suitable cardinal
the compact objects over each object of `D` are filtered, so the inclusion of the compact
objects into `D` is coinitial. The compact objects are essentially small, hence the
inclusion has a limit, and so does the identity of `D`. This limit is an initial object of
`D`, that is, a colimit of `p`.

## Main results

* `admitsSmallLimits_simplicialUndercategory`: small limits in undercategories.
* `isCofinal_op_ι_kappaCompactObjects`: the compact objects are coinitial.
* `exists_isInitial_of_admitsSmallLimits`: small limits give an initial object.
* `isPresentableQuasicategory_iff_admitsSmallLimits`: the characterization.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.PresentableSectionLocalization (AdmitsSmallLimits)
open HigherToposTheory.RepresentableToposSheaves (small_op_of_small)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherAlgebra.Presentable

private theorem admitsSmallColimits_op_of_admitsSmallLimits {C : SSet.{v}} [C.Quasicategory]
    (hC : AdmitsSmallLimits.{u, v} C) : PresheafAmbient.AdmitsSmallColimits.{u, v} C.op := by
  intro K _ d
  have : FunctorToTypes.Small.{u} K.op := small_op_of_small
  obtain ⟨q, hq, hlim⟩ := hC (opFunctor.map d ≫ (opFunctorCompOpFunctorIso.app C).hom)
  obtain ⟨c, hc⟩ := RTopSmallLimits.exists_isInfinityColimit_op d q hq hlim
  exact ⟨_, (simplicialUndercategoryVertexEquiv d c).property,
    (isInfinityColimit_iff_isColimitDiagram d c).1 hc⟩

/-- Undercategories of arbitrary diagrams inherit small limits. The form for finite limits is
`HigherAlgebra.Limits.admitsFiniteLimits_simplicialUndercategory`. -/
public theorem admitsSmallLimits_simplicialUndercategory {C K : SSet.{v}} [C.Quasicategory]
    (hC : AdmitsSmallLimits.{u, v} C) (p : K ⟶ C) :
    AdmitsSmallLimits.{u, v} (simplicialUndercategory p) := by
  intro L _ d
  have : C.op.Quasicategory := quasicategory_op
  have := quasicategory_simplicialUndercategory p
  have : (simplicialUndercategory p).op.Quasicategory := quasicategory_op
  have := quasicategory_simplicialOvercategory (opFunctor.map p)
  have : FunctorToTypes.Small.{u} L.op := small_op_of_small
  let e := simplicialUndercategoryOpIso p
  obtain ⟨f, hf, hcolim, -⟩ := exists_isColimitDiagram_simplicialOvercategory
    (admitsSmallColimits_op_of_admitsSmallLimits hC) (opFunctor.map p) (opFunctor.map d ≫ e.hom)
  have h := HigherAlgebra.Quasicategory.isColimitDiagram_comp_iso e.symm f hcolim
  obtain ⟨q, hq⟩ := (oppositeLimitConeDiagram_bijective L _).2 (f ≫ e.inv)
  have : opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  refine ⟨q, opFunctor.map_injective ?_,
    (isLimitDiagram_iff_isColimitDiagram_opposite q).2 (hq ▸ h)⟩
  rw [← oppositeLimitConeDiagram_diagram, hq, reassoc_of% hf, Iso.hom_inv_id, Category.comp_id]

/-- In an accessible quasicategory the inclusion of the compact objects is coinitial. -/
public theorem isCofinal_op_ι_kappaCompactObjects {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ) :
    IsCofinal (opFunctor.map (kappaCompactObjects.{u + 1, u, u} C κ).ι) := by
  refine (isLeftCofinal_iff_isCofinal_opFunctor _).1
    ((isLeftCofinal_iff_isWeaklyContractible_pullback _).2 fun d ↦ ?_)
  exact (isWeaklyContractible_iff_of_iso (SSet.Subcomplex.isPullback_fromPreimage
    (kappaCompactObjects.{u + 1, u, u} C κ) (simplicialOvercategoryProjection _)).isoPullback).1
    (isKappaFiltered_compactOvercategory hC.1 (SSet.const d)
      (hC.isFilteredColimitOfCompactObjects _)).isWeaklyContractible

/-- An accessible quasicategory with small limits has an initial object. -/
public theorem exists_isInitial_of_admitsSmallLimits {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsAccessibleQuasicategory.{u, u + 1} C) (hlim : AdmitsSmallLimits.{u, u + 1} C) :
    ∃ x : C _⦋0⦌, LeanFormalizations.Quasicategories.IsInitial C x := by
  obtain ⟨κ, hκ⟩ := hC.2
  obtain ⟨L, _, _, j, hj⟩ := hC.isEssentiallySmallQuasicategory_kappaCompactObjects κ
  have hj' : IsCofinal (opFunctor.map j) := isCofinal_of_isCategoricalEquivalence
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      ((categoricalEquivalences_op_iff j).2 hj))
  let i : L ⟶ C := j ≫ (kappaCompactObjects.{u + 1, u, u} C κ).ι
  have hi : IsCofinal (opFunctor.map i) := by
    rw [opFunctor.map_comp]
    exact hj'.comp (isCofinal_op_ι_kappaCompactObjects hκ)
  obtain ⟨q, hq, hqlim⟩ := hlim i
  obtain ⟨T, hT, hTlim⟩ := exists_limitDiagram_of_op_cofinal_restriction hi (𝟙 C)
    (hq.trans (Category.comp_id i).symm) hqlim
  exact ⟨_, Limits.isInitial_of_isLimitDiagram_id T hT hTlim⟩

/-- **An accessible quasicategory is presentable if and only if it has all small limits.** -/
public theorem isPresentableQuasicategory_iff_admitsSmallLimits {C : SSet.{u + 1}}
    [C.Quasicategory] (hC : IsAccessibleQuasicategory.{u, u + 1} C) :
    IsPresentableQuasicategory.{u, u + 1} C ↔ AdmitsSmallLimits.{u, u + 1} C := by
  refine ⟨fun h _ _ d ↦ ElementaryToposCartesianClosed.admitsSmallLimits_of_isPresentable h d,
    fun hlim ↦ ⟨hC, fun {K} _ p ↦ ?_⟩⟩
  have := quasicategory_simplicialUndercategory p
  obtain ⟨x, hx⟩ := exists_isInitial_of_admitsSmallLimits (hC.simplicialUndercategory p)
    (admitsSmallLimits_simplicialUndercategory hlim p)
  exact ⟨_, (simplicialUndercategoryVertexEquiv p x).property,
    (isInfinityColimit_iff_isColimitDiagram p x).1 hx⟩

end HigherAlgebra.Presentable
