module

public import HigherAlgebra.DGCategory.Nerve.UnderlyingCategory
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.DGCategory.Nerve.StrictDiagrams
import HigherAlgebra.DGCategory.SimplicialSquares
import HigherAlgebra.Pointed.ZeroObjects
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.MixedNerveInvariance

/-!
# Zero objects of the differential graded nerve

Let `Z` be an object of a differential graded category such that all complexes of morphisms to `Z`
and from `Z` are zero. Then the vertex of `Z` is a zero object of the differential graded nerve.

In the simplicial category of the differential graded category, all mapping spaces to `Z` and from
`Z` are points. So `Z` is initial and final in the homotopy coherent nerve, and the comparison map
to the differential graded nerve is a categorical equivalence.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.DoldKan
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory

variable {k : Type u} [CommRing k]

private theorem weakEquivalence_of_subsingleton {K : ChainComplex (ModuleCat.{v} k) ℤ}
    (h : ∀ p, Subsingleton (K.X p)) :
    simplicialGeometricWeakEquivalences
      (SSet.stdSimplex.isTerminalObj₀.from (normalizedFamilies K)) := by
  have ext {L : SSet.{v}} (f g : L ⟶ normalizedFamilies K) : f = g :=
    normalizedFamilies_hom_ext fun n x => funext₂ fun m α => (h m).elim _ _
  let p : (Δ[0] : SSet.{v}) ⟶ normalizedFamilies K :=
    SemiCartesianMonoidalCategory.toUnit _ ≫ normalizedFamiliesUnit 0 (map_zero _)
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (normalizedFamilies K)) :=
    ⟨p, ext _ _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact MorphismProperty.of_isIso _ _

/-- An object whose complexes of morphisms are zero is a zero object of the homotopy coherent
nerve. -/
private theorem isZero_simplicialNerveVertex {C : Type w} (D : DGCategory.{w, w} k C) (Z : C)
    (h : ∀ K p, Subsingleton ((D.Map K Z).X p)) (h' : ∀ K p, Subsingleton ((D.Map Z K).X p)) :
    IsZero (SimplicialNerve D.CycleCategory)
      (simplicialNerveVertex (C := D.CycleCategory) (D.cycleObj Z)) := by
  have := D.cycleModel.quasicategory_simplicialNerve
  constructor
  · refine (SimplicialMap.isHInitial_iff_isInitial _).1
      ((isHInitial_iff_isHInitial_simplicialNerve (C := D.CycleCategory)
        (hC := D.kanComplex_cycleCategory) _).1 ((isHInitial_iff_weakEquivalence
          (C := D.CycleCategory) _).2 fun K => ?_))
    exact weakEquivalence_of_subsingleton (h' K)
  · refine (SimplicialMap.isHFinal_iff_isFinal _).1
      ((isHFinal_iff_isHFinal_simplicialNerve (C := D.CycleCategory)
        (hC := D.kanComplex_cycleCategory) _).1 ((isHFinal_iff_weakEquivalence
          (C := D.CycleCategory) _).2 fun K => ?_))
    exact weakEquivalence_of_subsingleton (h K)

/-- If all complexes of morphisms to `Z` and from `Z` are zero, then the vertex of `Z` is a zero
object of the differential graded nerve. -/
theorem NerveModel.isZero_of_subsingleton {C : Type (max w v)} {D : DGCategory.{max w v, v} k C}
    (M : D.NerveModel) {Z : C} (h : ∀ K p, Subsingleton ((D.Map K Z).X p))
    (h' : ∀ K p, Subsingleton ((D.Map Z K).X p)) {z : M.toSSet _⦋0⦌} (hz : M.vertex z = Z) :
    IsZero M.toSSet z := by
  have := D.ulift.cycleModel.quasicategory_simplicialNerve
  have := M.ulift.quasicategory
  have H := (Pointed.isZero_app_iff_of_categoricalEquivalences
    (D.ulift.cycleModel.categoricalEquivalences_comparison M.ulift) _).2
    (isZero_simplicialNerveVertex D.ulift Z (fun K p => Equiv.ulift.subsingleton)
      fun K p => Equiv.ulift.subsingleton)
  have e : (D.ulift.cycleModel.comparison M.ulift).app (op ⦋0⦌)
      (simplicialNerveVertex (C := D.ulift.CycleCategory) (D.ulift.cycleObj Z)) = z := by
    refine M.vertex_bijective.1 (Eq.trans ?_ hz.symm)
    exact congrArg (fun x : D.ulift.CoherentFamily 0 => x.1.1 0)
      (D.ulift.cycleModel.equiv_comparison M.ulift _)
  exact e ▸ H

/-- Let `f` be a morphism of the underlying category with a homotopy inverse. If the vertex of its
source is a zero object, then so is the vertex of its target. -/
theorem NerveModel.isZero_of_isHomotopyInverse {C : Type w} {D : DGCategory.{w, v} k C}
    [Category.{v} C] {U : D.UnderlyingCategory} (M : D.NerveModel) {X Y : C} {f : X ⟶ Y}
    {g : Y ⟶ X} (h : U.IsHomotopyInverse f g) {x y : M.toSSet _⦋0⦌} (hx : M.vertex x = X)
    (hy : M.vertex y = Y) (h₀ : IsZero M.toSSet x) : IsZero M.toSSet y := by
  have := M.quasicategory
  obtain rfl := M.vertex_bijective.1 (hx.trans (M.vertex_ofObject X).symm)
  obtain rfl := M.vertex_bijective.1 (hy.trans (M.vertex_ofObject Y).symm)
  have := isIso_homMk_of_edge_eq h (M.ofCycle (U.equiv f)) (M.edge_ofCycle _)
  exact Pointed.isZero_of_nonempty_iso h₀ ⟨asIso (SSet.HomotopyCategory.homMk
    (M.ofCycle (U.equiv f)))⟩

end HigherAlgebra.DGCategory
