module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter4.FiniteProductDiagrams

/-!
# Pointwise limits of excisive and reduced functors

The image of a pushout is tested as a cone over a cospan. The image of a final
object is tested as a cone over the empty diagram. In each case taking the
pointwise limit of the functors commutes with the limit in the test.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {K C D : SSet.{u}} [D.Quasicategory]
  (q : simplicialLeftCone K ⟶ (ihom C).obj D)
  (hq : ∀ x : C _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex x D))

include hq in
/-- A pointwise limit of excisive functors is excisive. -/
theorem IsExcisive.of_pointwiseLimit
    (h : ∀ k : K _⦋0⦌, IsExcisive ((functionSpaceVertexEquiv C D).symm
      (q.app (op ⦋0⦌) (leftConeBaseVertex k)))) :
    IsExcisive ((functionSpaceVertexEquiv C D).symm
      (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))) := by
  intro σ hσ
  rw [IsPullbackSquare, ← Category.assoc]
  apply isLimitDiagram_comp_of_pointwise (horn22LeftConeIsoSquare.hom ≫ σ) q (fun _ => hq _)
  intro k
  have hk := h k σ hσ
  rw [IsPullbackSquare, ← Category.assoc] at hk
  exact hk

omit [D.Quasicategory] in
private theorem empty_limit_iff (x : D _⦋0⦌) :
    IsLimitDiagram (SSet.const (X := simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u})) x) ↔
      IsFinal D x := by
  have e := isLimitDiagram_iff_isFinal_of_isInitial (K := ⊥_ SSet.{u})
    Limits.initialIsInitial (SSet.const x)
  rw [SSet.comp_const, SSet.yonedaEquiv_const] at e
  exact e

include hq in
/-- A pointwise limit of reduced functors is reduced. -/
theorem IsReduced.of_pointwiseLimit
    (h : ∀ k : K _⦋0⦌, IsReduced ((functionSpaceVertexEquiv C D).symm
      (q.app (op ⦋0⦌) (leftConeBaseVertex k)))) :
    IsReduced ((functionSpaceVertexEquiv C D).symm
      (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))) := by
  intro x hx
  let c := SSet.const (X := simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u})) x
  have test (F : C ⟶ D) : IsLimitDiagram (c ≫ F) ↔ IsFinal D (F.app (op ⦋0⦌) x) := by
    unfold c
    rw [SSet.const_comp, empty_limit_iff]
  exact (test _).mp (isLimitDiagram_comp_of_pointwise c q (fun _ => hq _)
    (fun k => (test _).mpr (h k x hx)))

private theorem range_of_apex {X : SSet.{u}} (c : simplicialLeftCone K ⟶ X)
    (P : ObjectProperty X.HomotopyCategory)
    (step : (∀ k : K _⦋0⦌, P (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (leftConeBaseVertex k)))) →
      P (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialLeftConeVertex K))))
    (hb : Subcomplex.range (simplicialLeftConeDiagram.app K ≫ c) ≤ fullSubcategory X P) :
    Subcomplex.range c ≤ fullSubcategory X P := by
  refine simplicialJoin_range_le_fullSubcategory P c ?_ hb
  apply range_le_fullSubcategory_of_vertices
  intro x
  have hx : x = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  subst x
  have ha := step (fun k => (mem_fullSubcategory_obj_zero P _).mp (hb _ ⟨k, rfl⟩))
  rw [simplicialLeftConeVertex_eq] at ha
  exact ha

include hq

/-- If the base of a pointwise limit cone lands in the full subcategory of excisive
functors, then so does the entire cone. -/
theorem range_le_excisiveFunctors_of_pointwiseLimit
    (h : Subcomplex.range (simplicialLeftConeDiagram.app K ≫ q) ≤ excisiveFunctors C D) :
    Subcomplex.range q ≤ excisiveFunctors C D :=
  range_of_apex q _ (IsExcisive.of_pointwiseLimit q hq) h

/-- If the base of a pointwise limit cone lands in the full subcategory of reduced
functors, then so does the entire cone. -/
theorem range_le_reducedFunctors_of_pointwiseLimit
    (h : Subcomplex.range (simplicialLeftConeDiagram.app K ≫ q) ≤ reducedFunctors C D) :
    Subcomplex.range q ≤ reducedFunctors C D :=
  range_of_apex q _ (IsReduced.of_pointwiseLimit q hq) h

/-- Pointwise limit cones of reduced excisive functors lie in the intersection. -/
theorem range_le_reducedExcisiveFunctors_of_pointwiseLimit
    (h : Subcomplex.range (simplicialLeftConeDiagram.app K ≫ q) ≤ reducedExcisiveFunctors C D) :
    Subcomplex.range q ≤ reducedExcisiveFunctors C D :=
  le_inf (range_le_excisiveFunctors_of_pointwiseLimit q hq (h.trans inf_le_left))
    (range_le_reducedFunctors_of_pointwiseLimit q hq (h.trans inf_le_right))

end HigherAlgebra.Excision
