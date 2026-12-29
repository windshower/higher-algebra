module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# Simplices of finite products

The index type and the simplices may live in different universes. Use the
universal property of the product on maps out of a representable simplex.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe v w

namespace HigherAlgebra.ProductSimplices

variable {J : Type w} [Finite J] (A : J → SSet.{v}) {m n : SimplexCategoryᵒᵖ}

/-- A simplex of a finite product is a family of simplices of the factors. -/
noncomputable def toFamilyEquiv (n : SimplexCategoryᵒᵖ) :
    (∏ᶜ A).obj n ≃ (∀ j, (A j).obj n) where
  toFun z j := (Pi.π A j).app n z
  invFun x := SSet.yonedaEquiv (Pi.lift fun j => SSet.yonedaEquiv.symm (x j))
  left_inv z := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Pi.hom_ext
    intro j
    rw [Pi.lift_comp_π, SSet.yonedaEquiv_symm_comp]
  right_inv x := by
    funext j
    dsimp only
    rw [← SSet.yonedaEquiv_comp, Pi.lift_comp_π, Equiv.apply_symm_apply]

/-- Projection recovers the selected entry of a family. -/
theorem proj_pack (x : ∀ j, (A j).obj n) (j : J) :
    (Pi.π A j).app n ((toFamilyEquiv A n).symm x) = x j :=
  congrFun ((toFamilyEquiv A n).apply_symm_apply x) j

/-- The projections determine a product simplex. -/
theorem pack_proj (z : (∏ᶜ A).obj n) :
    (toFamilyEquiv A n).symm (fun j => (Pi.π A j).app n z) = z :=
  (toFamilyEquiv A n).symm_apply_apply z

/-- Simplicial operators on the product act componentwise. -/
theorem pack_naturality (s : m ⟶ n) (x : ∀ j, (A j).obj m) :
    (∏ᶜ A).map s ((toFamilyEquiv A m).symm x) =
      (toFamilyEquiv A n).symm (fun j => (A j).map s (x j)) := by
  apply (toFamilyEquiv A n).injective
  rw [Equiv.apply_symm_apply]
  funext j
  exact (ConcreteCategory.congr_hom ((Pi.π A j).naturality s) _).trans
    (congrArg ((A j).map s) (proj_pack A x j))

/-- Evaluate the universal map to a product on a simplex. -/
theorem pack_lift {B : SSet.{v}} (f : ∀ j, B ⟶ A j) (z : B.obj n) :
    (toFamilyEquiv A n).symm (fun j => (f j).app n z) = (Pi.lift f).app n z := by
  apply (toFamilyEquiv A n).injective
  rw [Equiv.apply_symm_apply]
  funext j
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_comp_π f j) n) z).symm

end HigherAlgebra.ProductSimplices
