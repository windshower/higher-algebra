module

public import HigherAlgebra.DGCategory.Nerve.ChainComplexes
public import HigherAlgebra.DGCategory.Nerve.UnderlyingCategory
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.DGCategory.Nerve.ZeroObjects

/-!
# The underlying category of the differential graded category of chain complexes

The category of chain complexes in a preadditive category `A` is the underlying category of the
differential graded category of chain complexes. We describe composition with a chain map in the
mapping complexes, and we show that chain homotopy equivalences are the homotopy equivalences of
the differential graded category. It follows that contractible complexes are zero objects of the
nerve.
-/

public section

open CategoryTheory CategoryTheory.Limits LeanFormalizations
open HigherAlgebra.DGCategory HigherAlgebra.MappingComplex
open scoped Simplicial

universe v u

namespace HigherAlgebra

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The category of chain complexes is the underlying category of its differential graded
category. -/
@[expose] noncomputable def chainComplexUnderlyingCategory (A : Type u) [Category.{v} A]
    [Preadditive A] : (chainComplexDGCategory A).UnderlyingCategory where
  equiv := chainMapEquivZeroCycles
  equiv_id := chainMapEquivZeroCycles_id
  equiv_comp := chainMapEquivZeroCycles_comp

/-- Chain maps that are inverse to each other up to homotopy are homotopy inverses in the
differential graded category of chain complexes. -/
theorem isHomotopyInverse_chainComplex {X Y : ChainComplex A ℤ} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : Nonempty (Homotopy (f ≫ g) (𝟙 X))) (h' : Nonempty (Homotopy (g ≫ f) (𝟙 Y))) :
    (chainComplexUnderlyingCategory A).IsHomotopyInverse f g :=
  ⟨(exists_d_eq_chainMapEquivZeroCycles_sub_iff _ _).2 h,
    (exists_d_eq_chainMapEquivZeroCycles_sub_iff _ _).2 h'⟩

/-- Composition with the cycle of a chain map on the right. -/
theorem comp_chainMapEquivZeroCycles_right {X Y Z : ChainComplex A ℤ} (f : X ⟶ Y) {p : ℤ}
    (x : Family Y Z p) (n : ℤ) :
    ((chainComplexDGCategory A).comp (add_zero p) x (chainMapEquivZeroCycles f).1 : Family X Z p)
      n = f.f n ≫ x n :=
  compose_ofHom x f n

/-- Composition with the cycle of a chain map on the left. -/
theorem comp_chainMapEquivZeroCycles_left {X Y Z : ChainComplex A ℤ} (g : Y ⟶ Z) {p : ℤ}
    (x : Family X Y p) (n : ℤ) :
    ((chainComplexDGCategory A).comp (zero_add p) (chainMapEquivZeroCycles g).1 x : Family X Z p)
      n = x n ≫ g.f (n + p) :=
  ofHom_compose g x n

/-- The terms of a zero complex are zero objects. -/
theorem isZero_X_of_isZero {Z : ChainComplex A ℤ} (hZ : Limits.IsZero Z) (n : ℤ) :
    Limits.IsZero (Z.X n) :=
  (HomologicalComplex.eval A _ n).map_isZero hZ

namespace DGCategory.NerveModel

variable (M : (chainComplexDGCategory A).NerveModel) {Z : ChainComplex A ℤ} {z : M.toSSet _⦋0⦌}

/-- The vertex of a zero complex is a zero object of the nerve. -/
theorem isZero_of_isZero_chainComplex (hZ : Limits.IsZero Z) (hz : M.vertex z = Z) :
    Quasicategories.IsZero M.toSSet z :=
  M.isZero_of_subsingleton (Z := Z)
    (fun _ q => ⟨fun _ _ => funext fun n => (isZero_X_of_isZero hZ (n + q)).eq_of_tgt _ _⟩)
    (fun _ _ => ⟨fun _ _ => funext fun n => (isZero_X_of_isZero hZ n).eq_of_src _ _⟩) hz

/-- The vertex of a contractible complex is a zero object of the nerve. -/
theorem isZero_of_homotopy_id_zero [HasZeroObject A] (h : Nonempty (Homotopy (𝟙 Z) 0))
    (hz : M.vertex z = Z) : Quasicategories.IsZero M.toSSet z := by
  obtain ⟨Z₀, hZ₀⟩ := HasZeroObject.zero (C := ChainComplex A ℤ)
  obtain ⟨H⟩ := h
  exact M.isZero_of_isHomotopyInverse (U := chainComplexUnderlyingCategory A) (f := (0 : Z₀ ⟶ Z))
    (g := 0) (isHomotopyInverse_chainComplex ⟨.ofEq (hZ₀.eq_of_src _ _)⟩
      ⟨(Homotopy.ofEq zero_comp).trans H.symm⟩)
    (M.vertex_ofObject Z₀) hz (M.isZero_of_isZero_chainComplex hZ₀ (M.vertex_ofObject Z₀))

end DGCategory.NerveModel

end HigherAlgebra
