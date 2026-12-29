module

public import HigherAlgebra.DGCategory.Nerve.ChainComplexes
public import HigherAlgebra.Homology.MappingCone
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.DGCategory.Nerve.ChainComplexesUnderlying
import HigherAlgebra.DGCategory.Nerve.StrictSquares
import HigherAlgebra.Homology.MappingComplexPushout

/-!
# Mapping cones are cofibers in the nerve of chain complexes

Let `f : M ⟶ M'` be a map of chain complexes in a preadditive category with finite biproducts, `K`
a mapping cone of `f`, and `E` a mapping cone of the identity of `M`. Then `K` is the pushout of `f`
along the inclusion `M ⟶ E`. We prove that this commutative square of chain complexes gives a
pushout square in the differential graded nerve and that `E` is a zero object there. So `K` is a
cofiber of `f`.

The inclusion `M ⟶ E` is a split monomorphism in each degree. Hence every element of a mapping
complex out of `M` extends to `E`, and the mapping complexes out of the square form a pullback
square with a surjective map. This is the criterion for strict squares.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.DGCategory HigherAlgebra.MappingComplex HigherAlgebra.DGNerve
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial

universe v u

namespace HigherAlgebra

variable {A : Type u} [Category.{v} A] [Preadditive A]

private theorem isMappingPushout_of_isPushout [HasZeroObject A] {X Y Z T : ChainComplex A ℤ}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : Y ⟶ T} {g' : Z ⟶ T} (sq : IsPushout f g f' g') :
    (chainComplexUnderlyingCategory A).IsMappingPushout sq.toCommSq where
  ext {Q p x y} h₁ h₂ := by
    refine moduleComplexPrecomp_ext sq Q p x y (funext fun n => ?_) (funext fun n => ?_)
    · exact (comp_chainMapEquivZeroCycles_right g' x n).symm.trans ((congrFun h₂ n).trans
        (comp_chainMapEquivZeroCycles_right g' y n))
    · exact (comp_chainMapEquivZeroCycles_right f' x n).symm.trans ((congrFun h₁ n).trans
        (comp_chainMapEquivZeroCycles_right f' y n))
  exists_eq {Q p} x y h := by
    obtain ⟨z, h₁, h₂⟩ := exists_moduleComplexPrecomp_eq sq Q p y x (funext fun n =>
      (comp_chainMapEquivZeroCycles_right g y n).symm.trans ((congrFun h n).symm.trans
        (comp_chainMapEquivZeroCycles_right f x n)))
    exact ⟨z, funext fun n => (comp_chainMapEquivZeroCycles_right f' z n).trans (congrFun h₂ n),
      funext fun n => (comp_chainMapEquivZeroCycles_right g' z n).trans (congrFun h₁ n)⟩

/-- Let `E` be a mapping cone of the identity of `M` and `K` a mapping cone of `f : M ⟶ M'`. There
is a map `g : E ⟶ K` that is the identity on the summands `M.X (n - 1)`. It makes `K` the pushout
of `f` along the inclusion of `M` in `E`. In every differential graded nerve of the category of
chain complexes, this square gives a pushout square, and `E` is a zero object. -/
theorem IsMappingCone.exists_isPushoutSquare [HasFiniteBiproducts A] {M M' E K : ChainComplex A ℤ}
    {f : M ⟶ M'} {i₀ : M ⟶ E} {j₀ : ∀ n : ℤ, M.X (n - 1) ⟶ E.X n} {i : M' ⟶ K}
    {j : ∀ n : ℤ, M.X (n - 1) ⟶ K.X n} (h₀ : IsMappingCone (𝟙 M) i₀ j₀)
    (h : IsMappingCone f i j) :
    ∃ g : E ⟶ K, (∀ n, j₀ n ≫ g.f n = j n) ∧ IsPushout f i₀ i g ∧
      ∀ N : (chainComplexDGCategory A).NerveModel,
        ∃ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ N.toSSet,
          (N.equiv 2 (σ.app (op ⦋2⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0)))).1 =
              ofComposableArrows chainMapEquivZeroCycles (ComposableArrows.mk₂ f i) ∧
          (N.equiv 2 (σ.app (op ⦋2⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1)))).1 =
              ofComposableArrows chainMapEquivZeroCycles (ComposableArrows.mk₂ i₀ g) ∧
          IsZero N.toSSet (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare σ := by
  have := hasBinaryBiproducts_of_finite_biproducts A
  have := hasZeroObject_of_hasFiniteBiproducts A
  obtain ⟨g, hg, sq⟩ := h₀.exists_isPushout h
  let U := chainComplexUnderlyingCategory A
  refine ⟨g, hg, sq, fun N => ⟨N.square U sq.toCommSq, (N.equiv_square_triangles U _).1,
    (N.equiv_square_triangles U _).2,
    N.isZero_of_homotopy_id_zero h₀.nonempty_homotopy_id_zero (N.vertex_square_zero_one U _),
    N.isPushoutSquare_square_of_left U _ (isMappingPushout_of_isPushout sq) fun Q p y => ?_⟩⟩
  obtain ⟨x, hx⟩ := moduleComplexPrecomp_f_surjective Q i₀ h₀.exists_retraction p y
  exact ⟨x, funext fun n => (comp_chainMapEquivZeroCycles_right i₀ x n).trans (congrFun hx n)⟩

end HigherAlgebra
