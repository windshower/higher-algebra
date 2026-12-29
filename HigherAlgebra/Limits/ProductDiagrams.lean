module

public import HigherAlgebra.Limits.ColimitConeAt
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams

/-!
# Colimit cones on a product

A map `R : X ⊗ Y ⟶ C` is a family of maps `Y ⟶ C`, one for each vertex of `X`, and also a family of
maps `X ⟶ C`, one for each vertex of `Y`. These are the slices `sliceRight R x` and `sliceLeft R y`
of `HigherToposTheory.ColimitPreservingBifunctors`.

Suppose that `Y` is a right cone with cone point `w` and that all maps `sliceRight R x` are colimit
cones. Then `sliceLeft R w` is a colimit of the other maps `sliceLeft R y`. We show that it is a
colimit cone if the others are (`isColimitConeAt_sliceLeft`), because colimits commute with
colimits.

The family of maps `Y ⟶ C` is also a map `transpose R` from `X` to the function space. Its values
are the maps `sliceRight R x` (`functionSpaceVertexEquiv_symm_transpose_app`), and its
composites with the evaluation maps are the maps `sliceLeft R y` (`transpose_evalAtVertex`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open HigherAlgebra.SimplicialSet
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight sliceLeft_uncurry)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

noncomputable section

variable {X Y C : SSet.{u}}

private theorem const_app_zero {Z : SSet.{u}} (z : Z _⦋0⦌) (y : Y _⦋0⦌) :
    (SSet.const z : Y ⟶ Z).app (op ⦋0⦌) y = z := by
  change Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

/-- The value of `sliceRight` at a vertex. -/
theorem sliceRight_app_zero (R : X ⊗ Y ⟶ C) (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (sliceRight R x).app (op ⦋0⦌) y = R.app (op ⦋0⦌) (x, y) :=
  congrArg (R.app (op ⦋0⦌)) (Prod.ext (const_app_zero x y) rfl)

/-- The value of `sliceLeft` at a vertex. -/
theorem sliceLeft_app_zero (R : X ⊗ Y ⟶ C) (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (sliceLeft R y).app (op ⦋0⦌) x = R.app (op ⦋0⦌) (x, y) :=
  congrArg (R.app (op ⦋0⦌)) (Prod.ext rfl (const_app_zero y x))

/-- Restriction to a vertex of the first factor, after a map of products. -/
theorem sliceRight_tensorHom_comp {X' Y' : SSet.{u}} (f : X' ⟶ X) (g : Y' ⟶ Y) (R : X ⊗ Y ⟶ C)
    (x : X' _⦋0⦌) : sliceRight ((f ⊗ₘ g) ≫ R) x = g ≫ sliceRight R (f.app _ x) := by
  rw [sliceRight, sliceRight, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]

/-- Restriction to a vertex of the second factor, after a map of products. -/
theorem sliceLeft_tensorHom_comp {X' Y' : SSet.{u}} (f : X' ⟶ X) (g : Y' ⟶ Y) (R : X ⊗ Y ⟶ C)
    (y : Y' _⦋0⦌) : sliceLeft ((f ⊗ₘ g) ≫ R) y = f ≫ sliceLeft R (g.app _ y) := by
  rw [sliceLeft, sliceLeft, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]

/-! ### Families as maps to a function space -/

/-- The map from `X` to the function space of maps `Y ⟶ C` that corresponds to `R`. -/
@[expose] def transpose (R : X ⊗ Y ⟶ C) : X ⟶ (ihom Y).obj C := curry ((β_ Y X).hom ≫ R)

/-- Every map to the function space is the transpose of exactly one map on the product. -/
theorem transpose_bijective :
    Function.Bijective (transpose : (X ⊗ Y ⟶ C) → (X ⟶ (ihom Y).obj C)) := by
  refine ⟨fun R S h ↦ ?_, fun F ↦ ⟨(β_ X Y).hom ≫ uncurry F, ?_⟩⟩
  · exact (cancel_epi _).1 (curry_injective h)
  · rw [transpose, SymmetricCategory.symmetry_assoc, curry_uncurry]

/-- The transpose is natural in the first factor. -/
theorem comp_transpose {X' : SSet.{u}} (f : X' ⟶ X) (R : X ⊗ Y ⟶ C) :
    f ≫ transpose R = transpose (f ▷ Y ≫ R) := by
  rw [transpose, transpose, ← curry_natural_left, ← BraidedCategory.braiding_naturality_right_assoc]

/-- The transpose is natural in the second factor. -/
theorem transpose_pre {Y' : SSet.{u}} (g : Y' ⟶ Y) (R : X ⊗ Y ⟶ C) :
    transpose R ≫ (pre g).app C = transpose (X ◁ g ≫ R) := by
  rw [transpose, transpose, curry_pre_app, BraidedCategory.braiding_naturality_left_assoc]

/-- The composite of the transpose with evaluation at a vertex. -/
theorem transpose_evalAtVertex (R : X ⊗ Y ⟶ C) (y : Y _⦋0⦌) :
    transpose R ≫ evalAtVertex y C = sliceLeft R y := by
  rw [comp_evalAtVertex, transpose, uncurry_curry, sliceLeft, ← Category.assoc]
  congr 1

/-- The value of the transpose at a vertex. -/
theorem functionSpaceVertexEquiv_symm_transpose_app (R : X ⊗ Y ⟶ C) (x : X _⦋0⦌) :
    (functionSpaceVertexEquiv Y C).symm ((transpose R).app (op ⦋0⦌) x) = sliceRight R x := by
  rw [← sliceLeft_uncurry, transpose, uncurry_curry, sliceLeft, sliceRight, ← Category.assoc]
  congr 1

/-! ### Colimits commute with colimits -/

variable {v : (Δ[0] : SSet.{u}) ⟶ X} {w : (Δ[0] : SSet.{u}) ⟶ Y}

/-- Let `R : X ⊗ Y ⟶ C` be a map to a quasicategory, where `X` and `Y` have right cone points `v`
and `w`. Suppose that `R` restricts to a colimit cone on `Y` at each vertex of `X`, and to a colimit
cone on `X` at each vertex of `Y` different from `w`. Then `R` also restricts to a colimit cone on
`X` at `w`. -/
theorem isColimitConeAt_sliceLeft [C.Quasicategory] (hv : IsRightConePoint v)
    (hw : IsRightConePoint w) (R : X ⊗ Y ⟶ C) (hX : ∀ x, IsColimitConeAt w (sliceRight R x))
    (hY : ∀ y, y ≠ yonedaEquiv w → IsColimitConeAt v (sliceLeft R y)) :
    IsColimitConeAt v (sliceLeft R (yonedaEquiv w)) := by
  obtain ⟨L, e, he⟩ := hv
  obtain ⟨K, g, hg⟩ := hw
  have hK : g.hom.app (op ⦋0⦌) (yonedaEquiv (simplicialJoinInr K Δ[0])) = yonedaEquiv w := by
    rw [← yonedaEquiv_comp, hg]
  have h := isColimitDiagram_productRightCones ((e.hom ⊗ₘ g.hom) ≫ R)
    (fun x ↦ by
      refine (iff_of_eq (congrArg _ (sliceRight_tensorHom_comp _ _ _ _))).2 ?_
      exact (isColimitConeAt_iff hg _).1 (hX _))
    (fun k ↦ by
      refine (iff_of_eq (congrArg _ (sliceLeft_tensorHom_comp _ _ _ _))).2 ?_
      refine (isColimitConeAt_iff he _).1 (hY _ fun hk ↦ ?_)
      have h' := (mem_puncture_iff _ _).1 ((mem_puncture_simplicialJoinInr_iff K _).2 ⟨k, rfl⟩) 0
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
        Functor.map_id_apply] at h'
      exact h' ((mono_iff_injective (g.hom.app (op ⦋0⦌))).1 inferInstance (hk.trans hK.symm)))
  rw [isColimitConeAt_iff he, ← hK]
  exact (iff_of_eq (congrArg _ (sliceLeft_tensorHom_comp _ _ _ _))).1 h

end

end HigherAlgebra.Limits
