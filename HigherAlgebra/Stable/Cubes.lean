module

public import HigherAlgebra.Limits.ColimitConeAt
public import HigherAlgebra.SimplicialSet.Cube
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Limits.OppositeFamilies
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.ColimitsOfCofiberSequences
import HigherAlgebra.Stable.PointwiseSquares
import HigherAlgebra.Stable.Rotation
import HigherAlgebra.Stable.SuspensionSquares

/-!
# Colimit cubes and limit cubes

A cube in a stable quasicategory is a colimit diagram exactly when it is a limit diagram
(`isColimitDiagram_cube_iff_isLimitDiagram`). A limit diagram is a colimit cone in the opposite
quasicategory, so we compare colimit cones in `C` and in `C.op`.

The proof is an induction on the dimension, and the induction step works for every shape `X` with a
right cone point `v` and a left cone point `w` (`isColimitConeAt_prod_interval_iff`). A map
`g : X ⊗ Δ[1] ⟶ C` is a colimit cone exactly when its cofiber is one. Dually, `g` is a limit cone
exactly when its fiber is one. The cofiber is a suspension of the fiber, so the statement for `X`
gives the statement for `X ⊗ Δ[1]`.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.SimplicialSet
open LeanFormalizations.Quasicategories (IsZero IsPointed IsInitial)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {X Y : SSet.{u}} {v w : (Δ[0] : SSet.{u}) ⟶ X}

private theorem const_one_comp_opIso_inv :
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      (stdSimplex.opIso ⦋1⦌).inv = oppositeVertex (SSet.const (stdSimplex.obj₀Equiv.symm 0)) :=
  yonedaEquiv.injective rfl

omit [C.Quasicategory] in
/-- The colimit cones on the opposite of a product with the interval. -/
private theorem isColimitConeAt_opposite_prod_iff (g : X ⊗ (Δ[1] : SSet.{u}) ⟶ C) :
    IsColimitConeAt (lift (oppositeVertex w) (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
        (oppositeFamily (stdSimplex.opIso ⦋1⦌).inv g) ↔
      IsColimitConeAt (oppositeVertex (lift w (SSet.const (stdSimplex.obj₀Equiv.symm 0))))
        (opFunctor.map g) := by
  refine Iff.trans (iff_of_eq (congrArg _ ?_)) (isColimitConeAt_iso_comp_iff
    (whiskerLeftIso X.op (stdSimplex.opIso ⦋1⦌).symm ≪≫ (opTensorIso X Δ[1]).symm) ?_ _)
  · rw [oppositeFamily, Iso.trans_hom, Category.assoc]
    rfl
  · rw [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc,
      CartesianMonoidalCategory.lift_whiskerLeft, const_one_comp_opIso_inv,
      lift_oppositeVertex_comp_inv]

private theorem ι₀_comp_squareOpposite : (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ squareOpposite =
    (stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctor.map (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u}))) :=
  yonedaEquiv.injective rfl

/-- Let `X` have a right cone point `v` and a left cone point `w`, and let `C` be a stable
quasicategory. If the colimit cones and the limit cones of shape `X` in `C` are the same, then
the colimit cones and the limit cones of shape `X ⊗ Δ[1]` are the same. Here a limit cone is
described as a colimit cone in the opposite quasicategory. -/
theorem isColimitConeAt_prod_interval_iff (hC : IsStable C) (hv : IsRightConePoint v)
    (hw : IsLeftConePoint w) (h : ∀ f : X ⟶ C, IsColimitConeAt v f ↔
      IsColimitConeAt (oppositeVertex w) (opFunctor.map f)) (g : X ⊗ (Δ[1] : SSet.{u}) ⟶ C) :
    IsColimitConeAt (lift v (SSet.const (stdSimplex.obj₀Equiv.symm 1))) g ↔
      IsColimitConeAt (oppositeVertex (lift w (SSet.const (stdSimplex.obj₀Equiv.symm 0))))
        (opFunctor.map g) := by
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨R, rfl, hR⟩ := hC.exists_family_isCofiberSequence g
  obtain ⟨W, O, hW, hO, h₁, h₂, h₃⟩ := hC.exists_family_rotation R hR
  have hW' (x) : IsCofiberSequence (sliceRight (oppositeFamily squareOpposite W) x) := by
    rw [sliceRight_oppositeFamily_squareOpposite, isCofiberSequence_oppositeSquare_iff,
      hC.isFiberSequence_iff_isCofiberSequence]
    exact hW _
  have h₄ : sliceLeft (oppositeFamily squareOpposite W) (squareShapeVertex 1 1) =
      opFunctor.map (sliceLeft W (squareShapeVertex 0 0)) := sliceLeft_oppositeFamily _ _ _
  have h₅ : X.op ◁ ι₀ ≫ oppositeFamily squareOpposite W =
      oppositeFamily (stdSimplex.opIso ⦋1⦌).inv (X ◁ ι₀ ≫ R) := by
    rw [← h₁]
    have := tensorHom_oppositeFamily (𝟙 X) _ _ _ _ ι₀_comp_squareOpposite W
    rwa [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at this
  rw [isColimitConeAt_topEdges_iff hC hv R hR, ← h₃,
    ← isColimitConeAt_iff_of_isSuspensionSquare hC hv O hO, h₂, h, ← h₄,
    ← isColimitConeAt_topEdges_iff (isStable_op_iff.2 hC) hw.oppositeVertex _ hW', h₅,
    isColimitConeAt_opposite_prod_iff]

/-- The statement for the point: an object of a pointed quasicategory is initial exactly when it is
final. -/
private theorem isColimitConeAt_point_iff (hC : IsPointed C) (f : (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitConeAt (𝟙 _) f ↔ IsColimitConeAt (oppositeVertex (𝟙 _)) (opFunctor.map f) := by
  have : C.op.Quasicategory := quasicategory_op
  have hC' : IsPointed C.op := by
    obtain ⟨z, hz⟩ := hC
    exact ⟨_, (isZero_op_iff z).2 hz⟩
  have hx (x y : (Δ[0] : SSet.{u}) _⦋0⦌) : x = y := stdSimplex.ext _ _ fun _ ↦
    Subsingleton.elim (α := Fin 1) _ _
  have h {D : SSet.{u}} [D.Quasicategory] (hD : IsPointed D) (x : D _⦋0⦌) :
      IsInitial D x ↔ IsZero D x := ⟨isZero_of_isInitial hD, fun h ↦ h.1⟩
  rw [isColimitConeAt_iff_isInitial isRightConePoint_id (fun _ ↦ hx _ _),
    isColimitConeAt_iff_isInitial isLeftConePoint_id.oppositeVertex
      (fun x ↦ opObjEquiv.injective (hx _ _)), h hC, h hC', Category.id_comp,
    ← oppositeVertex_comp, Category.id_comp, yonedaEquiv_oppositeVertex, isZero_op_iff]

omit [C.Quasicategory] in
/-- The statement for a shape gives the statement for an isomorphic shape. -/
private theorem isColimitConeAt_iff_of_iso (e : X ≅ Y) (h : ∀ f : X ⟶ C, IsColimitConeAt v f ↔
      IsColimitConeAt (oppositeVertex w) (opFunctor.map f)) (f : Y ⟶ C) :
    IsColimitConeAt (v ≫ e.hom) f ↔
      IsColimitConeAt (oppositeVertex (w ≫ e.hom)) (opFunctor.map f) := by
  rw [← isColimitConeAt_iso_comp_iff e rfl, h, Functor.map_comp]
  exact isColimitConeAt_iso_comp_iff (opFunctor.mapIso e) (oppositeVertex_comp _ _).symm _

/-- A cube in a stable quasicategory is a colimit cone at its last vertex exactly when the opposite
cube is a colimit cone at the first vertex. -/
theorem isColimitConeAt_cube_iff (hC : IsStable C) (n : ℕ) (σ : cube n ⟶ C) :
    IsColimitConeAt (cubeVertex n 1) σ ↔
      IsColimitConeAt (oppositeVertex (cubeVertex n 0)) (opFunctor.map σ) := by
  induction n with
  | zero =>
    have h (i : Fin 2) : cubeVertex.{u} 0 i = 𝟙 _ ≫ cubeZeroIso.hom := by
      rw [← cancel_mono cubeZeroIso.inv]
      exact stdSimplex.ext₀
    rw [h, h]
    exact isColimitConeAt_iff_of_iso cubeZeroIso (isColimitConeAt_point_iff hC.1) σ
  | succ n ih =>
    rw [← cubeVertex_cubeSuccIso_hom, ← cubeVertex_cubeSuccIso_hom]
    exact isColimitConeAt_iff_of_iso (cubeSuccIso n) (isColimitConeAt_prod_interval_iff hC
      (isRightConePoint_cubeVertex n) (isLeftConePoint_cubeVertex n) ih) σ

/-- **Colimit cubes are limit cubes.** Let `e` present the `n`-dimensional cube as a right cone with
the last vertex as cone point, and let `e'` present it as a left cone with the first vertex as cone
point. A cube in a stable quasicategory is a colimit diagram exactly when it is a limit diagram. -/
theorem isColimitDiagram_cube_iff_isLimitDiagram (hC : IsStable C) {n : ℕ} {K L : SSet.{u}}
    {e : simplicialJoin K Δ[0] ≅ cube n} {e' : simplicialJoin Δ[0] L ≅ cube n}
    (he : simplicialJoinInr K Δ[0] ≫ e.hom = cubeVertex n 1)
    (he' : simplicialJoinInl Δ[0] L ≫ e'.hom = cubeVertex n 0) (σ : cube n ⟶ C) :
    IsColimitDiagram (e.hom ≫ σ) ↔ IsLimitDiagram (e'.hom ≫ σ) := by
  rw [← isColimitConeAt_iff he, isColimitConeAt_cube_iff hC,
    isLimitDiagram_iff_isColimitConeAt_opposite he']

end HigherAlgebra.Stable
