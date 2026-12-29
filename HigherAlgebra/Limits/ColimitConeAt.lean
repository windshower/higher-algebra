module

public import HigherAlgebra.SimplicialSet.LeftConePoint
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter6.SquareShapeCharts
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences

/-!
# Colimit diagrams on shapes with a cone point

Many shapes are right cones in a way that is not visible in their definition. Examples are the
square, the cube and the product of a right cone with an interval. Let `v` be a right cone point of
`X`. We say that `f : X ⟶ C` is a colimit cone at `v` if it becomes a colimit diagram on a
right cone `K ⋆ Δ[0]` after some isomorphism of the cone with `X` that sends the cone point to `v`.

This does not depend on the isomorphism (`isColimitConeAt_iff`), and it is invariant under
isomorphisms of shapes (`isColimitConeAt_iso_comp_iff`). Pushout squares are the colimit cones at
the last vertex of the square (`isPushoutSquare_iff_isColimitConeAt`). The colimit cones on the
interval are the equivalences (`isColimitConeAt_const_one_iff`). Limit diagrams are the colimit
cones in the opposite simplicial set (`isLimitDiagram_iff_isColimitConeAt_opposite`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.SimplicialSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

noncomputable section

variable {X Y C : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ X} {w : (Δ[0] : SSet.{u}) ⟶ Y}

/-- The map `f` is a colimit diagram when `X` is viewed as a right cone with cone point `v`. -/
@[expose] def IsColimitConeAt (v : (Δ[0] : SSet.{u}) ⟶ X) (f : X ⟶ C) : Prop :=
  ∃ (K : SSet.{u}) (e : simplicialJoin K Δ[0] ≅ X),
    simplicialJoinInr K Δ[0] ≫ e.hom = v ∧ IsColimitDiagram (e.hom ≫ f)

private theorem comp_iff {K K' : SSet.{u}} (g : simplicialJoin K (Δ[0] : SSet.{u}) ≅
      simplicialJoin K' Δ[0]) (hg : simplicialJoinInr K Δ[0] ≫ g.hom = simplicialJoinInr K' Δ[0])
    (f : simplicialJoin K' (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram (g.hom ≫ f) ↔ IsColimitDiagram f := by
  obtain ⟨i, hi⟩ := exists_base_iso g hg
  rw [isColimitDiagram_iff_of_iso i f, ← hi]

/-- Any isomorphism of a right cone with `X` can be used to test for a colimit cone. -/
theorem isColimitConeAt_iff {K : SSet.{u}} {e : simplicialJoin K Δ[0] ≅ X}
    (he : simplicialJoinInr K Δ[0] ≫ e.hom = v) (f : X ⟶ C) :
    IsColimitConeAt v f ↔ IsColimitDiagram (e.hom ≫ f) := by
  refine ⟨?_, fun h ↦ ⟨K, e, he, h⟩⟩
  rintro ⟨K', e', he', h⟩
  refine (comp_iff (e' ≪≫ e.symm) ?_ (e.hom ≫ f)).1 (by simpa using h)
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, he', Iso.comp_inv_eq, he]

/-- For the standard right cone, colimit cones at the cone point are colimit diagrams. -/
theorem isColimitConeAt_simplicialJoinInr_iff {K : SSet.{u}} (f : simplicialJoin K Δ[0] ⟶ C) :
    IsColimitConeAt (simplicialJoinInr K Δ[0]) f ↔ IsColimitDiagram f := by
  rw [isColimitConeAt_iff (e := Iso.refl _) (Category.comp_id _), Iso.refl_hom, Category.id_comp]

/-- An isomorphism of shapes that preserves the cone points preserves colimit cones. -/
theorem isColimitConeAt_iso_comp_iff (g : X ≅ Y) (hg : v ≫ g.hom = w) (f : Y ⟶ C) :
    IsColimitConeAt v (g.hom ≫ f) ↔ IsColimitConeAt w f := by
  constructor
  · rintro ⟨K, e, rfl, h⟩
    exact ⟨K, e ≪≫ g, (Category.assoc _ _ _).symm.trans hg, by simpa using h⟩
  · rintro ⟨K, e, he, h⟩
    refine ⟨K, e ≪≫ g.symm, ?_, by simpa using h⟩
    rw [Iso.trans_hom, ← Category.assoc, he, Iso.symm_hom, Iso.comp_inv_eq, hg]

/-- If the shape has no other vertex than the cone point, then a colimit cone is an initial
object. -/
theorem isColimitConeAt_iff_isInitial [C.Quasicategory] (hv : IsRightConePoint v)
    (hX : ∀ x : X _⦋0⦌, x = yonedaEquiv v) (f : X ⟶ C) :
    IsColimitConeAt v f ↔ LeanFormalizations.Quasicategories.IsInitial C (yonedaEquiv (v ≫ f)) := by
  obtain ⟨K, e, rfl⟩ := hv
  have hK (n : SimplexCategoryᵒᵖ) : IsEmpty (K.obj n) := ⟨fun x ↦ by
    let y : K _⦋0⦌ := K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x
    have h := (mem_puncture_iff _ _).1 ((mem_puncture_simplicialJoinInr_iff K _).2 ⟨y, rfl⟩) 0
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply] at h
    refine h (yonedaEquiv.symm.injective ((cancel_mono e.hom).1 (yonedaEquiv.injective ?_)))
    rw [Equiv.symm_apply_apply, ← hX, yonedaEquiv_comp, Equiv.apply_symm_apply]⟩
  have hK' : Limits.IsInitial K := Limits.IsInitial.ofUniqueHom
    (fun Y ↦ ⟨fun n ↦ ↾fun x ↦ (hK n).elim x, fun n m f ↦ by ext x; exact (hK n).elim x⟩)
    (fun Y m ↦ by ext n x; exact (hK n).elim x)
  rw [isColimitConeAt_iff rfl, isColimitDiagram_iff_isInitial_of_isInitial hK', Category.assoc]

/-- The last vertex of the square is a right cone point. -/
theorem isRightConePoint_square :
    IsRightConePoint (SSet.const (squareShapeVertex 1 1) :
      (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
  isRightConePoint_const_one.prod isRightConePoint_const_one

/-- A square is a pushout square if and only if it is a colimit cone at its last vertex. -/
theorem isPushoutSquare_iff_isColimitConeAt [C.Quasicategory] (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare σ ↔ IsColimitConeAt (SSet.const (squareShapeVertex 1 1)) σ := by
  refine (isColimitConeAt_iff (e := horn20RightConeIsoSquare) ?_ σ).symm
  rw [← cancel_mono squareIsoNerve.hom, Category.assoc, horn20RightConeIsoSquare_hom_inr]
  apply yonedaEquiv.injective
  exact ComposableArrows.ext₀ rfl

/-- On the interval, a colimit cone at the vertex `1` is an equivalence. -/
theorem isColimitConeAt_const_one_iff [C.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsColimitConeAt (SSet.const (stdSimplex.obj₀Equiv.symm 1)) f ↔ IsEquivalenceEdge f := by
  rw [isColimitConeAt_iff simplicialJoinInr_simplicialJoinStdIso]
  refine ⟨fun h ↦ ?_, isColimitDiagram_pointCone_of_isEquivalenceEdge⟩
  have h := (isRelativeColimitDiagram_pointCone_iff_isCocartesianEdge (Limits.terminal.from C) _).1
    ((isRelativeColimitDiagram_terminal_iff _).2 h)
  rw [Iso.inv_hom_id_assoc] at h
  have : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  apply (isEquivalenceEdge_op_iff (f := f)).1
  apply (isCartesianEdge_iff_isIso_homMk_of_isTerminal (opFunctor.map (Limits.terminal.from C))
    ((Limits.terminalIsTerminal (C := SSet.{u})).isTerminalObj opEquivalence.functor) _).1
  rwa [Edge.mk'_edge, Equiv.symm_apply_apply]

/-- A diagram on a left cone is a limit diagram if and only if its opposite is a colimit cone. -/
theorem isLimitDiagram_iff_isColimitConeAt_opposite {K : SSet.{u}} {e : simplicialJoin Δ[0] K ≅ X}
    (he : simplicialJoinInl Δ[0] K ≫ e.hom = v) (f : X ⟶ C) :
    IsLimitDiagram (e.hom ≫ f) ↔ IsColimitConeAt (oppositeVertex v) (opFunctor.map f) := by
  have h : simplicialJoinInr K.op Δ[0] ≫ (oppositeConeIso e).hom = oppositeVertex v := by
    rw [simplicialJoinInr_oppositeConeIso, he]
  rw [isColimitConeAt_iff h, oppositeConeIso, Iso.trans_hom, Category.assoc, Functor.mapIso_hom,
    ← Functor.map_comp]
  exact isLimitDiagram_iff_isColimitDiagram_opposite _

end

end HigherAlgebra.Limits
