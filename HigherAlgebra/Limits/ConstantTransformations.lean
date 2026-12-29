module

public import HigherAlgebra.Limits.ColimitConeAt
public import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Colimit cones that do not depend on a coordinate

Let `v` be a right cone point of `X`, and let `p : X ⟶ C` be any map to a quasicategory. The pair
of `v` and the vertex `1` is a right cone point of `X ⊗ Δ[1]`. We show that the composite of `p`
with the projection from `X ⊗ Δ[1]` is a colimit cone (`isColimitConeAt_fst_comp`). In other words,
an identity transformation is a colimit cone.

This follows from a general criterion (`isColimitConeAt_comp_of_isCofinal`): the composite of `p`
with a map `r : Y ⟶ X` is a colimit cone if `r` preserves the cone points and is cofinal on
the punctured shape. In our case the punctured shape is glued from `X` and a cylinder on the
base of the cone, and the cylinder is collapsed.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.SimplicialSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

noncomputable section

variable {X Y C : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ X} {w : (Δ[0] : SSet.{u}) ⟶ Y}

/-- A right cone point is a cofinal vertex. -/
theorem _root_.HigherAlgebra.SimplicialSet.IsRightConePoint.isCofinal (hv : IsRightConePoint v) :
    IsCofinal v := by
  obtain ⟨K, e, rfl⟩ := hv
  exact (isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
    (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point K))).comp
      (isCofinal_of_isIso e.hom)

/-- Let `r : Y ⟶ X` send the right cone point `w` to the right cone point `v`, and suppose that `r`
is cofinal on the punctured shape. Then the composite of `r` with any map to a quasicategory is a
colimit cone. -/
theorem isColimitConeAt_comp_of_isCofinal [C.Quasicategory] (hv : IsRightConePoint v)
    (hw : IsRightConePoint w) (r : Y ⟶ X) (hr : w ≫ r = v) (hc : IsCofinal ((puncture w).ι ≫ r))
    (p : X ⟶ C) : IsColimitConeAt w (r ≫ p) := by
  obtain ⟨e, ⟨he, he'⟩, -⟩ := hw.existsUnique_iso
  -- The cone on `X` with cone point `v`.
  obtain ⟨s, hs, hs'⟩ := hv.exists_extension (𝟙 X)
  have key {S : SSet.{u}} (f : S ⟶ X) (g : simplicialJoin S Δ[0] ⟶ X)
      (hg : simplicialJoinInl S Δ[0] ≫ g = f) (hg' : simplicialJoinInr S Δ[0] ≫ g = v) :
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ s = g := by
    refine hv.hom_ext ?_ ?_ hg'
    · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hs, Category.comp_id, hg]
    · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, hs']
  have h₁ : e.hom ≫ r ≫ p =
      simplicialJoinBifunctor.map (((puncture w).ι ≫ r) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ s ≫ p := by
    rw [← Category.assoc, ← Category.assoc, key _ (e.hom ≫ r) (by rw [← Category.assoc, he])
      (by rw [← Category.assoc, he', hr])]
  have h₂ : simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ s ≫ p =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.const (yonedaEquiv (v ≫ p)) := by
    have hv' : (SSet.const (yonedaEquiv v) : (Δ[0] : SSet.{u}) ⟶ X) = v := by
      apply yonedaEquiv.injective
      change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
    rw [← Category.assoc, key v ((simplicialJoinStdIso 0 0).hom ≫ SSet.const (yonedaEquiv v))
      (by rw [SSet.comp_const, SSet.comp_const, hv'])
      (by rw [SSet.comp_const, SSet.comp_const, hv']),
      Category.assoc, SSet.const_comp, yonedaEquiv_comp]
  rw [isColimitConeAt_iff he', h₁, ← isColimitDiagram_restrict_iff hc,
    isColimitDiagram_restrict_iff hv.isCofinal, h₂]
  exact isColimitDiagram_pointCone_of_isEquivalenceEdge (isEquivalenceEdge_const _)

/-! ### The projection from a cylinder -/

section Cylinder

variable (K : SSet.{u})

/-- The last vertex of the cylinder on a right cone. -/
private abbrev cylinderPoint : (Δ[0] : SSet.{u}) ⟶ simplicialJoin K Δ[0] ⊗ Δ[1] :=
  lift (simplicialJoinInr K Δ[0]) (SSet.const (stdSimplex.obj₀Equiv.symm 1))

private theorem mem_puncture_cylinderPoint_iff {n : ℕ} (x : (simplicialJoin K Δ[0]) _⦋n⦌)
    (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    (x, t) ∈ (puncture (cylinderPoint K)).obj (op ⦋n⦌) ↔
      ∀ i, ¬ ((simplicialJoin K Δ[0]).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x =
        yonedaEquiv (simplicialJoinInr K Δ[0]) ∧ stdSimplex.objEquiv t i = 1) := by
  refine (mem_puncture_iff (cylinderPoint K) (x, t)).trans (forall_congr' fun i ↦ not_congr ?_)
  refine Prod.ext_iff.trans (and_congr_right fun _ ↦ ?_)
  refine ⟨fun h ↦ congrArg (fun y ↦ stdSimplex.objEquiv y 0) h, fun h ↦ ?_⟩
  apply stdSimplex.objEquiv.injective
  ext j : 3
  exact h

private theorem inl_mem_puncture {n : ℕ} (y : K _⦋n⦌) (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    ((simplicialJoinInl K Δ[0]).app _ y, t) ∈ (puncture (cylinderPoint K)).obj (op ⦋n⦌) := by
  rw [mem_puncture_cylinderPoint_iff]
  rintro i ⟨h, -⟩
  exact (mem_puncture_iff _ _).1 ((mem_puncture_simplicialJoinInr_iff K _).2 ⟨y, rfl⟩) i h

private def cylinderInclusion :
    K ⊗ (Δ[1] : SSet.{u}) ⟶ (puncture (cylinderPoint K) : SSet.{u}) :=
  Subcomplex.lift (simplicialJoinInl K Δ[0] ▷ Δ[1]) (by
    rintro ⟨⟨n⟩⟩ _ ⟨⟨y, t⟩, rfl⟩
    exact inl_mem_puncture K y t)

/-- A simplex of the punctured cylinder outside `K ⊗ Δ[1]` has second coordinate `0`. -/
private theorem objEquiv_eq_zero {n : ℕ} {x : (simplicialJoin K Δ[0]) _⦋n⦌}
    (hx : ∀ y : K _⦋n⦌, (simplicialJoinInl K (Δ[0] : SSet.{u})).app _ y ≠ x)
    {t : (Δ[1] : SSet.{u}) _⦋n⦌} (h : (x, t) ∈ (puncture (cylinderPoint K)).obj (op ⦋n⦌))
    (i : Fin (n + 1)) : stdSimplex.objEquiv t i = 0 := by
  have h₁ := (mem_puncture_cylinderPoint_iff K x t).1 h (Fin.last n)
  rw [(isRightConePoint_simplicialJoinInr K).map_last_eq fun h' ↦
    have ⟨y, hy⟩ := (mem_puncture_simplicialJoinInr_iff K x).1 h'
    hx y hy] at h₁
  have h₂ : stdSimplex.objEquiv t i ≤ stdSimplex.objEquiv t (Fin.last n) :=
    (stdSimplex.objEquiv t).toOrderHom.monotone (Fin.le_last i)
  have h₃ : ¬ stdSimplex.objEquiv t (Fin.last n) = 1 := fun e ↦ h₁ ⟨rfl, e⟩
  generalize stdSimplex.objEquiv t i = a at h₂ ⊢
  generalize stdSimplex.objEquiv t (Fin.last n) = b at h₂ h₃
  change (a : Fin 2) = 0
  change (a : Fin 2) ≤ b at h₂
  change ¬ (b : Fin 2) = 1 at h₃
  revert a b
  decide

/-- The projection from the punctured cylinder collapses the cylinder on the base. -/
private theorem isPushout_cylinder :
    IsPushout (fst K (Δ[1] : SSet.{u})) (cylinderInclusion K) (simplicialJoinInl K Δ[0])
      ((puncture (cylinderPoint K)).ι ≫ fst _ _) := by
  have hw : fst K (Δ[1] : SSet.{u}) ≫ simplicialJoinInl K Δ[0] =
      cylinderInclusion K ≫ (puncture (cylinderPoint K)).ι ≫ fst _ _ := rfl
  refine { w := hw, isColimit' := ⟨evaluationJointlyReflectsColimits _ fun ⟨n⟩ ↦ ?_⟩ }
  induction n using SimplexCategory.rec with | _ n
  refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
  have := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  have : Mono (((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)).map
      (simplicialJoinInl K (Δ[0] : SSet.{u}))) :=
    inferInstanceAs (Mono
      ((LeanFormalizations.Quasicategories.simplicialJoinInl K (Δ[0] : SSet.{u})).app _))
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
  · rw [Types.isPullback_iff]
    refine ⟨congrArg (fun q ↦ q.app (op ⦋n⦌)) hw, ?_, ?_⟩
    · rintro ⟨y, t⟩ ⟨y', t'⟩ ⟨h₁, h₂⟩
      exact Prod.ext h₁ (congrArg (fun z ↦ z.1.2) h₂)
    · rintro y ⟨⟨x, t⟩, hxt⟩ h
      exact ⟨(y, t), rfl, Subtype.ext (Prod.ext h rfl)⟩
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : ∃ y : K _⦋n⦌, (simplicialJoinInl K (Δ[0] : SSet.{u})).app _ y = x
    · exact Or.inl hx
    · refine Or.inr ⟨⟨(x, (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
        simplicialJoin K Δ[0] ⟶ Δ[1]).app _ x), ?_⟩, rfl⟩
      refine (mem_puncture_cylinderPoint_iff K _ _).2 ?_
      rintro i ⟨-, h⟩
      exact absurd (show (0 : Fin 2) = 1 from h) (by decide)
  · rintro ⟨⟨x, t⟩, h⟩ ⟨⟨x', t'⟩, h'⟩ h₁ - e
    obtain rfl : x = x' := e
    have hx (y : K _⦋n⦌) : (simplicialJoinInl K (Δ[0] : SSet.{u})).app _ y ≠ x := by
      rintro rfl
      exact h₁ ⟨(y, t), rfl⟩
    refine Subtype.ext (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
    ext i : 3
    exact (objEquiv_eq_zero K hx h i).trans (objEquiv_eq_zero K hx h' i).symm

private theorem isCofinal_fst : IsCofinal (fst K (Δ[1] : SSet.{u})) := by
  have h := (isCofinal_stdSimplexOne_toPoint (stdSimplex.isTerminalObj₀.from _)).whiskerLeft K
  have : IsIso (fst K (Δ[0] : SSet.{u})) :=
    (BinaryFan.isLimit_iff_isIso_fst stdSimplex.isTerminalObj₀ _).1
      ⟨CartesianMonoidalCategory.tensorProductIsBinaryProduct K (Δ[0] : SSet.{u})⟩
  have := h.comp (isCofinal_of_isIso (fst K (Δ[0] : SSet.{u})))
  rwa [CartesianMonoidalCategory.whiskerLeft_fst] at this

private theorem isCofinal_puncture_fst :
    IsCofinal ((puncture (cylinderPoint K)).ι ≫ fst _ _) := by
  have : Mono (cylinderInclusion K) := by
    have : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) :=
      LeanFormalizations.Quasicategories.mono_rightConeInclusion K
    have : Mono (simplicialJoinInl K (Δ[0] : SSet.{u}) ▷ (Δ[1] : SSet.{u})) := by
      refine ⟨fun a b h ↦ CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
      · rw [← cancel_mono (simplicialJoinInl K (Δ[0] : SSet.{u}))]
        simpa using congrArg (· ≫ fst _ _) h
      · simpa using congrArg (· ≫ snd _ _) h
    exact mono_of_mono_fac (show cylinderInclusion K ≫ (puncture (cylinderPoint K)).ι =
      simplicialJoinInl K (Δ[0] : SSet.{u}) ▷ Δ[1] from rfl)
  exact isCofinal_of_isPushout (isPushout_cylinder K).flip (isCofinal_fst K) (Or.inr inferInstance)

end Cylinder

/-- A transformation that does not depend on the coordinate in the interval is a colimit cone. -/
theorem isColimitConeAt_fst_comp [C.Quasicategory] (hv : IsRightConePoint v) (p : X ⟶ C) :
    IsColimitConeAt (lift v (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
      (fst X (Δ[1] : SSet.{u}) ≫ p) := by
  obtain ⟨K, e, rfl⟩ := hv
  have h := isColimitConeAt_comp_of_isCofinal (isRightConePoint_simplicialJoinInr K)
    ((isRightConePoint_simplicialJoinInr K).prod isRightConePoint_const_one) (fst _ _)
    (CartesianMonoidalCategory.lift_fst _ _) (isCofinal_puncture_fst K) (e.hom ≫ p)
  rw [← isColimitConeAt_iso_comp_iff (whiskerRightIso e (Δ[1] : SSet.{u}))
    (v := cylinderPoint K) (by
      rw [whiskerRightIso_hom, CartesianMonoidalCategory.lift_whiskerRight]), whiskerRightIso_hom,
    CartesianMonoidalCategory.whiskerRight_fst_assoc]
  exact h

end

end HigherAlgebra.Limits
