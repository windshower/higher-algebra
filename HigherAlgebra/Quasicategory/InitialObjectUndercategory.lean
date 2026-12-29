module

public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter2.UndercategoryPostcompLifting
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins

/-!
# Left fibrations with an initial object and undercategories

Let `p : E ⟶ C` be a left fibration of quasicategories and let `x` be an initial object of `E` with
image `c`. Then `E` is equivalent over `C` to the undercategory of `c`. Indeed, the undercategory of
`x` projects to `E` and maps to the undercategory of `c`, and both maps are trivial Kan fibrations.
The equivalence is a section of the first map followed by the second one. The section can be chosen
to send `x` to its identity, so the equivalence sends `x` to the identity of `c`.

We also describe the edges of an undercategory as triangles.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsLeftAnodyne IsLeftFibration IsRightAnodyne simplicialJoinBifunctor
  simplicialJoinInl simplicialJoinInr simplicialJoinStdIso simplicialUndercategory
  simplicialUndercategoryHomEquiv simplicialUndercategoryChange simplicialUndercategoryProjection
  trivialKanFibrations)
open LeanFormalizations.Quasicategories (IsInitial leftFibrations)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-! ### Objects and edges of an undercategory -/

section Edges

variable {C : SSet.{u}} {c : C _⦋0⦌}

/-- The arrow with source `c` given by an object of the undercategory of `c`. -/
@[expose]
noncomputable def undercategoryArrow
    (s : (simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫
    (simplicialUndercategoryHomEquiv _ Δ[0] (SSet.yonedaEquiv.symm s)).val

/-- An edge of the undercategory of `c` with source `s` and target `t` is a triangle whose edges
with source `c` are the arrows given by `s` and `t`. -/
theorem exists_triangle_of_undercategoryEdge
    {s t : (simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} (e : Edge s t) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ C, stdSimplex.δ 2 ≫ σ = undercategoryArrow s ∧
      stdSimplex.δ 1 ≫ σ = undercategoryArrow t ∧
      stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm e.edge ≫ simplicialUndercategoryProjection _ := by
  let w := simplicialUndercategoryHomEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) Δ[1]
    (SSet.yonedaEquiv.symm e.edge)
  -- the faces that contain the first vertex
  have face (i : Fin 2) (j : Fin 3)
      (hj : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
        SimplexCategory.δ j) {v} (hv : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge =
          SSet.yonedaEquiv.symm v) :
      stdSimplex.δ j ≫ (simplicialJoinStdIso 0 1).inv ≫ w.val = undercategoryArrow v := by
    have h := HigherToposTheory.simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
    rw [hj, CategoryTheory.Functor.map_id] at h
    rw [undercategoryArrow, ← hv, HigherToposTheory.simplicialUndercategoryHomEquiv_naturality]
    refine (Iso.eq_inv_comp _).2 ?_
    have h' := congrArg (· ≫ (simplicialJoinStdIso 0 1).inv ≫ w.val) h
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at h'
    exact h'.symm
  refine ⟨(simplicialJoinStdIso 0 1).inv ≫ w.val, face 1 2 ?_ ?_, face 0 1 ?_ ?_, ?_⟩
  · decide
  · rw [e.δ_one_yonedaEquiv_symm]
  · decide
  · rw [e.δ_zero_yonedaEquiv_symm]
  · rw [HigherToposTheory.simplicialUndercategoryProjection_homEquiv]
    have h := HigherToposTheory.simplicialJoinStdIso_inr.{u} 0 1
    have h' : stdSimplex.δ (0 : Fin 3) = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫
        (simplicialJoinStdIso 0 1).hom := by
      rw [h]
      exact congrArg stdSimplex.map (by decide)
    rw [h', Category.assoc, Iso.hom_inv_id_assoc]

end Edges

/-! ### Left fibrations with an initial object -/

/-- The join of the point with a monomorphism is left anodyne. -/
private theorem isLeftAnodyne_join_point {A B : SSet.{u}} (j : A ⟶ B) [Mono j] :
    IsLeftAnodyne (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j)) := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let e : Arrow.mk (SSet.opFunctor.map
      (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j))) ≅
      Arrow.mk (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.opFunctor.map j ×ₘ 𝟙 (Δ[0] : SSet.{u}).op)) :=
    Arrow.isoMk' _ _ (LeanFormalizations.Quasicategories.simplicialJoinOpIso _ A)
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso _ B)
      (by simpa only [SSet.opFunctor.map_id] using
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality (𝟙 _) j).symm)
  have h : IsRightAnodyne (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (SSet.opFunctor.map j ×ₘ 𝟙 (Δ[0] : SSet.{u}).op)) :=
    HigherToposTheory.isRightAnodyne_simplicialJoin_map_of_weaklyContractible _
      ((HigherToposTheory.isWeaklyContractible_op_iff _).2
        (HigherToposTheory.isWeaklyContractible_stdSimplex ⦋0⦌))
  exact (HigherToposTheory.isLeftAnodyne_iff_op_isRightAnodyne _).2 fun X Y q hq ↦
    (HasLiftingProperty.iff_of_arrow_iso_left e q).2 (h q hq)

/-- A left fibration induces trivial Kan fibrations on undercategories of objects. -/
private theorem trivialKanFibrations_undercategoryChange {E C : SSet.{u}}
    (a : (Δ[0] : SSet.{u}) ⟶ E) {p : E ⟶ C} (hp : leftFibrations p) {r : (Δ[0] : SSet.{u}) ⟶ C}
    (h : 𝟙 _ ≫ a ≫ p = r) :
    trivialKanFibrations (simplicialUndercategoryChange a (𝟙 _) p h) := by
  subst h
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B j hj
  have : Mono j := hj
  exact HigherToposTheory.hasLiftingProperty_simplicialUndercategoryPostcomp j a p
    (isLeftAnodyne_join_point j p ((HigherToposTheory.isLeftFibration_iff_leftFibrations p).2 hp))

/-- **Left fibrations with an initial object.** Let `x` be an initial object of the source of a left
fibration `p : E ⟶ C`. Then `E` is equivalent over `C` to the undercategory of `p(x)`, and the
equivalence sends `x` to the identity. -/
theorem exists_categoricalEquivalence_undercategory {E C : SSet.{u}} {p : E ⟶ C}
    (hp : leftFibrations p) {x : E _⦋0⦌} (hx : IsInitial E x) {c : C _⦋0⦌}
    (hc : p.app (op ⦋0⦌) x = c) :
    ∃ G : E ⟶ simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C),
      categoricalEquivalences G ∧ G ≫ simplicialUndercategoryProjection _ = p ∧
        undercategoryArrow (G.app (op ⦋0⦌) x) = SSet.const c := by
  let a : (Δ[0] : SSet.{u}) ⟶ E := SSet.const x
  -- the identity of `x`
  let z : (simplicialUndercategory a) _⦋0⦌ :=
    SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv a Δ[0]).symm
      ⟨SSet.const x, SSet.comp_const _ _⟩)
  have hz : (simplicialUndercategoryHomEquiv a Δ[0] (SSet.yonedaEquiv.symm z)).val =
      SSet.const x := by
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hr := (HigherToposTheory.isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection
    x).1 hx
  have hac : 𝟙 _ ≫ a ≫ p = SSet.const c := by rw [Category.id_comp, SSet.const_comp, hc]
  let d := simplicialUndercategoryChange a (𝟙 _) p hac
  have hd : trivialKanFibrations d := trivialKanFibrations_undercategoryChange a hp hac
  -- the section of the projection that sends `x` to the identity
  obtain ⟨s, hs, hsx⟩ : ∃ s : E ⟶ simplicialUndercategory a,
      s ≫ simplicialUndercategoryProjection a = 𝟙 E ∧ s.app (op ⦋0⦌) x = z := by
    have : Mono a := ⟨fun f g _ ↦ stdSimplex.isTerminalObj₀.hom_ext f g⟩
    have w : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) ≫ simplicialUndercategoryProjection a =
        a ≫ 𝟙 E := by
      rw [← SSet.yonedaEquiv_symm_zero,
        HigherToposTheory.simplicialUndercategoryProjection_homEquiv, hz, SSet.comp_const,
        Category.comp_id]
    rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hr
    have := hr a ‹_›
    refine ⟨(CommSq.mk w).lift, (CommSq.mk w).fac_right, ?_⟩
    have h := congrArg SSet.yonedaEquiv (CommSq.mk w).fac_left
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  have weq {A B : SSet.{u}} {f : A ⟶ B} (h : trivialKanFibrations f) : categoricalEquivalences f :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms
      (HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms.le _ h)
  refine ⟨s ≫ d, categoricalEquivalences.comp_mem _ _ ?_ (weq hd), ?_, ?_⟩
  · refine categoricalEquivalences.of_postcomp _ _ (weq hr) ?_
    rw [hs]
    exact MorphismProperty.of_isIso categoricalEquivalences _
  · rw [Category.assoc, HigherToposTheory.simplicialUndercategoryChange_projection,
      ← Category.assoc, hs, Category.id_comp]
  · have hv : SSet.yonedaEquiv.symm ((s ≫ d).app (op ⦋0⦌) x) = SSet.yonedaEquiv.symm z ≫ d := by
      rw [SSet.yonedaEquiv_symm_comp, ← hsx]
      rfl
    rw [undercategoryArrow, hv, HigherToposTheory.simplicialUndercategoryHomEquiv_change, hz,
      SSet.const_comp, SSet.comp_const, SSet.comp_const, hc]

end HigherAlgebra.Quasicategory
