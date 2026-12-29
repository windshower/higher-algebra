module

public import HigherToposTheory.Chapter4.EffectiveIdempotentRestriction
public import HigherToposTheory.Chapter4.IdempotentCoherence
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter5.FreeCocompletionIdempotent
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Loops that extend to coherent idempotents

A loop `e` at an object `x` of a quasicategory is coherently idempotent if it is the restriction of
a diagram `Idem ⟶ C` to the nondegenerate edge of `Idem`. If the class of `e` in the homotopy
category splits, then `e` is coherently idempotent. The converse holds if `C` is idempotent
complete. As every quasicategory has a fully faithful functor to an idempotent complete one, the
condition on `e` depends only on the conjugacy class of `e` in the homotopy category. It is also
invariant under the lift to a larger universe.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (Idem exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet (Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Quasicategories

variable {C D : SSet.{u}} {x y : C _⦋0⦌}

/-- The loop `e` is the restriction of a diagram `Idem ⟶ C` to the nondegenerate edge of
`Idem`. -/
@[expose] def IsCoherentIdempotent (e : Edge x x) : Prop :=
  ∃ F : (Idem : SSet.{u}) ⟶ C, F.app (op ⦋1⦌) (idemChainE 1) = e.edge

private theorem isCoherentIdempotent_iff_yoneda {e : Edge x x} :
    IsCoherentIdempotent e ↔ ∃ F : (Idem : SSet.{u}) ⟶ C,
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm e.edge :=
  exists_congr fun F => SSet.yonedaEquiv.symm.injective.eq_iff.symm.trans
    (iff_of_eq (congrArg (· = _) (SSet.yonedaEquiv_symm_comp (idemChainE 1) F).symm))

/-- The image of a coherently idempotent loop is coherently idempotent. -/
theorem IsCoherentIdempotent.map {e : Edge x x} (h : IsCoherentIdempotent e) (F : C ⟶ D) :
    IsCoherentIdempotent (e.map F) := by
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨ρ ≫ F, congrArg (F.app (op ⦋1⦌)) hρ⟩

variable [C.Quasicategory] [D.Quasicategory]

/-- A fully faithful functor reflects coherently idempotent loops. -/
theorem isCoherentIdempotent_map_iff {F : C ⟶ D} (hF : SimplicialMap.IsFullyFaithful F)
    {e : Edge x x} : IsCoherentIdempotent (e.map F) ↔ IsCoherentIdempotent e :=
  ⟨fun h => isCoherentIdempotent_iff_yoneda.2 (exists_idem_extension_of_fullyFaithful_map F hF e
    (isCoherentIdempotent_iff_yoneda.1 h)), fun h => h.map F⟩

/-- A loop is coherently idempotent if its class in the homotopy category splits. -/
theorem isCoherentIdempotent_of_splitting {e : Edge x x} {i : mk y ⟶ mk x} {r : mk x ⟶ mk y}
    (h₁ : i ≫ r = 𝟙 _) (h₂ : r ≫ i = homMk e) : IsCoherentIdempotent e := by
  obtain ⟨i, rfl⟩ := exists_edge_of_homotopyCategory_hom i
  obtain ⟨r, rfl⟩ := exists_edge_of_homotopyCategory_hom r
  obtain ⟨A⟩ := compStruct_of_homMk_comp_eq
    (h₁.trans (SSet.HomotopyCategory.homMk_id y).symm)
  obtain ⟨B⟩ := compStruct_of_homMk_comp_eq h₂
  exact isCoherentIdempotent_iff_yoneda.2 (exists_idem_extension_of_retraction_triangles A B)

omit [C.Quasicategory] in
private theorem homMk_map_comp {F : IdemPlus.{u} ⟶ C} {a b c : WalkingRetract} (f : a ⟶ b)
    (g : b ⟶ c) : homMk ((nerve.edgeMk f).map F) ≫ homMk ((nerve.edgeMk g).map F) =
      homMk ((nerve.edgeMk (f ≫ g)).map F) := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  exact SSet.HomotopyCategory.homMk_comp_homMk (t.map F)

omit [C.Quasicategory] in
/-- The class of a coherently idempotent loop splits in an idempotent complete quasicategory. -/
theorem IsCoherentIdempotent.exists_splitting (hC : IsIdempotentComplete C) {e : Edge x x}
    (h : IsCoherentIdempotent e) :
    ∃ (y : C _⦋0⦌) (i : mk y ⟶ mk x) (r : mk x ⟶ mk y), i ≫ r = 𝟙 _ ∧ r ≫ i = homMk e := by
  obtain ⟨ρ, hρ⟩ := h
  obtain ⟨F, rfl⟩ := hC ρ
  have he : ((nerve.edgeMk WalkingRetract.e.{u}).map F).edge = e.edge := by
    rw [← hρ]
    exact congrArg (F.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl rfl)
  have hx : F.app (op ⦋0⦌) (nerveVertex .X) = x := by
    rw [← e.src_eq, ← he]
    exact ((nerve.edgeMk WalkingRetract.e.{u}).map F).src_eq.symm
  subst hx
  obtain rfl := Edge.ext he
  refine ⟨_, _, _, (homMk_map_comp WalkingRetract.i WalkingRetract.r).trans ?_,
    homMk_map_comp WalkingRetract.r WalkingRetract.i⟩
  have : nerve.edgeMk (WalkingRetract.i.{u} ≫ WalkingRetract.r) =
      Edge.id (X := IdemPlus.{u}) (nerveVertex .Y) :=
    Edge.ext (ComposableArrows.ext₁ rfl rfl rfl)
  rw [this]
  exact (congrArg homMk (Edge.map_id _ F)).trans (SSet.HomotopyCategory.homMk_id _)

/-- If two loops are conjugate in the homotopy category and one of them is coherently idempotent,
then so is the other. -/
theorem IsCoherentIdempotent.of_iso {e : Edge x x} (h : IsCoherentIdempotent e) {e' : Edge y y}
    (a : mk x ≅ mk y) (ha : homMk e ≫ a.hom = a.hom ≫ homMk e') : IsCoherentIdempotent e' := by
  obtain ⟨D, _, j, hj⟩ := exists_sameUniverse_idempotentCompletion C
  obtain ⟨z, i, r, h₁, h₂⟩ := (h.map j).exists_splitting hj.isIdempotentComplete
  let J := SSet.mapHomotopyCategory j
  let b : mk (j.app (op ⦋0⦌) x) ≅ mk (j.app (op ⦋0⦌) y) := J.mapIso a
  have hb : homMk (e.map j) ≫ b.hom = b.hom ≫ homMk (e'.map j) :=
    (J.map_comp _ _).symm.trans ((congrArg J.map ha).trans (J.map_comp _ _))
  refine (isCoherentIdempotent_map_iff hj.isFullyFaithful).1
    (isCoherentIdempotent_of_splitting (i := i ≫ b.hom) (r := b.inv ≫ r) ?_ ?_)
  · rw [Category.assoc, b.hom_inv_id_assoc, h₁]
  · rw [Category.assoc, reassoc_of% h₂, hb, b.inv_hom_id_assoc]

/-- A class in the homotopy category contains a coherently idempotent loop exactly when all its
loops are coherently idempotent. -/
theorem exists_isCoherentIdempotent_iff {e : Edge x x} :
    (∃ e' : Edge x x, homMk e' = homMk e ∧ IsCoherentIdempotent e') ↔ IsCoherentIdempotent e :=
  ⟨fun ⟨_, h, h'⟩ => h'.of_iso (Iso.refl _) (by simp [h]), fun h => ⟨e, rfl, h⟩⟩

/-- A loop `e` is coherently idempotent exactly when there are a 2-simplex with all faces equal to
`e` and a 3-simplex with all faces equal to this 2-simplex. -/
theorem isCoherentIdempotent_iff_exists_simplex {e : Edge x x} :
    IsCoherentIdempotent e ↔ ∃ (s : C _⦋2⦌) (t : C _⦋3⦌),
      (∀ i : Fin 3, C.δ i s = e.edge) ∧ ∀ i : Fin 4, C.δ i t = s := by
  rw [isCoherentIdempotent_iff_yoneda, exists_idem_extension_iff_hasCoherentIdempotentTriangle,
    hasCoherentIdempotentTriangle_iff_exists_tetrahedron, SSet.yonedaEquiv.symm.exists_congr_left]
  refine exists_congr fun s => ?_
  rw [SSet.yonedaEquiv.symm.exists_congr_left]
  refine exists_congr fun t => ?_
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
  · rw [Equiv.eq_symm_apply, SSet.stdSimplex.yonedaEquiv_δ_comp]
    rfl
  · rw [← SSet.yonedaEquiv.injective.eq_iff, SSet.stdSimplex.yonedaEquiv_δ_comp]
    rfl

omit [C.Quasicategory] in
/-- A loop is idempotent in the homotopy category exactly when its lift to a larger universe is. -/
theorem homMk_comp_self_ulift_iff {e : Edge x x} :
    homMk (idempotentEdgeULift.{u, v} e) ≫ homMk (idempotentEdgeULift.{u, v} e) =
      homMk (idempotentEdgeULift.{u, v} e) ↔ homMk e ≫ homMk e = homMk e := by
  have h : (homotopyCategoryULiftUp.{v} C).map (homMk e) = homMk (idempotentEdgeULift.{u, v} e) :=
    homotopyCategoryULiftUp_map C e
  have h' : (homotopyCategoryULiftDown.{v} C).map (homMk (idempotentEdgeULift.{u, v} e)) =
      homMk e := homotopyCategoryULiftDown_map C _
  constructor <;> intro he
  · exact (congrArg₂ (· ≫ ·) h' h').symm.trans ((Functor.map_comp _ _ _).symm.trans
      ((congrArg (homotopyCategoryULiftDown.{v} C).map he).trans h'))
  · exact (congrArg₂ (· ≫ ·) h h).symm.trans ((Functor.map_comp _ _ _).symm.trans
      ((congrArg (homotopyCategoryULiftUp.{v} C).map he).trans h))

/-- A loop is coherently idempotent exactly when its lift to a larger universe is. -/
theorem isCoherentIdempotent_ulift_iff {e : Edge x x} :
    IsCoherentIdempotent (idempotentEdgeULift.{u, v} e) ↔ IsCoherentIdempotent e := by
  have : (SSet.uliftFunctor.{v, u}.obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  refine isCoherentIdempotent_iff_exists_simplex.trans
    (Iff.trans ?_ isCoherentIdempotent_iff_exists_simplex.symm)
  constructor
  · rintro ⟨s, t, hs, ht⟩
    exact ⟨s.down, t.down, fun i => congrArg ULift.down (hs i), fun i => congrArg ULift.down (ht i)⟩
  · rintro ⟨s, t, hs, ht⟩
    exact ⟨ULift.up s, ULift.up t, fun i => congrArg ULift.up (hs i),
      fun i => congrArg ULift.up (ht i)⟩

end HigherAlgebra.Quasicategories
