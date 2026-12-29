module

public import HigherAlgebra.Operad.DirectSum
public import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

/-!
# Base change of coCartesian fibrations of ∞-operads

Let `q : X ⟶ B` be a coCartesian fibration of ∞-operads and let `b : O ⟶ B` be a map of ∞-operads.
Let `t : T ⟶ O` be the base change of `q` along `b`. We show that `T` is an ∞-operad, that `t` is a
fibration of ∞-operads, and that relative algebras with values in `T` are relative algebras with
values in `X`.

The fibers of `t` are the fibers of `q`, and transports in `X` give transports in `T`. Since `b`
preserves direct sums, the criterion for coCartesian fibrations over an ∞-operad applies to `T`. An
edge of `T` is inert if its images in `O` and `X` are inert. This gives the last claim.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory Opposite
  SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert ρ)

section

variable {X O : SSet.{u}} {p : X ⟶ O} {r : O ⟶ FinitePointed.nerve.{u}}

/-- An inert edge whose lift is coCartesian relative to `p` is inert for the composite. -/
private theorem isInertEdge_comp {e : (Δ[1] : SSet.{u}) ⟶ X} (h : IsInertEdge r (e ≫ p))
    (hp : IsCocartesianEdge p e) : IsInertEdge (p ≫ r) e := by
  obtain ⟨⟨M, N, f, hf, hf'⟩, hc⟩ := h
  exact ⟨⟨M, N, f, (Category.assoc _ _ _).symm.trans hf, hf'⟩,
    Operads.isCocartesianEdge_comp p r e hp hc⟩

variable [O.Quasicategory] [X.Quasicategory]

/-- Let `p` be a coCartesian fibration and suppose that inert morphisms have `r`-coCartesian lifts.
An edge is inert for the composite if and only if it is `p`-coCartesian and its image under `p` is
inert. -/
theorem HasInertLifts.isInertEdge_comp_iff (hr : HasInertLifts r) (hp : IsCocartesianFibration p)
    {e : (Δ[1] : SSet.{u}) ⟶ X} :
    IsInertEdge (p ≫ r) e ↔ IsInertEdge r (e ≫ p) ∧ IsCocartesianEdge p e := by
  refine ⟨fun he ↦ ?_, fun h ↦ isInertEdge_comp h.1 h.2⟩
  obtain ⟨e, rfl⟩ : ∃ d, SSet.yonedaEquiv.symm (Edge.mk' d).edge = e :=
    SSet.yonedaEquiv.symm.surjective e
  obtain ⟨M, N, f, hf, he⟩ := isInertEdge_iff.1 he
  obtain ⟨h, h'⟩ := hr.isCocartesianLift_map hp hf he
  refine ⟨?_, h'⟩
  rw [SSet.yonedaEquiv_symm_comp]
  exact isInertEdge_iff.2 ⟨M, N, f, hf, h⟩

/-- A coCartesian fibration `p` over a simplicial set in which inert morphisms have coCartesian
lifts is a fibration of ∞-operads. -/
theorem HasInertLifts.isOperadFibration_of_isCocartesianFibration (hr : HasInertLifts r)
    (hp : IsCocartesianFibration p) : IsOperadFibration (p ≫ r) r p :=
  ⟨⟨rfl, fun _ he ↦ ((hr.isInertEdge_comp_iff hp).1 he).1⟩,
    (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations p).2
      hp.categoricalFibrations⟩

end

variable {T X O B : SSet.{u}} {k : T ⟶ X} {t : T ⟶ O} {q : X ⟶ B} {b : O ⟶ B}
  {r : O ⟶ FinitePointed.nerve.{u}} {s : B ⟶ FinitePointed.nerve.{u}}

/-- Maps of ∞-operads preserve direct sums. -/
theorem IsOperadMap.isDirectSum_map (hb : IsOperadMap r s b) {N : FinitePointed.{u}}
    {z : ULift.{u} (Fin N.arity) → O _⦋0⦌} {y : O _⦋0⦌} {g : ∀ i, Edge y (z i)}
    (h : IsDirectSum r z y g) : IsDirectSum s (fun i ↦ b.app (op ⦋0⦌) (z i))
      (b.app (op ⦋0⦌) y) fun i ↦ (g i).map b := by
  have hs {n : SimplexCategoryᵒᵖ} (x : O.obj n) : s.app n (b.app n x) = r.app n x :=
    ConcreteCategory.congr_hom (congr_app hb.1 n) x
  refine ⟨(hs y).trans h.1, fun i ↦ ⟨(hs _).trans (h.2 i).1, ?_⟩⟩
  have := (hb.2 _ (isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ N i, h.2 i⟩)).2
  rwa [SSet.yonedaEquiv_symm_comp] at this

/-- A transport in `X` along the image of an edge `g` of `O` gives a transport in the base change
along `g`. -/
private theorem isEdgeTransport_of_isPullback (sq : IsPullback k t q b) {y z : O _⦋0⦌}
    {g : Edge y z} {F : strictFiber q (b.app (op ⦋0⦌) y) ⟶ strictFiber q (b.app (op ⦋0⦌) z)}
    {H : strictFiber q (b.app (op ⦋0⦌) y) ⊗ Δ[1] ⟶ X} (hH : IsEdgeTransport q (g.map b) F H)
    {i : strictFiber t y ≅ strictFiber q (b.app (op ⦋0⦌) y)}
    (hi : i.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ k)
    {j : strictFiber t z ≅ strictFiber q (b.app (op ⦋0⦌) z)}
    (hj : j.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ k) :
    ∃ H', IsEdgeTransport t g (i.hom ≫ F ≫ j.inv) H' := by
  have w : (i.hom ▷ Δ[1] ≫ H) ≫ q = (snd _ _ ≫ SSet.yonedaEquiv.symm g.edge) ≫ b := by
    rw [Category.assoc, hH.comp_eq, CartesianMonoidalCategory.whiskerRight_snd_assoc,
      Category.assoc, SSet.yonedaEquiv_symm_comp]
    rfl
  have hj' : j.inv ≫ pullback.fst _ _ ≫ k = pullback.fst _ _ := by
    rw [← hj, Iso.inv_hom_id_assoc]
  refine ⟨sq.lift _ _ w, ⟨sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, sq.lift_snd _ _ w, fun c ↦ ?_⟩⟩
  · rw [Category.assoc, sq.lift_fst, ι₀_comp_assoc, hH.ι₀_comp, hi]
  · rw [Category.assoc, sq.lift_snd, pullback.condition, SSet.comp_const, ι₀_snd_assoc,
      ← SSet.comp_const (stdSimplex.isTerminalObj₀.from _), Category.assoc,
      ← stdSimplex.δ_one_eq_const, g.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
  · rw [Category.assoc, sq.lift_fst, ι₁_comp_assoc, hH.ι₁_comp]
    simp only [Category.assoc, hj']
  · rw [Category.assoc, sq.lift_snd, Category.assoc, Category.assoc, Category.assoc,
      pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const, ι₁_snd_assoc,
      ← SSet.comp_const (stdSimplex.isTerminalObj₀.from _), Category.assoc,
      ← stdSimplex.δ_zero_eq_const, g.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const, SSet.comp_const]
  · refine HigherToposTheory.isCocartesianEdge_of_isPullback sq _ ?_
    have := hH.isCocartesianEdge (i.hom.app _ c)
    rwa [Category.assoc, sq.lift_fst, CartesianMonoidalCategory.lift_whiskerRight_assoc,
      SSet.const_comp]

/-- The base change of a coCartesian fibration along a map from a quasicategory is a
quasicategory. -/
theorem quasicategory_of_isPullback_isCocartesianFibration [O.Quasicategory]
    (sq : IsPullback k t q b) (hq : IsCocartesianFibration q) : T.Quasicategory := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have : InnerFibration t := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations q))
  exact quasicategory_of_innerFibration t

variable [B.Quasicategory] [O.Quasicategory] [X.Quasicategory]

/-- **Base change of a coCartesian fibration of ∞-operads.** Let `q : X ⟶ B` be a coCartesian
fibration of ∞-operads. Its base change along a map of ∞-operads `O ⟶ B` is an ∞-operad. -/
theorem IsInfinityOperad.of_isPullback [T.Quasicategory] (sq : IsPullback k t q b)
    (hr : IsInfinityOperad r) (hs : IsInfinityOperad s) (hb : IsOperadMap r s b)
    (hq : IsCocartesianFibration q) (h : IsInfinityOperad (q ≫ s)) : IsInfinityOperad (t ≫ r) := by
  refine hr.comp_of_categoricalEquivalences
    (HigherToposTheory.isCocartesianFibration_of_isPullback sq hq) fun N y hy ↦ ?_
  obtain ⟨z, g, -, hg⟩ := hr.1.exists_isDirectSum hy
  choose F H hF using fun i ↦ exists_isEdgeTransport hq ((g i).map b)
  obtain ⟨i, hi⟩ := exists_fiber_iso_of_isPullback sq (x := y) rfl
  choose j hj using fun n ↦ exists_fiber_iso_of_isPullback sq (x := z n) rfl
  refine ⟨z, g, _, hg, fun n ↦ isEdgeTransport_of_isPullback sq (hF n) hi (hj n), ?_⟩
  have h₁ := hs.categoricalEquivalences_lift hq h (hb.isDirectSum_map hg) fun n ↦ ⟨H n, hF n⟩
  have h₂ : Pi.lift (fun n ↦ i.hom ≫ F n ≫ (j n).inv) =
      i.hom ≫ Pi.lift F ≫ Limits.Pi.map fun n ↦ (j n).inv := by
    refine Pi.hom_ext _ _ fun n ↦ ?_
    simp
  rw [h₂]
  exact categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso categoricalEquivalences _)
    (categoricalEquivalences.comp_mem _ _ h₁ (MorphismProperty.of_isIso categoricalEquivalences _))

/-- The base change `T` has the inert edges of `X` over inert edges of `O`. -/
private theorem isInertEdge_iff_of_isPullback [T.Quasicategory] (sq : IsPullback k t q b)
    (hr : HasInertLifts r) (hs : HasInertLifts s) (hb : IsOperadMap r s b)
    (hq : IsCocartesianFibration q) {e : (Δ[1] : SSet.{u}) ⟶ T} (he : IsInertEdge r (e ≫ t)) :
    IsInertEdge (t ≫ r) e ↔ IsInertEdge (q ≫ s) (e ≫ k) := by
  rw [hr.isInertEdge_comp_iff (HigherToposTheory.isCocartesianFibration_of_isPullback sq hq),
    hs.isInertEdge_comp_iff hq, and_iff_right he, and_iff_right,
    HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hq sq]
  rw [Category.assoc, sq.w, ← Category.assoc]
  exact hb.2 _ he

/-- Let `T` be the base change of a coCartesian fibration of ∞-operads `q : X ⟶ B` along a map of
∞-operads `b : O ⟶ B`. Let `a : P ⟶ O` be a map of ∞-operads. Then the maps of ∞-operads from `P` to
`X` over `B` are the maps of ∞-operads from `P` to `T` over `O`. -/
theorem exists_relativeAlgebraSubcomplex_iso_of_isPullback [T.Quasicategory]
    (sq : IsPullback k t q b) (hr : HasInertLifts r) (hs : HasInertLifts s)
    (hb : IsOperadMap r s b) (hq : IsCocartesianFibration q) {P : SSet.{u}} {a : P ⟶ O}
    {a' : P ⟶ B} (h : a ≫ b = a') (ha : IsOperadMap (a ≫ r) r a) :
    ∃ i : (relativeAlgebraSubcomplex s a' q : SSet.{u}) ≅
        (relativeAlgebraSubcomplex r a t : SSet.{u}),
      i.hom ≫ mapsOverInclusion a t _ ≫ (ihom P).map k = mapsOverInclusion a' q _ := by
  subst h
  have hs' : (a ≫ b) ≫ s = a ≫ r := by rw [Category.assoc, hb.1]
  obtain ⟨i, hi⟩ := exists_mapsOverSubcomplex_iso_of_isPullback sq (a := a) rfl
    (Q := IsOperadMap (a ≫ r) (t ≫ r)) (Q' := IsOperadMap ((a ≫ b) ≫ s) (q ≫ s)) fun F hF ↦ by
      rw [hs']
      refine and_congr ?_ (forall₂_congr fun e he ↦ ?_)
      · rw [← Category.assoc F, hF, Category.assoc F, ← Category.assoc k, sq.w, Category.assoc,
          hb.1, ← Category.assoc, hF]
      · rw [isInertEdge_iff_of_isPullback sq hr hs hb hq, Category.assoc]
        rw [Category.assoc, hF]
        exact ha.2 e he
  exact ⟨i.symm, (Iso.inv_comp_eq i).2 hi.symm⟩

/-- Let `q : X ⟶ N(Fin⁎)` be a coCartesian fibration of ∞-operads and let `T` be its base change to
an ∞-operad `O`. The algebras over `O` with values in `X` are the algebras over `O` with values in
`T` relative to `O`. -/
theorem exists_algebraSubcomplex_iso_relativeAlgebraSubcomplex [T.Quasicategory]
    {q : X ⟶ FinitePointed.nerve.{u}} (sq : IsPullback k t q r) (hr : HasInertLifts r)
    (hq : IsCocartesianFibration q) :
    ∃ i : (algebraSubcomplex r q : SSet.{u}) ≅ (relativeAlgebraSubcomplex r (𝟙 O) t : SSet.{u}),
      i.hom ≫ mapsOverInclusion (𝟙 O) t _ ≫ (ihom O).map k = mapsOverInclusion r q _ := by
  have h := exists_relativeAlgebraSubcomplex_iso_of_isPullback sq hr isInfinityOperad_id.1
    (isOperadMap_structureMap r) hq (Category.id_comp r)
    ⟨rfl, fun e he ↦ by rwa [Category.id_comp, ← Category.comp_id e] at he⟩
  have key (Q : (O ⟶ X) → Prop) (hQ : Q = IsOperadMap r q)
      (h : ∃ i : (mapsOverSubcomplex r q Q : SSet.{u}) ≅
          (relativeAlgebraSubcomplex r (𝟙 O) t : SSet.{u}),
        i.hom ≫ mapsOverInclusion (𝟙 O) t _ ≫ (ihom O).map k = mapsOverInclusion r q Q) :
      ∃ i : (mapsOverSubcomplex r q (IsOperadMap r q) : SSet.{u}) ≅
          (relativeAlgebraSubcomplex r (𝟙 O) t : SSet.{u}),
        i.hom ≫ mapsOverInclusion (𝟙 O) t _ ≫ (ihom O).map k =
          mapsOverInclusion r q (IsOperadMap r q) := by
    subst hQ
    exact h
  exact key _ (by simp only [Category.comp_id]) h

end HigherAlgebra.Operad
