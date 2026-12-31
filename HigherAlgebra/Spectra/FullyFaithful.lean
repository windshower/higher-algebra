module

public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherAlgebra.Stable.ExactFunctor
public import LeanFormalizations.Quasicategories.StableQuasicategories
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.LoopComparison
import HigherAlgebra.Excision.PointedFiniteLimits
import HigherAlgebra.Excision.PointedTarget
import HigherAlgebra.Excision.PointwiseLimits
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.FiniteSpaces.PointedInduction
import HigherAlgebra.Limits.SquareReplacement
import HigherAlgebra.Pointed.LoopFunctor
import HigherAlgebra.Pointed.SuspensionFunctor
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.PointedObjects.Free
import HigherAlgebra.Quasicategories.DiagramsInFullSubcategory
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Spectra.StabilityEvaluation
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.LocalicTopoi
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter6.SquareShapeCharts
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.PointedObjects
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Full faithfulness criterion for exact functors into spectrum objects

[Higher Algebra, Lemma 1.4.4.8](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=158).
Let `C` be a stable quasicategory, `D` a quasicategory admitting finite limits,
and `G : C ⟶ Sp(D)` an exact functor. If `Ω∞ ∘ G : C ⟶ D` is fully faithful,
then `G` is fully faithful.

## Proof overview

Let `D₀ ⊆ D` be the essential image of `g = Ω∞ ∘ G : C ⟶ D`. Since `g` is fully
faithful, `C ≃ D₀`, so `D₀` is stable. Moreover `g` preserves finite limits
(since `G` is exact between stable quasicategories and limits in `Sp(D)` are
computed pointwise), so `D₀` is closed under final objects and pullbacks in `D`.

By induction on pointed finite spaces (`forall_pointedFiniteSpaces_of_pushouts`)
together with the suspension-shift homotopy
`G ≫ ev_{Σ x} ≃ Σ_C ≫ G ≫ ev_x`, every value `G(c)(x)` lies in `D₀` for all
`c ∈ C` and `x ∈ S^fin_*`. Thus `G` factors through `G₀ : C ⟶ Sp(D₀)` followed
by the fully faithful inclusion `j : Sp(D₀) ⟶ Sp(D)` induced by `D₀.ι`.
Since `D₀` is stable, `Ω∞ : Sp(D₀) ⟶ D₀` is a categorical equivalence
(`isStableQuasicategory_iff_isCategoricalEquivalence_omegaInfinity`), so from
`G₀ ≫ Ω∞_{D₀} ≃ e` (an equivalence `C ≃ D₀`) we deduce `G₀` is fully faithful,
and hence `G = G₀ ≫ j` is fully faithful.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Pointed
open HigherAlgebra.PointedObjects HigherAlgebra.Quasicategories HigherAlgebra.Spectra
open HigherAlgebra.Stable
open HigherToposTheory.ColimitCompletion
  (essImageSubcategory toEssImage toEssImage_ι exists_inverse_toEssImage)
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial IsPointed IsStableQuasicategory IsZero exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

noncomputable section

private abbrev Q := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]

private theorem isLimitDiagram_const_iff_isFinal {X : SSet.{u + 1}} [X.Quasicategory]
    (x : X _⦋0⦌) :
    let K0 : SSet.{u + 1} := (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex)
    IsLimitDiagram (SSet.const (X := simplicialJoin (Δ[0] : SSet.{u + 1}) K0) x) ↔
      IsFinal X x := by
  intro K0
  have e := isLimitDiagram_iff_isFinal_of_isInitial (K := K0) SSet.Subcomplex.isInitialBot
    (SSet.const (X := simplicialJoin (Δ[0] : SSet.{u + 1}) K0) x)
  rw [SSet.comp_const, SSet.yonedaEquiv_const] at e
  exact e

private theorem areHomotopic_iso_app_zero {A B : SSet.{u + 1}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) (a : A _⦋0⦌) :
    Nonempty (mk (f.app (op ⦋0⦌) a) ≅ mk (g.app (op ⦋0⦌) a)) := by
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  obtain ⟨iso⟩ := h
  have hiso := (mapHomotopyCategory (evalAtVertex a B)).mapIso iso
  have hf : (evalAtVertex a B).app (op ⦋0⦌) (functionSpaceVertexEquiv A B f) =
      f.app (op ⦋0⦌) a := evalAtVertex_app_functionSpaceVertexEquiv f a
  have hg : (evalAtVertex a B).app (op ⦋0⦌) (functionSpaceVertexEquiv A B g) =
      g.app (op ⦋0⦌) a := evalAtVertex_app_functionSpaceVertexEquiv g a
  exact ⟨eqToIso (congrArg mk hf.symm) ≪≫ hiso ≪≫ eqToIso (congrArg mk hg)⟩

/-! ### Suspension-shift homotopy for exact functors into `Sp(D)` (finite limits only) -/

/-- A family of loop squares in a pointed quasicategory with pullbacks is
determined up to homotopy by its `11`-vertex via the loop functor. -/
private theorem areHomotopic_loopFamily' {X P : SSet.{u + 1}} [P.Quasicategory]
    (hP : IsPointed P) (hp : AdmitsPullbacks P)
    {t : P ⟶ (ihom Q).obj P} (ht : IsLoopSection t)
    {a : X ⟶ (ihom Q).obj P}
    (ha : ∀ x : X _⦋0⦌, ∃ l y, IsLoopSquare l y (a.app (op ⦋0⦌) x)) :
    AreHomotopic (a ≫ evalAtVertex (squareShapeVertex 1 1) P ≫ loopFunctor t)
      (a ≫ evalAtVertex (squareShapeVertex 0 0) P) := by
  let S : ObjectProperty ((ihom Q).obj P).HomotopyCategory := fun v =>
    ∃ l y, IsLoopSquare l y (HomotopyCategory.objEquiv v)
  let L := fullSubcategory _ S
  let p := L.ι ≫ evalAtVertex (squareShapeVertex 1 1) P
  have triv : trivialKanFibrations p := by
    rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
    intro A B i hi
    have : Mono i := hi
    refine ⟨fun {f b} sq => ?_⟩
    obtain ⟨c, h₁, h₂, h₃⟩ := exists_extension_isLoopSquare hP
      (hasFiber_of_admitsPullbacks hP hp) i (f ≫ L.ι)
      (fun x => (mem_fullSubcategory_obj_zero S _).1 (f.app _ x).2)
      b ((Category.assoc _ _ _).trans sq.w)
    exact ⟨⟨Subcomplex.lift c (range_le_fullSubcategory_of_vertices S _ h₁),
      (cancel_mono L.ι).1 h₂, h₃⟩⟩
  let l := Subcomplex.lift a (range_le_fullSubcategory_of_vertices S _ ha)
  let r := Subcomplex.lift t (range_le_fullSubcategory_of_vertices S _ fun x =>
    ⟨_, _, ht.isLoopSquare x⟩)
  have hl : l ≫ L.ι = a := Subcomplex.lift_ι _ _
  have hr : r ≫ L.ι = t := Subcomplex.lift_ι _ _
  have h : AreHomotopic ((a ≫ evalAtVertex (squareShapeVertex 1 1) P) ≫ r) l := by
    apply areHomotopic_of_comp_trivialKanFibration triv
    unfold p
    rw [Category.assoc, ← Category.assoc r, hr, ht.comp_evalAtVertex_one_one,
      Category.comp_id, ← Category.assoc, hl]
  have e := (h.comp_right L.ι).comp_right (evalAtVertex (squareShapeVertex 0 0) P)
  rwa [Category.assoc _ r, hr, hl, Category.assoc, Category.assoc, ← loopFunctor] at e

/-- Evaluation at a vertex `w` on `Sp(D)` preserves any limit diagram of shape `K`
when `D` admits limits of shape `K`. -/
private theorem isLimitDiagram_evalAtVertex_spectrumObjects {D K : SSet.{u + 1}} [D.Quasicategory]
    (hD : ∀ p : K ⟶ D, ∃ q : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q)
    (w : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {q : simplicialLeftCone K ⟶ (spectrumObjects D : SSet.{u + 1})} (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ (spectrumObjects D).ι ≫ evalAtVertex w D) := by
  let Spt : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let : ((ihom Spt).obj D).Quasicategory := functorSimplicialSet_quasicategory Spt D
  let : (spectrumObjects D : SSet.{u + 1}).Quasicategory := quasicategory_spectrumObjects D
  -- Build a pointwise limit cone `q'` on the same base `simplicialLeftConeDiagram.app K ≫ q`:
  obtain ⟨q', hq'_base, hq'_lim, hq'_pt⟩ :=
    exists_pointwiseLimitDiagram ((simplicialLeftConeDiagram.app K ≫ q) ≫ (spectrumObjects D).ι)
      fun c => hD _
  have hrange : Subcomplex.range q' ≤ spectrumObjects D :=
    range_le_reducedExcisiveFunctors_of_pointwiseLimit q' hq'_pt
      (by
        rw [hq'_base]
        intro n x hx
        rcases hx with ⟨y, rfl⟩
        exact ((simplicialLeftConeDiagram.app K ≫ q).app n y).property)
  let q'' : simplicialLeftCone K ⟶ (spectrumObjects D : SSet.{u + 1}) :=
    Subcomplex.lift q' hrange
  have hq''_ι : q'' ≫ (spectrumObjects D).ι = q' := Subcomplex.lift_ι q' hrange
  have hq''_base : simplicialLeftConeDiagram.app K ≫ q'' = simplicialLeftConeDiagram.app K ≫ q := by
    apply (cancel_mono (spectrumObjects D).ι).1
    exact (Category.assoc _ _ _).trans ((congrArg (simplicialLeftConeDiagram.app K ≫ ·) hq''_ι).trans hq'_base)
  have hff : SimplicialMap.IsFullyFaithful (spectrumObjects D).ι := by
    let P_sp : ObjectProperty ((ihom Spt).obj D).HomotopyCategory := fun X =>
      let F := (functionSpaceVertexEquiv Spt D).symm (HomotopyCategory.objEquiv X)
      IsExcisive F ∧ IsReduced F
    have heq : spectrumObjects D = fullSubcategory _ P_sp := by
      ext n x; exact forall_and.symm
    rw [heq]
    exact isFullyFaithful_fullSubcategory_ι P_sp
  have hq''_lim : IsLimitDiagram q'' :=
    isLimitDiagram_of_fullyFaithful hff q'' (hq''_ι.symm ▸ hq'_lim)
  -- Two limit cones over the same base in `Sp(D)` are homotopic!
  have hhom : AreHomotopic q'' q :=
    areHomotopic_of_isLimitDiagram_of_areHomotopic_base hq''_lim hq
      (hq''_base ▸ AreHomotopic.refl _)
  have hhom_w : AreHomotopic (q'' ≫ (spectrumObjects D).ι ≫ evalAtVertex w D)
      (q ≫ (spectrumObjects D).ι ≫ evalAtVertex w D) :=
    hhom.comp_right ((spectrumObjects D).ι ≫ evalAtVertex w D)
  have hq''_w : IsLimitDiagram (q'' ≫ (spectrumObjects D).ι ≫ evalAtVertex w D) := by
    have heq : q'' ≫ (spectrumObjects D).ι ≫ evalAtVertex w D = q' ≫ evalAtVertex w D :=
      (Category.assoc q'' (spectrumObjects D).ι (evalAtVertex w D)).symm.trans
        (congrArg (· ≫ evalAtVertex w D) hq''_ι)
    exact heq.symm ▸ hq'_pt w
  exact (isLimitDiagram_iff_of_areHomotopic hhom_w).1 hq''_w

/-- For an exact functor `G : C ⟶ Sp(D)` from a stable quasicategory `C` into
spectrum objects of a quasicategory `D` admitting finite limits, evaluating at a
suspension `Σ x` is homotopic to precomposing with the suspension functor of `C`
and evaluating at `x`. -/
private theorem areHomotopic_eval_suspension_of_finiteLimits {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory]
    (hCst : IsStableQuasicategory C)
    (hDlim : ∀ (J : SSet.{u + 1}) [J.Finite] (p : J ⟶ D), ∃ q : simplicialLeftCone J ⟶ D,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q)
    {G : C ⟶ (spectrumObjects D : SSet.{u + 1})} (hG : IsExact G)
    {sC : C ⟶ (ihom Q).obj C} (hsC : IsSuspensionSection sC)
    {x y : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {sq : ((ihom Q).obj (pointedFiniteSpaces.{u} : SSet.{u + 1})) _⦋0⦌}
    (hsq : IsSuspensionSquare x y sq) :
    AreHomotopic (G ≫ (spectrumObjects D).ι ≫ evalAtVertex y D)
      (suspension sC ≫ G ≫ (spectrumObjects D).ι ≫ evalAtVertex x D) := by
  let Spt : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let : Spt.Quasicategory := pointedFiniteSpaces_quasicategory
  let : (reducedExcisiveFunctors Spt D : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors Spt D
  let : (spectrumObjects D : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors Spt D
  have hCs : IsStable C := .of_isStableQuasicategory hCst
  have ht : ∃ t, IsFinal D t :=
    exists_isFinal_of_admitsFiniteColimits_op
      ((LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram D).2 hDlim)
  have hp : AdmitsPullbacks D := fun p => hDlim _ p
  let P : SSet.{u + 1} := pointedObjects D
  let : P.Quasicategory := pointedObjects_quasicategory D
  let : (reducedExcisiveFunctors Spt P : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors Spt P
  let : (spectrumObjects P : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors Spt P
  let p : P ⟶ D := pointedObjectsTarget D
  have hP : IsPointed P := exists_isZeroObject_pointedObjects ht
  have hPpb : AdmitsPullbacks P := fun d => by
    obtain ⟨q, hq, h, _⟩ := exists_isLimitDiagram_pointedObjects hp d
    exact ⟨q, hq, h⟩
  obtain ⟨t, htP⟩ := exists_isLoopSection hP (hasFiber_of_admitsPullbacks hP hPpb)
  obtain ⟨u, hu, huf⟩ := exists_trivialKanFibration_reducedExcisiveFunctors
    isPointed_pointedFiniteSpaces ht hp
  obtain ⟨v, hv⟩ := exists_section_of_trivialKanFibrations huf
  have hu_eq : categoricalEquivalences u := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at huf
    exact categoricalEquivalence_of_rlp_monomorphisms huf
  have hv_eq : categoricalEquivalences v :=
    categoricalEquivalences.of_postcomp v u hu_eq (hv ▸ categoricalEquivalences.of_isIso _)
  let G' : C ⟶ (spectrumObjects P : SSet.{u + 1}) := G ≫ v
  have hG' : IsExact G' := hG.comp (IsExact.of_categoricalEquivalences hv_eq)
  have hev_comp (w : Spt _⦋0⦌) :
      ((spectrumObjects P).ι ≫ evalAtVertex w P) ≫ p =
        u ≫ (spectrumObjects D).ι ≫ evalAtVertex w D := by
    dsimp only [spectrumObjects, p]
    rw [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc, ← hu, Category.assoc]
  have hG'_ev (w : Spt _⦋0⦌) :
      (G' ≫ (spectrumObjects P).ι ≫ evalAtVertex w P) ≫ p =
        G ≫ (spectrumObjects D).ι ≫ evalAtVertex w D := by
    let G0 : C ⟶ (reducedExcisiveFunctors Spt D : SSet.{u + 1}) := G
    have h1 : ((reducedExcisiveFunctors Spt (pointedObjects D)).ι ≫
        evalAtVertex w (pointedObjects D)) ≫ pointedObjectsTarget D =
        u ≫ (reducedExcisiveFunctors Spt D).ι ≫ evalAtVertex w D := hev_comp w
    change (G0 ≫ v) ≫ ((reducedExcisiveFunctors Spt (pointedObjects D)).ι ≫
        evalAtVertex w (pointedObjects D)) ≫ pointedObjectsTarget D =
      G0 ≫ (reducedExcisiveFunctors Spt D).ι ≫ evalAtVertex w D
    rw [h1, Category.assoc, ← Category.assoc v u, hv, Category.id_comp]
  -- Evaluation on `Sp(P)` preserves pullbacks and zero objects (since limits in `Sp(D)` are pointwise).
  have hev_pb (w : Spt _⦋0⦌) {τ : Q ⟶ (spectrumObjects P : SSet.{u + 1})}
      (hτ : IsPullbackSquare τ) :
      IsPullbackSquare (τ ≫ (spectrumObjects P).ι ≫ evalAtVertex w P) := by
    rw [IsPullbackSquare, ← Category.assoc]
    apply isLimitDiagram_of_pointedObjectsTarget
    change IsLimitDiagram (((horn22LeftConeIsoSquare.hom ≫ τ) ≫
      (spectrumObjects P).ι ≫ evalAtVertex w P) ≫ p)
    rw [Category.assoc, hev_comp]
    dsimp only [spectrumObjects]
    rw [← Category.assoc]
    exact isLimitDiagram_evalAtVertex_spectrumObjects (hDlim (Λ[2, 2] : SSet.{u + 1})) w
      ((isLimitDiagram_comp_iff_of_categoricalEquivalences hu_eq _).2 hτ)
  have hev_zero (w : Spt _⦋0⦌) {z : (spectrumObjects P : SSet.{u + 1}) _⦋0⦌} (hz : IsZero _ z) :
      IsZero P (((spectrumObjects P).ι ≫ evalAtVertex w P).app (op ⦋0⦌) z) := by
    obtain ⟨zP, hzP⟩ := hP
    apply isZero_of_isFinal hzP
    apply (isFinal_pointedObjects_iff _).2
    change IsFinal D ((((spectrumObjects P).ι ≫ evalAtVertex w P) ≫ p).app (op ⦋0⦌) z)
    rw [hev_comp]
    have hu_fin : IsFinal (reducedExcisiveFunctors Spt D : SSet.{u + 1}) (u.app (op ⦋0⦌) z) :=
      (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hu_eq z).1 hz.2
    let K0 : SSet.{u + 1} := (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex)
    have hemp : IsLimitDiagram
        (SSet.const (X := simplicialJoin (Δ[0] : SSet.{u + 1}) K0) (u.app (op ⦋0⦌) z)) :=
      (isLimitDiagram_const_iff_isFinal _).2 hu_fin
    have hlim := isLimitDiagram_evalAtVertex_spectrumObjects (hDlim K0) w hemp
    have hconst_eq : SSet.const (X := simplicialJoin (Δ[0] : SSet.{u + 1}) K0) (u.app (op ⦋0⦌) z) ≫
        (spectrumObjects D).ι ≫ evalAtVertex w D =
        SSet.const (X := simplicialJoin (Δ[0] : SSet.{u + 1}) K0)
          (((spectrumObjects D).ι ≫ evalAtVertex w D).app (op ⦋0⦌) (u.app (op ⦋0⦌) z)) :=
      SSet.const_comp _ _
    exact (isLimitDiagram_const_iff_isFinal _).1 (hconst_eq ▸ hlim)
  -- Family 1: apply `G' ≫ ev_y` to the suspension squares of `C`.
  let evP (w : Spt _⦋0⦌) : (spectrumObjects P : SSet.{u + 1}) ⟶ P :=
    (spectrumObjects P).ι ≫ evalAtVertex w P
  let a₁ : C ⟶ (ihom Q).obj P := sC ≫ (ihom Q).map (G' ≫ evP y)
  have ha₁ (c : C _⦋0⦌) : ∃ l r, IsLoopSquare l r (a₁.app (op ⦋0⦌) c) := by
    let τC := (functionSpaceVertexEquiv Q C).symm (sC.app (op ⦋0⦌) c)
    have hτC_susp := hsC.isSuspensionSquare c
    have hτC_pb : IsPullbackSquare τC :=
      (hCs.isPushoutSquare_iff_isPullbackSquare τC).1 hτC_susp.isPushoutSquare
    have hτC_z01 : IsZero C (τC.app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
      have h := hτC_susp.zero_one
      rwa [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q C) (sC.app (op ⦋0⦌) c),
        evalAtVertex_app_functionSpaceVertexEquiv] at h
    have hτC_z10 : IsZero C (τC.app (op ⦋0⦌) (squareShapeVertex 1 0)) := by
      have h := hτC_susp.one_zero
      rwa [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q C) (sC.app (op ⦋0⦌) c),
        evalAtVertex_app_functionSpaceVertexEquiv] at h
    have ha_eq : (functionSpaceVertexEquiv Q P).symm (a₁.app (op ⦋0⦌) c) =
        τC ≫ G' ≫ evP y := by
      dsimp only [a₁, τC]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        ← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q C) (sC.app (op ⦋0⦌) c),
        functionSpaceVertexEquiv_post, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hGτ : IsFiberSequence (τC ≫ G') := hG'.isFiberSequence_comp ⟨hτC_z01, hτC_pb⟩
    refine ⟨_, _, ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩⟩
    · rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q P) (a₁.app (op ⦋0⦌) c),
        evalAtVertex_app_functionSpaceVertexEquiv, ha_eq]
      exact hev_zero y (hG'.isZero_app hτC_z10)
    · rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q P) (a₁.app (op ⦋0⦌) c),
        evalAtVertex_app_functionSpaceVertexEquiv, ha_eq]
      exact hev_zero y (hG'.isZero_app hτC_z01)
    · rw [ha_eq, ← Category.assoc]
      exact hev_pb y hGτ.2
  have h1 := areHomotopic_loopFamily' hP hPpb htP ha₁
  have ha₁_00 : a₁ ≫ evalAtVertex (squareShapeVertex 0 0) P = G' ≫ evP y := by
    dsimp only [a₁]
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc,
      hsC.comp_evalAtVertex_zero_zero, Category.id_comp]
  have ha₁_11 : a₁ ≫ evalAtVertex (squareShapeVertex 1 1) P = suspension sC ≫ G' ≫ evP y := by
    dsimp only [a₁]
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
    rfl
  rw [← Category.assoc, ha₁_00, ha₁_11] at h1
  -- Family 2: evaluate `suspension sC ≫ G'` on the suspension square `sq` in `pointedFiniteSpaces`.
  let σ : Q ⟶ Spt := (functionSpaceVertexEquiv Q Spt).symm sq
  let a₂ : C ⟶ (ihom Q).obj P := suspension sC ≫ G' ≫ (spectrumObjects P).ι ≫ (pre σ).app P
  have ha₂ (c : C _⦋0⦌) : ∃ l r, IsLoopSquare l r (a₂.app (op ⦋0⦌) c) := by
    let F : Spt ⟶ P := (functionSpaceVertexEquiv Spt P).symm
      ((suspension sC ≫ G' ≫ (spectrumObjects P).ι).app (op ⦋0⦌) c)
    have hF_ex : IsExcisive F :=
      (mem_fullSubcategory_obj_zero _ _).1 ((suspension sC ≫ G').app (op ⦋0⦌) c).property.1
    have hF_red : IsReduced F :=
      (mem_fullSubcategory_obj_zero _ _).1 ((suspension sC ≫ G').app (op ⦋0⦌) c).property.2
    have ha_eq : (functionSpaceVertexEquiv Q P).symm (a₂.app (op ⦋0⦌) c) = σ ≫ F := by
      dsimp only [a₂, F]
      rw [← Category.assoc, ← Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ← Equiv.apply_symm_apply (functionSpaceVertexEquiv Spt P)
          (((suspension sC ≫ G') ≫ (spectrumObjects P).ι).app (op ⦋0⦌) c),
        functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      exact congrArg (fun k : C ⟶ _ => σ ≫ (functionSpaceVertexEquiv Spt P).symm (k.app (op ⦋0⦌) c))
        (Category.assoc (suspension sC) G' (spectrumObjects P).ι)
    obtain ⟨zP, hzP⟩ := hP
    refine ⟨_, _, ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩⟩
    · rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q P) (a₂.app (op ⦋0⦌) c),
        evalAtVertex_app_functionSpaceVertexEquiv, ha_eq]
      have hz10 : IsFinal Spt (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) := by
        have h := hsq.one_zero.2
        rwa [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q Spt) sq,
          evalAtVertex_app_functionSpaceVertexEquiv] at h
      exact isZero_of_isFinal hzP (hF_red _ hz10)
    · rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q P) (a₂.app (op ⦋0⦌) c),
        evalAtVertex_app_functionSpaceVertexEquiv, ha_eq]
      have hz01 : IsFinal Spt (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
        have h := hsq.zero_one.2
        rwa [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q Spt) sq,
          evalAtVertex_app_functionSpaceVertexEquiv] at h
      exact isZero_of_isFinal hzP (hF_red _ hz01)
    · rw [ha_eq]
      exact hF_ex σ hsq.isPushoutSquare
  have h2 := areHomotopic_loopFamily' hP hPpb htP ha₂
  have hσ_00 : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = x := by
    dsimp only [σ]
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
    exact hsq.zero_zero
  have hσ_11 : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = y := by
    dsimp only [σ]
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
    exact hsq.one_one
  have ha₂_00 : a₂ ≫ evalAtVertex (squareShapeVertex 0 0) P = suspension sC ≫ G' ≫ evP x := by
    dsimp only [a₂, evP]
    rw [Category.assoc, Category.assoc, Category.assoc, pre_app_comp_evalAtVertex, hσ_00]
  have ha₂_11 : a₂ ≫ evalAtVertex (squareShapeVertex 1 1) P = suspension sC ≫ G' ≫ evP y := by
    dsimp only [a₂, evP]
    rw [Category.assoc, Category.assoc, Category.assoc, pre_app_comp_evalAtVertex, hσ_11]
  rw [← Category.assoc, ha₂_00, ha₂_11] at h2
  have hcomb : AreHomotopic (G' ≫ evP y) (suspension sC ≫ G' ≫ evP x) := h1.symm.trans h2
  have hfin := hcomb.comp_right p
  rw [hG'_ev y, Category.assoc, hG'_ev x] at hfin
  exact hfin

/-! ### Main theorem: Higher Algebra, Lemma 1.4.4.8 -/

/-- **Higher Algebra, Lemma 1.4.4.8 (p. 158).** Let `C` be a stable quasicategory,
`D` a quasicategory admitting finite limits, and `G : C ⟶ Sp(D)` an exact functor.
If `Ω∞ ∘ G : C ⟶ D` is fully faithful, then `G` is fully faithful. -/
theorem fullyFaithful_of_comp_omegaInfinity {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory]
    (hC : IsStableQuasicategory C)
    (hD : ∀ (J : SSet.{u + 1}) [J.Finite] (p : J ⟶ D), ∃ q : simplicialLeftCone J ⟶ D,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q)
    (s0 : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (hs0 : IsZeroSphere s0)
    (G : C ⟶ (spectrumObjects D : SSet.{u + 1})) (hG : IsExact G)
    (hg : SimplicialMap.IsFullyFaithful (G ≫ (spectrumObjects D).ι ≫ evalAtVertex s0 D)) :
    SimplicialMap.IsFullyFaithful G := by
  let Spt : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let : Spt.Quasicategory := pointedFiniteSpaces_quasicategory
  let : ((ihom Spt).obj D).Quasicategory := functorSimplicialSet_quasicategory Spt D
  let : (spectrumObjects D : SSet.{u + 1}).Quasicategory := quasicategory_spectrumObjects D
  have hCs : IsStable C := .of_isStableQuasicategory hC
  have ht : ∃ t, IsFinal D t :=
    exists_isFinal_of_admitsFiniteColimits_op
      ((LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram D).2 hD)
  have hp : AdmitsPullbacks D := fun p => hD _ p
  have hSpD_stab : IsStable (spectrumObjects D : SSet.{u + 1}) :=
    HigherAlgebra.Spectra.isStable_spectrumObjects ht hp
  let Ωinf : (spectrumObjects D : SSet.{u + 1}) ⟶ D := (spectrumObjects D).ι ≫ evalAtVertex s0 D
  let g : C ⟶ D := G ≫ Ωinf
  -- 1. Let `D₀` be the essential image of `g`. Then `C ≃ D₀`, so `D₀` is stable and closed
  --    under final objects and pullbacks in `D`.
  let R_ess : ObjectProperty D.HomotopyCategory := (mapHomotopyCategory g).essImage
  let D₀ : D.Subcomplex := essImageSubcategory g
  let : (D₀ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory R_ess
  let i : (D₀ : SSet.{u + 1}) ⟶ D := D₀.ι
  let e : C ⟶ (D₀ : SSet.{u + 1}) := toEssImage g
  have hei : e ≫ i = g := toEssImage_ι g
  have hi_ff : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι R_ess
  obtain ⟨eInv, he_left, he_right⟩ := exists_inverse_toEssImage hg
  have he_eq : categoricalEquivalences e :=
    (SSet.categoricalEquivalences_iff_exists_inverse e).2
      ⟨eInv, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 he_left,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 he_right⟩
  have heInv_eq : categoricalEquivalences eInv :=
    (SSet.categoricalEquivalences_iff_exists_inverse eInv).2
      ⟨e, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 he_right,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 he_left⟩
  have hD₀_stab : IsStable (D₀ : SSet.{u + 1}) :=
    (isStable_iff_of_categoricalEquivalences he_eq).1 hCs
  -- `g = G ≫ Ωinf` preserves finite limits (hence `i : D₀ ⟶ D` preserves pullbacks and final objects).
  have hG_lim : PreservesFiniteLimits G :=
    (preservesFiniteLimits_iff_isExact hCs hSpD_stab).2 hG
  have hΩ_lim : PreservesFiniteLimits Ωinf := fun K _ q hq =>
    isLimitDiagram_evalAtVertex_spectrumObjects (hD K) s0 hq
  have hg_lim : PreservesFiniteLimits g := hG_lim.comp hΩ_lim
  have hi_lim : PreservesFiniteLimits i := fun K _ q hq => by
    have hq' : IsLimitDiagram (q ≫ eInv) :=
      (isLimitDiagram_comp_iff_of_categoricalEquivalences heInv_eq q).2 hq
    have hgq : IsLimitDiagram ((q ≫ eInv) ≫ g) := hg_lim K (q ≫ eInv) hq'
    have hhom : AreHomotopic ((q ≫ eInv) ≫ g) (q ≫ i) := by
      rw [← hei, Category.assoc, ← Category.assoc eInv e, ← Category.assoc q (eInv ≫ e)]
      have h := (he_right.comp_left q).comp_right i
      rwa [Category.comp_id] at h
    exact (isLimitDiagram_iff_of_areHomotopic hhom).1 hgq
  -- Closure of `D₀` under final objects and pullbacks in `D`:
  have hR_final : ∀ d : D _⦋0⦌, IsFinal D d → R_ess (mk d) := by
    intro d hd
    obtain ⟨zC, hzC⟩ := hCs.1
    let K0 : SSet.{u + 1} := (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex)
    have hz_lim : IsLimitDiagram
        (SSet.const (X := simplicialJoin (Δ[0] : SSet.{u + 1}) K0) zC) :=
      (isLimitDiagram_const_iff_isFinal zC).2 hzC.2
    have hgz_lim := hg_lim K0 _ hz_lim
    rw [SSet.const_comp] at hgz_lim
    have hgz_fin : IsFinal D (g.app (op ⦋0⦌) zC) :=
      (isLimitDiagram_const_iff_isFinal _).1 hgz_lim
    obtain ⟨t1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hgz_fin).isTerminal_homotopyCategory
    obtain ⟨t2⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hd).isTerminal_homotopyCategory
    exact ⟨mk zC, ⟨t1.uniqueUpToIso t2⟩⟩
  have hR_pb : ∀ τ : Q ⟶ D, IsPullbackSquare τ →
      R_ess (mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      R_ess (mk (τ.app (op ⦋0⦌) (squareShapeVertex 0 1))) →
      R_ess (mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
      R_ess (mk (τ.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
    intro τ hτ h10 h01 h11
    let cospan : (Λ[2, 2] : SSet.{u + 1}) ⟶ D :=
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ horn22LeftConeIsoSquare.hom ≫ τ
    have hcospan_eq : cospan =
        productSquareCospan ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ τ := by
      dsimp only [cospan]
      change LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Λ[2, 2] ≫
        horn22LeftConeIsoSquare.hom ≫ τ = _
      rw [horn22LeftConeIsoSquare_hom_eq, Category.assoc, productSquareCospan_eq_assoc]
    have hcospan_range : Subcomplex.range cospan ≤ D₀ := by
      refine range_le_fullSubcategory_of_vertices R_ess cospan fun w => ?_
      rw [hcospan_eq]
      have h0 : stdSimplex.obj₀Equiv
          (SSet.horn₂₂.ι₀₂.{u + 1}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val = 0 := rfl
      have h1 : stdSimplex.obj₀Equiv
          (SSet.horn₂₂.ι₁₂.{u + 1}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val = 1 := rfl
      have h2 : stdSimplex.obj₀Equiv
          (SSet.horn₂₂.ι₀₂.{u + 1}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).val = 2 := rfl
      match hk : stdSimplex.obj₀Equiv w.val with
      | ⟨0, _⟩ =>
        have hw : w = SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
          Subtype.ext (stdSimplex.obj₀Equiv.injective (hk.trans h0.symm))
        rw [hw]
        change R_ess (mk ((SSet.horn₂₂.ι₀₂ ≫ productSquareCospan ≫
          (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ τ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        rw [← Category.assoc, productSquareCospan_first]
        exact h10
      | ⟨1, _⟩ =>
        have hw : w = SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
          Subtype.ext (stdSimplex.obj₀Equiv.injective (hk.trans h1.symm))
        rw [hw]
        change R_ess (mk ((SSet.horn₂₂.ι₁₂ ≫ productSquareCospan ≫
          (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ τ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        rw [← Category.assoc, productSquareCospan_second]
        exact h01
      | ⟨2, _⟩ =>
        have hw : w = SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) :=
          Subtype.ext (stdSimplex.obj₀Equiv.injective (hk.trans h2.symm))
        rw [hw]
        change R_ess (mk ((SSet.horn₂₂.ι₀₂ ≫ productSquareCospan ≫
          (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ τ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
        rw [← Category.assoc, productSquareCospan_first]
        exact h11
    let cospan₀ : (Λ[2, 2] : SSet.{u + 1}) ⟶ (D₀ : SSet.{u + 1}) :=
      Subcomplex.lift cospan hcospan_range
    obtain ⟨q₀, hq₀_base, hq₀_lim⟩ := hD₀_stab.admitsPullbacks cospan₀
    have hq₀i_lim : IsLimitDiagram (q₀ ≫ i) := hi_lim (Λ[2, 2] : SSet.{u + 1}) q₀ hq₀_lim
    have hq₀i_base : simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ (q₀ ≫ i) =
        simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ horn22LeftConeIsoSquare.hom ≫ τ := by
      rw [← Category.assoc, hq₀_base]
      exact Subcomplex.lift_ι cospan hcospan_range
    have hhom : AreHomotopic (q₀ ≫ i) (horn22LeftConeIsoSquare.hom ≫ τ) :=
      areHomotopic_of_isLimitDiagram_of_areHomotopic_base hq₀i_lim hτ
        (hq₀i_base ▸ AreHomotopic.refl _)
    obtain ⟨iso_apex⟩ := areHomotopic_iso_app_zero hhom
      (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u + 1}))
    have hapex_eq : (horn22LeftConeIsoSquare.hom ≫ τ).app (op ⦋0⦌)
        (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u + 1})) =
        τ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
      let q := horn22LeftConeIsoSquare.hom ≫ τ
      let p := LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] _ ≫ q
      let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
      have hproj := HigherAlgebra.Limits.squareCone_projection τ
      have e := congrArg SSet.yonedaEquiv
        (simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm c))
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        ← simplicialOvercategoryVertexEquiv_apply_val] at e
      have hval : (simplicialOvercategoryVertexEquiv p c).val = q :=
        congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨q, rfl⟩)
      rw [hval] at e
      have hyon : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫ q) =
          q.app (op ⦋0⦌) (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u + 1})) := by
        rw [simplicialLeftConeVertex_eq, SSet.yonedaEquiv_comp]
        let f := simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Λ[2, 2] : SSet.{u + 1})
        have h0 : SSet.yonedaEquiv f = f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
          have h1 : (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = SSet.yonedaEquiv f :=
            (congrArg ((SSet.yonedaEquiv.symm (SSet.yonedaEquiv f)).app (op ⦋0⦌))
              (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))).trans
              (SSet.yonedaEquiv_symm_app_id (SSet.yonedaEquiv f))
          rw [Equiv.symm_apply_apply] at h1
          exact h1.symm
        exact congrArg (q.app (op ⦋0⦌)) h0
      exact hyon.symm.trans (e.symm.trans hproj)
    exact R_ess.prop_of_iso (iso_apex ≪≫ eqToIso (congrArg mk hapex_eq))
      ((mem_fullSubcategory_obj_zero R_ess _).1
        (q₀.app (op ⦋0⦌) (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u + 1}))).2)
  -- 2. By induction on pointed finite spaces, `G(c)(x) ∈ D₀` for all `c ∈ C` and `x ∈ Spt`.
  have hmem : ∀ (x : Spt _⦋0⦌) (c : C _⦋0⦌),
      R_ess (mk ((G ≫ (spectrumObjects D).ι ≫ evalAtVertex x D).app (op ⦋0⦌) c)) := by
    let PropEss : ObjectProperty Spt.HomotopyCategory := fun X =>
      ∀ c : C _⦋0⦌, R_ess (mk ((G ≫ (spectrumObjects D).ι ≫
        evalAtVertex (HomotopyCategory.objEquiv X) D).app (op ⦋0⦌) c))
    have hPropEss_iso : PropEss.IsClosedUnderIsomorphisms := ⟨fun {X Y} iso hX c => by
      induction X using SSet.HomotopyCategory.rec with | mk x =>
      induction Y using SSet.HomotopyCategory.rec with | mk y =>
      obtain ⟨e_arr, he_arr⟩ := exists_edge_of_homotopyCategory_hom iso.hom
      have hEdge : AreHomotopic (SSet.const x : (Δ[1] : SSet.{u + 1}) ⟶ Spt)
          (SSet.yonedaEquiv.symm e_arr.edge) :=
        areHomotopic_const_of_isIso e_arr (he_arr.symm ▸ (inferInstance : IsIso iso.hom))
      have hConst : AreHomotopic (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Spt) (SSet.const y) := by
        have h := hEdge.comp_left (stdSimplex.δ (0 : Fin 2))
        have h0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.const x =
            (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Spt) := SSet.comp_const _ _
        have h1 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e_arr.edge =
            (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Spt) := by
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
          exact e_arr.tgt_eq
        rwa [h0, h1] at h
      have hPre := (PresheafToposCotensors.areHomotopic_pre_app hConst D).comp_right
        (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D)
      rw [pre_app_comp_evalAtVertex, pre_app_comp_evalAtVertex,
        const_app_zero_vertex, const_app_zero_vertex] at hPre
      obtain ⟨hiso⟩ := areHomotopic_iso_app_zero (hPre.comp_left (G ≫ (spectrumObjects D).ι)) c
      exact R_ess.prop_of_iso hiso (hX c)⟩
    have hzero : ∀ x, IsZero Spt x → PropEss (mk x) := by
      intro x hx c
      apply hR_final
      have hred : IsReduced ((functionSpaceVertexEquiv Spt D).symm
          ((G ≫ (spectrumObjects D).ι).app (op ⦋0⦌) c)) :=
        (mem_fullSubcategory_obj_zero _ _).1 (G.app (op ⦋0⦌) c).property.2
      have hval := evalAtVertex_app_functionSpaceVertexEquiv
        ((functionSpaceVertexEquiv Spt D).symm ((G ≫ (spectrumObjects D).ι).app (op ⦋0⦌) c)) x
      rw [Equiv.apply_symm_apply] at hval
      exact hval ▸ hred x hx.2
    have hsphere : ∀ w, IsZeroSphere w → PropEss (mk w) := by
      intro w hw
      obtain ⟨iso⟩ := HigherAlgebra.FiniteSpaces.nonempty_iso_of_isZeroSphere hs0 hw
      refine hPropEss_iso.of_iso iso fun c => ⟨mk c, ⟨Iso.refl _⟩⟩
    have hpull : ∀ σ : Q ⟶ Spt, IsPushoutSquare σ →
        PropEss (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
        PropEss (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))) →
        PropEss (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
        PropEss (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
      intro σ hσ h10 h01 h11 c
      let F : Spt ⟶ D := (functionSpaceVertexEquiv Spt D).symm
        ((G ≫ (spectrumObjects D).ι).app (op ⦋0⦌) c)
      have hF : IsExcisive F :=
        (mem_fullSubcategory_obj_zero _ _).1 (G.app (op ⦋0⦌) c).property.1
      have hval (v : Q _⦋0⦌) : (σ ≫ F).app (op ⦋0⦌) v =
          (G ≫ (spectrumObjects D).ι ≫ evalAtVertex (σ.app (op ⦋0⦌) v) D).app (op ⦋0⦌) c := by
        have hv := evalAtVertex_app_functionSpaceVertexEquiv F (σ.app (op ⦋0⦌) v)
        dsimp only [F] at hv ⊢
        rw [Equiv.apply_symm_apply] at hv
        exact hv.symm
      change R_ess (mk ((G ≫ (spectrumObjects D).ι ≫
        evalAtVertex (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) D).app (op ⦋0⦌) c))
      rw [← hval (squareShapeVertex 0 0)]
      exact hR_pb (σ ≫ F) (hF σ hσ)
        (hval (squareShapeVertex 1 0) ▸ h10 c)
        (hval (squareShapeVertex 0 1) ▸ h01 c)
        (hval (squareShapeVertex 1 1) ▸ h11 c)
    obtain ⟨sC, hsC⟩ := exists_isSuspensionSection hCs.1 hCs.hasCofiber
    have hsusp : ∀ x y sq, IsSuspensionSquare x y sq → PropEss (mk x) → PropEss (mk y) := by
      intro x y sq hsq hx c
      have hhom := areHomotopic_eval_suspension_of_finiteLimits hC hD hG hsC hsq
      obtain ⟨hiso⟩ := areHomotopic_iso_app_zero hhom.symm c
      exact R_ess.prop_of_iso hiso (hx ((suspension sC).app (op ⦋0⦌) c))
    have hpush : StableUnderColimitsOfShape PropEss (Λ[2, 0] : SSet.{u + 1}) :=
      stableUnderPushouts_of_pullbackPushout_and_suspension isPointed_pointedFiniteSpaces
        (((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts _).1
          admitsFiniteColimits_pointedFiniteSpaces).2)
        PropEss hzero hpull hsusp
    intro x
    exact @forall_pointedFiniteSpaces_of_pushouts PropEss hPropEss_iso hzero hsphere hpush (mk x)
  -- 3. Factor `G` as `G₀ ≫ j` through `Sp(D₀) ⟶ Sp(D)` where `j` is fully faithful.
  let : ((ihom Spt).obj (D₀ : SSet.{u + 1})).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (spectrumObjects (D₀ : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    quasicategory_spectrumObjects (D₀ : SSet.{u + 1})
  obtain ⟨G_fun, hG_fun⟩ := exists_lift_ihom_fullSubcategory R_ess (G ≫ (spectrumObjects D).ι)
    fun c x => by
      have hv := evalAtVertex_app_functionSpaceVertexEquiv
        ((functionSpaceVertexEquiv Spt D).symm ((G ≫ (spectrumObjects D).ι).app (op ⦋0⦌) c)) x
      rw [Equiv.apply_symm_apply] at hv
      exact hv.symm ▸ hmem x c
  have hG_sp : Subcomplex.range G_fun ≤ spectrumObjects (D₀ : SSet.{u + 1}) := by
    refine le_inf (range_le_fullSubcategory_of_vertices _ _ fun c => ?_)
      (range_le_fullSubcategory_of_vertices _ _ fun c => ?_)
    · let F₀ := (functionSpaceVertexEquiv Spt (D₀ : SSet.{u + 1})).symm (G_fun.app (op ⦋0⦌) c)
      have hcomp : F₀ ≫ i = (functionSpaceVertexEquiv Spt D).symm ((G ≫ (spectrumObjects D).ι).app (op ⦋0⦌) c) := by
        apply (functionSpaceVertexEquiv Spt D).injective
        rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hG_fun (op ⦋0⦌)) c
      intro σ hσ
      have hpb : IsPullbackSquare (σ ≫ F₀ ≫ i) := by
        rw [hcomp]
        exact (mem_fullSubcategory_obj_zero _ _).1 (G.app (op ⦋0⦌) c).property.1 σ hσ
      exact isPullbackSquare_of_fullyFaithful hi_ff (σ ≫ F₀) (by rwa [Category.assoc])
    · let F₀ := (functionSpaceVertexEquiv Spt (D₀ : SSet.{u + 1})).symm (G_fun.app (op ⦋0⦌) c)
      have hcomp : F₀ ≫ i = (functionSpaceVertexEquiv Spt D).symm ((G ≫ (spectrumObjects D).ι).app (op ⦋0⦌) c) := by
        apply (functionSpaceVertexEquiv Spt D).injective
        rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hG_fun (op ⦋0⦌)) c
      intro a ha
      have hfin : IsFinal D ((F₀ ≫ i).app (op ⦋0⦌) a) := by
        rw [hcomp]
        exact (mem_fullSubcategory_obj_zero _ _).1 (G.app (op ⦋0⦌) c).property.2 a ha
      exact isFinal_of_isFullyFaithful hi_ff hfin
  let G₀ : C ⟶ (spectrumObjects (D₀ : SSet.{u + 1}) : SSet.{u + 1}) :=
    Subcomplex.lift G_fun hG_sp
  have hG₀_ι : G₀ ≫ (spectrumObjects (D₀ : SSet.{u + 1})).ι = G_fun := Subcomplex.lift_ι _ _
  -- Induced functor `j : Sp(D₀) ⟶ Sp(D)` from postcomposition by `i : D₀ ⟶ D`.
  have hj_range : Subcomplex.range
      ((spectrumObjects (D₀ : SSet.{u + 1})).ι ≫ (ihom Spt).map i) ≤ spectrumObjects D := by
    refine le_inf (range_le_fullSubcategory_of_vertices _ _ fun x => ?_)
      (range_le_fullSubcategory_of_vertices _ _ fun x => ?_)
    · let F₀ := (functionSpaceVertexEquiv Spt (D₀ : SSet.{u + 1})).symm x.val
      have hF₀ : IsExcisive F₀ := (mem_fullSubcategory_obj_zero _ _).1 x.2.1
      change IsExcisive ((functionSpaceVertexEquiv Spt D).symm
        (((ihom Spt).map i).app (op ⦋0⦌) x.val))
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Spt (D₀ : SSet.{u + 1})) x.val,
        functionSpaceVertexEquiv_post, Equiv.symm_apply_apply]
      intro σ hσ
      rw [IsPullbackSquare, ← Category.assoc, ← Category.assoc]
      exact hi_lim (Λ[2, 2] : SSet.{u + 1}) (horn22LeftConeIsoSquare.hom ≫ σ ≫ F₀) (hF₀ σ hσ)
    · let F₀ := (functionSpaceVertexEquiv Spt (D₀ : SSet.{u + 1})).symm x.val
      have hF₀ : IsReduced F₀ := (mem_fullSubcategory_obj_zero _ _).1 x.2.2
      change IsReduced ((functionSpaceVertexEquiv Spt D).symm
        (((ihom Spt).map i).app (op ⦋0⦌) x.val))
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Spt (D₀ : SSet.{u + 1})) x.val,
        functionSpaceVertexEquiv_post, Equiv.symm_apply_apply]
      intro a ha
      let K0 : SSet.{u + 1} := (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex)
      have hlim : IsLimitDiagram
          (SSet.const (X := simplicialJoin (Δ[0] : SSet.{u + 1}) K0) (F₀.app (op ⦋0⦌) a)) :=
        (isLimitDiagram_const_iff_isFinal _).2 (hF₀ a ha)
      have hlim' := hi_lim K0 _ hlim
      rw [SSet.const_comp] at hlim'
      exact (isLimitDiagram_const_iff_isFinal _).1 hlim'
  let j : (spectrumObjects (D₀ : SSet.{u + 1}) : SSet.{u + 1}) ⟶ (spectrumObjects D : SSet.{u + 1}) :=
    Subcomplex.lift ((spectrumObjects (D₀ : SSet.{u + 1})).ι ≫ (ihom Spt).map i) hj_range
  have hj_ι : j ≫ (spectrumObjects D).ι =
      (spectrumObjects (D₀ : SSet.{u + 1})).ι ≫ (ihom Spt).map i := Subcomplex.lift_ι _ _
  have hG_fac : G₀ ≫ j = G := by
    apply (cancel_mono (spectrumObjects D).ι).1
    rw [Category.assoc, hj_ι, ← Category.assoc, hG₀_ι, hG_fun]
  have hj_ff : SimplicialMap.IsFullyFaithful j := by
    let P_spD : ObjectProperty ((ihom Spt).obj D).HomotopyCategory := fun X =>
      let F := (functionSpaceVertexEquiv Spt D).symm (HomotopyCategory.objEquiv X)
      IsExcisive F ∧ IsReduced F
    have hspD_eq : spectrumObjects D = fullSubcategory _ P_spD := by
      ext n x; exact forall_and.symm
    have hff_spD : SimplicialMap.IsFullyFaithful (spectrumObjects D).ι := by
      rw [hspD_eq]; exact isFullyFaithful_fullSubcategory_ι P_spD
    let P_spD₀ : ObjectProperty ((ihom Spt).obj (D₀ : SSet.{u + 1})).HomotopyCategory := fun X =>
      let F := (functionSpaceVertexEquiv Spt (D₀ : SSet.{u + 1})).symm (HomotopyCategory.objEquiv X)
      IsExcisive F ∧ IsReduced F
    have hspD₀_eq : spectrumObjects (D₀ : SSet.{u + 1}) = fullSubcategory _ P_spD₀ := by
      ext n x; exact forall_and.symm
    let S_ess : ObjectProperty ((ihom Spt).obj D).HomotopyCategory := fun X =>
      let F := (functionSpaceVertexEquiv Spt D).symm (HomotopyCategory.objEquiv X)
      IsExcisive F ∧ IsReduced F ∧ ∀ k : Spt _⦋0⦌, R_ess (mk (F.app (op ⦋0⦌) k))
    have hS_ess' : ∀ y : ((ihom Spt).obj (D₀ : SSet.{u + 1})) _⦋0⦌,
        P_spD₀ (mk y) ↔ S_ess (mk (((ihom Spt).map i).app (op ⦋0⦌) y)) := by
      intro y
      let F₀ := (functionSpaceVertexEquiv Spt (D₀ : SSet.{u + 1})).symm y
      have hpost : (functionSpaceVertexEquiv Spt D).symm (((ihom Spt).map i).app (op ⦋0⦌) y) =
          F₀ ≫ i := by
        apply (functionSpaceVertexEquiv Spt D).injective
        rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
      change (IsExcisive F₀ ∧ IsReduced F₀) ↔
        (IsExcisive ((functionSpaceVertexEquiv Spt D).symm (((ihom Spt).map i).app (op ⦋0⦌) y)) ∧
         IsReduced ((functionSpaceVertexEquiv Spt D).symm (((ihom Spt).map i).app (op ⦋0⦌) y)) ∧
         ∀ k : Spt _⦋0⦌, R_ess (mk (((functionSpaceVertexEquiv Spt D).symm
           (((ihom Spt).map i).app (op ⦋0⦌) y)).app (op ⦋0⦌) k)))
      rw [hpost]
      constructor
      · rintro ⟨hF₀_ex, hF₀_red⟩
        refine ⟨fun σ hσ => ?_, fun a ha => ?_, fun k =>
          (mem_fullSubcategory_obj_zero R_ess _).1 (F₀.app (op ⦋0⦌) k).2⟩
        · rw [IsPullbackSquare, ← Category.assoc, ← Category.assoc]
          exact hi_lim (Λ[2, 2] : SSet.{u + 1}) (horn22LeftConeIsoSquare.hom ≫ σ ≫ F₀) (hF₀_ex σ hσ)
        · let K0 : SSet.{u + 1} := (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex)
          have hlim' := hi_lim K0 _ ((isLimitDiagram_const_iff_isFinal _).2 (hF₀_red a ha))
          rw [SSet.const_comp] at hlim'
          exact (isLimitDiagram_const_iff_isFinal _).1 hlim'
      · rintro ⟨hFi_ex, hFi_red, _⟩
        refine ⟨fun σ hσ => isPullbackSquare_of_fullyFaithful hi_ff (σ ≫ F₀)
            (by rw [Category.assoc]; exact hFi_ex σ hσ),
          fun a ha => isFinal_of_isFullyFaithful hi_ff (hFi_red a ha)⟩
    let : (fullSubcategory _ P_spD₀ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    let : (fullSubcategory _ S_ess : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    have hjS_range : Subcomplex.range ((fullSubcategory _ P_spD₀).ι ≫ (ihom Spt).map i) ≤
        fullSubcategory _ S_ess :=
      range_le_fullSubcategory_of_vertices S_ess _ fun x =>
        (hS_ess' x.val).1 ((mem_fullSubcategory_obj_zero P_spD₀ _).1 x.2)
    let jS : (fullSubcategory _ P_spD₀ : SSet.{u + 1}) ⟶ (fullSubcategory _ S_ess : SSet.{u + 1}) :=
      Subcomplex.lift ((fullSubcategory _ P_spD₀).ι ≫ (ihom Spt).map i) hjS_range
    have hjS_ι : jS ≫ (fullSubcategory _ S_ess).ι =
        (fullSubcategory _ P_spD₀).ι ≫ (ihom Spt).map i := Subcomplex.lift_ι _ _
    have hjS_iso : IsIso jS :=
      isIso_diagrams_fullSubcategory (fun _ hx => hx.2.2) hS_ess' hjS_ι
    have hjS_ff : SimplicialMap.IsFullyFaithful jS :=
      ((SimplicialMap.isGeometricEquivalence_iff jS).1
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences jS).2
          (SSet.categoricalEquivalences.of_isIso jS))).1
    have hff_comp : SimplicialMap.IsFullyFaithful
        ((spectrumObjects (D₀ : SSet.{u + 1})).ι ≫ (ihom Spt).map i) := by
      have hff' : SimplicialMap.IsFullyFaithful ((fullSubcategory _ P_spD₀).ι ≫ (ihom Spt).map i) :=
        hjS_ι ▸ hjS_ff.comp (isFullyFaithful_fullSubcategory_ι S_ess)
      rwa [hspD₀_eq]
    exact SimplicialMap.IsFullyFaithful.of_comp (g := (spectrumObjects D).ι)
      (hj_ι ▸ hff_comp) hff_spD
  -- 4. Since `D₀` is stable, `Ω∞_{D₀} : Sp(D₀) ⟶ D₀` is a categorical equivalence (hence fully faithful),
  --    and `G₀ ≫ Ω∞_{D₀} = e` is an equivalence (hence fully faithful), so `G₀` and `G = G₀ ≫ j` are!
  have hD₀_lim : ∀ (J : SSet.{u + 1}) [J.Finite] (p : J ⟶ (D₀ : SSet.{u + 1})),
      ∃ q : simplicialLeftCone J ⟶ (D₀ : SSet.{u + 1}),
        simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q := fun J _ p => by
    obtain ⟨c, hc⟩ := hD₀_stab.exists_isInfinityLimit p
    exact ⟨(simplicialOvercategoryVertexEquiv p c).1,
      (simplicialOvercategoryVertexEquiv p c).2,
      (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩
  have hΩD₀_eq : SimplicialMap.IsCategoricalEquivalence
      (omegaInfinity (D₀ : SSet.{u + 1}) ⟨s0, hs0⟩) :=
    (isStableQuasicategory_iff_isCategoricalEquivalence_omegaInfinity
      (D₀ : SSet.{u + 1}) hD₀_lim ⟨s0, hs0⟩).1
      (isStable_iff_isStableQuasicategory.1 hD₀_stab)
  have hΩD₀_ff : SimplicialMap.IsFullyFaithful (omegaInfinity (D₀ : SSet.{u + 1}) ⟨s0, hs0⟩) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1 hΩD₀_eq).1
  have hG₀Ω : G₀ ≫ omegaInfinity (D₀ : SSet.{u + 1}) ⟨s0, hs0⟩ = e := by
    apply (cancel_mono i).1
    calc (G₀ ≫ omegaInfinity (D₀ : SSet.{u + 1}) ⟨s0, hs0⟩) ≫ i
        = G₀ ≫ (spectrumObjects (D₀ : SSet.{u + 1})).ι ≫
            (evalAtVertex s0 (D₀ : SSet.{u + 1}) ≫ i) := by
          simp only [omegaInfinity, Category.assoc]
      _ = G₀ ≫ (spectrumObjects (D₀ : SSet.{u + 1})).ι ≫
            (ihom Spt).map i ≫ evalAtVertex s0 D := by
          rw [ihom_map_comp_evalAtVertex]
      _ = G₀ ≫ ((spectrumObjects (D₀ : SSet.{u + 1})).ι ≫ (ihom Spt).map i) ≫
            evalAtVertex s0 D := by
          simp only [Category.assoc]
      _ = G₀ ≫ (j ≫ (spectrumObjects D).ι) ≫ evalAtVertex s0 D := by
          rw [hj_ι]
      _ = (G₀ ≫ j) ≫ (spectrumObjects D).ι ≫ evalAtVertex s0 D := by
          simp only [Category.assoc]
      _ = e ≫ i := by
          rw [hG_fac, hei]
  have he_ff : SimplicialMap.IsFullyFaithful e :=
    SimplicialMap.IsFullyFaithful.of_comp (hei.symm ▸ hg) hi_ff
  have hG₀_ff : SimplicialMap.IsFullyFaithful G₀ :=
    SimplicialMap.IsFullyFaithful.of_comp (hG₀Ω.symm ▸ he_ff) hΩD₀_ff
  rw [← hG_fac]
  exact hG₀_ff.comp hj_ff

end

end HigherAlgebra.Spectra
