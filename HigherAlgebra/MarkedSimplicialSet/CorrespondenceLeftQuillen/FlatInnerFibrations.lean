module

public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.Pushforward
public import HigherAlgebra.Fibrations.InnerHornPreimages
public import LeanFormalizations.Quasicategories.LeftRightFibrations
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Flat inner fibrations, sieve/cosieve base change, and pushforward along monomorphisms

This module collects the foundational facts about flat inner fibrations (HA B.3.1, B.3.8–B.3.12),
base change of left and inner anodyne maps along sieves and cosieves, and basic properties of
`ssetPushforward` on trivial Kan fibrations and monomorphisms.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory SSet Opposite
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen

noncomputable section

/-- A map `f : X ⟶ S` is flat over a 2-simplex `σ : Δ[2] ⟶ S` if the induced map
`X ×_S Λ[2, 1] ⟶ X ×_S Δ[2]` is a categorical equivalence. -/
def IsFlatOverTriangle {X S : SSet.{u}} (f : X ⟶ S) (σ : (Δ[2] : SSet.{u}) ⟶ S) : Prop :=
  let i : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2] := (horn 2 (1 : Fin 3)).ι
  SSet.categoricalEquivalences (pullback.lift (f := f) (g := σ) (pullback.fst f (i ≫ σ))
    (pullback.snd f (i ≫ σ) ≫ i) (by rw [Category.assoc, pullback.condition]))

/-- A map `f : X ⟶ S` is flat if it is flat over every 2-simplex of `S`.
This is definitionally equal to the `flat` predicate in `HASpec.markedCorrespondenceLeftQuillen`. -/
def IsFlat {X S : SSet.{u}} (f : X ⟶ S) : Prop :=
  ∀ σ : (Δ[2] : SSet.{u}) ⟶ S, IsFlatOverTriangle f σ

/-- Equivalent characterization of flatness over `σ` via pulling back `pullback.snd f σ` along
`Λ[2, 1] ↪ Δ[2]`. -/
theorem isFlatOverTriangle_iff_pullback_fst {X S : SSet.{u}} (f : X ⟶ S)
    (σ : (Δ[2] : SSet.{u}) ⟶ S) :
    IsFlatOverTriangle f σ ↔
      SSet.categoricalEquivalences (pullback.fst (pullback.snd f σ) (horn 2 (1 : Fin 3)).ι) := by
  let i : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2] := (horn 2 (1 : Fin 3)).ι
  let l := pullback.lift (f := f) (g := σ) (pullback.fst f (i ≫ σ))
    (pullback.snd f (i ≫ σ) ≫ i) (by rw [Category.assoc, pullback.condition])
  have hsq : IsPullback l (pullback.snd f (i ≫ σ)) (pullback.snd f σ) i := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f σ)
    simpa only [l, pullback.lift_fst] using IsPullback.of_hasPullback f (i ≫ σ)
  have hfac : hsq.isoPullback.inv ≫ l = pullback.fst (pullback.snd f σ) i :=
    hsq.isoPullback_inv_fst
  change SSet.categoricalEquivalences l ↔ SSet.categoricalEquivalences (pullback.fst (pullback.snd f σ) i)
  rw [← hfac]
  exact (MorphismProperty.cancel_left_of_respectsIso SSet.categoricalEquivalences
    hsq.isoPullback.inv l).symm

/-- For `p : X ⟶ Δ[2]`, flatness over `𝟙 Δ[2]` is equivalent to `pullback.fst p Λ[2, 1].ι` being
a categorical equivalence. -/
theorem isFlatOverTriangle_id_iff_pullback_fst {X : SSet.{u}} (p : X ⟶ Δ[2]) :
    IsFlatOverTriangle p (𝟙 Δ[2]) ↔
      SSet.categoricalEquivalences (pullback.fst p (horn 2 (1 : Fin 3)).ι) := by
  let i : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2] := (horn 2 (1 : Fin 3)).ι
  let l := pullback.lift (f := p) (g := 𝟙 Δ[2]) (pullback.fst p (i ≫ 𝟙 Δ[2]))
    (pullback.snd p (i ≫ 𝟙 Δ[2]) ≫ i) (by rw [Category.assoc, pullback.condition])
  let e₁ : pullback p (i ≫ 𝟙 Δ[2]) ≅ pullback p i :=
    pullback.congrHom rfl (Category.comp_id i)
  let e₂ : pullback p (𝟙 Δ[2]) ≅ X :=
    (IsPullback.of_hasPullback p (𝟙 Δ[2])).isoIsPullback _ _
      (IsPullback.of_id_fst (f := p))
  have hcomm : e₁.inv ≫ l ≫ e₂.hom = pullback.fst p i := by
    have h2 : e₂.hom = pullback.fst p (𝟙 Δ[2]) := by
      simpa [e₂] using IsPullback.isoIsPullback_hom_fst _ _
        (IsPullback.of_hasPullback p (𝟙 Δ[2])) (IsPullback.of_id_fst (f := p))
    rw [h2, ← Category.assoc]
    simp only [l, e₁, pullback.congrHom]
    simp
  change SSet.categoricalEquivalences l ↔ SSet.categoricalEquivalences (pullback.fst p i)
  rw [← hcomm, MorphismProperty.cancel_left_of_respectsIso SSet.categoricalEquivalences,
    MorphismProperty.cancel_right_of_respectsIso SSet.categoricalEquivalences]

/-- Flatness over `σ` is invariant under passing to a pullback square. -/
theorem isFlatOverTriangle_of_isPullback {X' X S' S : SSet.{u}}
    {a : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}
    (sq : IsPullback a p' p b) (σ : (Δ[2] : SSet.{u}) ⟶ S')
    (h : IsFlatOverTriangle p (σ ≫ b)) :
    IsFlatOverTriangle p' σ := by
  let i : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2] := (horn 2 (1 : Fin 3)).ι
  have sq₁ : IsPullback (pullback.fst p' σ ≫ a) (pullback.snd p' σ) p (σ ≫ b) :=
    (IsPullback.of_hasPullback p' σ).paste_horiz sq
  have sq₂ : IsPullback (pullback.fst p' (i ≫ σ) ≫ a) (pullback.snd p' (i ≫ σ)) p ((i ≫ σ) ≫ b) :=
    (IsPullback.of_hasPullback p' (i ≫ σ)).paste_horiz sq
  let e₁ : pullback p' σ ≅ pullback p (σ ≫ b) := sq₁.isoPullback
  let e₂ : pullback p' (i ≫ σ) ≅ pullback p (i ≫ σ ≫ b) :=
    sq₂.isoPullback ≪≫ pullback.congrHom rfl (Category.assoc i σ b)
  let l' := pullback.lift (f := p') (g := σ) (pullback.fst p' (i ≫ σ))
    (pullback.snd p' (i ≫ σ) ≫ i) (by rw [Category.assoc, pullback.condition])
  let l := pullback.lift (f := p) (g := σ ≫ b) (pullback.fst p (i ≫ σ ≫ b))
    (pullback.snd p (i ≫ σ ≫ b) ≫ i) (by rw [Category.assoc, pullback.condition])
  have hcomm : l' ≫ e₁.hom = e₂.hom ≫ l := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← Category.assoc,
        pullback.lift_fst, Category.assoc, pullback.lift_fst]
      simp [e₂, pullback.congrHom]
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd,
        Category.assoc, pullback.lift_snd]
      simp [e₂, pullback.congrHom]
  change SSet.categoricalEquivalences l'
  change SSet.categoricalEquivalences l at h
  rw [← MorphismProperty.cancel_right_of_respectsIso SSet.categoricalEquivalences l' e₁.hom,
    hcomm, MorphismProperty.cancel_left_of_respectsIso SSet.categoricalEquivalences]
  exact h

/-- Flatness is stable under base change along any pullback square. -/
theorem IsFlat.of_isPullback {X' X S' S : SSet.{u}}
    {a : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}
    (sq : IsPullback a p' p b) (hp : IsFlat p) :
    IsFlat p' :=
  fun σ ↦ isFlatOverTriangle_of_isPullback sq σ (hp (σ ≫ b))

/-- Opposite of `horn 2 1` is isomorphic to `horn 2 1` compatibly with `stdSimplex.opIso ⦋2⦌`. -/
private def hornTwoOneOpIso :
    (horn.{u} 2 (1 : Fin 3) : SSet.{u}).op ≅ (horn.{u} 2 (1 : Fin 3) : SSet.{u}) := by
  have hrev_ne_one : ∀ l : Fin 3, l ≠ 1 → l.rev ≠ 1 := by
    intro l hl h
    apply hl
    rw [← Fin.rev_rev l, h]
    rfl
  have hrev_iff : ∀ (m : ℕ) (s : (Δ[2] : SSet.{u}) _⦋m⦌),
      SSet.opObjEquiv ((stdSimplex.opIso.{u} ⦋2⦌).inv.app (op ⦋m⦌) s) ∈
          (horn.{u} 2 (1 : Fin 3)).obj (op ⦋m⦌) ↔
        s ∈ (horn.{u} 2 (1 : Fin 3)).obj (op ⦋m⦌) := by
    intro m s
    rw [mem_horn_iff_notMem_range, mem_horn_iff_notMem_range]
    constructor
    · rintro ⟨l, hl, hlr⟩
      refine ⟨l.rev, hrev_ne_one l hl, ?_⟩
      rintro ⟨k, hk⟩
      apply hlr
      refine ⟨k.rev, ?_⟩
      have hval : (SSet.opObjEquiv ((stdSimplex.opIso.{u} ⦋2⦌).inv.app (op ⦋m⦌) s)) k.rev =
          (s k.rev.rev).rev := by
        rw [stdSimplex.opIso_inv_app_hom_apply]
        rfl
      rw [hval, Fin.rev_rev, hk, Fin.rev_rev]
    · rintro ⟨l, hl, hlr⟩
      refine ⟨l.rev, hrev_ne_one l hl, ?_⟩
      rintro ⟨k, hk⟩
      apply hlr
      refine ⟨k.rev, ?_⟩
      have hval : (SSet.opObjEquiv ((stdSimplex.opIso.{u} ⦋2⦌).inv.app (op ⦋m⦌) s)) k =
          (s k.rev).rev := by
        rw [stdSimplex.opIso_inv_app_hom_apply]
        rfl
      rw [hval] at hk
      exact Fin.rev_injective hk
  have hhom_mem : ∀ (n : SimplexCategoryᵒᵖ)
      (x : ((horn.{u} 2 (1 : Fin 3) : SSet.{u}).op).obj n),
      (stdSimplex.opIso ⦋2⦌).hom.app n
        ((SSet.opFunctor.map (horn.{u} 2 (1 : Fin 3)).ι).app n x) ∈
        (horn.{u} 2 (1 : Fin 3)).obj n := by
    rintro ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ m =>
    rw [← hrev_iff m]
    have hinv : (stdSimplex.opIso.{u} ⦋2⦌).inv.app (op ⦋m⦌)
        ((stdSimplex.opIso.{u} ⦋2⦌).hom.app (op ⦋m⦌)
          ((SSet.opFunctor.map (horn.{u} 2 (1 : Fin 3)).ι).app (op ⦋m⦌) x)) =
        (SSet.opFunctor.map (horn.{u} 2 (1 : Fin 3)).ι).app (op ⦋m⦌) x :=
      ConcreteCategory.congr_hom (congr_app (stdSimplex.opIso.{u} ⦋2⦌).hom_inv_id (op ⦋m⦌)) _
    rw [hinv]
    exact (SSet.opObjEquiv x).2
  have hinv_mem : ∀ (n : SimplexCategoryᵒᵖ) (x : (horn.{u} 2 (1 : Fin 3) : SSet.{u}).obj n),
      SSet.opObjEquiv ((stdSimplex.opIso ⦋2⦌).inv.app n x.1) ∈
        (horn.{u} 2 (1 : Fin 3)).obj n := by
    rintro ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ m =>
    exact (hrev_iff m x.1).2 x.2
  let homMap : (horn.{u} 2 (1 : Fin 3) : SSet.{u}).op ⟶ (horn.{u} 2 (1 : Fin 3) : SSet.{u}) :=
    (horn 2 (1 : Fin 3)).lift (SSet.opFunctor.map (horn 2 (1 : Fin 3)).ι ≫
      (stdSimplex.opIso ⦋2⦌).hom) (by rintro n _ ⟨x, rfl⟩; exact hhom_mem n x)
  let invMap : (horn.{u} 2 (1 : Fin 3) : SSet.{u}) ⟶ (horn.{u} 2 (1 : Fin 3) : SSet.{u}).op :=
    { app := fun n ↦ TypeCat.ofHom fun x ↦
        SSet.opObjEquiv.symm ⟨SSet.opObjEquiv ((stdSimplex.opIso ⦋2⦌).inv.app n x.1), hinv_mem n x⟩
      naturality := fun n m f ↦ by
        ext x
        apply SSet.opObjEquiv.injective
        apply Subtype.ext
        have hnat := sset_nat_apply (stdSimplex.opIso ⦋2⦌).inv f x.1
        exact congrArg SSet.opObjEquiv hnat }
  have hinv_ι : invMap ≫ SSet.opFunctor.map (horn.{u} 2 (1 : Fin 3)).ι =
      (horn.{u} 2 (1 : Fin 3)).ι ≫ (stdSimplex.opIso ⦋2⦌).inv := by
    ext n x
    apply SSet.opObjEquiv.injective
    change SSet.opObjEquiv ((stdSimplex.opIso ⦋2⦌).inv.app n x.1) = _
    rfl
  have hhom_ι : homMap ≫ (horn.{u} 2 (1 : Fin 3)).ι =
      SSet.opFunctor.map (horn.{u} 2 (1 : Fin 3)).ι ≫ (stdSimplex.opIso ⦋2⦌).hom :=
    Subcomplex.lift_ι _ _
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have : Mono (SSet.opFunctor.map (horn.{u} 2 (1 : Fin 3)).ι) := inferInstance
  refine
    { hom := homMap
      inv := invMap
      hom_inv_id := (cancel_mono (SSet.opFunctor.map (horn.{u} 2 (1 : Fin 3)).ι)).1 (by
        rw [Category.assoc, hinv_ι, ← Category.assoc, hhom_ι, Category.assoc,
          Iso.hom_inv_id, Category.comp_id, Category.id_comp])
      inv_hom_id := (cancel_mono (horn.{u} 2 (1 : Fin 3)).ι).1 (by
        rw [Category.assoc, hhom_ι, ← Category.assoc, hinv_ι, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, Category.id_comp]) }

private theorem hornTwoOneOpIso_hom_ι :
    hornTwoOneOpIso.{u}.hom ≫ (horn 2 (1 : Fin 3)).ι =
      SSet.opFunctor.map (horn 2 (1 : Fin 3)).ι ≫ (stdSimplex.opIso ⦋2⦌).hom := by
  dsimp only [hornTwoOneOpIso]
  exact Subcomplex.lift_ι _ _

/-- Flatness over `𝟙 Δ[2]` is invariant under passing to opposite simplicial sets. -/
theorem isFlatOverTriangle_id_op_iff {X : SSet.{u}} (p : X ⟶ Δ[2]) :
    IsFlatOverTriangle (SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋2⦌).hom) (𝟙 Δ[2]) ↔
      IsFlatOverTriangle p (𝟙 Δ[2]) := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  rw [isFlatOverTriangle_id_iff_pullback_fst, isFlatOverTriangle_id_iff_pullback_fst]
  have sq₁ : IsPullback (SSet.opFunctor.map (pullback.fst p (horn 2 (1 : Fin 3)).ι))
      (SSet.opFunctor.map (pullback.snd p (horn 2 (1 : Fin 3)).ι))
      (SSet.opFunctor.map p) (SSet.opFunctor.map (horn 2 (1 : Fin 3)).ι) :=
    (IsPullback.of_hasPullback p (horn 2 (1 : Fin 3)).ι).map SSet.opFunctor
  have sq₂ : IsPullback (SSet.opFunctor.map (pullback.fst p (horn 2 (1 : Fin 3)).ι))
      (SSet.opFunctor.map (pullback.snd p (horn 2 (1 : Fin 3)).ι) ≫ hornTwoOneOpIso.hom)
      (SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋2⦌).hom) (horn 2 (1 : Fin 3)).ι := by
    refine IsPullback.of_iso sq₁ (Iso.refl _) (Iso.refl _) hornTwoOneOpIso (stdSimplex.opIso ⦋2⦌)
      (by simp) (by simp) (by simp) ?_
    exact hornTwoOneOpIso_hom_ι.symm
  rw [← sq₂.isoPullback_inv_fst, MorphismProperty.cancel_left_of_respectsIso SSet.categoricalEquivalences]
  exact SSet.categoricalEquivalences_op_iff _

/-- Flatness is preserved by `SSet.opFunctor`. -/
theorem IsFlat.op {X S : SSet.{u}} {f : X ⟶ S} (hf : IsFlat f) :
    IsFlat (SSet.opFunctor.map f) := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  intro σ
  let ff := SSet.opEquivalence.{u}.fullyFaithfulFunctor
  let σ₀ : (Δ[2] : SSet.{u}) ⟶ S := ff.preimage ((stdSimplex.opIso ⦋2⦌).hom ≫ σ)
  have hσ₀ : SSet.opFunctor.map σ₀ = (stdSimplex.opIso ⦋2⦌).hom ≫ σ := ff.map_preimage _
  have hbase : IsFlatOverTriangle (pullback.snd f σ₀) (𝟙 Δ[2]) :=
    isFlatOverTriangle_of_isPullback (IsPullback.of_hasPullback f σ₀) (𝟙 Δ[2])
      (by rw [Category.id_comp]; exact hf σ₀)
  have hop := (isFlatOverTriangle_id_op_iff (pullback.snd f σ₀)).2 hbase
  have sqop : IsPullback (SSet.opFunctor.map (pullback.fst f σ₀))
      (SSet.opFunctor.map (pullback.snd f σ₀) ≫ (stdSimplex.opIso ⦋2⦌).hom)
      (SSet.opFunctor.map f) σ := by
    refine IsPullback.of_iso ((IsPullback.of_hasPullback f σ₀).map SSet.opFunctor)
      (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋2⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) ?_
    simp [hσ₀]
  rw [isFlatOverTriangle_iff_pullback_fst]
  rw [isFlatOverTriangle_id_iff_pullback_fst] at hop
  let e : pullback (SSet.opFunctor.map f) σ ≅ (pullback f σ₀).op := sqop.isoPullback.symm
  have sqp : IsPullback (pullback.fst (pullback.snd (SSet.opFunctor.map f) σ) (horn 2 (1 : Fin 3)).ι ≫ e.hom)
      (pullback.snd (pullback.snd (SSet.opFunctor.map f) σ) (horn 2 (1 : Fin 3)).ι)
      (SSet.opFunctor.map (pullback.snd f σ₀) ≫ (stdSimplex.opIso ⦋2⦌).hom)
      (horn 2 (1 : Fin 3)).ι := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback
        (pullback.snd (SSet.opFunctor.map f) σ) (horn 2 (1 : Fin 3)).ι)
      (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
    dsimp only [e]
    rw [Iso.refl_hom, Category.comp_id]
    exact (IsPullback.isoPullback_inv_snd sqop).symm
  rw [← MorphismProperty.cancel_right_of_respectsIso SSet.categoricalEquivalences _ e.hom,
    ← sqp.isoPullback_hom_fst, MorphismProperty.cancel_left_of_respectsIso SSet.categoricalEquivalences]
  exact hop

/-- A degenerate 2-simplex `σ : Δ[2] ⟶ S` factors through `stdSimplex.σ 0` or `stdSimplex.σ 1`. -/
private theorem degenerate_two_factors {S : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ S)
    (hσ : SSet.yonedaEquiv σ ∈ S.degenerate 2) :
    (∃ e : (Δ[1] : SSet.{u}) ⟶ S, σ = stdSimplex.σ (0 : Fin 2) ≫ e) ∨
      (∃ e : (Δ[1] : SSet.{u}) ⟶ S, σ = stdSimplex.σ (1 : Fin 2) ≫ e) := by
  rw [SSet.mem_degenerate_iff] at hσ
  obtain ⟨m, hm, f, _, x, hx⟩ := hσ
  have hm_le : m ≤ 1 := Nat.lt_succ_iff.mp hm
  have hle : f.toOrderHom 0 ≤ f.toOrderHom 1 ∧ f.toOrderHom 1 ≤ f.toOrderHom 2 :=
    ⟨f.toOrderHom.monotone (by decide), f.toOrderHom.monotone (by decide)⟩
  have hcases : f.toOrderHom 0 = f.toOrderHom 1 ∨ f.toOrderHom 1 = f.toOrderHom 2 := by
    have h0 : (f.toOrderHom 0).val < m + 1 := (f.toOrderHom 0).isLt
    have h1 : (f.toOrderHom 1).val < m + 1 := (f.toOrderHom 1).isLt
    have h2 : (f.toOrderHom 2).val < m + 1 := (f.toOrderHom 2).isLt
    have h01 : (f.toOrderHom 0).val ≤ (f.toOrderHom 1).val := hle.1
    have h12 : (f.toOrderHom 1).val ≤ (f.toOrderHom 2).val := hle.2
    by_cases h : (f.toOrderHom 0).val = (f.toOrderHom 1).val
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by omega))
  rcases hcases with h01 | h12
  · left
    let β : ⦋1⦌ ⟶ ⦋m⦌ := SimplexCategory.δ (0 : Fin 3) ≫ f
    refine ⟨stdSimplex.map β ≫ SSet.yonedaEquiv.symm x, ?_⟩
    apply SSet.yonedaEquiv.injective
    have hfac : SimplexCategory.σ (0 : Fin 2) ≫ β = f := by
      ext i : 3
      fin_cases i
      · exact h01.symm
      · rfl
      · rfl
    change SSet.yonedaEquiv σ = SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.σ 0 ≫ β) ≫
      SSet.yonedaEquiv.symm x)
    rw [hfac, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact hx.symm
  · right
    let β : ⦋1⦌ ⟶ ⦋m⦌ := SimplexCategory.δ (2 : Fin 3) ≫ f
    refine ⟨stdSimplex.map β ≫ SSet.yonedaEquiv.symm x, ?_⟩
    apply SSet.yonedaEquiv.injective
    have hfac : SimplexCategory.σ (1 : Fin 2) ≫ β = f := by
      ext i : 3
      fin_cases i
      · rfl
      · rfl
      · exact h12
    change SSet.yonedaEquiv σ = SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.σ 1 ≫ β) ≫
      SSet.yonedaEquiv.symm x)
    rw [hfac, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact hx.symm

/-- Any inner fibration is flat over every 2-simplex factoring through `stdSimplex.σ 0`. -/
private theorem isFlatOverTriangle_of_comp_σ_zero {X S : SSet.{u}} (f : X ⟶ S)
    [InnerFibration f] (e : (Δ[1] : SSet.{u}) ⟶ S) :
    IsFlatOverTriangle f (stdSimplex.σ (0 : Fin 2) ≫ e) := by
  let r : pullback f e ⟶ Δ[1] := pullback.snd f e
  have : InnerFibration r :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback f e) (SSet.mem_innerFibrations f)⟩
  suffices hred : IsFlatOverTriangle r (stdSimplex.σ (0 : Fin 2)) by
    let σ := stdSimplex.σ (0 : Fin 2) ≫ e
    have sqe : IsPullback (pullback.fst f e) r f e := IsPullback.of_hasPullback f e
    have hpb : IsFlatOverTriangle (pullback.snd r (stdSimplex.σ (0 : Fin 2))) (𝟙 Δ[2]) :=
      isFlatOverTriangle_of_isPullback (IsPullback.of_hasPullback r (stdSimplex.σ (0 : Fin 2)))
        (𝟙 Δ[2]) (by rw [Category.id_comp]; exact hred)
    have sqcomp : IsPullback (pullback.fst r (stdSimplex.σ (0 : Fin 2)) ≫ pullback.fst f e)
        (pullback.snd r (stdSimplex.σ (0 : Fin 2))) f σ :=
      (IsPullback.of_hasPullback r (stdSimplex.σ (0 : Fin 2))).paste_horiz sqe
    let eiso : pullback f σ ≅ pullback r (stdSimplex.σ (0 : Fin 2)) := sqcomp.isoPullback.symm
    have sqiso : IsPullback eiso.hom (pullback.snd f σ) (pullback.snd r (stdSimplex.σ (0 : Fin 2))) (𝟙 Δ[2]) := by
      refine IsPullback.of_iso (IsPullback.of_id_fst (f := pullback.snd f σ))
        (Iso.refl _) eiso (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
      dsimp only [eiso]
      rw [Iso.refl_hom, Category.comp_id]
      exact (IsPullback.isoPullback_inv_snd sqcomp).symm
    rw [isFlatOverTriangle_iff_pullback_fst]
    exact (isFlatOverTriangle_id_iff_pullback_fst _).1
      (isFlatOverTriangle_of_isPullback sqiso (𝟙 Δ[2]) (by rw [Category.id_comp]; exact hpb))
  rw [isFlatOverTriangle_iff_pullback_fst]
  let q := pullback.snd r (stdSimplex.σ (0 : Fin 2))
  have : InnerFibration q :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback r (stdSimplex.σ (0 : Fin 2)))
      (SSet.mem_innerFibrations r)⟩
  refine HigherAlgebra.Fibrations.categoricalEquivalences_pullback_fst_horn q (1 : Fin 3) (0 : Fin 3)
    rfl (by decide) ?_
  intro x hx
  let x₀ : (pullback f e) _⦋0⦌ := (pullback.fst r (stdSimplex.σ (0 : Fin 2))).app (op ⦋0⦌) x
  have hcond : r.app (op ⦋0⦌) x₀ =
      (stdSimplex.σ (0 : Fin 2)).app (op ⦋0⦌) (q.app (op ⦋0⦌) x) :=
    ConcreteCategory.congr_hom
      (congr_app (pullback.condition (f := r) (g := stdSimplex.σ (0 : Fin 2))) (op ⦋0⦌)) x
  have hq0 : q.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0 := by
    rw [← hx, Equiv.symm_apply_apply]
  have hrx₀ : SSet.const x₀ ≫ r = stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) := by
    apply SSet.yonedaEquiv.injective
    have hδσ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext; intro k; fin_cases k <;> rfl
    rw [hδσ, SSet.const_comp]
    congr 1
    rw [hcond, hq0]
    rfl
  let edge : (Δ[1] : SSet.{u}) ⟶ pullback r (stdSimplex.σ (0 : Fin 2)) :=
    pullback.lift (SSet.const x₀) (stdSimplex.δ (2 : Fin 3)) hrx₀
  refine ⟨edge, ?_, ?_, ?_⟩
  · refine HigherToposTheory.isCocartesianEdge_of_isPullback
      (IsPullback.of_hasPullback r (stdSimplex.σ (0 : Fin 2))) edge ?_
    rw [pullback.lift_fst]
    exact (HigherToposTheory.isCocartesianEdge_iff_shared r _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const r x₀)
  · have hv : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        edge = SSet.const x := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, SSet.comp_const, SSet.const_comp]
      · rw [Category.assoc, pullback.lift_snd, SSet.const_comp, SSet.const_comp]
        change SSet.const _ = SSet.const (q.app (op ⦋0⦌) x)
        rw [hq0]
        congr 1
    have h := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ pullback r (stdSimplex.σ (0 : Fin 2)) ↦
      u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hv
    simpa [SSet.const_app] using h
  · have hqedge : edge ≫ q = stdSimplex.δ (2 : Fin 3) := pullback.lift_snd _ _ _
    have h := ConcreteCategory.congr_hom (congr_app hqedge (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
    change stdSimplex.obj₀Equiv ((edge ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = 1
    rw [h]
    rfl

/-- Any inner fibration is flat over every degenerate 2-simplex. -/
theorem IsFlatOverTriangle.of_degenerate {X S : SSet.{u}} (f : X ⟶ S) [InnerFibration f]
    (σ : (Δ[2] : SSet.{u}) ⟶ S) (hσ : SSet.yonedaEquiv σ ∈ S.degenerate 2) :
    IsFlatOverTriangle f σ := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  rcases degenerate_two_factors σ hσ with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact isFlatOverTriangle_of_comp_σ_zero f e
  · have hop_inner : InnerFibration (SSet.opFunctor.map f) :=
      ⟨(LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations f).1
        (SSet.mem_innerFibrations f)⟩
    let e_op : (Δ[1] : SSet.{u}) ⟶ S.op := (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e
    have hσ_op : (stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map (stdSimplex.σ (1 : Fin 2) ≫ e) =
        stdSimplex.σ (0 : Fin 2) ≫ e_op := by
      dsimp only [e_op]
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [Iso.eq_comp_inv]
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext; intro k; fin_cases k <;> rfl
    have hflat_op : IsFlatOverTriangle (SSet.opFunctor.map f) (stdSimplex.σ (0 : Fin 2) ≫ e_op) :=
      isFlatOverTriangle_of_comp_σ_zero (SSet.opFunctor.map f) e_op
    rw [← hσ_op] at hflat_op
    have hpb_op : IsFlatOverTriangle (SSet.opFunctor.map (pullback.snd f (stdSimplex.σ 1 ≫ e)) ≫
        (stdSimplex.opIso ⦋2⦌).hom) (𝟙 Δ[2]) := by
      have sqop : IsPullback (SSet.opFunctor.map (pullback.fst f (stdSimplex.σ 1 ≫ e)))
          (SSet.opFunctor.map (pullback.snd f (stdSimplex.σ 1 ≫ e)) ≫ (stdSimplex.opIso ⦋2⦌).hom)
          (SSet.opFunctor.map f) ((stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map (stdSimplex.σ 1 ≫ e)) := by
        refine IsPullback.of_iso
          ((IsPullback.of_hasPullback f (stdSimplex.σ (1 : Fin 2) ≫ e)).map SSet.opFunctor)
          (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋2⦌) (Iso.refl _)
          (by simp) (by simp) (by simp) (by simp)
      exact isFlatOverTriangle_of_isPullback sqop (𝟙 Δ[2]) (by rw [Category.id_comp]; exact hflat_op)
    have hpb := (isFlatOverTriangle_id_op_iff (pullback.snd f (stdSimplex.σ 1 ≫ e))).1 hpb_op
    rw [isFlatOverTriangle_iff_pullback_fst]
    exact (isFlatOverTriangle_id_iff_pullback_fst _).1 hpb

/-- An inner fibration `p : X ⟶ Δ[2]` is flat if and only if it is flat over `𝟙 Δ[2]`. -/
theorem isFlat_stdSimplex_two_iff {X : SSet.{u}} (p : X ⟶ Δ[2]) [InnerFibration p] :
    IsFlat p ↔ IsFlatOverTriangle p (𝟙 Δ[2]) := by
  refine ⟨fun h ↦ h (𝟙 Δ[2]), fun h σ ↦ ?_⟩
  let f : ⦋2⦌ ⟶ ⦋2⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv σ)
  by_cases hid : f = 𝟙 ⦋2⦌
  · have hσ : σ = 𝟙 Δ[2] := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.objEquiv.injective
      exact hid
    rw [hσ]
    exact h
  · apply IsFlatOverTriangle.of_degenerate p σ
    rw [SSet.mem_degenerate_iff]
    have hnot : ¬ (f.toOrderHom 0 < f.toOrderHom 1 ∧ f.toOrderHom 1 < f.toOrderHom 2) := by
      rintro ⟨h01, h12⟩
      apply hid
      ext i : 3
      have h01' : (f.toOrderHom 0).val < (f.toOrderHom 1).val := h01
      have h12' : (f.toOrderHom 1).val < (f.toOrderHom 2).val := h12
      have h2lt : (f.toOrderHom 2).val < 3 := (f.toOrderHom 2).isLt
      have h0 : (f.toOrderHom 0).val = 0 := by omega
      have h1 : (f.toOrderHom 1).val = 1 := by omega
      have h2 : (f.toOrderHom 2).val = 2 := by omega
      fin_cases i
      · exact Fin.ext h0
      · exact Fin.ext h1
      · exact Fin.ext h2
    have h01_le := f.toOrderHom.monotone (show (0 : Fin 3) ≤ 1 by decide)
    have h12_le := f.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
    by_cases heq01 : f.toOrderHom 0 = f.toOrderHom 1
    · refine ⟨1, by decide, SimplexCategory.σ (0 : Fin 2), inferInstance,
        stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3) ≫ f), ?_⟩
      apply stdSimplex.objEquiv.injective
      ext i : 3
      fin_cases i
      · exact heq01.symm
      · rfl
      · rfl
    · have heq12 : f.toOrderHom 1 = f.toOrderHom 2 := by
        have hlt01 : f.toOrderHom 0 < f.toOrderHom 1 := lt_of_le_of_ne h01_le heq01
        have hnot12 : ¬ f.toOrderHom 1 < f.toOrderHom 2 := fun h12 ↦ hnot ⟨hlt01, h12⟩
        exact le_antisymm h12_le (not_lt.mp hnot12)
      refine ⟨1, by decide, SimplexCategory.σ (1 : Fin 2), inferInstance,
        stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3) ≫ f), ?_⟩
      apply stdSimplex.objEquiv.injective
      ext i : 3
      fin_cases i
      · rfl
      · rfl
      · exact heq12

/-! ### Sieve and cosieve pullback of left and inner anodyne maps -/

/-- A subcomplex `S₀ ≤ S` is a sieve if a simplex belongs to `S₀` whenever its last vertex does. -/
def IsSieve {S : SSet.{u}} (S₀ : S.Subcomplex) : Prop :=
  ∀ (n : ℕ) (x : S _⦋n⦌),
    S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x ∈ S₀.obj (op ⦋0⦌) →
      x ∈ S₀.obj (op ⦋n⦌)

/-- A subcomplex `S₀ ≤ S` is a cosieve if a simplex belongs to `S₀` whenever its first vertex does. -/
def IsCosieve {S : SSet.{u}} (S₀ : S.Subcomplex) : Prop :=
  ∀ (n : ℕ) (x : S _⦋n⦌),
    S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x ∈ S₀.obj (op ⦋0⦌) →
      x ∈ S₀.obj (op ⦋n⦌)

theorem IsSieve.preimage {X S : SSet.{u}} {S₀ : S.Subcomplex} (h : IsSieve S₀) (p : X ⟶ S) :
    IsSieve (S₀.preimage p) := by
  intro n x hx
  apply h n (p.app (op ⦋n⦌) x)
  rwa [← sset_nat_apply p]

theorem IsCosieve.preimage {X S : SSet.{u}} {S₀ : S.Subcomplex} (h : IsCosieve S₀) (p : X ⟶ S) :
    IsCosieve (S₀.preimage p) := by
  intro n x hx
  apply h n (p.app (op ⦋n⦌) x)
  rwa [← sset_nat_apply p]

theorem isSieve_stdSimplex_face_compl_last {n : ℕ} (k : Fin (n + 1)) :
    IsSieve (stdSimplex.face.{u} (Finset.univ.filter fun j : Fin (n + 1) ↦ j ≤ k)) := by
  intro m x hx
  rw [stdSimplex.mem_face_iff] at hx ⊢
  intro i
  have hlast := hx 0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlast ⊢
  exact (stdSimplex.monotone_apply x (Fin.le_last i)).trans hlast

theorem isCosieve_stdSimplex_face_compl_first {n : ℕ} (k : Fin (n + 1)) :
    IsCosieve (stdSimplex.face.{u} (Finset.univ.filter fun j : Fin (n + 1) ↦ k ≤ j)) := by
  intro m x hx
  rw [stdSimplex.mem_face_iff] at hx ⊢
  intro i
  have hfirst := hx 0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfirst ⊢
  exact hfirst.trans (stdSimplex.monotone_apply x (Fin.zero_le i))

/-- Common lifting helper: if for every `σ : Δ[N] ⟶ S`, either `S₀.preimage σ = ⊤` or
`S₀.preimage σ ≤ horn N k`, then `(ssetPushforward S₀.ι).map q` has the RLP against `horn N k`
whenever `q` does. -/
private theorem hasLiftingProperty_ssetPushforward_horn {S : SSet.{u}} (S₀ : S.Subcomplex)
    {X Y : Over (S₀ : SSet.{u})} (q : X ⟶ Y) {N : ℕ} {k : Fin (N + 1)}
    (hq : HasLiftingProperty (horn N k).ι q.left)
    (hsplit : ∀ σ : (Δ[N] : SSet.{u}) ⟶ S,
      S₀.preimage σ = ⊤ ∨ S₀.preimage σ ≤ horn N k) :
    HasLiftingProperty (horn N k).ι ((ssetPushforward S₀.ι).map q).left := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let gO : Over S := Over.mk (g ≫ ((ssetPushforward S₀.ι).obj Y).hom)
  let fO : Over S := Over.mk ((horn N k).ι ≫ g ≫ ((ssetPushforward S₀.ι).obj Y).hom)
  let iO : fO ⟶ gO := Over.homMk (horn N k).ι rfl
  let f' : fO ⟶ (ssetPushforward S₀.ι).obj X :=
    Over.homMk f (by
      have := congrArg (· ≫ ((ssetPushforward S₀.ι).obj Y).hom) sq.w
      change f ≫ ((ssetPushforward S₀.ι).obj X).hom =
        (horn N k).ι ≫ g ≫ ((ssetPushforward S₀.ι).obj Y).hom
      simpa only [Category.assoc, Over.w] using this)
  let g' : gO ⟶ (ssetPushforward S₀.ι).obj Y := Over.homMk g rfl
  have sqO : CommSq f' iO ((ssetPushforward S₀.ι).map q) g' := ⟨Over.OverMorphism.ext sq.w⟩
  suffices hlift : HasLiftingProperty ((Over.pullback S₀.ι).map iO).left q.left by
    let adj := ssetPullbackPushforwardAdj S₀.ι
    let fA := (adj.homEquiv fO X).symm f'
    let gA := (adj.homEquiv gO Y).symm g'
    have sqA : CommSq fA ((Over.pullback S₀.ι).map iO) q gA := by
      refine ⟨?_⟩
      rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm, sqO.w]
    have sqA₀ : CommSq fA.left ((Over.pullback S₀.ι).map iO).left q.left gA.left :=
      ⟨congrArg Over.Hom.left sqA.w⟩
    let lA : (Over.pullback S₀.ι).obj gO ⟶ X :=
      Over.homMk sqA₀.lift (by
        rw [← Over.w q, ← Category.assoc, sqA₀.fac_right]
        exact Over.w gA)
    let lO : gO ⟶ (ssetPushforward S₀.ι).obj X := adj.homEquiv gO X lA
    refine ⟨⟨⟨lO.left, ?_, ?_⟩⟩⟩
    · have hl : iO ≫ lO = f' := by
        apply (adj.homEquiv fO X).symm.injective
        rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
        exact Over.OverMorphism.ext sqA₀.fac_left
      exact congrArg Over.Hom.left hl
    · have hr : lO ≫ (ssetPushforward S₀.ι).map q = g' := by
        apply (adj.homEquiv gO Y).symm.injective
        rw [adj.homEquiv_naturality_right_symm, Equiv.symm_apply_apply]
        exact Over.OverMorphism.ext sqA₀.fac_right
      exact congrArg Over.Hom.left hr
  let σ : (Δ[N] : SSet.{u}) ⟶ S := gO.hom
  have hpb_g := (Subcomplex.isPullback_fromPreimage S₀ σ).flip
  have hpb_f := (Subcomplex.isPullback_fromPreimage S₀ ((horn N k).ι ≫ σ)).flip
  let pbIso_g : (S₀.preimage σ : SSet.{u}) ≅ pullback σ S₀.ι := hpb_g.isoPullback
  let pbIso_f : (S₀.preimage ((horn N k).ι ≫ σ) : SSet.{u}) ≅ pullback ((horn N k).ι ≫ σ) S₀.ι :=
    hpb_f.isoPullback
  rcases hsplit σ with htop_g | hle
  · have htop_f : S₀.preimage ((horn N k).ι ≫ σ) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨m⟩ x _
      have : ((horn N k).ι ≫ σ).app (op m) x = σ.app (op m) ((horn N k).ι.app (op m) x) := rfl
      change ((horn N k).ι ≫ σ).app (op m) x ∈ S₀.obj (op m)
      rw [this]
      exact (htop_g.symm ▸ trivial : (horn N k).ι.app (op m) x ∈ (S₀.preimage σ).obj (op m))
    have hIso_g : IsIso (pullback.fst σ S₀.ι) := by
      have : IsIso (S₀.preimage σ).ι := by
        rw [htop_g]; exact (Subcomplex.topIso _).isIso_hom
      exact IsIso.of_isIso_fac_left (f := pbIso_g.hom) (hpb_g.isoPullback_hom_fst)
    have hIso_f : IsIso (pullback.fst ((horn N k).ι ≫ σ) S₀.ι) := by
      have : IsIso (S₀.preimage ((horn N k).ι ≫ σ)).ι := by
        rw [htop_f]; exact (Subcomplex.topIso _).isIso_hom
      exact IsIso.of_isIso_fac_left (f := pbIso_f.hom) (hpb_f.isoPullback_hom_fst)
    have hcomm : ((Over.pullback S₀.ι).map iO).left ≫ pullback.fst σ S₀.ι =
        pullback.fst ((horn N k).ι ≫ σ) S₀.ι ≫ (horn N k).ι := by
      simp [Over.pullback_map_left, iO, fO, gO, σ]
    have hArrIso : Arrow.mk ((Over.pullback S₀.ι).map iO).left ≅ Arrow.mk (horn N k).ι :=
      Arrow.isoMk (asIso (pullback.fst ((horn N k).ι ≫ σ) S₀.ι))
        (asIso (pullback.fst σ S₀.ι)) hcomm.symm
    exact (HasLiftingProperty.iff_of_arrow_iso_left hArrIso q.left).2 hq
  · have hIso : IsIso ((Over.pullback S₀.ι).map iO).left := by
      let e : (S₀.preimage σ : SSet.{u}) ⟶ (S₀.preimage ((horn N k).ι ≫ σ) : SSet.{u}) :=
        { app := fun m ↦ TypeCat.ofHom fun x ↦ ⟨⟨x.1, hle m x.2⟩, x.2⟩
          naturality := fun _ _ _ ↦ rfl }
      let invMap : pullback σ S₀.ι ⟶ pullback ((horn N k).ι ≫ σ) S₀.ι :=
        pbIso_g.inv ≫ e ≫ pbIso_f.hom
      have he_fst : e ≫ (S₀.preimage ((horn N k).ι ≫ σ)).ι ≫ (horn N k).ι =
          (S₀.preimage σ).ι := rfl
      have he_snd : e ≫ S₀.fromPreimage ((horn N k).ι ≫ σ) = S₀.fromPreimage σ := rfl
      have hmap_fst : ((Over.pullback S₀.ι).map iO).left ≫ pullback.fst σ S₀.ι =
          pullback.fst ((horn N k).ι ≫ σ) S₀.ι ≫ (horn N k).ι := by
        simp [Over.pullback_map_left, iO, fO, gO, σ]
      have hmap_snd : ((Over.pullback S₀.ι).map iO).left ≫ pullback.snd σ S₀.ι =
          pullback.snd ((horn N k).ι ≫ σ) S₀.ι := by
        simp [Over.pullback_map_left, iO, fO, gO, σ]
      have hinv_fst : invMap ≫ pullback.fst ((horn N k).ι ≫ σ) S₀.ι ≫ (horn N k).ι =
          pullback.fst σ S₀.ι := by
        dsimp only [invMap, pbIso_g, pbIso_f]
        rw [Category.assoc, Category.assoc, hpb_f.isoPullback_hom_fst_assoc, he_fst,
          hpb_g.isoPullback_inv_fst]
      have hinv_snd : invMap ≫ pullback.snd ((horn N k).ι ≫ σ) S₀.ι = pullback.snd σ S₀.ι := by
        dsimp only [invMap, pbIso_g, pbIso_f]
        rw [Category.assoc, Category.assoc, hpb_f.isoPullback_hom_snd, he_snd,
          hpb_g.isoPullback_inv_snd]
      refine ⟨invMap, ?_, ?_⟩
      · apply pullback.hom_ext
        · rw [Category.id_comp, Category.assoc]
          apply (cancel_mono (horn N k).ι).1
          simp only [fO, gO, σ, Over.mk_hom] at hinv_fst hmap_fst ⊢
          rw [Category.assoc, Category.assoc, hinv_fst, hmap_fst]
        · simp only [fO, gO, σ, Over.mk_hom] at hinv_snd hmap_snd ⊢
          rw [Category.id_comp, Category.assoc, hinv_snd, hmap_snd]
      · apply pullback.hom_ext
        · simp only [fO, gO, σ, Over.mk_hom] at hinv_fst hmap_fst ⊢
          rw [Category.id_comp, Category.assoc, hmap_fst, ← Category.assoc, Category.assoc, hinv_fst]
        · simp only [fO, gO, σ, Over.mk_hom] at hinv_snd hmap_snd ⊢
          rw [Category.id_comp, Category.assoc, hmap_snd, hinv_snd]
    exact inferInstance

private theorem simplex_apply_eq_map_yoneda {S : SSet.{u}} {N m : ℕ}
    (σ : (Δ[N] : SSet.{u}) ⟶ S) (x : (Δ[N] : SSet.{u}) _⦋m⦌) :
    σ.app (op ⦋m⦌) x = S.map (stdSimplex.objEquiv x).op (SSet.yonedaEquiv σ) := by
  have hx : x = (Δ[N] : SSet.{u}).map (stdSimplex.objEquiv x).op (stdSimplex.objEquiv.symm (𝟙 ⦋N⦌)) := by
    apply stdSimplex.ext
    intro k
    rfl
  conv_lhs => rw [hx]
  exact sset_nat_apply σ (stdSimplex.objEquiv x).op (stdSimplex.objEquiv.symm (𝟙 ⦋N⦌))

private theorem sieve_preimage_horn_split {S : SSet.{u}} {S₀ : S.Subcomplex} (hS : IsSieve S₀)
    {N : ℕ} {k : Fin (N + 1)} (hk : k < Fin.last N) (σ : (Δ[N] : SSet.{u}) ⟶ S) :
    S₀.preimage σ = ⊤ ∨ S₀.preimage σ ≤ horn N k := by
  by_cases hlast : S.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ (Fin.last N)).op
      (SSet.yonedaEquiv σ) ∈ S₀.obj (op ⦋0⦌)
  · left
    rw [eq_top_iff]
    rintro ⟨m⟩ x _
    induction m using SimplexCategory.rec with | _ m =>
    have hfull : SSet.yonedaEquiv σ ∈ S₀.obj (op ⦋N⦌) := hS N _ hlast
    change σ.app (op ⦋m⦌) x ∈ S₀.obj (op ⦋m⦌)
    rw [simplex_apply_eq_map_yoneda]
    exact S₀.map _ hfull
  · right
    rintro ⟨m⟩ x hx
    induction m using SimplexCategory.rec with | _ m =>
    rw [mem_horn_iff_notMem_range]
    refine ⟨Fin.last N, Fin.ne_of_gt hk, ?_⟩
    rintro ⟨j, hj⟩
    apply hlast
    have hcomp : SimplexCategory.const ⦋0⦌ ⦋m⦌ j ≫ stdSimplex.objEquiv x =
        SimplexCategory.const ⦋0⦌ ⦋N⦌ (Fin.last N) := by
      ext a : 3; exact hj
    have h1 : S.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ (Fin.last N)).op (SSet.yonedaEquiv σ) =
        S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op (σ.app (op ⦋m⦌) x) := by
      rw [simplex_apply_eq_map_yoneda, ← sset_map_comp_apply, ← op_comp, hcomp]
    rw [h1]
    exact S₀.map _ hx

private theorem cosieve_preimage_horn_split {S : SSet.{u}} {S₀ : S.Subcomplex} (hS : IsCosieve S₀)
    {N : ℕ} {k : Fin (N + 1)} (hk : 0 < k) (σ : (Δ[N] : SSet.{u}) ⟶ S) :
    S₀.preimage σ = ⊤ ∨ S₀.preimage σ ≤ horn N k := by
  by_cases hfirst : S.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ 0).op
      (SSet.yonedaEquiv σ) ∈ S₀.obj (op ⦋0⦌)
  · left
    rw [eq_top_iff]
    rintro ⟨m⟩ x _
    induction m using SimplexCategory.rec with | _ m =>
    have hfull : SSet.yonedaEquiv σ ∈ S₀.obj (op ⦋N⦌) := hS N _ hfirst
    change σ.app (op ⦋m⦌) x ∈ S₀.obj (op ⦋m⦌)
    rw [simplex_apply_eq_map_yoneda]
    exact S₀.map _ hfull
  · right
    rintro ⟨m⟩ x hx
    induction m using SimplexCategory.rec with | _ m =>
    rw [mem_horn_iff_notMem_range]
    refine ⟨0, Fin.ne_of_lt hk, ?_⟩
    rintro ⟨j, hj⟩
    apply hfirst
    have hcomp : SimplexCategory.const ⦋0⦌ ⦋m⦌ j ≫ stdSimplex.objEquiv x =
        SimplexCategory.const ⦋0⦌ ⦋N⦌ 0 := by
      ext a : 3; exact hj
    have h1 : S.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ 0).op (SSet.yonedaEquiv σ) =
        S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op (σ.app (op ⦋m⦌) x) := by
      rw [simplex_apply_eq_map_yoneda, ← sset_map_comp_apply, ← op_comp, hcomp]
    rw [h1]
    exact S₀.map _ hx

/-- Pushing forward a left fibration along a sieve yields a left fibration. -/
theorem leftFibrations_ssetPushforward_of_isSieve {S : SSet.{u}} {S₀ : S.Subcomplex}
    (hS : IsSieve S₀) {X Y : Over (S₀ : SSet.{u})} (q : X ⟶ Y)
    (hq : LeanFormalizations.Quasicategories.leftFibrations q.left) :
    LeanFormalizations.Quasicategories.leftFibrations ((ssetPushforward S₀.ι).map q).left := by
  rw [← HigherToposTheory.isLeftFibration_iff_leftFibrations] at hq ⊢
  intro n k hk
  exact hasLiftingProperty_ssetPushforward_horn S₀ q (hq n k hk)
    (sieve_preimage_horn_split hS hk)

/-- Pushing forward a right fibration along a cosieve yields a right fibration. -/
theorem rightFibrations_ssetPushforward_of_isCosieve {S : SSet.{u}} {S₀ : S.Subcomplex}
    (hS : IsCosieve S₀) {X Y : Over (S₀ : SSet.{u})} (q : X ⟶ Y)
    (hq : LeanFormalizations.Quasicategories.rightFibrations q.left) :
    LeanFormalizations.Quasicategories.rightFibrations ((ssetPushforward S₀.ι).map q).left := by
  rw [← HigherToposTheory.isRightFibration_iff_rightFibrations] at hq ⊢
  intro n k hk
  exact hasLiftingProperty_ssetPushforward_horn S₀ q (hq n k hk)
    (cosieve_preimage_horn_split hS hk)

/-- Pushing forward an inner fibration along a sieve yields an inner fibration. -/
theorem innerFibrations_ssetPushforward_of_isSieve {S : SSet.{u}} {S₀ : S.Subcomplex}
    (hS : IsSieve S₀) {U V : Over (S₀ : SSet.{u})} (q : U ⟶ V)
    (hq : innerFibrations q.left) :
    innerFibrations ((ssetPushforward S₀.ι).map q).left := by
  intro A B i hi
  rw [innerHornInclusions_eq_iSup] at hi
  simp only [MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k, hk0, hkn⟩⟩ := hi
  exact hasLiftingProperty_ssetPushforward_horn S₀ q
    (hq _ (horn_ι_mem_innerHornInclusions hk0 hkn)) (sieve_preimage_horn_split hS hkn)

/-- Pushing forward an inner fibration along a cosieve yields an inner fibration. -/
theorem innerFibrations_ssetPushforward_of_isCosieve {S : SSet.{u}} {S₀ : S.Subcomplex}
    (hS : IsCosieve S₀) {U V : Over (S₀ : SSet.{u})} (q : U ⟶ V)
    (hq : innerFibrations q.left) :
    innerFibrations ((ssetPushforward S₀.ι).map q).left := by
  intro A B i hi
  rw [innerHornInclusions_eq_iSup] at hi
  simp only [MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k, hk0, hkn⟩⟩ := hi
  exact hasLiftingProperty_ssetPushforward_horn S₀ q
    (hq _ (horn_ι_mem_innerHornInclusions hk0 hkn)) (cosieve_preimage_horn_split hS hk0)

/-- General lifting transfer along `Over.pullback π ⊣ ssetPushforward π`. -/
theorem hasLiftingProperty_overPullback_of_pushforward {K C : SSet.{u}} (π : K ⟶ C)
    {A B : Over C} (f : A ⟶ B) {X Y : SSet.{u}} (p : X ⟶ Y)
    (hlift : ∀ (v : ((Over.pullback π).obj B).left ⟶ Y),
      let q : Over K := Over.mk (pullback.snd p v ≫ ((Over.pullback π).obj B).hom)
      let qMap : q ⟶ (Over.pullback π).obj B := Over.homMk (pullback.snd p v) rfl
      HasLiftingProperty f.left ((ssetPushforward π).map qMap).left) :
    HasLiftingProperty ((Over.pullback π).map f).left p := by
  refine ⟨fun {u v} sq ↦ ?_⟩
  let q : Over K := Over.mk (pullback.snd p v ≫ ((Over.pullback π).obj B).hom)
  let qMap : q ⟶ (Over.pullback π).obj B := Over.homMk (pullback.snd p v) rfl
  have : HasLiftingProperty f.left ((ssetPushforward π).map qMap).left := hlift v
  let adj := ssetPullbackPushforwardAdj π
  let u' : (Over.pullback π).obj A ⟶ q :=
    Over.homMk (pullback.lift u ((Over.pullback π).map f).left sq.w) (by
      change pullback.lift u ((Over.pullback π).map f).left sq.w ≫
        pullback.snd p v ≫ ((Over.pullback π).obj B).hom = ((Over.pullback π).obj A).hom
      rw [← Category.assoc, pullback.lift_snd]
      exact Over.w ((Over.pullback π).map f))
  let uO : A ⟶ (ssetPushforward π).obj q := adj.homEquiv A q u'
  let vO : B ⟶ (ssetPushforward π).obj ((Over.pullback π).obj B) :=
    adj.homEquiv B _ (𝟙 _)
  have sqO : CommSq uO f ((ssetPushforward π).map qMap) vO := by
    refine ⟨?_⟩
    dsimp only [uO, vO]
    rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left, Category.comp_id]
    congr 1
    apply Over.OverMorphism.ext
    exact pullback.lift_snd _ _ _
  have sqO₀ : CommSq uO.left f.left ((ssetPushforward π).map qMap).left vO.left :=
    ⟨congrArg Over.Hom.left sqO.w⟩
  let lO : B ⟶ (ssetPushforward π).obj q :=
    Over.homMk sqO₀.lift (by
      rw [← Over.w ((ssetPushforward π).map qMap), ← Category.assoc, sqO₀.fac_right]
      exact Over.w vO)
  let lA : (Over.pullback π).obj B ⟶ q := (adj.homEquiv B q).symm lO
  have hlA_left : ((Over.pullback π).map f) ≫ lA = u' := by
    dsimp only [lA]
    rw [← adj.homEquiv_naturality_left_symm]
    exact (congrArg (adj.homEquiv A q).symm (Over.OverMorphism.ext sqO₀.fac_left)).trans
      (Equiv.symm_apply_apply (adj.homEquiv A q) u')
  have hlA_right : lA ≫ qMap = 𝟙 _ := by
    dsimp only [lA]
    rw [← adj.homEquiv_naturality_right_symm]
    exact (congrArg (adj.homEquiv B _).symm (Over.OverMorphism.ext sqO₀.fac_right)).trans
      (Equiv.symm_apply_apply (adj.homEquiv B _) (𝟙 _))
  refine ⟨⟨⟨lA.left ≫ pullback.fst p v, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, show ((Over.pullback π).map f).left ≫ lA.left = u'.left from
      congrArg Over.Hom.left hlA_left]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
    have : lA.left ≫ pullback.snd p v = 𝟙 _ := congrArg Over.Hom.left hlA_right
    rw [this, Category.id_comp]

/-- Pulling back a left anodyne map along a sieve produces a left anodyne map. -/
theorem leftAnodyneExtensions_overPullback_of_isSieve {S : SSet.{u}} {S₀ : S.Subcomplex}
    (hS : IsSieve S₀) {A B : Over S} (f : A ⟶ B)
    (hf : LeanFormalizations.Quasicategories.leftAnodyneExtensions f.left) :
    LeanFormalizations.Quasicategories.leftAnodyneExtensions ((Over.pullback S₀.ι).map f).left :=
  fun _ _ p hp ↦ hasLiftingProperty_overPullback_of_pushforward S₀.ι f p fun v ↦
    hf _ (leftFibrations_ssetPushforward_of_isSieve hS _
      (LeanFormalizations.Quasicategories.leftFibrations.of_isPullback
        (IsPullback.of_hasPullback p v) hp))

/-- Pulling back a right anodyne map along a cosieve produces a right anodyne map. -/
theorem rightAnodyneExtensions_overPullback_of_isCosieve {S : SSet.{u}} {S₀ : S.Subcomplex}
    (hS : IsCosieve S₀) {A B : Over S} (f : A ⟶ B)
    (hf : LeanFormalizations.Quasicategories.rightAnodyneExtensions f.left) :
    LeanFormalizations.Quasicategories.rightAnodyneExtensions ((Over.pullback S₀.ι).map f).left :=
  fun _ _ p hp ↦ hasLiftingProperty_overPullback_of_pushforward S₀.ι f p fun v ↦
    hf _ (rightFibrations_ssetPushforward_of_isCosieve hS _
      (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
        (IsPullback.of_hasPullback p v) hp))

/-- Pulling back an inner anodyne map along a sieve produces an inner anodyne map. -/
theorem innerAnodyneExtensions_overPullback_of_isSieve {S : SSet.{u}} {S₀ : S.Subcomplex}
    (hS : IsSieve S₀) {A B : Over S} (f : A ⟶ B)
    (hf : SSet.innerAnodyneExtensions f.left) :
    SSet.innerAnodyneExtensions ((Over.pullback S₀.ι).map f).left :=
  fun _ _ p hp ↦ hasLiftingProperty_overPullback_of_pushforward S₀.ι f p fun v ↦
    hf _ (innerFibrations_ssetPushforward_of_isSieve hS _
      (innerFibrations.of_isPullback (IsPullback.of_hasPullback p v) hp))

/-- Pulling back an inner anodyne map along a cosieve produces an inner anodyne map. -/
theorem innerAnodyneExtensions_overPullback_of_isCosieve {S : SSet.{u}} {S₀ : S.Subcomplex}
    (hS : IsCosieve S₀) {A B : Over S} (f : A ⟶ B)
    (hf : SSet.innerAnodyneExtensions f.left) :
    SSet.innerAnodyneExtensions ((Over.pullback S₀.ι).map f).left :=
  fun _ _ p hp ↦ hasLiftingProperty_overPullback_of_pushforward S₀.ι f p fun v ↦
    hf _ (innerFibrations_ssetPushforward_of_isCosieve hS _
      (innerFibrations.of_isPullback (IsPullback.of_hasPullback p v) hp))

/-! ### Pushforward of trivial Kan fibrations and along monomorphisms -/

/-- Simplicial pushforward along any map preserves trivial Kan fibrations. -/
theorem trivialKanFibrations_ssetPushforward {K C : SSet.{u}} (π : K ⟶ C)
    {X Y : Over K} (q : X ⟶ Y) (hq : HigherToposTheory.trivialKanFibrations q.left) :
    HigherToposTheory.trivialKanFibrations ((ssetPushforward π).map q).left := by
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hq ⊢
  intro A B i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  let gO : Over C := Over.mk (g ≫ ((ssetPushforward π).obj Y).hom)
  let fO : Over C := Over.mk (i ≫ g ≫ ((ssetPushforward π).obj Y).hom)
  let iO : fO ⟶ gO := Over.homMk i rfl
  let f' : fO ⟶ (ssetPushforward π).obj X :=
    Over.homMk f (by
      have := congrArg (· ≫ ((ssetPushforward π).obj Y).hom) sq.w
      change f ≫ ((ssetPushforward π).obj X).hom = i ≫ g ≫ ((ssetPushforward π).obj Y).hom
      simpa only [Category.assoc, Over.w] using this)
  let g' : gO ⟶ (ssetPushforward π).obj Y := Over.homMk g rfl
  have sqO : CommSq f' iO ((ssetPushforward π).map q) g' := ⟨Over.OverMorphism.ext sq.w⟩
  have hmono : Mono ((Over.pullback π).map iO).left := by
    have hsq : IsPullback ((Over.pullback π).map iO).left (pullback.fst fO.hom π)
        (pullback.fst gO.hom π) i := by
      have h1 : IsPullback (((Over.pullback π).map iO).left ≫ pullback.snd gO.hom π)
          (pullback.fst fO.hom π) π (i ≫ gO.hom) := by
        have htop : ((Over.pullback π).map iO).left ≫ pullback.snd gO.hom π = pullback.snd fO.hom π := by
          simp [Over.pullback_map_left]
        rw [htop]
        exact (IsPullback.of_hasPullback fO.hom π).flip
      exact IsPullback.of_right h1 (by simp [Over.pullback_map_left, iO])
        (IsPullback.of_hasPullback gO.hom π).flip
    exact (MorphismProperty.monomorphisms SSet.{u}).of_isPullback hsq.flip hi
  have hlift : HasLiftingProperty ((Over.pullback π).map iO).left q.left := hq _ hmono
  let adj := ssetPullbackPushforwardAdj π
  let fA := (adj.homEquiv fO X).symm f'
  let gA := (adj.homEquiv gO Y).symm g'
  have sqA : CommSq fA ((Over.pullback π).map iO) q gA := by
    refine ⟨?_⟩
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm, sqO.w]
  have sqA₀ : CommSq fA.left ((Over.pullback π).map iO).left q.left gA.left :=
    ⟨congrArg Over.Hom.left sqA.w⟩
  let lA : (Over.pullback π).obj gO ⟶ X :=
    Over.homMk sqA₀.lift (by
      rw [← Over.w q, ← Category.assoc, sqA₀.fac_right]
      exact Over.w gA)
  let lO : gO ⟶ (ssetPushforward π).obj X := adj.homEquiv gO X lA
  refine ⟨⟨⟨lO.left, ?_, ?_⟩⟩⟩
  · have hl : iO ≫ lO = f' := by
      apply (adj.homEquiv fO X).symm.injective
      rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
      exact Over.OverMorphism.ext sqA₀.fac_left
    exact congrArg Over.Hom.left hl
  · have hr : lO ≫ (ssetPushforward π).map q = g' := by
      apply (adj.homEquiv gO Y).symm.injective
      rw [adj.homEquiv_naturality_right_symm, Equiv.symm_apply_apply]
      exact Over.OverMorphism.ext sqA₀.fac_right
    exact congrArg Over.Hom.left hr

/-- When `i : D ⟶ M` is a monomorphism, the pullback of `i_* X` back along `i` is canonically
isomorphic to `X` over `D` (the counit of `Over.pullback i ⊣ ssetPushforward i` is an iso). -/
def ssetPushforwardPullbackIsoOfMono {D M : SSet.{u}} (i : D ⟶ M) [Mono i] (X : Over D) :
    (Over.pullback i).obj ((ssetPushforward i).obj X) ≅ X := by
  let ε : (Over.pullback i).obj ((ssetPushforward i).obj X) ⟶ X :=
    (ssetPullbackPushforwardAdj i).counit.app X
  have hinj : ∀ m, Function.Injective (i.app m) := fun m ↦
    (mono_iff_injective (i.app m)).1 (inferInstance : Mono (i.app m))
  let toPush : X.left ⟶ ((ssetPushforward i).obj X).left :=
    { app := fun m ↦ TypeCat.ofHom fun x ↦
        { base := i.app m (X.hom.app m x)
          app := fun m' α d h ↦ X.left.map α.op x
          naturality := fun {m₁ m₂} f α d h ↦ by
            rw [← sset_map_comp_apply]; rfl
          fac := fun m' α d h ↦ by
            apply hinj m'
            rw [← h, sset_nat_apply X.hom, sset_nat_apply i] }
      naturality := fun m₁ m₂ f ↦ by
        ext x
        apply SSetPushforwardSimplex.ext
        · exact sset_nat_apply (X.hom ≫ i) f x
        · intro m' α d h ht
          change X.left.map α.op (X.left.map f x) = X.left.map (α ≫ f.unop).op x
          rw [op_comp, sset_map_comp_apply, Quiver.Hom.op_unop] }
  let invLeft : X.left ⟶ pullback ((ssetPushforward i).obj X).hom i :=
    pullback.lift toPush X.hom (by ext m x; rfl)
  let invO : X ⟶ (Over.pullback i).obj ((ssetPushforward i).obj X) :=
    Over.homMk invLeft (pullback.lift_snd _ _ _)
  have hε_eq : ε = (ssetPushforwardHomEquiv i ((ssetPushforward i).obj X) X).symm (𝟙 _) := by
    dsimp only [ε, ssetPullbackPushforwardAdj]
    rw [Adjunction.mkOfHomEquiv_counit_app]
  have hε_app : ∀ (m : SimplexCategoryᵒᵖ) (z : (pullback ((ssetPushforward i).obj X).hom i).obj m),
      ε.left.app m z =
        ((pullback.fst ((ssetPushforward i).obj X).hom i).app m z).app m (𝟙 _)
          ((pullback.snd ((ssetPushforward i).obj X).hom i).app m z)
          (by
            rw [op_id, sset_map_id_apply]
            exact ConcreteCategory.congr_hom
              (congr_app (pullback.condition (f := ((ssetPushforward i).obj X).hom) (g := i)) m) z) := by
    intro m z
    rw [hε_eq]
    rfl
  refine
    { hom := ε
      inv := invO
      hom_inv_id := by
        apply Over.OverMorphism.ext
        apply pullback.hom_ext
        · have hcompL : (ε ≫ invO).left ≫ pullback.fst ((ssetPushforward i).obj X).hom i =
              ε.left ≫ toPush := by
            change (ε.left ≫ invLeft) ≫ pullback.fst _ _ = _
            rw [Category.assoc]
            exact congrArg (ε.left ≫ ·) (pullback.lift_fst toPush X.hom _)
          have hcompR : (𝟙 ((Over.pullback i).obj ((ssetPushforward i).obj X)) : _ ⟶ _).left ≫
              pullback.fst ((ssetPushforward i).obj X).hom i =
              pullback.fst ((ssetPushforward i).obj X).hom i := Category.id_comp _
          rw [hcompL, hcompR]
          ext m z
          cases m with | op m =>
          let s : SSetPushforwardSimplex i X m :=
            (pullback.fst ((ssetPushforward i).obj X).hom i).app (op m) z
          let d₀ : D.obj (op m) := (pullback.snd ((ssetPushforward i).obj X).hom i).app (op m) z
          have hcond : s.base = i.app (op m) d₀ := by
            have hc := ConcreteCategory.congr_hom
              (congr_app (pullback.condition (f := ((ssetPushforward i).obj X).hom) (g := i)) (op m)) z
            exact hc
          apply SSetPushforwardSimplex.ext
          · have hfac : X.hom.app (op m) (ε.left.app (op m) z) = d₀ :=
              ConcreteCategory.congr_hom (congr_app (Over.w ε) (op m)) z
            change i.app (op m) (X.hom.app (op m) (ε.left.app (op m) z)) = s.base
            rw [hfac, hcond]
          · intro m' α d h ht
            change X.left.map α.op (ε.left.app (op m) z) = s.app m' α d ht
            have hnat := s.naturality α.op (𝟙 _) d₀ (by
              rw [op_id, sset_map_id_apply]; exact hcond)
            rw [hε_app (op m) z, hnat]
            have hd : D.map α.op d₀ = d := by
              apply hinj m'
              rw [sset_nat_apply i, ← hcond]
              exact ht
            have hcmp : ∀ (β : m'.unop ⟶ m) (hβ : β = α) (d' : D.obj m') (hd' : d' = d)
                (h₁ : M.map β.op s.base = i.app m' d'),
                s.app m' β d' h₁ = s.app m' α d ht := by
              rintro _ rfl _ rfl _; rfl
            exact hcmp _ (Category.comp_id α) _ hd _
        · change (ε.left ≫ invLeft) ≫ pullback.snd _ _ = 𝟙 _ ≫ pullback.snd _ _
          rw [Category.assoc, Category.id_comp]
          exact (congrArg (ε.left ≫ ·) (pullback.lift_snd toPush X.hom _)).trans (Over.w ε)
      inv_hom_id := by
        apply Over.OverMorphism.ext
        ext m x
        change ε.left.app m (invLeft.app m x) = x
        rw [hε_app m (invLeft.app m x)]
        have hfst : (pullback.fst ((ssetPushforward i).obj X).hom i).app m (invLeft.app m x) =
            toPush.app m x :=
          ConcreteCategory.congr_hom (congr_app (pullback.lift_fst toPush X.hom _) m) x
        have hsnd : (pullback.snd ((ssetPushforward i).obj X).hom i).app m (invLeft.app m x) =
            X.hom.app m x :=
          ConcreteCategory.congr_hom (congr_app (pullback.lift_snd toPush X.hom _) m) x
        have htrans : ∀ (p₁ p₂ : SSetPushforwardSimplex i X m.unop) (d₁ d₂ : D.obj m)
            (hp : p₁ = p₂) (hd : d₁ = d₂) (h1 : M.map (𝟙 m.unop).op p₁.base = i.app m d₁)
            (h2 : M.map (𝟙 m.unop).op p₂.base = i.app m d₂),
            p₁.app m (𝟙 _) d₁ h1 = p₂.app m (𝟙 _) d₂ h2 := by
          rintro p _ d _ rfl rfl h1 h2; rfl
        rw [htrans _ (toPush.app m x) _ (X.hom.app m x) hfst hsnd _
          (by rw [op_id, sset_map_id_apply]; rfl)]
        exact sset_map_id_apply x }

end

end HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
