module

public import HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
public import HigherAlgebra.Operad.RelativeAlgebras
import HigherToposTheory.Chapter5.LocalObjectLimits

/-!
# Pushforward reduction for HA 3.4.1.3

This helper module establishes the canonical isomorphisms
`AlgModTilde ≅ AlgKO` and `AlgM1 ≅ Fun(Δ¹, Alg_{/O}(C))`, defines the restriction map
`thetaKO : AlgKO r q ⟶ AlgM1 r q` along `γO`, and proves that under these isomorphisms
`thetaKO` recovers the exact `θRaw` morphism in `HASpec.operadicModuleTildeAlgebras`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsEquivalenceEdge comp_evalAtVertex edgeSource evalAtVertex
  fullSubcategory intervalMax overMappingSpace overMappingSpaceHomEquiv
  overMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Module.OperadicModuleTildeAlgebras

noncomputable section

section PushforwardAndReduction

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

/-- Given `isPushforward KO e₀ e₁ MMod πM evM hevM`, the mapping space of sections of `πM` is
canonically isomorphic to `overMappingSpace (Over.mk e₁) (Over.mk q)`. -/
def pushforwardOverIso {MMod : SSet.{u}} {πM : MMod ⟶ O}
    {evM : pullback πM (e₀ r) ⟶ C}
    {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}
    (hpush : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q MMod πM evM hevM) :
    overMappingSpace (Over.mk (𝟙 O)) (Over.mk πM) ≅
      overMappingSpace (Over.mk (e₁ r)) (Over.mk q) := by
  let S₁ := overMappingSpace (Over.mk (𝟙 O)) (Over.mk πM)
  let S₂ := overMappingSpace (Over.mk (e₁ r)) (Over.mk q)
  let forward (Y : SSet.{u}) (h : Y ⟶ S₁) : Y ⟶ S₂ :=
    let g := overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πM) Y h
    (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) Y).symm
      ⟨pullback.lift (lift (fst (KO r : SSet.{u}) Y ≫ e₀ r) (snd _ _) ≫ g.val) (fst _ _) (by
          have hg : g.val ≫ πM = fst O Y := by simpa using g.property
          rw [Category.assoc, hg]; simp) ≫ evM, by
        change (pullback.lift _ _ _ ≫ evM) ≫ q = _
        rw [Category.assoc, hevM, ← Category.assoc, pullback.lift_snd]; rfl⟩
  have hbij (Y : SSet.{u}) : Function.Bijective (forward Y) := by
    let eA : (Y ⟶ S₁) ≃ { g : O ⊗ Y ⟶ MMod // g ≫ πM = fst O Y } :=
      (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πM) Y).trans
        { toFun := fun g ↦ ⟨g.1, g.2.trans (Category.comp_id _)⟩
          invFun := fun g ↦ ⟨g.1, g.2.trans (Category.comp_id _).symm⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    let eB : { F : pullback (fst O Y) (e₀ r) ⟶ C //
        F ≫ q = pullback.snd (fst O Y) (e₀ r) ≫ e₁ r } ≃ (Y ⟶ S₂) :=
      { toFun := fun F ↦ (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) Y).symm
          ⟨(prodPullbackIso (KO r : SSet.{u}) (e₀ r) Y).hom ≫ F.1, by
            dsimp only [Over.mk_left, Over.mk_hom]
            rw [Category.assoc, F.2, ← Category.assoc, prodPullbackIso_hom_snd]⟩
        invFun := fun h ↦
          let f := overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) Y h
          ⟨(prodPullbackIso (KO r : SSet.{u}) (e₀ r) Y).inv ≫ f.1, by
            have hf : f.1 ≫ q = fst (KO r : SSet.{u}) Y ≫ e₁ r := f.2
            rw [Category.assoc, hf, ← Category.assoc]
            congr 1⟩
        left_inv := fun F ↦ by
          apply Subtype.ext; dsimp only
          rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
        right_inv := fun h ↦ by
          dsimp only
          apply (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) Y).injective
          apply Subtype.ext
          simp only [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc] }
    have hcomp : forward Y = fun h ↦ eB ⟨pullback.map (fst O Y) (e₀ r) πM (e₀ r) (eA h).1
        (𝟙 _) (𝟙 O) (by simpa using (eA h).2.symm) (by simp) ≫ evM, by
        rw [Category.assoc, hevM, ← Category.assoc, pullback.lift_snd, Category.comp_id]⟩ := by
      funext h; dsimp only [forward, eA, eB, Equiv.coe_fn_mk, Equiv.trans_apply]
      apply (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) Y).injective
      apply Subtype.ext
      simp only [Equiv.apply_symm_apply, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [prodPullbackIso]
    rw [hcomp]
    exact eB.bijective.comp ((hpush (O ⊗ Y) (fst O Y)).comp eA.bijective)
  have hnat {Y Z : SSet.{u}} (a : Y ⟶ Z) (h : Z ⟶ S₁) : forward Y (a ≫ h) = a ≫ forward Z h := by
    apply (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) Y).injective
    apply Subtype.ext
    rw [overMappingSpaceHomEquiv_naturality]
    dsimp only [forward]
    simp only [Equiv.apply_symm_apply, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst,
        overMappingSpaceHomEquiv_naturality, ← Category.assoc, ← Category.assoc]
      congr 1
    · simp
  let hom : S₁ ⟶ S₂ := forward S₁ (𝟙 S₁)
  let inv : S₂ ⟶ S₁ := (hbij S₂).2 (𝟙 S₂) |>.choose
  have hinv_spec : forward S₂ inv = 𝟙 S₂ := (hbij S₂).2 (𝟙 S₂) |>.choose_spec
  refine ⟨hom, inv, ?_, ?_⟩
  · apply (hbij S₁).1
    rw [hnat, hinv_spec, Category.comp_id]
  · rw [← hnat, Category.comp_id, hinv_spec]

omit [O.Quasicategory] [C.Quasicategory] in
/-- Evaluation formula for `pushforwardOverIso` on a vertex `v`. -/
theorem pushforwardOverIso_vertex {MMod : SSet.{u}} {πM : MMod ⟶ O}
    {evM : pullback πM (e₀ r) ⟶ C}
    {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}
    (hpush : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q MMod πM evM hevM)
    (v : (overMappingSpace (Over.mk (𝟙 O)) (Over.mk πM)) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk (e₁ r)) (Over.mk q)
      ((pushforwardOverIso hpush).hom.app (op ⦋0⦌) v)).left =
    pullback.lift (e₀ r ≫ (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk πM) v).left)
      (𝟙 (KO r : SSet.{u})) (by
        have h := Over.w (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk πM) v)
        dsimp only [Over.mk_left, Over.mk_hom] at h
        rw [Category.assoc, h, Category.comp_id, Category.id_comp]) ≫ evM := by
  let S₁ := overMappingSpace (Over.mk (𝟙 O)) (Over.mk πM)
  have hv₁ : (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πM) Δ[0]
      (SSet.yonedaEquiv.symm v)).val =
      fst O Δ[0] ≫ (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk πM) v).left := by
    have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply (Over.mk (𝟙 O)) (Over.mk πM)
      (overMappingSpaceVertexEquiv _ _ v)
    rwa [Equiv.symm_apply_apply] at h
  have hv₂ : (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) Δ[0]
      (SSet.yonedaEquiv.symm ((pushforwardOverIso hpush).hom.app (op ⦋0⦌) v))).val =
      fst (KO r : SSet.{u}) Δ[0] ≫
        (overMappingSpaceVertexEquiv (Over.mk (e₁ r)) (Over.mk q)
          ((pushforwardOverIso hpush).hom.app (op ⦋0⦌) v)).left := by
    have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply (Over.mk (e₁ r)) (Over.mk q)
      (overMappingSpaceVertexEquiv _ _ ((pushforwardOverIso hpush).hom.app (op ⦋0⦌) v))
    rwa [Equiv.symm_apply_apply] at h
  have hnat : SSet.yonedaEquiv.symm ((pushforwardOverIso hpush).hom.app (op ⦋0⦌) v) =
      SSet.yonedaEquiv.symm v ≫ (pushforwardOverIso hpush).hom :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  rw [hnat, overMappingSpaceHomEquiv_naturality] at hv₂
  have hhom : (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) S₁
      (pushforwardOverIso hpush).hom).val =
      pullback.lift (lift (fst (KO r : SSet.{u}) S₁ ≫ e₀ r) (snd _ _) ≫
        (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πM) S₁ (𝟙 S₁)).val) (fst _ _)
        (by
          have hg : (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πM) S₁ (𝟙 S₁)).val ≫ πM =
              fst O S₁ := by
            have hp := (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πM) S₁ (𝟙 S₁)).property
            dsimp only [Over.mk_left, Over.mk_hom] at hp
            exact hp.trans (Category.comp_id _)
          rw [Category.assoc, hg]; simp) ≫ evM := by
    dsimp only [pushforwardOverIso]
    exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [hhom] at hv₂
  have hsec := congrArg (lift (𝟙 (KO r : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫ ·) hv₂
  dsimp only at hsec
  rw [← Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] at hsec
  rw [← hsec, ← Category.assoc _ _ evM]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
      ← Category.assoc, ← Category.assoc]
    have h1 : (lift (𝟙 (KO r : SSet.{u})) (stdSimplex.isTerminalObj₀.from (KO r : SSet.{u})) ≫
        ((KO r : SSet.{u}) ◁ SSet.yonedaEquiv.symm v)) ≫
          lift (fst (KO r : SSet.{u}) S₁ ≫ e₀ r) (snd _ _) =
        lift (e₀ r) (stdSimplex.isTerminalObj₀.from (KO r : SSet.{u})) ≫
          (O ◁ SSet.yonedaEquiv.symm v) := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [S₁]; simp
      · simp
    dsimp only [Over.mk_left]
    rw [h1, Category.assoc]
    change lift (e₀ r) (stdSimplex.isTerminalObj₀.from (KO r : SSet.{u})) ≫
      ((Over.mk (𝟙 O)).left ◁ SSet.yonedaEquiv.symm v) ≫ _ = _
    rw [← overMappingSpaceHomEquiv_naturality,
      Category.comp_id, hv₁, ← Category.assoc, CartesianMonoidalCategory.lift_fst]
  · dsimp only [S₁]; simp

/-- The full subcomplex `ModTilde ⊆ MMod` spanned by vertices satisfying `FiberPreservesInert`. -/
def ModTilde (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    {MMod : SSet.{u}} (πM : MMod ⟶ O) (evM : pullback πM (e₀ r) ⟶ C) :
    MMod.Subcomplex :=
  fullSubcategory MMod fun v ↦
    FiberPreservesInert r q (KO r : SSet.{u}) (e₀ r) (e₁ r) MMod πM evM
      (HomotopyCategory.objEquiv v)

/-- The inert edge predicate on `ModTilde` (matching `HASpec.operadicModuleTildeAlgebras`). -/
def InertEdgeModTilde (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    {MMod : SSet.{u}} (πM : MMod ⟶ O) (evM : pullback πM (e₀ r) ⟶ C)
    (e : (Δ[1] : SSet.{u}) ⟶ (ModTilde r q πM evM : SSet.{u})) : Prop :=
  IsInertEdge r (e ≫ (ModTilde r q πM evM).ι ≫ πM) ∧
  ∀ (fTilde : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hf : fTilde ≫ e₀ r = e ≫ (ModTilde r q πM evM).ι ≫ πM),
    IsEquivalenceEdge (fTilde ≫ e₁ r) →
    IsInertEdge (q ≫ r)
      (pullback.lift (e ≫ (ModTilde r q πM evM).ι) fTilde
        (by simpa [Category.assoc] using hf.symm) ≫ evM)

/-- The full subcomplex `AlgModTilde ⊆ overMappingSpace (Over.mk (𝟙 O)) (Over.mk (ModTilde.ι ≫ πM))`. -/
def AlgModTilde (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    {MMod : SSet.{u}} (πM : MMod ⟶ O) (evM : pullback πM (e₀ r) ⟶ C) :
    (overMappingSpace (Over.mk (𝟙 O)) (Over.mk ((ModTilde r q πM evM).ι ≫ πM))).Subcomplex :=
  fullSubcategory _ fun F ↦
    ∀ e : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r e →
      InertEdgeModTilde r q πM evM
        (e ≫ (overMappingSpaceVertexEquiv (Over.mk (𝟙 O))
          (Over.mk ((ModTilde r q πM evM).ι ≫ πM)) (HomotopyCategory.objEquiv F)).left)

/-- The isomorphism `AlgModTilde ≅ AlgKO` induced by the pushforward universal property. -/
def algModTildeIsoAlgKO {MMod : SSet.{u}} {πM : MMod ⟶ O}
    {evM : pullback πM (e₀ r) ⟶ C}
    {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}
    (hpush : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q MMod πM evM hevM) :
    (AlgModTilde r q πM evM : SSet.{u}) ≅ (AlgKO r q : SSet.{u}) := by
  let MT := ModTilde r q πM evM
  let S_MT := overMappingSpace (Over.mk (𝟙 O)) (Over.mk (MT.ι ≫ πM))
  let S_M := overMappingSpace (Over.mk (𝟙 O)) (Over.mk πM)
  let S_K := overMappingSpace (Over.mk (e₁ r)) (Over.mk q)
  let Φ : S_M ≅ S_K := pushforwardOverIso hpush
  let jMT : S_MT ⟶ S_M :=
    (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πM) S_MT).symm
      ⟨(overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk (MT.ι ≫ πM)) S_MT (𝟙 S_MT)).val ≫ MT.ι,
        by
          have h := (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk (MT.ι ≫ πM)) S_MT (𝟙 S_MT)).property
          simpa [Category.assoc] using h⟩
  have hjMT_mono : Mono jMT := by
    refine ⟨fun {Z} a b hab ↦ ?_⟩
    apply (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk (MT.ι ≫ πM)) Z).injective
    apply Subtype.ext
    apply (cancel_mono MT.ι).1
    have h1 := congrArg (fun k ↦ (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πM) Z k).val) hab
    rw [overMappingSpaceHomEquiv_naturality, overMappingSpaceHomEquiv_naturality] at h1
    have hjval : (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πM) S_MT jMT).val =
        (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk (MT.ι ≫ πM)) S_MT (𝟙 S_MT)).val ≫
          MT.ι := by
      dsimp only [jMT]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [hjval, ← Category.assoc, ← Category.assoc,
      ← overMappingSpaceHomEquiv_naturality, ← overMappingSpaceHomEquiv_naturality,
      Category.comp_id, Category.comp_id] at h1
    exact h1
  have hjMT_vertex (v : S_MT _⦋0⦌) :
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk πM) (jMT.app (op ⦋0⦌) v)).left =
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk (MT.ι ≫ πM)) v).left ≫ MT.ι := by
    have hv1 : (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk (MT.ι ≫ πM)) Δ[0]
        (SSet.yonedaEquiv.symm v)).val =
        fst O Δ[0] ≫ (overMappingSpaceVertexEquiv _ _ v).left := by
      have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
        (Over.mk (𝟙 O)) (Over.mk (MT.ι ≫ πM)) (overMappingSpaceVertexEquiv _ _ v)
      rwa [Equiv.symm_apply_apply] at h
    have hv2 : (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πM) Δ[0]
        (SSet.yonedaEquiv.symm (jMT.app (op ⦋0⦌) v))).val =
        fst O Δ[0] ≫ (overMappingSpaceVertexEquiv _ _ (jMT.app (op ⦋0⦌) v)).left := by
      have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
        (Over.mk (𝟙 O)) (Over.mk πM) (overMappingSpaceVertexEquiv _ _ (jMT.app (op ⦋0⦌) v))
      rwa [Equiv.symm_apply_apply] at h
    have hnat : SSet.yonedaEquiv.symm (jMT.app (op ⦋0⦌) v) = SSet.yonedaEquiv.symm v ≫ jMT :=
      (SSet.yonedaEquiv_symm_comp _ _).symm
    rw [hnat, overMappingSpaceHomEquiv_naturality] at hv2
    dsimp only [jMT] at hv2
    rw [Equiv.apply_symm_apply, ← Category.assoc, ← overMappingSpaceHomEquiv_naturality,
      Category.comp_id, hv1, Category.assoc] at hv2
    have hsec := congrArg (lift (𝟙 O) (stdSimplex.isTerminalObj₀.from O) ≫ ·) hv2
    simpa [← Category.assoc] using hsec.symm
  have hfwd_range : Subcomplex.range ((AlgModTilde r q πM evM).ι ≫ jMT ≫ Φ.hom) ≤ AlgKO r q := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
    change ∀ u : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}), IsInertEdgeKO r u →
      IsInertEdge (q ≫ r) (u ≫ (overMappingSpaceVertexEquiv (Over.mk (e₁ r)) (Over.mk q)
        (((AlgModTilde r q πM evM).ι ≫ jMT ≫ Φ.hom).app (op ⦋0⦌) v)).left)
    intro u hu
    let F : O ⟶ (MT : SSet.{u}) :=
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk (MT.ι ≫ πM)) v.1).left
    have hF_w : F ≫ MT.ι ≫ πM = 𝟙 O := by
      simpa using Over.w (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk (MT.ι ≫ πM)) v.1)
    have hF_alg : ∀ e : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r e → InertEdgeModTilde r q πM evM (e ≫ F) :=
      (HigherToposTheory.mem_fullSubcategory_obj_zero _ v.1).1 v.2
    have hval : (overMappingSpaceVertexEquiv (Over.mk (e₁ r)) (Over.mk q)
        (((AlgModTilde r q πM evM).ι ≫ jMT ≫ Φ.hom).app (op ⦋0⦌) v)).left =
        pullback.lift (e₀ r ≫ F ≫ MT.ι) (𝟙 (KO r : SSet.{u})) (by
          rw [Category.assoc, Category.assoc, hF_w, Category.comp_id, Category.id_comp]) ≫ evM := by
      change (overMappingSpaceVertexEquiv _ _ (Φ.hom.app (op ⦋0⦌) (jMT.app (op ⦋0⦌) v.1))).left = _
      rw [pushforwardOverIso_vertex hpush]
      congr 1
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, hjMT_vertex]
      · simp
    rw [hval]
    obtain ⟨τ, hτ1, hτ20, hτ21, hτ00, hτ01⟩ := exists_factor_inertEdgeKO u hu
    let f : (KO r : SSet.{u}) ⟶ C :=
      pullback.lift (e₀ r ≫ F ≫ MT.ι) (𝟙 (KO r : SSet.{u})) (by
        rw [Category.assoc, Category.assoc, hF_w, Category.comp_id, Category.id_comp]) ≫ evM
    rw [← hτ1, Category.assoc]
    refine isInertEdge_of_simplex (τ ≫ f) ?_ ?_
    · rw [← Category.assoc]
      let x0 : O _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ u ≫ e₀ r)
      have hx0_mem : FiberPreservesInert r q (KO r : SSet.{u}) (e₀ r) (e₁ r) MMod πM evM
          ((F ≫ MT.ι).app (op ⦋0⦌) x0) :=
        (HigherToposTheory.mem_fullSubcategory_obj_zero _ ((F ≫ MT.ι).app (op ⦋0⦌) x0)).1
          (F.app (op ⦋0⦌) x0).2
      let vx : (Δ[0] : SSet.{u}) ⟶ MMod := SSet.yonedaEquiv.symm ((F ≫ MT.ι).app (op ⦋0⦌) x0)
      have hvx_π : vx ≫ πM = SSet.const x0 := by
        dsimp only [vx]
        rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
        have h : ((F ≫ MT.ι) ≫ πM).app (op ⦋0⦌) x0 = x0 := by
          rw [Category.assoc, hF_w]; rfl
        exact congrArg SSet.const h
      let eFib : (Δ[1] : SSet.{u}) ⟶ pullback (vx ≫ πM) (e₀ r) :=
        pullback.lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.δ 2 ≫ τ) (by
          rw [hvx_π, SSet.comp_const, Category.assoc, hτ20])
      have heFib_eq : eFib ≫ pullback.map (vx ≫ πM) (e₀ r) πM (e₀ r) vx (𝟙 _) (𝟙 O)
          (by simp) (by simp) ≫ evM = (stdSimplex.δ 2 ≫ τ) ≫ f := by
        dsimp only [f]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, eFib]
          rw [← Category.assoc (stdSimplex.δ 2), ← Category.assoc (stdSimplex.δ 2 ≫ τ),
            Category.assoc (stdSimplex.δ 2), hτ20]
          dsimp only [vx]
          rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.const_comp]
        · simp [eFib]
      rw [← heFib_eq]
      refine hx0_mem eFib ?_ ?_
      · rw [← Category.assoc, pullback.lift_snd, Category.assoc, hτ20]
        exact isInertEdge_const x0
      · rw [← Category.assoc, pullback.lift_snd, Category.assoc, hτ21]
        exact hu.2
    · rw [← Category.assoc]
      have hMT := (hF_alg (u ≫ e₀ r) hu.1).2 (stdSimplex.δ 0 ≫ τ)
        (by rw [Category.assoc, hτ00, Category.assoc, Category.assoc, hF_w, Category.comp_id])
        (by rw [Category.assoc, hτ01]; exact isEquivalenceEdge_const _)
      have heq : pullback.lift ((u ≫ e₀ r) ≫ F ≫ MT.ι) (stdSimplex.δ 0 ≫ τ)
          (by
            rw [Category.assoc, Category.assoc, Category.assoc F, hF_w, Category.comp_id,
              Category.assoc, hτ00]) ≫
          evM = (stdSimplex.δ 0 ≫ τ) ≫ f := by
        dsimp only [f]
        rw [← Category.assoc (stdSimplex.δ 0 ≫ τ)]
        congr 1
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.assoc (stdSimplex.δ 0 ≫ τ), pullback.lift_fst,
            ← Category.assoc (stdSimplex.δ 0 ≫ τ), Category.assoc (stdSimplex.δ 0), hτ00]
        · simp
      have hMT' : IsInertEdge (q ≫ r)
          (pullback.lift ((u ≫ e₀ r) ≫ F ≫ MT.ι) (stdSimplex.δ 0 ≫ τ)
            (by rw [Category.assoc, Category.assoc, Category.assoc F, hF_w, Category.comp_id,
              Category.assoc, hτ00]) ≫ evM) := hMT
      exact heq ▸ hMT'
  let fwd : (AlgModTilde r q πM evM : SSet.{u}) ⟶ (AlgKO r q : SSet.{u}) :=
    Subcomplex.lift ((AlgModTilde r q πM evM).ι ≫ jMT ≫ Φ.hom) hfwd_range
  let famM : O ⊗ (AlgKO r q : SSet.{u}) ⟶ MMod :=
    (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πM) (AlgKO r q : SSet.{u})
      ((AlgKO r q).ι ≫ Φ.inv)).val
  have hfamM_w : famM ≫ πM = fst O (AlgKO r q : SSet.{u}) := by
    simpa using (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πM) (AlgKO r q : SSet.{u})
      ((AlgKO r q).ι ≫ Φ.inv)).property
  have hfamM_range : Subcomplex.range famM ≤ MT := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ famM fun xy ↦ ?_
    rcases xy with ⟨x, y⟩
    let vM : S_M _⦋0⦌ := ((AlgKO r q).ι ≫ Φ.inv).app (op ⦋0⦌) y
    let Fy : O ⟶ MMod := (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk πM) vM).left
    have hFy_w : Fy ≫ πM = 𝟙 O := by
      simpa using Over.w (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk πM) vM)
    have hfamM_app : famM.app (op ⦋0⦌) (x, y) = Fy.app (op ⦋0⦌) x := by
      have hv : (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πM) Δ[0]
          (SSet.yonedaEquiv.symm vM)).val = fst O Δ[0] ≫ Fy := by
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (𝟙 O)) (Over.mk πM) (overMappingSpaceVertexEquiv _ _ vM)
        rwa [Equiv.symm_apply_apply] at h
      have hnat : SSet.yonedaEquiv.symm vM = SSet.yonedaEquiv.symm y ≫ (AlgKO r q).ι ≫ Φ.inv :=
        (SSet.yonedaEquiv_symm_comp _ _).symm
      rw [hnat, overMappingSpaceHomEquiv_naturality] at hv
      have h1 := congrArg (fun f : (O ⊗ (Δ[0] : SSet.{u})) ⟶ MMod ↦
          f.app (op ⦋0⦌) (x, (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌))) hv
      dsimp only [famM]
      have hpt0 : ((O ◁ SSet.yonedaEquiv.symm y) ≫ famM).app (op ⦋0⦌)
          (x, (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)) =
          famM.app (op ⦋0⦌) (x, y) := by
        change famM.app (op ⦋0⦌) (x, (SSet.yonedaEquiv.symm y).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) = _
        congr 2
        exact SSet.yonedaEquiv_const y
      exact hpt0.symm.trans h1
    change FiberPreservesInert r q (KO r : SSet.{u}) (e₀ r) (e₁ r) MMod πM evM
      (famM.app (op ⦋0⦌) (x, y))
    rw [hfamM_app]
    intro e he0 he1
    let u : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}) := e ≫ pullback.snd _ _
    have hfy_eq : (overMappingSpaceVertexEquiv (Over.mk (e₁ r)) (Over.mk q) y.1).left =
        pullback.lift (e₀ r ≫ Fy) (𝟙 (KO r : SSet.{u})) (by
          rw [Category.assoc, hFy_w, Category.comp_id, Category.id_comp]) ≫ evM := by
      have hback : Φ.hom.app (op ⦋0⦌) vM = y.1 := by
        change (Φ.inv ≫ Φ.hom).app (op ⦋0⦌) y.1 = y.1
        rw [Φ.inv_hom_id]; rfl
      rw [← hback, pushforwardOverIso_vertex hpush]
    have hfy_inert : IsInertEdge (q ≫ r)
        (u ≫ (overMappingSpaceVertexEquiv (Over.mk (e₁ r)) (Over.mk q) y.1).left) :=
      prop_of_mapsOver y u ⟨he0, he1⟩
    rw [hfy_eq] at hfy_inert
    have heq : e ≫ pullback.map (SSet.yonedaEquiv.symm (Fy.app (op ⦋0⦌) x) ≫ πM) (e₀ r) πM (e₀ r)
        (SSet.yonedaEquiv.symm (Fy.app (op ⦋0⦌) x)) (𝟙 _) (𝟙 O) (by simp) (by simp) ≫ evM =
        u ≫ pullback.lift (e₀ r ≫ Fy) (𝟙 (KO r : SSet.{u})) (by
          rw [Category.assoc, hFy_w, Category.comp_id, Category.id_comp]) ≫ evM := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc]
        have hcond := congrArg (e ≫ ·)
          (pullback.condition (f := SSet.yonedaEquiv.symm (Fy.app (op ⦋0⦌) x) ≫ πM) (g := e₀ r))
        have hπ : SSet.yonedaEquiv.symm (Fy.app (op ⦋0⦌) x) ≫ πM = SSet.const x := by
          rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
          have h : (Fy ≫ πM).app (op ⦋0⦌) x = x := by rw [hFy_w]; rfl
          exact congrArg SSet.const h
        have hu0 : u ≫ e₀ r = SSet.const x := by
          calc u ≫ e₀ r
              = e ≫ pullback.fst (SSet.yonedaEquiv.symm (Fy.app (op ⦋0⦌) x) ≫ πM) (e₀ r) ≫
                  (SSet.yonedaEquiv.symm (Fy.app (op ⦋0⦌) x) ≫ πM) := by
                dsimp only [u]; rw [Category.assoc, ← hcond]
            _ = e ≫ pullback.fst _ _ ≫ SSet.const x :=
                congrArg (e ≫ pullback.fst _ _ ≫ ·) hπ
            _ = SSet.const x := by rw [← Category.assoc, SSet.comp_const]
        have h1 : (u ≫ e₀ r) ≫ Fy = SSet.const (Fy.app (op ⦋0⦌) x) := by
          rw [hu0, SSet.const_comp]
        have h2 : (e ≫ pullback.fst (SSet.yonedaEquiv.symm (Fy.app (op ⦋0⦌) x) ≫ πM) (e₀ r)) ≫
            SSet.yonedaEquiv.symm (Fy.app (op ⦋0⦌) x) = SSet.const (Fy.app (op ⦋0⦌) x) := by
          calc (e ≫ pullback.fst (SSet.yonedaEquiv.symm (Fy.app (op ⦋0⦌) x) ≫ πM) (e₀ r)) ≫
                SSet.yonedaEquiv.symm (Fy.app (op ⦋0⦌) x)
              = (e ≫ pullback.fst _ _) ≫ SSet.const (Fy.app (op ⦋0⦌) x) :=
                congrArg (_ ≫ ·) (SSet.yonedaEquiv_symm_zero _)
            _ = SSet.const (Fy.app (op ⦋0⦌) x) := SSet.comp_const _ _
        exact h2.trans (by rw [← h1, Category.assoc])
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.comp_id,
          Category.comp_id]
    rwa [heq]
  let bwdMT : (AlgKO r q : SSet.{u}) ⟶ S_MT :=
    (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk (MT.ι ≫ πM)) (AlgKO r q : SSet.{u})).symm
      ⟨Subcomplex.lift famM hfamM_range, by
        change Subcomplex.lift famM hfamM_range ≫ MT.ι ≫ πM = fst O _ ≫ 𝟙 O
        rw [← Category.assoc, Subcomplex.lift_ι, hfamM_w, Category.comp_id]⟩
  have hbwdMT_j : bwdMT ≫ jMT = (AlgKO r q).ι ≫ Φ.inv := by
    apply (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πM) _).injective
    apply Subtype.ext
    dsimp only [bwdMT, jMT]
    rw [overMappingSpaceHomEquiv_naturality, Equiv.apply_symm_apply, ← Category.assoc,
      ← overMappingSpaceHomEquiv_naturality, Category.comp_id, Equiv.apply_symm_apply,
      Subcomplex.lift_ι]
  have hbwd_range : Subcomplex.range bwdMT ≤ AlgModTilde r q πM evM := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ bwdMT fun y ↦ ?_
    change ∀ e : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r e →
      InertEdgeModTilde r q πM evM
        (e ≫ (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk (MT.ι ≫ πM))
          (bwdMT.app (op ⦋0⦌) y)).left)
    intro e he
    let F := (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk (MT.ι ≫ πM))
      (bwdMT.app (op ⦋0⦌) y)).left
    have hFw : F ≫ MT.ι ≫ πM = 𝟙 O := by
      simpa using Over.w (overMappingSpaceVertexEquiv _ _ (bwdMT.app (op ⦋0⦌) y))
    refine ⟨?_, fun fTilde hf hf1 ↦ ?_⟩
    · change IsInertEdge r ((e ≫ F) ≫ MT.ι ≫ πM)
      simpa [Category.assoc, hFw] using he
    · have hfy_eq : (overMappingSpaceVertexEquiv (Over.mk (e₁ r)) (Over.mk q) y.1).left =
          pullback.lift (e₀ r ≫ F ≫ MT.ι) (𝟙 (KO r : SSet.{u})) (by
            rw [Category.assoc, Category.assoc, hFw, Category.comp_id, Category.id_comp]) ≫ evM := by
        have hback : Φ.hom.app (op ⦋0⦌) (jMT.app (op ⦋0⦌) (bwdMT.app (op ⦋0⦌) y)) = y.1 := by
          have h1 : (bwdMT ≫ jMT ≫ Φ.hom).app (op ⦋0⦌) y = y.1 := by
            rw [← Category.assoc, hbwdMT_j, Category.assoc, Φ.inv_hom_id, Category.comp_id]; rfl
          exact h1
        rw [← hback, pushforwardOverIso_vertex hpush]
        congr 1
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst, hjMT_vertex]
        · simp
      have hfTilde_inert : IsInertEdgeKO r fTilde :=
        ⟨by rw [hf, Category.assoc, hFw, Category.comp_id]; exact he,
          isInertEdge_of_isEquivalenceEdge hf1⟩
      have hfy_inert := prop_of_mapsOver y fTilde hfTilde_inert
      rw [hfy_eq] at hfy_inert
      have heq : pullback.lift ((e ≫ F) ≫ MT.ι) fTilde (by simpa [Category.assoc] using hf.symm) ≫
          evM = fTilde ≫ pullback.lift (e₀ r ≫ F ≫ MT.ι) (𝟙 (KO r : SSet.{u})) (by
            rw [Category.assoc, Category.assoc, hFw, Category.comp_id, Category.id_comp]) ≫ evM := by
        rw [← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · change fTilde ≫ e₀ r = (e ≫ F) ≫ MT.ι ≫ πM at hf
          rw [pullback.lift_fst, Category.assoc fTilde, pullback.lift_fst, ← Category.assoc, hf,
            Category.assoc e F (MT.ι ≫ πM), hFw, Category.comp_id, Category.assoc]
        · simp
      exact heq.symm ▸ hfy_inert
  let bwd : (AlgKO r q : SSet.{u}) ⟶ (AlgModTilde r q πM evM : SSet.{u}) :=
    Subcomplex.lift bwdMT hbwd_range
  refine ⟨fwd, bwd, ?_, ?_⟩
  · apply (cancel_mono (AlgModTilde r q πM evM).ι).1
    apply (cancel_mono jMT).1
    rw [Category.id_comp, Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc, hbwdMT_j,
      ← Category.assoc]
    dsimp only [fwd]
    rw [Subcomplex.lift_ι, Category.assoc, Category.assoc, Φ.hom_inv_id, Category.comp_id]
  · apply (cancel_mono (AlgKO r q).ι).1
    rw [Category.id_comp, Category.assoc, Subcomplex.lift_ι, ← Category.assoc]
    dsimp only [bwd]
    rw [Subcomplex.lift_ι, ← Category.assoc, hbwdMT_j, Category.assoc,
      Φ.inv_hom_id, Category.comp_id]

/-- The full subcomplex of `overMappingSpace (Over.mk (fst O Δ[1])) (Over.mk q)` spanned by arrows
of `O`-algebras in `C`. -/
def AlgM1 (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) :
    (overMappingSpace (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q)).Subcomplex :=
  mapsOverSubcomplex (fst O (Δ[1] : SSet.{u})) q fun F₁ ↦
    IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const v0) ≫ F₁) ∧
    IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const v1) ≫ F₁)

/-- The canonical isomorphism between `AlgM1 r q` and `Fun(Δ¹, Alg_{/O}(C))`. -/
def algM1IsoArrowAlg (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) :
    (AlgM1 r q : SSet.{u}) ≅
      (ihom (Δ[1] : SSet.{u})).obj (relativeAlgebraSubcomplex r (𝟙 O) q : SSet.{u}) := by
  let FunOver := overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)
  let Alg := relativeAlgebraSubcomplex r (𝟙 O) q
  let S_M1 := overMappingSpace (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q)
  let toArrow (Y : SSet.{u}) (h : Y ⟶ S_M1) : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj FunOver :=
    let F := overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) Y h
    curry ((overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) ((Δ[1] : SSet.{u}) ⊗ Y)).symm
      ⟨lift (lift (fst O _) (snd O _ ≫ fst (Δ[1] : SSet.{u}) Y)) (snd O _ ≫ snd _ _) ≫ F.val, by
        rw [Category.assoc, F.property]; simp⟩)
  let fromArrow (Y : SSet.{u}) (h : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj FunOver) : Y ⟶ S_M1 :=
    let G := overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) ((Δ[1] : SSet.{u}) ⊗ Y) (uncurry h)
    (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) Y).symm
      ⟨lift (fst _ _ ≫ fst O (Δ[1] : SSet.{u}))
          (lift (fst _ _ ≫ snd O (Δ[1] : SSet.{u})) (snd _ _)) ≫ G.val, by
        rw [Category.assoc, G.property]; simp⟩
  have htf (Y : SSet.{u}) (h : Y ⟶ S_M1) : fromArrow Y (toArrow Y h) = h := by
    apply (overMappingSpaceHomEquiv _ _ Y).injective
    apply Subtype.ext; dsimp only [fromArrow]
    rw [Equiv.apply_symm_apply]
    have huc : (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) ((Δ[1] : SSet.{u}) ⊗ Y)
        (uncurry (toArrow Y h))).val =
        lift (lift (fst O _) (snd O _ ≫ fst (Δ[1] : SSet.{u}) Y)) (snd O _ ≫ snd _ _) ≫
          (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) Y h).val := by
      dsimp only [toArrow]; rw [uncurry_curry, Equiv.apply_symm_apply]
    simp only [huc, ← Category.assoc]
    have hid : lift (fst _ _ ≫ fst O (Δ[1] : SSet.{u}))
        (lift (fst _ _ ≫ snd O (Δ[1] : SSet.{u})) (snd _ _)) ≫
        lift (lift (fst O _) (snd O _ ≫ fst (Δ[1] : SSet.{u}) Y)) (snd O _ ≫ snd _ _) =
        𝟙 ((O ⊗ Δ[1]) ⊗ Y) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp
    dsimp only [Over.mk_left]
    rw [hid, Category.id_comp]
  have hft (Y : SSet.{u}) (h : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj FunOver) :
      toArrow Y (fromArrow Y h) = h := by
    apply uncurry_injective; dsimp only [toArrow]
    rw [uncurry_curry]
    apply (overMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    have hae : (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) Y
        (fromArrow Y h)).val =
        lift (fst _ _ ≫ fst O (Δ[1] : SSet.{u}))
          (lift (fst _ _ ≫ snd O (Δ[1] : SSet.{u})) (snd _ _)) ≫
        (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) ((Δ[1] : SSet.{u}) ⊗ Y)
          (uncurry h)).val := by
      dsimp only [fromArrow]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    simp only [hae, ← Category.assoc]
    have hid : lift (lift (fst O _) (snd O _ ≫ fst (Δ[1] : SSet.{u}) Y)) (snd O _ ≫ snd _ _) ≫
        lift (fst _ _ ≫ fst O (Δ[1] : SSet.{u}))
          (lift (fst _ _ ≫ snd O (Δ[1] : SSet.{u})) (snd _ _)) =
        𝟙 (O ⊗ (Δ[1] ⊗ Y)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    dsimp only [Over.mk_left]
    rw [hid, Category.id_comp]
  have hnat_to {Y Z : SSet.{u}} (a : Y ⟶ Z) (h : Z ⟶ S_M1) :
      toArrow Y (a ≫ h) = a ≫ toArrow Z h := by
    apply uncurry_injective
    rw [uncurry_natural_left]
    dsimp only [toArrow]
    rw [uncurry_curry, uncurry_curry]
    apply (overMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [overMappingSpaceHomEquiv_naturality, overMappingSpaceHomEquiv_naturality,
      Equiv.apply_symm_apply]
    dsimp only
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  have hnat_from {Y Z : SSet.{u}} (a : Y ⟶ Z) (h : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj FunOver) :
      fromArrow Y (a ≫ h) = a ≫ fromArrow Z h := by
    have := congrArg (fromArrow Y) (hnat_to a (fromArrow Z h))
    rw [htf, hft] at this
    exact this.symm
  let eAmb : S_M1 ≅ (ihom (Δ[1] : SSet.{u})).obj FunOver :=
    { hom := toArrow S_M1 (𝟙 S_M1)
      inv := fromArrow _ (𝟙 _)
      hom_inv_id := by rw [← hnat_from, Category.comp_id, htf]
      inv_hom_id := by rw [← hnat_to, Category.comp_id, hft] }
  have hfwd_range : Subcomplex.range (uncurry ((AlgM1 r q).ι ≫ eAmb.hom)) ≤ Alg := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun ⟨t, y⟩ ↦ ?_
    rw [Category.id_comp]
    let Fy := (overMappingSpaceVertexEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) y.1).left
    have hFy : IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const v0) ≫ Fy) ∧
        IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const v1) ≫ Fy) :=
      prop_of_mapsOver y
    have hvertex : (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q)
        ((uncurry ((AlgM1 r q).ι ≫ eAmb.hom)).app (op ⦋0⦌) (t, y))).left =
        lift (𝟙 O) (SSet.const t) ≫ Fy := by
      have hv1 : (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) Δ[0]
          (SSet.yonedaEquiv.symm y.1)).val = fst (O ⊗ Δ[1]) Δ[0] ≫ Fy := by
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) (overMappingSpaceVertexEquiv _ _ y.1)
        rwa [Equiv.symm_apply_apply] at h
      let ty : ((Δ[1] : SSet.{u}) ⊗ (AlgM1 r q : SSet.{u})) _⦋0⦌ := (t, y)
      let pt : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (AlgM1 r q : SSet.{u}) :=
        SSet.yonedaEquiv.symm ty
      have hv2 : (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) Δ[0]
          (pt ≫ uncurry ((AlgM1 r q).ι ≫ eAmb.hom))).val =
          fst O Δ[0] ≫ (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q)
            ((uncurry ((AlgM1 r q).ι ≫ eAmb.hom)).app (op ⦋0⦌) (t, y))).left := by
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (𝟙 O)) (Over.mk q)
          (overMappingSpaceVertexEquiv _ _ ((uncurry ((AlgM1 r q).ι ≫ eAmb.hom)).app (op ⦋0⦌) (t, y)))
        rw [Equiv.symm_apply_apply] at h
        have hpt_eq : SSet.yonedaEquiv.symm ((uncurry ((AlgM1 r q).ι ≫ eAmb.hom)).app (op ⦋0⦌) ty) =
            pt ≫ uncurry ((AlgM1 r q).ι ≫ eAmb.hom) := (SSet.yonedaEquiv_symm_comp _ _).symm
        rwa [hpt_eq] at h
      have h3 : (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) Δ[0]
          (pt ≫ uncurry ((AlgM1 r q).ι ≫ eAmb.hom))).val =
          fst O Δ[0] ≫ lift (𝟙 O) (SSet.const t) ≫ Fy := by
        rw [overMappingSpaceHomEquiv_naturality]
        have he : uncurry ((AlgM1 r q).ι ≫ eAmb.hom) = uncurry (toArrow _ (AlgM1 r q).ι) := by
          dsimp only [eAmb]; rw [← hnat_to, Category.comp_id]
        rw [he]; dsimp only [toArrow]
        rw [uncurry_curry, Equiv.apply_symm_apply, ← Category.assoc]
        have hpt_fst : pt ≫ fst (Δ[1] : SSet.{u}) (AlgM1 r q : SSet.{u}) = SSet.const t := by
          dsimp only [pt]; rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]; rfl
        have hpt_snd : pt ≫ snd (Δ[1] : SSet.{u}) (AlgM1 r q : SSet.{u}) = SSet.const y := by
          dsimp only [pt]; rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]; rfl
        have hcomm : (O ◁ pt) ≫
            lift (lift (fst O _) (snd O _ ≫ fst (Δ[1] : SSet.{u}) _)) (snd O _ ≫ snd _ _) =
            lift (fst O Δ[0] ≫ lift (𝟙 O) (SSet.const t)) (snd O Δ[0]) ≫
              ((O ⊗ Δ[1]) ◁ (SSet.yonedaEquiv.symm y)) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp [hpt_fst, SSet.comp_const]
          · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
              CartesianMonoidalCategory.whiskerLeft_snd,
              CartesianMonoidalCategory.whiskerLeft_snd_assoc, hpt_snd, SSet.comp_const]
            rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.comp_const]
        change ((O ◁ pt) ≫ lift (lift (fst O _) (snd O _ ≫ fst (Δ[1] : SSet.{u}) _)) (snd O _ ≫ snd _ _)) ≫ _ = _
        rw [hcomm, Category.assoc]
        change lift (fst O Δ[0] ≫ lift (𝟙 O) (SSet.const t)) (snd O Δ[0]) ≫
          ((Over.mk (fst O (Δ[1] : SSet.{u}))).left ◁ (SSet.yonedaEquiv.symm y)) ≫ _ = _
        rw [← overMappingSpaceHomEquiv_naturality, SSet.yonedaEquiv_symm_comp]
        change lift (fst O Δ[0] ≫ lift (𝟙 O) (SSet.const t)) (snd O Δ[0]) ≫
          (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) Δ[0]
            (SSet.yonedaEquiv.symm y.1)).val = _
        rw [hv1, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc]
      have h4 := congrArg (lift (𝟙 O) (stdSimplex.isTerminalObj₀.from O) ≫ ·) (hv2.symm.trans h3)
      simpa [← Category.assoc] using h4
    change IsOperadMap r (q ≫ r) (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q)
      ((uncurry ((AlgM1 r q).ι ≫ eAmb.hom)).app (op ⦋0⦌) (t, y))).left
    rw [hvertex]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact hFy.1
    · exact hFy.2
  have hbwd_range : Subcomplex.range ((ihom (Δ[1] : SSet.{u})).map Alg.ι ≫ eAmb.inv) ≤ AlgM1 r q := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun g ↦ ?_
    change IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const v0) ≫
        (overMappingSpaceVertexEquiv _ _ (((ihom (Δ[1] : SSet.{u})).map Alg.ι ≫ eAmb.inv).app
          (op ⦋0⦌) g)).left) ∧
      IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const v1) ≫
        (overMappingSpaceVertexEquiv _ _ (((ihom (Δ[1] : SSet.{u})).map Alg.ι ≫ eAmb.inv).app
          (op ⦋0⦌) g)).left)
    have hpt (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
        lift (𝟙 O) (SSet.const t) ≫
          (overMappingSpaceVertexEquiv _ _ (((ihom (Δ[1] : SSet.{u})).map Alg.ι ≫ eAmb.inv).app
            (op ⦋0⦌) g)).left =
        (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q)
          ((uncurry ((SSet.yonedaEquiv.symm g) ≫ (ihom (Δ[1] : SSet.{u})).map Alg.ι)).app
            (op ⦋0⦌) (t, stdSimplex.obj₀Equiv.symm 0))).left := by
      let u := ((ihom (Δ[1] : SSet.{u})).map Alg.ι ≫ eAmb.inv).app (op ⦋0⦌) g
      have hv1 : (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) Δ[0]
          (SSet.yonedaEquiv.symm u)).val =
          fst (O ⊗ Δ[1]) Δ[0] ≫ (overMappingSpaceVertexEquiv _ _ u).left := by
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) (overMappingSpaceVertexEquiv _ _ u)
        rwa [Equiv.symm_apply_apply] at h
      have hnat : SSet.yonedaEquiv.symm u =
          fromArrow Δ[0] (SSet.yonedaEquiv.symm g ≫ (ihom (Δ[1] : SSet.{u})).map Alg.ι) := by
        have hfr := hnat_from (SSet.yonedaEquiv.symm g ≫ (ihom (Δ[1] : SSet.{u})).map Alg.ι) (𝟙 _)
        rw [Category.comp_id] at hfr
        have hu' : SSet.yonedaEquiv.symm u =
            SSet.yonedaEquiv.symm g ≫ (ihom (Δ[1] : SSet.{u})).map Alg.ι ≫ eAmb.inv :=
          (SSet.yonedaEquiv_symm_comp _ _).symm
        rw [hu', ← Category.assoc, hfr]
      rw [hnat] at hv1
      dsimp only [fromArrow] at hv1
      rw [Equiv.apply_symm_apply] at hv1
      let t0 : ((Δ[1] : SSet.{u}) ⊗ Δ[0]) _⦋0⦌ := (t, stdSimplex.obj₀Equiv.symm 0)
      let pt : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[0] :=
        SSet.yonedaEquiv.symm t0
      have hv2 : (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) Δ[0]
          (pt ≫ uncurry (SSet.yonedaEquiv.symm g ≫ (ihom (Δ[1] : SSet.{u})).map Alg.ι))).val =
          fst O Δ[0] ≫ (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q)
            ((uncurry (SSet.yonedaEquiv.symm g ≫ (ihom (Δ[1] : SSet.{u})).map Alg.ι)).app
              (op ⦋0⦌) (t, stdSimplex.obj₀Equiv.symm 0))).left := by
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (𝟙 O)) (Over.mk q)
          (overMappingSpaceVertexEquiv _ _ ((uncurry (SSet.yonedaEquiv.symm g ≫
            (ihom (Δ[1] : SSet.{u})).map Alg.ι)).app (op ⦋0⦌) (t, stdSimplex.obj₀Equiv.symm 0)))
        rw [Equiv.symm_apply_apply] at h
        have hpt_eq : SSet.yonedaEquiv.symm ((uncurry (SSet.yonedaEquiv.symm g ≫
            (ihom (Δ[1] : SSet.{u})).map Alg.ι)).app (op ⦋0⦌) t0) =
            pt ≫ uncurry (SSet.yonedaEquiv.symm g ≫ (ihom (Δ[1] : SSet.{u})).map Alg.ι) :=
          (SSet.yonedaEquiv_symm_comp _ _).symm
        rwa [hpt_eq] at h
      rw [overMappingSpaceHomEquiv_naturality] at hv2
      have hsec := congrArg (lift (lift (𝟙 O) (SSet.const t)) (stdSimplex.isTerminalObj₀.from O) ≫ ·)
        hv1
      dsimp only at hsec
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst_assoc] at hsec
      rw [← hsec]
      have hsec2 := congrArg (lift (𝟙 O) (stdSimplex.isTerminalObj₀.from O) ≫ ·) hv2
      dsimp only at hsec2
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] at hsec2
      rw [← hsec2]
      have hpt_fst : pt ≫ fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) = SSet.const t := by
        dsimp only [pt]; rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]; rfl
      refine congrArg (· ≫ _) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext
        · simp [hpt_fst, SSet.comp_const]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hmem (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
        IsOperadMap r (q ≫ r)
          (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q)
            ((uncurry (SSet.yonedaEquiv.symm g ≫ (ihom (Δ[1] : SSet.{u})).map Alg.ι)).app
              (op ⦋0⦌) (t, stdSimplex.obj₀Equiv.symm 0))).left := by
      let z := (uncurry (SSet.yonedaEquiv.symm g)).app (op ⦋0⦌) (t, stdSimplex.obj₀Equiv.symm 0)
      have hz := prop_of_mapsOver z
      have hval_z : (uncurry (SSet.yonedaEquiv.symm g ≫ (ihom (Δ[1] : SSet.{u})).map Alg.ι)).app
          (op ⦋0⦌) (t, stdSimplex.obj₀Equiv.symm 0) = z.1 := by
        rw [uncurry_natural_right]; rfl
      rw [hval_z]
      exact ⟨by simpa [Category.id_comp] using hz.1, hz.2⟩
    exact ⟨(hpt v0).symm ▸ hmem v0, (hpt v1).symm ▸ hmem v1⟩
  let fwd : (AlgM1 r q : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (Alg : SSet.{u}) :=
    curry (Subcomplex.lift (uncurry ((AlgM1 r q).ι ≫ eAmb.hom)) hfwd_range)
  have hfwd : fwd ≫ (ihom (Δ[1] : SSet.{u})).map Alg.ι = (AlgM1 r q).ι ≫ eAmb.hom := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]
  let bwd : (ihom (Δ[1] : SSet.{u})).obj (Alg : SSet.{u}) ⟶ (AlgM1 r q : SSet.{u}) :=
    Subcomplex.lift ((ihom (Δ[1] : SSet.{u})).map Alg.ι ≫ eAmb.inv) hbwd_range
  have hm : Mono ((ihom (Δ[1] : SSet.{u})).map Alg.ι) := by
    refine ⟨fun {Z} a b h ↦ uncurry_injective ?_⟩
    apply (cancel_mono Alg.ι).1
    rw [← uncurry_natural_right, ← uncurry_natural_right, h]
  refine ⟨fwd, bwd, ?_, ?_⟩
  · apply (cancel_mono (AlgM1 r q).ι).1
    rw [Category.id_comp, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, hfwd,
      Category.assoc, eAmb.hom_inv_id, Category.comp_id]
  · apply (cancel_mono ((ihom (Δ[1] : SSet.{u})).map Alg.ι)).1
    rw [Category.id_comp, Category.assoc, hfwd, ← Category.assoc]
    have hbwd_ι : bwd ≫ (AlgM1 r q).ι = (ihom (Δ[1] : SSet.{u})).map Alg.ι ≫ eAmb.inv :=
      Subcomplex.lift_ι _ _
    rw [hbwd_ι, Category.assoc, eAmb.inv_hom_id, Category.comp_id]

theorem δ_one_comp_eq_const_edgeSource {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const (edgeSource f) := by
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp]

/-- Given `sSec : O ⟶ OPointed` and `γO : O ⊗ Δ[1] ⟶ KO` as in Notation 3.4.1.1,
the endpoints `γO|_{O × {0}}` and `γO|_{O × {1}}` send inert edges of `O` to inert edges of `KO`. -/
theorem isInertEdgeKO_comp_γO_endpoints (hr : IsInfinityOperad r)
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u}))
    (e : (Δ[1] : SSet.{u}) ⟶ O) (he : IsInertEdge r e) :
    IsInertEdgeKO r (e ≫ lift (𝟙 O) (SSet.const v0) ≫ γO) ∧
    IsInertEdgeKO r (e ≫ lift (𝟙 O) (SSet.const v1) ≫ γO) := by
  have hmax0 : lift (SSet.const v0 : O ⟶ Δ[1]) (SSet.const v0) ≫ intervalMax =
      SSet.const v0 := by
    ext d z; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
    apply OrderHom.ext; funext i; exact max_self _
  have hmax1 : lift (SSet.const v0 : O ⟶ Δ[1]) (SSet.const v1) ≫ intervalMax =
      SSet.const v1 := by
    ext d z; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
    apply OrderHom.ext; funext i; exact max_eq_right (Fin.zero_le _)
  have hγ0_e0 : lift (𝟙 O) (SSet.const v0) ≫ γO ≫ e₀ r =
      sSec ≫ (OPointed r).ι ≫ evalAtVertex v0 O := by
    change lift (𝟙 O) (SSet.const v0) ≫ γO ≫ (KO r).ι ≫ evalAtVertex v0 O =
      sSec ≫ (OPointed r).ι ≫ evalAtVertex v0 O
    rw [← Category.assoc γO, hγO, ← Category.assoc, comp_evalAtVertex, ← Category.assoc sSec,
      comp_evalAtVertex, uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
    have hstep0 : (lift (SSet.const v0) (𝟙 O) ≫ ((Δ[1] : SSet.{u}) ◁ lift (𝟙 O) (SSet.const v0))) ≫
        lift (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) =
        lift (SSet.const v0) (𝟙 O) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [CartesianMonoidalCategory.comp_lift, Category.assoc,
          CartesianMonoidalCategory.lift_snd_assoc,
          CartesianMonoidalCategory.whiskerLeft_snd_assoc]
        exact hmax0
      · simp
    rw [hstep0]
  have hγ1_e0 : lift (𝟙 O) (SSet.const v1) ≫ γO ≫ e₀ r = 𝟙 O := by
    change lift (𝟙 O) (SSet.const v1) ≫ γO ≫ (KO r).ι ≫ evalAtVertex v0 O = 𝟙 O
    rw [← Category.assoc γO, hγO, ← Category.assoc, comp_evalAtVertex, uncurry_natural_left,
      uncurry_curry, ← Category.assoc, ← Category.assoc]
    have hstep : (lift (SSet.const v0) (𝟙 O) ≫ ((Δ[1] : SSet.{u}) ◁ lift (𝟙 O) (SSet.const v1))) ≫
        lift (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) =
        lift (SSet.const v1) (𝟙 O) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [CartesianMonoidalCategory.comp_lift, Category.assoc,
          CartesianMonoidalCategory.lift_snd_assoc,
          CartesianMonoidalCategory.whiskerLeft_snd_assoc]
        exact hmax1
      · simp
    rw [hstep, ← comp_evalAtVertex, Category.assoc]
    exact hsSec
  have hv0 (x : O _⦋0⦌) : r.app (op ⦋0⦌) ((sSec ≫ (OPointed r).ι ≫ evalAtVertex v0 O).app
      (op ⦋0⦌) x) = ComposableArrows.mk₀ (FinitePointed.obj 0) := by
    have hmem : r.app (op ⦋0⦌) (edgeSource ((functionSpaceVertexEquiv Δ[1] O).symm
        ((sSec ≫ (OPointed r).ι).app (op ⦋0⦌) x))) =
        ComposableArrows.mk₀ (FinitePointed.obj 0) :=
      (HigherToposTheory.mem_fullSubcategory_obj_zero _ ((sSec ≫ (OPointed r).ι).app (op ⦋0⦌) x)).1
        (sSec.app (op ⦋0⦌) x).2
    have hsrc : edgeSource ((functionSpaceVertexEquiv Δ[1] O).symm
        ((sSec ≫ (OPointed r).ι).app (op ⦋0⦌) x)) =
        (sSec ≫ (OPointed r).ι ≫ evalAtVertex v0 O).app (op ⦋0⦌) x := by
      apply SSet.yonedaEquiv.symm.injective
      rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← δ_one_comp_eq_const_edgeSource,
        HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app, ← Category.assoc,
        ← SSet.const_comp]
      have hcomp : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ O) ≫ sSec ≫ (OPointed r).ι ≫ evalAtVertex v0 O =
          ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ O) ≫ sSec ≫ (OPointed r).ι) ≫ evalAtVertex v0 O := by
        rfl
      rw [hcomp, comp_evalAtVertex, uncurry_natural_left (SSet.const x), ← Category.assoc]
      refine congrArg (· ≫ uncurry (sSec ≫ (OPointed r).ι)) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const, v0]
      · simp [SSet.comp_const]
    rwa [← hsrc]
  constructor
  · refine ⟨?_, ?_⟩
    · rw [Category.assoc, Category.assoc, hγ0_e0]
      refine isInertEdge_of_over_zero hr ?_ ?_
      · have := hv0 (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e))
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        exact this
      · have := hv0 (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e))
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        exact this
    · rw [Category.assoc, Category.assoc, hγ₁, CartesianMonoidalCategory.lift_fst, Category.comp_id]
      exact he
  · refine ⟨?_, ?_⟩
    · rw [Category.assoc, Category.assoc, hγ1_e0, Category.comp_id]
      exact he
    · rw [Category.assoc, Category.assoc, hγ₁, CartesianMonoidalCategory.lift_fst, Category.comp_id]
      exact he

/-- Restriction along `γO : O ⊗ Δ[1] ⟶ KO` defines a map `thetaKO : AlgKO r q ⟶ AlgM1 r q`. -/
def thetaKO (hr : IsInfinityOperad r)
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u})) :
    (AlgKO r q : SSet.{u}) ⟶ (AlgM1 r q : SSet.{u}) :=
  let raw : (AlgKO r q : SSet.{u}) ⟶
      overMappingSpace (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) :=
    (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) _).symm
      ⟨(γO ▷ (AlgKO r q : SSet.{u})) ≫
        (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) _ (AlgKO r q).ι).val, by
        rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc,
          CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
        exact congrArg (fst _ _ ≫ ·) hγ₁⟩
  Subcomplex.lift raw (HigherToposTheory.range_le_fullSubcategory_of_vertices _ raw fun y ↦ by
    let fy := (overMappingSpaceVertexEquiv (Over.mk (e₁ r)) (Over.mk q) y.1).left
    have hfy_w : fy ≫ q = e₁ r := by
      simpa using Over.w (overMappingSpaceVertexEquiv (Over.mk (e₁ r)) (Over.mk q) y.1)
    have hfy_inert : ∀ u, IsInertEdgeKO r u → IsInertEdge (q ≫ r) (u ≫ fy) :=
      prop_of_mapsOver y
    have hval : (overMappingSpaceVertexEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q)
        (raw.app (op ⦋0⦌) y)).left = γO ≫ fy := by
      have hv1 : (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) Δ[0]
          (SSet.yonedaEquiv.symm y.1)).val = fst (KO r : SSet.{u}) Δ[0] ≫ fy := by
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (e₁ r)) (Over.mk q) (overMappingSpaceVertexEquiv _ _ y.1)
        rwa [Equiv.symm_apply_apply] at h
      have hv2 : (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) Δ[0]
          (SSet.yonedaEquiv.symm (raw.app (op ⦋0⦌) y))).val =
          fst (O ⊗ Δ[1]) Δ[0] ≫ (overMappingSpaceVertexEquiv _ _ (raw.app (op ⦋0⦌) y)).left := by
        have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
          (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q)
          (overMappingSpaceVertexEquiv _ _ (raw.app (op ⦋0⦌) y))
        rwa [Equiv.symm_apply_apply] at h
      rw [← SSet.yonedaEquiv_symm_comp, overMappingSpaceHomEquiv_naturality] at hv2
      dsimp only [raw, Over.mk_left] at hv2
      rw [Equiv.apply_symm_apply, ← Category.assoc, MonoidalCategory.whisker_exchange,
        Category.assoc] at hv2
      change (γO ▷ Δ[0]) ≫ ((Over.mk (e₁ r)).left ◁ SSet.yonedaEquiv.symm y) ≫ _ = _ at hv2
      rw [← overMappingSpaceHomEquiv_naturality, SSet.yonedaEquiv_symm_comp] at hv2
      change (γO ▷ Δ[0]) ≫ (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) Δ[0]
        (SSet.yonedaEquiv.symm y.1)).val = _ at hv2
      rw [hv1, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc] at hv2
      have hsec := congrArg (lift (𝟙 (O ⊗ Δ[1])) (stdSimplex.isTerminalObj₀.from _) ≫ ·) hv2
      simpa [← Category.assoc] using hsec.symm
    change IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const v0) ≫
        (overMappingSpaceVertexEquiv _ _ (raw.app (op ⦋0⦌) y)).left) ∧
      IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const v1) ≫
        (overMappingSpaceVertexEquiv _ _ (raw.app (op ⦋0⦌) y)).left)
    rw [hval]
    refine ⟨⟨?_, fun e he ↦ ?_⟩, ⟨?_, fun e he ↦ ?_⟩⟩
    · rw [Category.assoc, Category.assoc, ← Category.assoc fy, hfy_w, ← Category.assoc γO, hγ₁,
        CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    · rw [← Category.assoc, ← Category.assoc]
      exact hfy_inert _ (isInertEdgeKO_comp_γO_endpoints hr sSec hsSec γO hγO hγ₁ e he).1
    · rw [Category.assoc, Category.assoc, ← Category.assoc fy, hfy_w, ← Category.assoc γO, hγ₁,
        CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    · rw [← Category.assoc, ← Category.assoc]
      exact hfy_inert _ (isInertEdgeKO_comp_γO_endpoints hr sSec hsSec γO hγO hγ₁ e he).2)

/-- Under `algModTildeIsoAlgKO` and `algM1IsoArrowAlg`, `thetaKO` recovers the exact `θRaw`
morphism from `HASpec.operadicModuleTildeAlgebras`. -/
theorem thetaKO_recovers_thetaRaw (hr : IsInfinityOperad r)
    {MMod : SSet.{u}} {πM : MMod ⟶ O} {evM : pullback πM (e₀ r) ⟶ C}
    {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}
    (hpush : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q MMod πM evM hevM)
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u})) :
    let MT := ModTilde r q πM evM
    let AMT := AlgModTilde r q πM evM
    let evMT := overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk (MT.ι ≫ πM)) (AMT : SSet.{u}) AMT.ι
    let Xdom : SSet.{u} := O ⊗ ((Δ[1] : SSet.{u}) ⊗ (AMT : SSet.{u}))
    let toPair : Xdom ⟶ O ⊗ (Δ[1] : SSet.{u}) :=
      lift (fst O _) (snd O _ ≫ fst (Δ[1] : SSet.{u}) _)
    let toMMod : Xdom ⟶ MMod :=
      lift (toPair ≫ γO ≫ e₀ r) (snd O _ ≫ snd (Δ[1] : SSet.{u}) _) ≫ evMT.val ≫ MT.ι
    let toC : Xdom ⟶ C :=
      pullback.lift toMMod (toPair ≫ γO) (by
        have h : evMT.val ≫ MT.ι ≫ πM = fst O (AMT : SSet.{u}) := by simpa using evMT.property
        dsimp only [toMMod]
        rw [Category.assoc, Category.assoc, h]
        simp) ≫ evM
    let toFunOver : (Δ[1] : SSet.{u}) ⊗ (AMT : SSet.{u}) ⟶
        overMappingSpace (Over.mk (𝟙 O)) (Over.mk q) :=
      (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q)
        ((Δ[1] : SSet.{u}) ⊗ (AMT : SSet.{u}))).symm
        ⟨toC, by
          change (pullback.lift _ _ _ ≫ evM) ≫ q = _
          rw [Category.assoc, hevM, ← Category.assoc, pullback.lift_snd, Category.assoc, hγ₁]
          simp [toPair]⟩
    ((algModTildeIsoAlgKO hpush).hom ≫ thetaKO hr sSec hsSec γO hγO hγ₁ ≫
      (algM1IsoArrowAlg r q).hom) ≫
      (ihom (Δ[1] : SSet.{u})).map (relativeAlgebraSubcomplex r (𝟙 O) q).ι =
      curry toFunOver := by
  intro MT AMT evMT Xdom toPair toMMod toC toFunOver
  have h1 : (algM1IsoArrowAlg r q).hom ≫
      (ihom (Δ[1] : SSet.{u})).map (relativeAlgebraSubcomplex r (𝟙 O) q).ι =
      (AlgM1 r q).ι ≫
        curry ((overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) _).symm
          ⟨lift (lift (fst O _) (snd O _ ≫ fst (Δ[1] : SSet.{u}) _)) (snd O _ ≫ snd _ _) ≫
            (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) _ (𝟙 _)).val,
            by rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property]; simp⟩) := by
    dsimp only [algM1IsoArrowAlg]
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry]
    exact Subcomplex.lift_ι _ _
  rw [Category.assoc, Category.assoc, h1]
  apply uncurry_injective
  rw [← Category.assoc, uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
  apply (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) _).injective
  apply Subtype.ext
  dsimp only [toFunOver]
  rw [Equiv.apply_symm_apply, overMappingSpaceHomEquiv_naturality, overMappingSpaceHomEquiv_naturality,
    Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc]
  have h2 : ((algModTildeIsoAlgKO hpush).hom ≫ thetaKO hr sSec hsSec γO hγO hγ₁) ≫
      (AlgM1 r q).ι =
      (overMappingSpaceHomEquiv (Over.mk (fst O (Δ[1] : SSet.{u}))) (Over.mk q) _).symm
        ⟨(γO ▷ (AMT : SSet.{u})) ≫
          (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) _
            ((algModTildeIsoAlgKO hpush).hom ≫ (AlgKO r q).ι)).val, by
          rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc,
            CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
          exact congrArg (fst _ _ ≫ ·) hγ₁⟩ := by
    rw [Category.assoc]
    dsimp only [thetaKO, AlgM1, mapsOverSubcomplex]
    rw [Subcomplex.lift_ι]
    apply (overMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [overMappingSpaceHomEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc]
    change (γO ▷ _) ≫ ((Over.mk (e₁ r)).left ◁ _) ≫ _ = _
    rw [← overMappingSpaceHomEquiv_naturality]
  have h3 : (overMappingSpaceHomEquiv (Over.mk (e₁ r)) (Over.mk q) _
      ((algModTildeIsoAlgKO hpush).hom ≫ (AlgKO r q).ι)).val =
      pullback.lift (lift (fst (KO r : SSet.{u}) (AMT : SSet.{u}) ≫ e₀ r) (snd _ _) ≫
        evMT.val ≫ MT.ι) (fst _ _) (by
          have h : evMT.val ≫ MT.ι ≫ πM = fst O (AMT : SSet.{u}) := by simpa using evMT.property
          rw [Category.assoc, Category.assoc, h]; simp) ≫ evM := by
    dsimp only [algModTildeIsoAlgKO, AlgKO, mapsOverSubcomplex]
    rw [Subcomplex.lift_ι, ← Category.assoc, overMappingSpaceHomEquiv_naturality]
    dsimp only [pushforwardOverIso]
    rw [Equiv.apply_symm_apply, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc]
      dsimp only [Over.mk_left]
      have hcomm {X Y : SSet.{u}} (f : X ⟶ Y) :
          ((KO r : SSet.{u}) ◁ f) ≫ lift (fst (KO r : SSet.{u}) Y ≫ e₀ r) (snd _ _) =
          lift (fst (KO r : SSet.{u}) X ≫ e₀ r) (snd _ _) ≫ (O ◁ f) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hcomm, Category.assoc]
      congr 1
      change ((Over.mk (𝟙 O)).left ◁ _) ≫ _ = _
      rw [← overMappingSpaceHomEquiv_naturality, Category.comp_id,
        overMappingSpaceHomEquiv_naturality, Equiv.apply_symm_apply, ← Category.assoc]
      change (((Over.mk (𝟙 O)).left ◁ _) ≫ _) ≫ _ = _
      rw [← overMappingSpaceHomEquiv_naturality, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      dsimp only [Over.mk_left]
      simp; rfl
  rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
  change ((O ◁ ((Δ[1] : SSet.{u}) ◁ (((algModTildeIsoAlgKO hpush).hom ≫
        thetaKO hr sSec hsSec γO hγO hγ₁) ≫ (AlgM1 r q).ι))) ≫
      lift (lift (fst O _) (snd O _ ≫ fst (Δ[1] : SSet.{u}) _)) (snd O _ ≫ snd _ _)) ≫ _ = _
  rw [show (O ◁ ((Δ[1] : SSet.{u}) ◁ (((algModTildeIsoAlgKO hpush).hom ≫
        thetaKO hr sSec hsSec γO hγO hγ₁) ≫ (AlgM1 r q).ι))) ≫
      lift (lift (fst O _) (snd O _ ≫ fst (Δ[1] : SSet.{u}) _)) (snd O _ ≫ snd _ _) =
      lift toPair (snd O _ ≫ snd (Δ[1] : SSet.{u}) _) ≫
        ((O ⊗ Δ[1]) ◁ (((algModTildeIsoAlgKO hpush).hom ≫
          thetaKO hr sSec hsSec γO hγO hγ₁) ≫ (AlgM1 r q).ι)) by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [toPair, AMT]; apply CartesianMonoidalCategory.hom_ext <;> simp
    · dsimp only [AMT]; simp]
  rw [Category.assoc]
  change lift toPair (snd O _ ≫ snd (Δ[1] : SSet.{u}) _) ≫
    ((Over.mk (fst O (Δ[1] : SSet.{u}))).left ◁ (((algModTildeIsoAlgKO hpush).hom ≫
      thetaKO hr sSec hsSec γO hγO hγ₁) ≫ (AlgM1 r q).ι)) ≫ _ = _
  rw [← overMappingSpaceHomEquiv_naturality, Category.comp_id, h2, Equiv.apply_symm_apply]
  dsimp only
  rw [h3, ← Category.assoc, ← Category.assoc]
  dsimp only [toC, toMMod]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
      ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ evMT.val ≫ MT.ι) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp [toPair]
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
    simp [toPair]

end PushforwardAndReduction

end

end HigherAlgebra.Module.OperadicModuleTildeAlgebras
