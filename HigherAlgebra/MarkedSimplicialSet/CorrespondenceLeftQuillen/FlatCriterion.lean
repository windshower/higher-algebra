module

public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.FlatInnerFibrations
public import HigherAlgebra.SimplicialSet.FibrationBaseChange
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.CovariantBaseChangeEquivalence
import HigherToposTheory.Chapter2.CovariantEquivalencePushouts
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.CovariantModelCategory
import HigherToposTheory.Chapter2.CovariantModelStructure
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter7.PosetPresheafMappingSections
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda

/-!
# Flatness recognition criterion over `Δ[2]`

This module proves Lemma B.3.7 of Higher Algebra via the covariant model structure:
for a map `p : X₀ ⟶ Λ[2, 1]` with `M = p⁻¹ Δ^{0,1}`, `N = p⁻¹ Δ^{1,2}`, `D = p⁻¹{1}`,
a left-anodyne vertex `c ∈ M`, a right-anodyne vertex `e ∈ N`, and a categorical equivalence
`f : X₀ ⟶ X'` to a quasicategory `X'`, the mapping space `leftMappingSpace (f c) (f e)` is
weakly contractible if and only if `D` is weakly contractible.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory SSet Opposite
open LeanFormalizations.Quasicategories (leftAnodyneExtensions rightAnodyneExtensions
  leftFibrations rightFibrations leftMappingSpace joinExtensionsProjection
  leftFibrations_joinExtensionsProjection
  pointUndercategoryIdentity pointUndercategoryIdentity_comp_projection
  isInitial_pointUndercategoryIdentity)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen

noncomputable section

/-- Every sieve inclusion `S₀.ι : S₀ ⟶ S` is a right fibration. -/
theorem rightFibrations_of_isSieve {S : SSet.{u}} {S₀ : S.Subcomplex} (hS : IsSieve S₀) :
    rightFibrations S₀.ι := by
  rw [← HigherToposTheory.isRightFibration_iff_rightFibrations]
  intro n k hk
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hlast_mem : (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)) : (Δ[n + 1] : SSet.{u}) _⦋0⦌) ∈
      (horn (n + 1) k).obj (op ⦋0⦌) := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨0, Fin.ne_of_lt hk, ?_⟩
    rintro ⟨j, hj⟩
    have hj0 : Fin.last (n + 1) = (0 : Fin (n + 2)) := by
      simp [stdSimplex.obj₀Equiv, stdSimplex.const] at hj
    exact absurd (congrArg Fin.val hj0) (Nat.succ_ne_zero n)
  have hlast_in : S.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op
      (SSet.yonedaEquiv g) ∈ S₀.obj (op ⦋0⦌) := by
    have hpt : S.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op
        (SSet.yonedaEquiv g) = g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) := by
      have hx : (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)) : (Δ[n + 1] : SSet.{u}) _⦋0⦌) =
          (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op
            (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) := by
        apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [hx]
      exact (sset_nat_apply g (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op _).symm
    rw [hpt]
    have hw := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌))
      ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), hlast_mem⟩
    have hw' : (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), hlast_mem⟩).1 =
        g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) := hw
    rw [← hw']
    exact (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), hlast_mem⟩).2
  have hfull : SSet.yonedaEquiv g ∈ S₀.obj (op ⦋n + 1⦌) := hS (n + 1) _ hlast_in
  have hrange : Subcomplex.range g ≤ S₀ := by
    rintro ⟨m⟩ _ ⟨x, rfl⟩
    induction m using SimplexCategory.rec with | _ m =>
    have hx : x = (Δ[n + 1] : SSet.{u}).map (stdSimplex.objEquiv x).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) := by
      apply stdSimplex.ext; intro j; rfl
    change g.app (op ⦋m⦌) x ∈ S₀.obj (op ⦋m⦌)
    rw [hx, sset_nat_apply g]
    exact S₀.map _ hfull
  let l : (Δ[n + 1] : SSet.{u}) ⟶ (S₀ : SSet.{u}) := S₀.lift g hrange
  refine ⟨⟨⟨l, ?_, Subcomplex.lift_ι g hrange⟩⟩⟩
  apply (cancel_mono S₀.ι).1
  rw [Category.assoc, Subcomplex.lift_ι, sq.w]

/-- Every cosieve inclusion `S₀.ι : S₀ ⟶ S` is a left fibration. -/
theorem leftFibrations_of_isCosieve {S : SSet.{u}} {S₀ : S.Subcomplex} (hS : IsCosieve S₀) :
    leftFibrations S₀.ι := by
  rw [← HigherToposTheory.isLeftFibration_iff_leftFibrations]
  intro n k hk
  refine ⟨fun {f g} sq ↦ ?_⟩
  have h0_mem : (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2)) : (Δ[n + 1] : SSet.{u}) _⦋0⦌) ∈
      (horn (n + 1) k).obj (op ⦋0⦌) := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨Fin.last (n + 1), Fin.ne_of_gt hk, ?_⟩
    rintro ⟨j, hj⟩
    have hj0 : (0 : Fin (n + 2)) = Fin.last (n + 1) := by
      simp [stdSimplex.obj₀Equiv, stdSimplex.const] at hj
    exact absurd (congrArg Fin.val hj0) (Nat.succ_ne_zero n).symm
  have h0_in : S.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op (SSet.yonedaEquiv g) ∈
      S₀.obj (op ⦋0⦌) := by
    have hpt : S.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op (SSet.yonedaEquiv g) =
        g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      have hx : (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2)) : (Δ[n + 1] : SSet.{u}) _⦋0⦌) =
          (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op
            (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) := by
        apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [hx]
      exact (sset_nat_apply g (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op _).symm
    rw [hpt]
    have hw := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌))
      ⟨stdSimplex.obj₀Equiv.symm 0, h0_mem⟩
    have hw' : (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 0, h0_mem⟩).1 =
        g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := hw
    rw [← hw']
    exact (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 0, h0_mem⟩).2
  have hfull : SSet.yonedaEquiv g ∈ S₀.obj (op ⦋n + 1⦌) := hS (n + 1) _ h0_in
  have hrange : Subcomplex.range g ≤ S₀ := by
    rintro ⟨m⟩ _ ⟨x, rfl⟩
    induction m using SimplexCategory.rec with | _ m =>
    have hx : x = (Δ[n + 1] : SSet.{u}).map (stdSimplex.objEquiv x).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) := by
      apply stdSimplex.ext; intro j; rfl
    change g.app (op ⦋m⦌) x ∈ S₀.obj (op ⦋m⦌)
    rw [hx, sset_nat_apply g]
    exact S₀.map _ hfull
  let l : (Δ[n + 1] : SSet.{u}) ⟶ (S₀ : SSet.{u}) := S₀.lift g hrange
  refine ⟨⟨⟨l, ?_, Subcomplex.lift_ι g hrange⟩⟩⟩
  apply (cancel_mono S₀.ι).1
  rw [Category.assoc, Subcomplex.lift_ι, sq.w]

/-- For a monomorphism `j : A ⟶ B` and a map `f : X ⟶ A`, the pullback of `f ≫ j` along `j`
is canonically `X` (with projections `𝟙 X` and `f`). -/
private theorem isPullback_of_mono_factor {X A B : SSet.{u}} (f : X ⟶ A) (j : A ⟶ B) [Mono j] :
    IsPullback (𝟙 X) f (f ≫ j) j := by
  refine ⟨⟨Category.id_comp _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst)
    (fun s ↦ Category.comp_id _) (fun s ↦ (cancel_mono j).1 (by rw [Category.assoc]; exact s.condition))
    (fun s m hm _ ↦ by simpa using hm)⟩⟩

/-- Intersection of two subcomplexes `M, N ≤ X₀` is their pullback over `X₀`. -/
private theorem isPullback_subcomplex_inf {X₀ : SSet.{u}} (M N D : X₀.Subcomplex)
    (hinf : M ⊓ N = D) :
    IsPullback (Subcomplex.homOfLE (hinf ▸ inf_le_left : D ≤ M))
      (Subcomplex.homOfLE (hinf ▸ inf_le_right : D ≤ N)) M.ι N.ι := by
  refine ⟨⟨rfl⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ {
      app := fun m ↦ TypeCat.ofHom fun x ↦ ⟨(s.fst.app m x).1, by
        rw [← hinf]
        refine ⟨(s.fst.app m x).2, ?_⟩
        have hc : (s.fst.app m x).1 = (s.snd.app m x).1 := by
          simpa [sset_map_comp_apply] using ConcreteCategory.congr_hom (congr_app s.condition m) x
        rw [hc]
        exact (s.snd.app m x).2⟩
      naturality := fun m₁ m₂ φ ↦ by
        ext x; apply Subtype.ext
        exact sset_nat_apply (s.fst ≫ M.ι) φ x })
    (fun s ↦ by ext m x; rfl)
    (fun s ↦ by
      ext m x; apply Subtype.ext
      simpa [sset_map_comp_apply] using ConcreteCategory.congr_hom (congr_app s.condition m) x)
    (fun s m hm _ ↦ by
      ext k x; apply Subtype.ext
      simpa [sset_map_comp_apply] using congrArg Subtype.val (ConcreteCategory.congr_hom (congr_app hm k) x))⟩⟩

/-- In any pushout square, if the left vertical arrow is an isomorphism then so is the right. -/
private theorem isIso_inl_of_isPushout_of_isIso_snd {C : Type*} [Category C]
    {A B P Q : C} {f : A ⟶ B} {g : A ⟶ P} {inl : B ⟶ Q} {inr : P ⟶ Q}
    (hpo : IsPushout f g inl inr) [IsIso g] : IsIso inl := by
  let r : Q ⟶ B := hpo.desc (𝟙 B) (inv g ≫ f) (by rw [Category.comp_id, ← Category.assoc,
    IsIso.hom_inv_id, Category.id_comp])
  refine ⟨⟨r, hpo.inl_desc _ _ _, ?_⟩⟩
  apply hpo.hom_ext
  · rw [← Category.assoc, hpo.inl_desc, Category.id_comp, Category.comp_id]
  · rw [← Category.assoc, hpo.inr_desc, Category.assoc, hpo.w, ← Category.assoc,
      IsIso.inv_hom_id, Category.id_comp, Category.comp_id]

/-- Gluing two left fibrations `qM : M' ⟶ M` and `qN : N' ⟶ N` over a pushout `X₀ = M ⊔_D N`
produces a left fibration `Q ⟶ X₀` whose pullbacks over `M` and `N` recover `M'` and `N'`. -/
private theorem glued_leftFibration_of_subcomplex_union {X₀ : SSet.{u}}
    {M N D : X₀.Subcomplex} (hsup : M ⊔ N = ⊤) (hinf : M ⊓ N = D)
    {M' N' D' : SSet.{u}} (qM : M' ⟶ (M : SSet.{u})) (qN : N' ⟶ (N : SSet.{u}))
    (hqM : leftFibrations qM) (hqN : leftFibrations qN)
    (iM : D' ⟶ M') (iN : D' ⟶ N') (qD : D' ⟶ (D : SSet.{u}))
    (sqM : IsPullback iM qD qM (Subcomplex.homOfLE (hinf ▸ inf_le_left : D ≤ M)))
    (sqN : IsPullback iN qD qN (Subcomplex.homOfLE (hinf ▸ inf_le_right : D ≤ N))) :
    let Q := pushout iM iN
    let q : Q ⟶ X₀ := pushout.desc (qM ≫ M.ι) (qN ≫ N.ι) (by
      rw [← Category.assoc, sqM.w, Category.assoc, Subcomplex.homOfLE_ι]
      rw [← Category.assoc, sqN.w, Category.assoc, Subcomplex.homOfLE_ι])
    leftFibrations q ∧
      IsPullback (pushout.inl iM iN) qM q M.ι ∧
      IsPullback (pushout.inr iM iN) qN q N.ι := by
  let Q := pushout iM iN
  let q : Q ⟶ X₀ := pushout.desc (qM ≫ M.ι) (qN ≫ N.ι) (by
    rw [← Category.assoc, sqM.w, Category.assoc, Subcomplex.homOfLE_ι]
    rw [← Category.assoc, sqN.w, Category.assoc, Subcomplex.homOfLE_ι])
  have hiM_w : iM ≫ qM ≫ M.ι = qD ≫ D.ι := by
    rw [← Category.assoc, sqM.w, Category.assoc, Subcomplex.homOfLE_ι]
  have hiN_w : iN ≫ qN ≫ N.ι = qD ≫ D.ι := by
    rw [← Category.assoc, sqN.w, Category.assoc, Subcomplex.homOfLE_ι]
  have hpoO : IsPushout
      (Over.homMk (U := Over.mk (qD ≫ D.ι)) (V := Over.mk (qM ≫ M.ι)) iM hiM_w)
      (Over.homMk (U := Over.mk (qD ≫ D.ι)) (V := Over.mk (qN ≫ N.ι)) iN hiN_w)
      (Over.homMk (U := Over.mk (qM ≫ M.ι)) (V := Over.mk q) (pushout.inl iM iN)
        (pushout.inl_desc _ _ _))
      (Over.homMk (U := Over.mk (qN ≫ N.ι)) (V := Over.mk q) (pushout.inr iM iN)
        (pushout.inr_desc _ _ _)) := by
    refine ⟨⟨Over.OverMorphism.ext pushout.condition⟩, ⟨PushoutCocone.IsColimit.mk _
      (fun s ↦ Over.homMk (pushout.desc s.inl.left s.inr.left
          (by simpa using congrArg Over.Hom.left s.condition)) (by
        apply pushout.hom_ext
        · rw [← Category.assoc, pushout.inl_desc]
          simpa using (Over.w s.inl).trans (pushout.inl_desc (qM ≫ M.ι) (qN ≫ N.ι) _).symm
        · rw [← Category.assoc, pushout.inr_desc]
          simpa using (Over.w s.inr).trans (pushout.inr_desc (qM ≫ M.ι) (qN ≫ N.ι) _).symm))
      (fun s ↦ Over.OverMorphism.ext (pushout.inl_desc _ _ _))
      (fun s ↦ Over.OverMorphism.ext (pushout.inr_desc _ _ _))
      (fun s m hm₁ hm₂ ↦ Over.OverMorphism.ext (pushout.hom_ext
        ((congrArg Over.Hom.left hm₁).trans (pushout.inl_desc _ _ _).symm)
        ((congrArg Over.Hom.left hm₂).trans (pushout.inr_desc _ _ _).symm)))⟩⟩
  have hpb_side : ∀ {A B : X₀.Subcomplex} (hinf' : A ⊓ B = D)
      {A' B' : SSet.{u}} (qA : A' ⟶ (A : SSet.{u})) (qB : B' ⟶ (B : SSet.{u}))
      (iA : D' ⟶ A') (iB : D' ⟶ B')
      (sqA : IsPullback iA qD qA (Subcomplex.homOfLE (hinf' ▸ inf_le_left : D ≤ A)))
      (sqB : IsPullback iB qD qB (Subcomplex.homOfLE (hinf' ▸ inf_le_right : D ≤ B)))
      {P : SSet.{u}} (pA : A' ⟶ P) (pB : B' ⟶ P) (qP : P ⟶ X₀)
      (hpA : pA ≫ qP = qA ≫ A.ι) (hpB : pB ≫ qP = qB ≫ B.ι)
      (hpo : IsPushout
        (Over.homMk (U := Over.mk (qD ≫ D.ι)) (V := Over.mk (qA ≫ A.ι)) iA
          (by dsimp only [Over.mk_hom]; rw [← Category.assoc, sqA.w, Category.assoc, Subcomplex.homOfLE_ι]))
        (Over.homMk (U := Over.mk (qD ≫ D.ι)) (V := Over.mk (qB ≫ B.ι)) iB
          (by dsimp only [Over.mk_hom]; rw [← Category.assoc, sqB.w, Category.assoc, Subcomplex.homOfLE_ι]))
        (Over.homMk (U := Over.mk (qA ≫ A.ι)) (V := Over.mk qP) pA hpA)
        (Over.homMk (U := Over.mk (qB ≫ B.ι)) (V := Over.mk qP) pB hpB)),
      IsPullback pA qA qP A.ι := by
    intro A B hinf' A' B' qA qB iA iB sqA sqB P pA pB qP hpA hpB hpo
    have : (Over.pullback A.ι).IsLeftAdjoint := (ssetPullbackPushforwardAdj A.ι).isLeftAdjoint
    have hpoA := hpo.map (Over.pullback A.ι)
    -- Show that the left vertical arrow `(Over.pullback A.ι).map iB` is an iso!
    have sqB_X : IsPullback iB (qD ≫ Subcomplex.homOfLE (hinf' ▸ inf_le_left : D ≤ A))
        (qB ≫ B.ι) A.ι := by
      have sq1 := isPullback_subcomplex_inf B A D (inf_comm B A ▸ hinf')
      exact sqB.paste_vert sq1
    have hpbD : IsPullback (𝟙 D') (qD ≫ Subcomplex.homOfLE (hinf' ▸ inf_le_left : D ≤ A))
        (qD ≫ D.ι) A.ι := by
      have hfac : (qD ≫ Subcomplex.homOfLE (hinf' ▸ inf_le_left : D ≤ A)) ≫ A.ι = qD ≫ D.ι := by
        rw [Category.assoc, Subcomplex.homOfLE_ι]
      rw [← hfac]
      exact isPullback_of_mono_factor _ A.ι
    let fB : Over.mk (qD ≫ D.ι) ⟶ Over.mk (qB ≫ B.ι) :=
      Over.homMk iB (by dsimp only [Over.mk_hom]; rw [← Category.assoc, sqB.w, Category.assoc, Subcomplex.homOfLE_ι])
    have hiso_iB : IsIso ((Over.pullback A.ι).map fB) := by
      let eD : Over.mk (qD ≫ Subcomplex.homOfLE (hinf' ▸ inf_le_left : D ≤ A)) ≅
          (Over.pullback A.ι).obj (Over.mk (qD ≫ D.ι)) :=
        Over.isoMk hpbD.isoPullback (by
          change hpbD.isoPullback.hom ≫ pullback.snd _ _ = _
          exact hpbD.isoPullback_hom_snd)
      let eB : Over.mk (qD ≫ Subcomplex.homOfLE (hinf' ▸ inf_le_left : D ≤ A)) ≅
          (Over.pullback A.ι).obj (Over.mk (qB ≫ B.ι)) :=
        Over.isoMk sqB_X.isoPullback (by
          change sqB_X.isoPullback.hom ≫ pullback.snd _ _ = _
          exact sqB_X.isoPullback_hom_snd)
      have hcomm : eD.hom ≫ (Over.pullback A.ι).map fB = eB.hom := by
        apply Over.OverMorphism.ext
        apply pullback.hom_ext
        · dsimp only [eD, eB, fB]
          simp only [Over.comp_left, Over.isoMk_hom_left, Over.pullback_map_left, Category.assoc,
            pullback.lift_fst]
          dsimp only [Over.mk_hom, Over.homMk_left]
          rw [← Category.assoc, hpbD.isoPullback_hom_fst]
          change 𝟙 D' ≫ iB = sqB_X.isoPullback.hom ≫ pullback.fst (qB ≫ B.ι) A.ι
          rw [Category.id_comp, sqB_X.isoPullback_hom_fst]
        · dsimp only [eD, eB, fB]
          simp only [Over.comp_left, Over.isoMk_hom_left, Over.pullback_map_left, Category.assoc,
            pullback.lift_snd]
          dsimp only [Over.mk_hom]
          rw [hpbD.isoPullback_hom_snd, sqB_X.isoPullback_hom_snd]
      exact IsIso.of_isIso_fac_left hcomm
    have hiso_pA : IsIso ((Over.pullback A.ι).map
        (Over.homMk (U := Over.mk (qA ≫ A.ι)) (V := Over.mk qP) pA hpA)) :=
      @isIso_inl_of_isPushout_of_isIso_snd _ _ _ _ _ _ _ _ _ _ hpoA hiso_iB
    have hpbA : IsPullback (𝟙 A') qA (qA ≫ A.ι) A.ι := isPullback_of_mono_factor qA A.ι
    let eA : A' ≅ pullback (qA ≫ A.ι) A.ι := hpbA.isoPullback
    let m : pullback (qA ≫ A.ι) A.ι ⟶ pullback qP A.ι :=
      ((Over.pullback A.ι).map (Over.homMk (U := Over.mk (qA ≫ A.ι)) (V := Over.mk qP) pA hpA)).left
    have : IsIso m :=
      inferInstanceAs (IsIso ((Over.forget (A : SSet.{u})).map
        ((Over.pullback A.ι).map (Over.homMk (U := Over.mk (qA ≫ A.ι)) (V := Over.mk qP) pA hpA))))
    have hfst : (eA.hom ≫ m) ≫ pullback.fst qP A.ι = pA := by
      rw [Category.assoc]
      have hm : m ≫ pullback.fst qP A.ι = pullback.fst (qA ≫ A.ι) A.ι ≫ pA :=
        pullback.lift_fst _ _ _
      rw [hm, ← Category.assoc, hpbA.isoPullback_hom_fst, Category.id_comp]
    have hsnd : (eA.hom ≫ m) ≫ pullback.snd qP A.ι = qA := by
      rw [Category.assoc]
      have hm : m ≫ pullback.snd qP A.ι = pullback.snd (qA ≫ A.ι) A.ι :=
        pullback.lift_snd _ _ _
      rw [hm, hpbA.isoPullback_hom_snd]
    exact IsPullback.of_iso (IsPullback.of_hasPullback qP A.ι) (asIso (eA.hom ≫ m)).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        simp only [Iso.symm_hom, asIso_inv, Iso.refl_hom, Category.comp_id]
        rw [IsIso.eq_inv_comp]
        exact hfst)
      (by
        simp only [Iso.symm_hom, asIso_inv, Iso.refl_hom, Category.comp_id]
        rw [IsIso.eq_inv_comp]
        exact hsnd)
      (by simp) (by simp)
  have hpbM : IsPullback (pushout.inl iM iN) qM q M.ι :=
    hpb_side hinf qM qN iM iN sqM sqN (pushout.inl iM iN) (pushout.inr iM iN) q
      (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _) hpoO
  have hpbN : IsPullback (pushout.inr iM iN) qN q N.ι :=
    hpb_side (inf_comm N M ▸ hinf) qN qM iN iM sqN sqM (pushout.inr iM iN) (pushout.inl iM iN) q
      (pushout.inr_desc _ _ _) (pushout.inl_desc _ _ _) hpoO.flip
  refine ⟨?_, hpbM, hpbN⟩
  rw [← HigherToposTheory.isLeftFibration_iff_leftFibrations] at hqM hqN ⊢
  intro n k hk
  refine ⟨fun {f g} sq ↦ ?_⟩
  have htop : SSet.yonedaEquiv g ∈ (M ⊔ N).obj (op ⦋n + 1⦌) := by rw [hsup]; trivial
  have hlift_of_sub : ∀ {A : X₀.Subcomplex} {A' : SSet.{u}} {qA : A' ⟶ (A : SSet.{u})}
      {pA : A' ⟶ Q} (hpb : IsPullback pA qA q A.ι)
      (hqA : HasLiftingProperty (horn (n + 1) k).ι qA)
      (hmem : SSet.yonedaEquiv g ∈ A.obj (op ⦋n + 1⦌)), sq.HasLift := by
    intro A A' qA pA hpb hqA hmem
    have hrange : Subcomplex.range g ≤ A := by
      rintro ⟨m⟩ _ ⟨x, rfl⟩
      induction m using SimplexCategory.rec with | _ m =>
      have hx : x = (Δ[n + 1] : SSet.{u}).map (stdSimplex.objEquiv x).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) := by
        apply stdSimplex.ext; intro j; rfl
      change g.app (op ⦋m⦌) x ∈ A.obj (op ⦋m⦌)
      rw [hx, sset_nat_apply g]
      exact A.map _ hmem
    let gA : (Δ[n + 1] : SSet.{u}) ⟶ (A : SSet.{u}) := A.lift g hrange
    have hgA : gA ≫ A.ι = g := Subcomplex.lift_ι g hrange
    let fA : (horn (n + 1) k : SSet.{u}) ⟶ A' :=
      hpb.lift f ((horn (n + 1) k).ι ≫ gA) (by rw [Category.assoc, hgA]; exact sq.w)
    have sqA : CommSq fA (horn (n + 1) k).ι qA gA := ⟨hpb.lift_snd _ _ _⟩
    have : sqA.HasLift := hqA.sq_hasLift sqA
    refine ⟨⟨⟨sqA.lift ≫ pA, ?_, ?_⟩⟩⟩
    · rw [← Category.assoc, sqA.fac_left, hpb.lift_fst]
    · rw [Category.assoc, hpb.w, ← Category.assoc, sqA.fac_right, hgA]
  rcases htop with hM | hN
  · exact hlift_of_sub hpbM (hqM n k hk) hM
  · exact hlift_of_sub hpbN (hqN n k hk) hN

/-- **Higher Algebra, Lemma B.3.7 (via covariant model structure).**
For a map `p : X₀ ⟶ Λ[2, 1]` with `M = p⁻¹ Δ^{0,1}`, `N = p⁻¹ Δ^{1,2}`, `D = p⁻¹{1}`,
a left-anodyne vertex `c ∈ M`, a right-anodyne vertex `e ∈ N`, and a categorical equivalence
`f : X₀ ⟶ X'` to a quasicategory `X'`, the mapping space `leftMappingSpace (f c) (f e)` is
weakly contractible if and only if `D` is weakly contractible. -/
theorem isWeaklyContractible_leftMappingSpace_of_hornTwoOne {X₀ X' : SSet.{u}}
    [X'.Quasicategory] (p : X₀ ⟶ (horn 2 (1 : Fin 3) : SSet.{u}))
    (f : X₀ ⟶ X') (hf : SSet.categoricalEquivalences f)
    (c : ((stdSimplex.face ({0, 1} : Finset (Fin 3))).preimage (p ≫ (horn 2 1).ι) : SSet.{u}) _⦋0⦌)
    (hc : leftAnodyneExtensions (SSet.const c : (Δ[0] : SSet.{u}) ⟶ _))
    (e : ((stdSimplex.face ({1, 2} : Finset (Fin 3))).preimage (p ≫ (horn 2 1).ι) : SSet.{u}) _⦋0⦌)
    (he : rightAnodyneExtensions (SSet.const e : (Δ[0] : SSet.{u}) ⟶ _)) :
    IsWeaklyContractible (leftMappingSpace (f.app (op ⦋0⦌) c.1) (f.app (op ⦋0⦌) e.1)) ↔
      IsWeaklyContractible (((stdSimplex.face ({1} : Finset (Fin 3))).preimage
        (p ≫ (horn 2 1).ι) : SSet.{u})) := by
  let p₂ : X₀ ⟶ Δ[2] := p ≫ (horn 2 (1 : Fin 3)).ι
  let M : X₀.Subcomplex := (stdSimplex.face ({0, 1} : Finset (Fin 3))).preimage p₂
  let N : X₀.Subcomplex := (stdSimplex.face ({1, 2} : Finset (Fin 3))).preimage p₂
  let D : X₀.Subcomplex := (stdSimplex.face ({1} : Finset (Fin 3))).preimage p₂
  have hMN_inf : M ⊓ N = D := by
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ m =>
    change p₂.app (op ⦋m⦌) x ∈ (stdSimplex.face ({0, 1} : Finset (Fin 3))).obj (op ⦋m⦌) ∧
        p₂.app (op ⦋m⦌) x ∈ (stdSimplex.face ({1, 2} : Finset (Fin 3))).obj (op ⦋m⦌) ↔
      p₂.app (op ⦋m⦌) x ∈ (stdSimplex.face ({1} : Finset (Fin 3))).obj (op ⦋m⦌)
    simp only [stdSimplex.mem_face_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩ i
      have hi1 := h1 i
      have hi2 := h2 i
      rcases hi1 with h | h <;> rcases hi2 with h' | h'
      · exact absurd (h.symm.trans h') (by decide)
      · exact absurd (h.symm.trans h') (by decide)
      · exact h
      · exact h
    · intro h
      exact ⟨fun i ↦ Or.inr (h i), fun i ↦ Or.inl (h i)⟩
  have hMN_sup : M ⊔ N = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨m⟩ x _
    induction m using SimplexCategory.rec with | _ m =>
    have hmem : p₂.app (op ⦋m⦌) x ∈ (horn 2 (1 : Fin 3)).obj (op ⦋m⦌) := (p.app (op ⦋m⦌) x).2
    rw [mem_horn_iff_notMem_range] at hmem
    obtain ⟨l, hl, hlr⟩ := hmem
    fin_cases l
    · right
      change p₂.app (op ⦋m⦌) x ∈ (stdSimplex.face ({1, 2} : Finset (Fin 3))).obj (op ⦋m⦌)
      rw [stdSimplex.mem_face_iff]
      intro i
      have hne : p₂.app (op ⦋m⦌) x i ≠ 0 := fun h ↦ hlr ⟨i, h⟩
      generalize p₂.app (op ⦋m⦌) x i = v at hne ⊢
      fin_cases v <;> simp_all
    · exact absurd rfl hl
    · left
      change p₂.app (op ⦋m⦌) x ∈ (stdSimplex.face ({0, 1} : Finset (Fin 3))).obj (op ⦋m⦌)
      rw [stdSimplex.mem_face_iff]
      intro i
      have hne : p₂.app (op ⦋m⦌) x i ≠ 2 := fun h ↦ hlr ⟨i, h⟩
      generalize p₂.app (op ⦋m⦌) x i = v at hne ⊢
      fin_cases v <;> simp_all
  -- Step 1: Factor `D ↪ N` into left anodyne `jN' : D ⟶ L'_N` followed by left fibration `rN : L'_N ⟶ N`.
  let jM : (D : SSet.{u}) ⟶ (M : SSet.{u}) := Subcomplex.homOfLE (hMN_inf ▸ inf_le_left)
  let jN : (D : SSet.{u}) ⟶ (N : SSet.{u}) := Subcomplex.homOfLE (hMN_inf ▸ inf_le_right)
  have hm_jM : Mono jM := mono_of_mono_fac (Subcomplex.homOfLE_ι (hMN_inf ▸ inf_le_left))
  have hm_jN : Mono jN := mono_of_mono_fac (Subcomplex.homOfLE_ι (hMN_inf ▸ inf_le_right))
  let fac := MorphismProperty.factorizationData leftAnodyneExtensions leftFibrations jN
  let L'_N := fac.Z
  let jN' : (D : SSet.{u}) ⟶ L'_N := fac.i
  let rN : L'_N ⟶ (N : SSet.{u}) := fac.p
  have hjN'_la : leftAnodyneExtensions jN' := fac.hi
  have hrN_lf : leftFibrations rN := fac.hp
  have hfac_eq : jN' ≫ rN = jN := fac.fac
  -- Step 2: `D` is a sieve in `N`, so pulling back `jN'` along `jN` yields a left anodyne section of
  -- the left fibration `rD : L'_D ⟶ D`, hence `rD` is a trivial Kan fibration.
  let D_in_N : (N : SSet.{u}).Subcomplex := D.preimage N.ι
  have hDN_sieve : IsSieve D_in_N := by
    have hD_sieve : IsSieve ((stdSimplex.face ({0, 1} : Finset (Fin 3))).preimage p₂) := by
      have hface : ({0, 1} : Finset (Fin 3)) = Finset.univ.filter fun j : Fin 3 ↦ j ≤ 1 := by
        decide
      rw [hface]
      exact (isSieve_stdSimplex_face_compl_last (1 : Fin 3)).preimage p₂
    intro n x hx
    change (N.ι.app (op ⦋n⦌) x) ∈ D.obj (op ⦋n⦌)
    rw [← hMN_inf]
    refine ⟨hD_sieve n (N.ι.app (op ⦋n⦌) x) ?_, x.2⟩
    have hx' : (N.ι.app (op ⦋0⦌) ((N : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x)) ∈ D.obj (op ⦋0⦌) := hx
    rw [← hMN_inf] at hx'
    exact (sset_nat_apply N.ι _ x).symm ▸ hx'.1
  let eDN : (D : SSet.{u}) ≅ (D_in_N : SSet.{u}) :=
    { hom := { app := fun m ↦ TypeCat.ofHom fun x ↦ ⟨⟨x.1, (hMN_inf ▸ inf_le_right) m x.2⟩, x.2⟩
               naturality := fun _ _ _ ↦ rfl }
      inv := { app := fun m ↦ TypeCat.ofHom fun x ↦ ⟨x.1.1, x.2⟩
               naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have heDN_ι : eDN.hom ≫ D_in_N.ι = jN := rfl
  let L'_D := pullback rN jN
  let rD : L'_D ⟶ (D : SSet.{u}) := pullback.snd rN jN
  let iN : L'_D ⟶ L'_N := pullback.fst rN jN
  have hrD_lf : leftFibrations rD := leftFibrations.of_isPullback (IsPullback.of_hasPullback rN jN) hrN_lf
  let secD : (D : SSet.{u}) ⟶ L'_D := pullback.lift jN' (𝟙 _) (by rw [hfac_eq, Category.id_comp])
  have hsecD_la : leftAnodyneExtensions secD := by
    let jN'O : Over.mk jN ⟶ Over.mk rN := Over.homMk jN' hfac_eq
    have hla := leftAnodyneExtensions_overPullback_of_isSieve hDN_sieve jN'O hjN'_la
    have hpb1 : IsPullback (𝟙 (D : SSet.{u})) eDN.hom jN D_in_N.ι := by
      rw [← heDN_ι]
      exact (isPullback_of_mono_factor eDN.hom D_in_N.ι).of_iso (Iso.refl _) (Iso.refl _)
        (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
    have hpb2 : IsPullback iN (rD ≫ eDN.hom) rN D_in_N.ι :=
      IsPullback.of_iso (IsPullback.of_hasPullback rN jN) (Iso.refl _) (Iso.refl _) eDN (Iso.refl _)
        (by simp [iN]) (by simp [rD]) (by simp) (by simp [heDN_ι])
    have hfst_map : ((Over.pullback D_in_N.ι).map jN'O).left ≫ pullback.fst rN D_in_N.ι =
        pullback.fst jN D_in_N.ι ≫ jN' := pullback.lift_fst _ _ _
    have hsnd_map : ((Over.pullback D_in_N.ι).map jN'O).left ≫ pullback.snd rN D_in_N.ι =
        pullback.snd jN D_in_N.ι := pullback.lift_snd _ _ _
    have earr : Arrow.mk ((Over.pullback D_in_N.ι).map jN'O).left ≅ Arrow.mk secD :=
      Arrow.isoMk hpb1.isoPullback.symm hpb2.isoPullback.symm (by
        apply pullback.hom_ext
        · dsimp only [Arrow.mk_hom, Iso.symm_hom, secD]
          rw [Category.assoc, pullback.lift_fst, Category.assoc, hpb2.isoPullback_inv_fst,
            hfst_map]
          have h1 : hpb1.isoPullback.inv = pullback.fst jN D_in_N.ι :=
            calc hpb1.isoPullback.inv
                = hpb1.isoPullback.inv ≫ 𝟙 _ := (Category.comp_id _).symm
              _ = hpb1.isoPullback.inv ≫ (hpb1.isoPullback.hom ≫ pullback.fst jN D_in_N.ι) := by
                    rw [hpb1.isoPullback_hom_fst]
              _ = pullback.fst jN D_in_N.ι := Iso.inv_hom_id_assoc _ _
          rw [h1]
        · dsimp only [Arrow.mk_hom, Iso.symm_hom, secD]
          apply (Iso.cancel_iso_hom_right _ _ eDN).1
          calc (hpb1.isoPullback.inv ≫ pullback.lift jN' (𝟙 D.toSSet) (by rw [hfac_eq, Category.id_comp])) ≫
                pullback.snd rN jN ≫ eDN.hom
              = hpb1.isoPullback.inv ≫ (pullback.lift jN' (𝟙 D.toSSet) (by rw [hfac_eq, Category.id_comp]) ≫
                  pullback.snd rN jN) ≫ eDN.hom := by simp only [Category.assoc]
            _ = hpb1.isoPullback.inv ≫ eDN.hom := by rw [pullback.lift_snd, Category.id_comp]
            _ = pullback.snd jN D_in_N.ι := hpb1.isoPullback_inv_snd
            _ = ((Over.pullback D_in_N.ι).map jN'O).left ≫ pullback.snd rN D_in_N.ι := hsnd_map.symm
            _ = ((Over.pullback D_in_N.ι).map jN'O).left ≫ (hpb2.isoPullback.inv ≫ (rD ≫ eDN.hom)) := by
                  rw [hpb2.isoPullback_inv_snd]
            _ = (((Over.pullback D_in_N.ι).map jN'O).left ≫ hpb2.isoPullback.inv) ≫
                  pullback.snd rN jN ≫ eDN.hom := by simp only [Category.assoc, rD])
    intro _ _ q hq
    have : HasLiftingProperty ((Over.pullback D_in_N.ι).map jN'O).left q := hla q hq
    exact HasLiftingProperty.of_arrow_iso_left earr q
  have hrD_tk : trivialKanFibrations rD := by
    -- Since `secD` is left anodyne and `secD ≫ rD = 𝟙 D`, `rD : Over.mk rD ⟶ Over.mk (𝟙 D)` is a
    -- trivial fibration in the covariant model structure on `Over D`, hence has the RLP w.r.t. all
    -- monomorphisms in `SSet`.
    have hsecO : covariantHEquivalences (D : SSet.{u})
        (Over.homMk (U := Over.mk (𝟙 (D : SSet.{u}))) (V := Over.mk rD) secD
          (pullback.lift_snd _ _ _)) :=
      covariantHEquivalences_of_isLeftAnodyne _
        ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 hsecD_la)
    let _ := (exists_covariantModelCategory (D : SSet.{u})).choose
    have hC_D := (exists_covariantModelCategory (D : SSet.{u})).choose_spec.2.2.1
    have hW_D := (exists_covariantModelCategory (D : SSet.{u})).choose_spec.2.2.2.1
    have hF_D := (exists_covariantModelCategory (D : SSet.{u})).choose_spec.2.2.2.2.1
    let rDO : Over.mk rD ⟶ Over.mk (𝟙 (D : SSet.{u})) := Over.homMk rD (Category.comp_id _)
    have : WeakEquivalence (Over.homMk (U := Over.mk (𝟙 (D : SSet.{u}))) (V := Over.mk rD)
        secD (pullback.lift_snd _ _ _)) := (weakEquivalence_iff _).2 (hW_D.symm ▸ hsecO)
    have hcomp : Over.homMk (U := Over.mk (𝟙 (D : SSet.{u}))) (V := Over.mk rD) secD
        (pullback.lift_snd _ _ _) ≫ rDO = 𝟙 (Over.mk (𝟙 (D : SSet.{u}))) :=
      Over.OverMorphism.ext (pullback.lift_snd _ _ _)
    have : WeakEquivalence rDO := weakEquivalence_of_precomp_of_fac hcomp
    have : Fibration rDO := (fibration_iff _).2 (hF_D.symm ▸
      covariantHFibrations_terminal_of_leftFibrations (Over.mk rD) hrD_lf)
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    intro A B i hi
    refine ⟨fun {u v} sq ↦ ?_⟩
    let iO : Over.mk (i ≫ v) ⟶ Over.mk v := Over.homMk i rfl
    have : Cofibration iO := (cofibration_iff _).2 (hC_D.symm ▸ (covariantCofibrations_iff iO).2 hi)
    have sqO : CommSq (Over.homMk u sq.w : Over.mk (i ≫ v) ⟶ Over.mk rD) iO rDO
        (Over.homMk v (Category.comp_id _) : Over.mk v ⟶ Over.mk (𝟙 (D : SSet.{u}))) :=
      ⟨Over.OverMorphism.ext (by simp [iO, rDO, sq.w])⟩
    exact ⟨⟨⟨sqO.lift.left, congrArg Over.Hom.left sqO.fac_left,
      congrArg Over.Hom.left sqO.fac_right⟩⟩⟩
  -- Step 3: Push forward `rD : L'_D ⟶ D` along `jM : D ↪ M` to get a trivial Kan fibration `qM : M' ⟶ M`
  -- with pullback over `D` isomorphic to `rD`.
  let M'O := (ssetPushforward jM).obj (Over.mk rD)
  let M' := M'O.left
  let qM : M' ⟶ (M : SSet.{u}) := M'O.hom
  have hqM_tk : trivialKanFibrations qM := by
    have h := trivialKanFibrations_ssetPushforward jM
      (Over.homMk (U := Over.mk rD) (V := Over.mk (𝟙 (D : SSet.{u}))) rD (Category.comp_id _)) hrD_tk
    have hterm : IsIso ((ssetPushforward jM).obj (Over.mk (𝟙 (D : SSet.{u})))).hom := by
      let invMap : (M : SSet.{u}) ⟶ ((ssetPushforward jM).obj (Over.mk (𝟙 (D : SSet.{u})))).left :=
        { app := fun m ↦ TypeCat.ofHom fun x ↦
            { base := x
              app := fun _ _ d _ ↦ d
              naturality := fun _ _ _ _ ↦ rfl
              fac := fun _ _ _ _ ↦ rfl }
          naturality := fun _ _ _ ↦ rfl }
      refine ⟨⟨invMap, ?_, rfl⟩⟩
      ext m s
      cases m with | op m =>
      change invMap.app (op m) (((ssetPushforward jM).obj (Over.mk (𝟙 (D : SSet.{u})))).hom.app (op m) s) = s
      refine SSetPushforwardSimplex.ext rfl ?_
      intro l α d hs ht
      exact (s.fac l α d hs).symm
    have hfac : ((ssetPushforward jM).map
        (Over.homMk (U := Over.mk rD) (V := Over.mk (𝟙 (D : SSet.{u}))) rD (Category.comp_id _))).left ≫
        ((ssetPushforward jM).obj (Over.mk (𝟙 (D : SSet.{u})))).hom = qM := Over.w _
    rw [← hfac, trivialKanFibrations_eq_rlp_monomorphisms] at *
    exact (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _ h
      (MorphismProperty.of_isIso _ _)
  have hqM_lf : leftFibrations qM := by
    rw [← isLeftFibration_iff_leftFibrations]
    intro n k _
    exact (trivialKanFibrations_eq_rlp_monomorphisms ▸ hqM_tk) _ inferInstance
  let eM := @ssetPushforwardPullbackIsoOfMono _ _ jM hm_jM (Over.mk rD)
  let iM : L'_D ⟶ M' := eM.inv.left ≫ pullback.fst qM jM
  have sqM : IsPullback iM rD qM jM := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback qM jM)
      ((Over.forget (D : SSet.{u})).mapIso eM) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
      (by simp) (by simp)
    · dsimp only [Functor.mapIso_hom, Over.forget_map, Iso.refl_hom, iM]
      rw [Category.comp_id, ← Category.assoc, ← Over.comp_left, eM.hom_inv_id, Over.id_left]
      exact (Category.id_comp _).symm
    · dsimp only [Functor.mapIso_hom, Over.forget_map, Iso.refl_hom]
      rw [Category.comp_id]
      exact (Over.w eM.hom).symm
  -- Step 4: Glue `M' ⟶ M` and `L'_N ⟶ N` along `L'_D ⟶ D` to obtain a left fibration `qQ : Q ⟶ X₀`.
  obtain ⟨hqQ_lf, hpbM, hpbN⟩ := glued_leftFibration_of_subcomplex_union hMN_sup hMN_inf
    qM rN hqM_lf hrN_lf iM iN rD sqM (IsPullback.of_hasPullback rN jN)
  let Q := pushout iM iN
  let qQ : Q ⟶ X₀ := pushout.desc (qM ≫ M.ι) (rN ≫ N.ι) (by
    rw [← Category.assoc, sqM.w, Category.assoc, Subcomplex.homOfLE_ι]
    rw [← Category.assoc, pullback.condition, Category.assoc, Subcomplex.homOfLE_ι])
  -- Step 5: Show `{c} ⟶ Q` is a covariant equivalence over `X₀`.
  -- Lift `c` to a vertex `cM` of `M'` (since `qM` is a trivial Kan fibration).
  have hsq_c : CommSq (initial.to M') (initial.to (Δ[0] : SSet.{u})) qM (SSet.const c) :=
    ⟨initial.hom_ext _ _⟩
  have hmono_init : Mono (initial.to (Δ[0] : SSet.{u})) := inferInstance
  have : hsq_c.HasLift :=
    ((trivialKanFibrations_eq_rlp_monomorphisms ▸ hqM_tk) _ hmono_init).sq_hasLift hsq_c
  let cM_map : (Δ[0] : SSet.{u}) ⟶ M' := hsq_c.lift
  have hcM_proj : cM_map ≫ qM = SSet.const c := hsq_c.fac_right
  -- In `Over X₀`, `{c} ⟶ M'` is a covariant equivalence (since `qM` is a trivial Kan fibration
  -- and `{c} ⟶ M` is left anodyne), and `M' ⟶ Q` is a pushout of the covariant cofibration +
  -- covariant equivalence `iN : L'_D ⟶ L'_N`.
  have hcM_projX : cM_map ≫ qM ≫ M.ι = SSet.const c.1 := by
    rw [← Category.assoc, hcM_proj, SSet.const_comp]; rfl
  have hcQ_projX : (cM_map ≫ pushout.inl iM iN) ≫ qQ = SSet.const c.1 := by
    rw [Category.assoc, pushout.inl_desc, hcM_projX]
  let _ := (exists_covariantModelCategory X₀).choose
  have hC₀ := (exists_covariantModelCategory X₀).choose_spec.2.2.1
  have hW₀ := (exists_covariantModelCategory X₀).choose_spec.2.2.2.1
  have hF₀ := (exists_covariantModelCategory X₀).choose_spec.2.2.2.2.1
  have hcM_cov : covariantHEquivalences X₀
      (Over.homMk (U := Over.mk (SSet.const c.1)) (V := Over.mk (qM ≫ M.ι)) cM_map hcM_projX) := by
    have hqMO : covariantHEquivalences X₀
        (Over.homMk (U := Over.mk (qM ≫ M.ι)) (V := Over.mk M.ι) qM rfl) :=
      covariantHEquivalences_of_rlp_monomorphisms _
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hqM_tk)
    have hcO : covariantHEquivalences X₀
        (Over.homMk (U := Over.mk (SSet.const c.1)) (V := Over.mk M.ι) (SSet.const c)
          (by dsimp only [Over.mk_hom]; rw [SSet.const_comp]; rfl)) :=
      covariantHEquivalences_of_isLeftAnodyne _
        ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 hc)
    have hcomp : Over.homMk (U := Over.mk (SSet.const c.1)) (V := Over.mk (qM ≫ M.ι)) cM_map
        hcM_projX ≫
        Over.homMk (U := Over.mk (qM ≫ M.ι)) (V := Over.mk M.ι) qM rfl =
        Over.homMk (U := Over.mk (SSet.const c.1)) (V := Over.mk M.ι) (SSet.const c)
          (by dsimp only [Over.mk_hom]; rw [SSet.const_comp]; rfl) :=
      Over.OverMorphism.ext hcM_proj
    have : WeakEquivalence (Over.homMk (U := Over.mk (qM ≫ M.ι)) (V := Over.mk M.ι) qM rfl) :=
      (weakEquivalence_iff _).2 (hW₀.symm ▸ hqMO)
    have : WeakEquivalence (Over.homMk (U := Over.mk (SSet.const c.1)) (V := Over.mk M.ι)
        (SSet.const c) (by dsimp only [Over.mk_hom]; rw [SSet.const_comp]; rfl)) :=
      (weakEquivalence_iff _).2 (hW₀.symm ▸ hcO)
    exact hW₀ ▸ (weakEquivalence_iff _).1
      (weakEquivalence_of_postcomp_of_fac hcomp)
  have hiN_cov : covariantHEquivalences X₀
      (Over.homMk (U := Over.mk (rD ≫ D.ι)) (V := Over.mk (rN ≫ N.ι)) iN (by
        change iN ≫ rN ≫ N.ι = rD ≫ D.ι
        rw [← Category.assoc, pullback.condition, Category.assoc, Subcomplex.homOfLE_ι])) := by
    have h1 : covariantHEquivalences X₀
        (Over.homMk (U := Over.mk D.ι) (V := Over.mk (rD ≫ D.ι)) secD (by
          change secD ≫ rD ≫ D.ι = D.ι
          rw [← Category.assoc, pullback.lift_snd, Category.id_comp])) :=
      covariantHEquivalences_of_isLeftAnodyne _
        ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 hsecD_la)
    have h2 : covariantHEquivalences X₀
        (Over.homMk (U := Over.mk D.ι) (V := Over.mk (rN ≫ N.ι)) jN' (by
          change jN' ≫ rN ≫ N.ι = D.ι
          rw [← Category.assoc, hfac_eq, Subcomplex.homOfLE_ι])) :=
      covariantHEquivalences_of_isLeftAnodyne _
        ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 hjN'_la)
    have hcomp : Over.homMk (U := Over.mk D.ι) (V := Over.mk (rD ≫ D.ι)) secD (by
          change secD ≫ rD ≫ D.ι = D.ι
          rw [← Category.assoc, pullback.lift_snd, Category.id_comp]) ≫
        Over.homMk (U := Over.mk (rD ≫ D.ι)) (V := Over.mk (rN ≫ N.ι)) iN (by
          change iN ≫ rN ≫ N.ι = rD ≫ D.ι
          rw [← Category.assoc, pullback.condition, Category.assoc, Subcomplex.homOfLE_ι]) =
        Over.homMk (U := Over.mk D.ι) (V := Over.mk (rN ≫ N.ι)) jN' (by
          change jN' ≫ rN ≫ N.ι = D.ι
          rw [← Category.assoc, hfac_eq, Subcomplex.homOfLE_ι]) :=
      Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    have : WeakEquivalence (Over.homMk (U := Over.mk D.ι) (V := Over.mk (rD ≫ D.ι)) secD (by
          change secD ≫ rD ≫ D.ι = D.ι
          rw [← Category.assoc, pullback.lift_snd, Category.id_comp])) :=
      (weakEquivalence_iff _).2 (hW₀.symm ▸ h1)
    have : WeakEquivalence (Over.homMk (U := Over.mk D.ι) (V := Over.mk (rN ≫ N.ι)) jN' (by
          change jN' ≫ rN ≫ N.ι = D.ι
          rw [← Category.assoc, hfac_eq, Subcomplex.homOfLE_ι])) :=
      (weakEquivalence_iff _).2 (hW₀.symm ▸ h2)
    exact hW₀ ▸ (weakEquivalence_iff _).1
      (weakEquivalence_of_precomp_of_fac hcomp)
  have hmiM : Mono iM :=
    (MorphismProperty.monomorphisms SSet.{u}).of_isPullback sqM.flip hm_jM
  have hinl_cov : covariantHEquivalences X₀
      (Over.homMk (U := Over.mk (qM ≫ M.ι)) (V := Over.mk qQ) (pushout.inl iM iN)
        (pushout.inl_desc _ _ _)) := by
    have hpoO : IsPushout
        (Over.homMk (U := Over.mk (rD ≫ D.ι)) (V := Over.mk (qM ≫ M.ι)) iM (by
          change iM ≫ qM ≫ M.ι = rD ≫ D.ι
          rw [← Category.assoc, sqM.w, Category.assoc, Subcomplex.homOfLE_ι]))
        (Over.homMk (U := Over.mk (rD ≫ D.ι)) (V := Over.mk (rN ≫ N.ι)) iN (by
          change iN ≫ rN ≫ N.ι = rD ≫ D.ι
          rw [← Category.assoc, pullback.condition, Category.assoc, Subcomplex.homOfLE_ι]))
        (Over.homMk (U := Over.mk (qM ≫ M.ι)) (V := Over.mk qQ) (pushout.inl iM iN)
          (pushout.inl_desc _ _ _))
        (Over.homMk (U := Over.mk (rN ≫ N.ι)) (V := Over.mk qQ) (pushout.inr iM iN)
          (pushout.inr_desc _ _ _)) := by
      refine ⟨⟨Over.OverMorphism.ext pushout.condition⟩, ⟨PushoutCocone.IsColimit.mk _
        (fun s ↦ Over.homMk (pushout.desc s.inl.left s.inr.left
            (by simpa using congrArg Over.Hom.left s.condition)) (by
          apply pushout.hom_ext
          · rw [← Category.assoc, pushout.inl_desc]
            simpa using (Over.w s.inl).trans (pushout.inl_desc (qM ≫ M.ι) (rN ≫ N.ι) _).symm
          · rw [← Category.assoc, pushout.inr_desc]
            simpa using (Over.w s.inr).trans (pushout.inr_desc (qM ≫ M.ι) (rN ≫ N.ι) _).symm))
        (fun s ↦ Over.OverMorphism.ext (pushout.inl_desc _ _ _))
        (fun s ↦ Over.OverMorphism.ext (pushout.inr_desc _ _ _))
        (fun s m hm₁ hm₂ ↦ Over.OverMorphism.ext (pushout.hom_ext
          ((congrArg Over.Hom.left hm₁).trans (pushout.inl_desc _ _ _).symm)
          ((congrArg Over.Hom.left hm₂).trans (pushout.inr_desc _ _ _).symm)))⟩⟩
    exact covariantHEquivalences_of_isPushout_of_covariantCofibration hpoO.flip hiN_cov
      ((covariantCofibrations_iff _).2 hmiM)
  have hcQ_cov : covariantHEquivalences X₀
      (Over.homMk (U := Over.mk (SSet.const c.1)) (V := Over.mk qQ)
        (cM_map ≫ pushout.inl iM iN) hcQ_projX) := by
    have : WeakEquivalence (Over.homMk (U := Over.mk (SSet.const c.1)) (V := Over.mk (qM ≫ M.ι))
        cM_map hcM_projX) :=
      (weakEquivalence_iff _).2 (hW₀.symm ▸ hcM_cov)
    have : WeakEquivalence (Over.homMk (U := Over.mk (qM ≫ M.ι)) (V := Over.mk qQ)
        (pushout.inl iM iN) (pushout.inl_desc _ _ _)) :=
      (weakEquivalence_iff _).2 (hW₀.symm ▸ hinl_cov)
    have hcomp : Over.homMk (U := Over.mk (SSet.const c.1)) (V := Over.mk (qM ≫ M.ι))
        cM_map hcM_projX ≫
        Over.homMk (U := Over.mk (qM ≫ M.ι)) (V := Over.mk qQ)
          (pushout.inl iM iN) (pushout.inl_desc _ _ _) =
        Over.homMk (U := Over.mk (SSet.const c.1)) (V := Over.mk qQ)
          (cM_map ≫ pushout.inl iM iN) hcQ_projX :=
      Over.OverMorphism.ext rfl
    rw [← hcomp]
    exact hW₀ ▸ (weakEquivalence_iff _).1 inferInstance
  -- Step 6: Compare `Q ⟶ X₀` with `L = X₀ ×_{X'} X'_{f(c)/} ⟶ X₀`.
  let c' : X' _⦋0⦌ := f.app (op ⦋0⦌) c.1
  let e' : X' _⦋0⦌ := f.app (op ⦋0⦌) e.1
  let qU : _ ⟶ X' := joinExtensionsProjection (SSet.const c' : (Δ[0] : SSet.{u}) ⟶ X')
  have hqU_lf : leftFibrations qU := leftFibrations_joinExtensionsProjection _
  let L : SSet.{u} := pullback qU f
  let qL : L ⟶ X₀ := pullback.snd qU f
  have hqL_lf : leftFibrations qL :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback qU f) hqU_lf
  let idc := pointUndercategoryIdentity c'
  have hidc_proj : (SSet.const idc : (Δ[0] : SSet.{u}) ⟶ _) ≫ qU = SSet.const c' :=
    pointUndercategoryIdentity_comp_projection c'
  let ℓ₀_map : (Δ[0] : SSet.{u}) ⟶ L :=
    pullback.lift (SSet.const idc) (SSet.const c.1) (by rw [hidc_proj, SSet.const_comp])
  have hf_ce : SimplicialMap.IsCategoricalEquivalence f :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf
  have hℓ₀_cov : covariantHEquivalences X₀
      (Over.homMk (U := Over.mk (SSet.const c.1)) (V := Over.mk qL) ℓ₀_map
        (pullback.lift_snd _ _ _)) := by
    rw [← covariantHEquivalences_over_map_iff (j := f) hf_ce]
    let _ := (exists_covariantModelCategory X').choose
    have hW' := (exists_covariantModelCategory X').choose_spec.2.2.2.1
    have hcomp : ((Over.map f).map (Over.homMk (U := Over.mk (SSet.const c.1)) (V := Over.mk qL)
        ℓ₀_map (pullback.lift_snd _ _ _))) ≫
        (Over.homMk (U := (Over.map f).obj (Over.mk qL)) (V := Over.mk qU) (pullback.fst qU f)
          pullback.condition) =
        Over.homMk (U := (Over.map f).obj (Over.mk (SSet.const c.1))) (V := Over.mk qU)
          (SSet.const idc) (hidc_proj.trans (SSet.const_comp c.1 f).symm) :=
      Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    have hcounit : covariantHEquivalences X'
        (Over.homMk (U := (Over.map f).obj (Over.mk qL)) (V := Over.mk qU) (pullback.fst qU f)
          pullback.condition) :=
      covariantHEquivalences_covariantBaseChange_counit (j := f) hf_ce (Over.mk qU)
        ((isLeftFibration_iff_leftFibrations qU).2 hqU_lf)
    have hinit : covariantHEquivalences X'
        (Over.homMk (U := (Over.map f).obj (Over.mk (SSet.const c.1))) (V := Over.mk qU)
          (SSet.const idc) (hidc_proj.trans (SSet.const_comp c.1 f).symm)) :=
      covariantHEquivalences_of_isLeftAnodyne _
        ((isLeftAnodyne_iff_leftAnodyneExtensions _).2
          (isInitial_pointUndercategoryIdentity c').leftAnodyneExtensions_point)
    have : WeakEquivalence (Over.homMk (U := (Over.map f).obj (Over.mk qL)) (V := Over.mk qU)
        (pullback.fst qU f) pullback.condition) :=
      (weakEquivalence_iff _).2 (hW'.symm ▸ hcounit)
    have : WeakEquivalence (Over.homMk (U := (Over.map f).obj (Over.mk (SSet.const c.1)))
        (V := Over.mk qU) (SSet.const idc) (hidc_proj.trans (SSet.const_comp c.1 f).symm)) :=
      (weakEquivalence_iff _).2 (hW'.symm ▸ hinit)
    exact hW' ▸ (weakEquivalence_iff _).1
      (weakEquivalence_of_postcomp_of_fac hcomp)
  -- Since `cQ : {c} ⟶ Q` is a covariant equivalence with monomorphic underlying map (hence trivial
  -- cofibration in the covariant model structure on `Over X₀`) and `qL : L ⟶ X₀` is covariant fibrant,
  -- `ℓ₀ : {c} ⟶ L` extends to a covariant equivalence `φ : Q ⟶ L` over `X₀`!
  have hcQ_mono : Mono (cM_map ≫ pushout.inl iM iN) :=
    stdSimplex.isTerminalObj₀.mono_from _
  let cQO : Over.mk (SSet.const c.1) ⟶ Over.mk qQ :=
    Over.homMk (cM_map ≫ pushout.inl iM iN) hcQ_projX
  let qLO : Over.mk qL ⟶ Over.mk (𝟙 X₀) := Over.homMk qL (Category.comp_id _)
  let qQO : Over.mk qQ ⟶ Over.mk (𝟙 X₀) := Over.homMk qQ (Category.comp_id _)
  have : Cofibration cQO := (cofibration_iff _).2 (hC₀.symm ▸ (covariantCofibrations_iff cQO).2 hcQ_mono)
  have : WeakEquivalence cQO := (weakEquivalence_iff _).2 (hW₀.symm ▸ hcQ_cov)
  have : Fibration qLO := (fibration_iff _).2 (hF₀.symm ▸
    covariantHFibrations_terminal_of_leftFibrations (Over.mk qL) hqL_lf)
  have sq_φ : CommSq
      (Over.homMk (U := Over.mk (SSet.const c.1)) (V := Over.mk qL) ℓ₀_map
        (pullback.lift_snd _ _ _))
      cQO qLO qQO :=
    ⟨Over.OverMorphism.ext (by
      change ℓ₀_map ≫ qL = (cM_map ≫ pushout.inl iM iN) ≫ qQ
      rw [hcQ_projX]
      exact pullback.lift_snd _ _ _)⟩
  let φ : Over.mk qQ ⟶ Over.mk qL := sq_φ.lift
  have hφ_cov : covariantHEquivalences X₀ φ := by
    have : WeakEquivalence (Over.homMk (U := Over.mk (SSet.const c.1)) (V := Over.mk qL) ℓ₀_map
        (pullback.lift_snd _ _ _)) :=
      (weakEquivalence_iff _).2 (hW₀.symm ▸ hℓ₀_cov)
    exact hW₀ ▸ (weakEquivalence_iff _).1
      (weakEquivalence_of_precomp_of_fac sq_φ.fac_left)
  -- Step 7: Compare fibers of `φ : Q ⟶ L` over `e.1 : X₀ _⦋0⦌`.
  let e_pt : (Δ[0] : SSet.{u}) ⟶ (N : SSet.{u}) := SSet.const e
  let e₁_pt : (Δ[0] : SSet.{u}) ⟶ X₀ := SSet.const e.1
  let e'_pt : (Δ[0] : SSet.{u}) ⟶ X' := SSet.const e'
  have hfib_e := (covariantHEquivalences_iff_geometric_vertexFibres φ hqQ_lf hqL_lf).1 hφ_cov e₁_pt
  -- Fiber of `qL` over `e.1` is `leftMappingSpace c' e'`.
  have hsqL_e : IsPullback (pullback.fst qL e₁_pt ≫ pullback.fst qU f)
      (pullback.snd qL e₁_pt) qU e'_pt := by
    have h1 := (IsPullback.of_hasPullback qL e₁_pt).paste_horiz
      (IsPullback.of_hasPullback qU f)
    have he' : e₁_pt ≫ f = e'_pt := SSet.const_comp e.1 f
    rw [he'] at h1
    exact h1
  have hsqU_shared : IsPullback
      (pullback.fst (simplicialUndercategoryProjection (SSet.const c' : (Δ[0] : SSet.{u}) ⟶ X')) e'_pt ≫
        (simplicialUndercategoryIsoShared (SSet.const c' : (Δ[0] : SSet.{u}) ⟶ X')).hom)
      (pullback.snd (simplicialUndercategoryProjection (SSet.const c' : (Δ[0] : SSet.{u}) ⟶ X')) e'_pt)
      qU e'_pt := by
    refine IsPullback.of_iso
      (IsPullback.of_hasPullback
        (simplicialUndercategoryProjection (SSet.const c' : (Δ[0] : SSet.{u}) ⟶ X')) e'_pt)
      (Iso.refl _) (simplicialUndercategoryIsoShared (SSet.const c' : (Δ[0] : SSet.{u}) ⟶ X'))
      (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
    simpa [qU] using
      (simplicialUndercategoryIsoShared_projection (SSet.const c' : (Δ[0] : SSet.{u}) ⟶ X')).symm
  let hLe_iso : pullback qL e₁_pt ≅ leftMappingSpace c' e' :=
    hsqL_e.isoPullback ≪≫ hsqU_shared.isoPullback.symm ≪≫
      simplicialUndercategoryPointFiberIsoLeftMappingSpace c' e'
  -- Fiber of `qQ` over `e.1` is the fiber of `rN : L'_N ⟶ N` over `e`, which is weakly equivalent
  -- to `L'_N`, which is weakly equivalent to `D`!
  have hsqQ_e : IsPullback (pullback.fst rN e_pt ≫ pushout.inr iM iN)
      (pullback.snd rN e_pt) qQ e₁_pt := by
    have h1 := (IsPullback.of_hasPullback rN e_pt).paste_horiz hpbN
    have he1 : e_pt ≫ N.ι = e₁_pt := SSet.const_comp e N.ι
    rw [he1] at h1
    exact h1
  let hQe_iso : pullback rN e_pt ≅ pullback qQ e₁_pt := hsqQ_e.isoPullback
  have hNe_geom : simplicialGeometricWeakEquivalences (pullback.fst rN e_pt) :=
    HigherAlgebra.SimplicialSet.simplicialGeometricWeakEquivalences_of_isPullback_rightAnodyne
      (IsPullback.of_hasPullback rN e_pt) hrN_lf he
  have hDN_geom : simplicialGeometricWeakEquivalences jN' :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions jN' hjN'_la)
  have h1 : IsWeaklyContractible (leftMappingSpace c' e') ↔
      IsWeaklyContractible (pullback qL e₁_pt) :=
    isWeaklyContractible_iff_of_iso hLe_iso.symm
  have h2 : IsWeaklyContractible (pullback qQ e₁_pt) ↔
      IsWeaklyContractible (pullback qL e₁_pt) :=
    isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hfib_e
  have h3 : IsWeaklyContractible (pullback qQ e₁_pt) ↔
      IsWeaklyContractible (pullback rN e_pt) :=
    isWeaklyContractible_iff_of_iso hQe_iso.symm
  have h4 : IsWeaklyContractible (pullback rN e_pt) ↔ IsWeaklyContractible L'_N :=
    isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hNe_geom
  have h5 : IsWeaklyContractible (D : SSet.{u}) ↔ IsWeaklyContractible L'_N :=
    isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hDN_geom
  exact h1.trans (h2.symm.trans (h3.trans (h4.trans h5.symm)))

end

end HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
