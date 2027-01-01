module

public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.FlatCriterion
public import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.SmallObjectPreservation
import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.CovariantBaseChangeEquivalence
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.InnerAnodyneSaturation
import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.RelativeSliceFibrations
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.CategoryOfSimplicesComma
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter6.CartesianConeTransport
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.PosetPresheafMappingSections
import Mathlib.CategoryTheory.MorphismProperty.IsSmall
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Flatness recognition over `Δ[2]` (Higher Algebra, Proposition B.3.2)

This module proves Proposition B.3.2 of Higher Algebra: an inner fibration `p : M ⟶ Δ[2]` is flat
(i.e. `((horn 2 1).preimage p).ι` is a categorical equivalence) if and only if for every vertex
`E ∈ p⁻¹{2}` and every vertex `a` of `M_{/E}` lying over `C ∈ p⁻¹{0}`, the middle fiber
`((M_{/E})_{a/}) ×_{Δ[2]} {1}` is weakly contractible.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory SSet Opposite
open LeanFormalizations.Quasicategories (leftAnodyneExtensions rightAnodyneExtensions
  leftFibrations rightFibrations leftMappingSpace IsFinal IsInitial
  HasSimplicialHomotopyInverse joinExtensionsProjection
  leftJoinExtensionsProjection pointUndercategoryIdentity pointOvercategoryIdentity
  pointUndercategoryIdentity_comp_projection pointOvercategoryIdentity_comp_projection
  isInitial_pointUndercategoryIdentity isFinal_pointOvercategoryIdentity
  leftAnodyneExtensions_initialVertex
  categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
  rlp_monomorphisms_of_fibration_of_homotopyInverse)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen

noncomputable section

/-! ### 1. Inner anodyne maps are surjective on vertices -/

/-- Every inner anodyne extension is surjective on 0-simplices (proved by lifting against the
full subcomplex spanned by the vertices in its image, whose inclusion is an inner fibration). -/
theorem surjective_app_zero_of_innerAnodyneExtensions {A B : SSet.{u}} {i : A ⟶ B}
    (hi : SSet.innerAnodyneExtensions i) : Function.Surjective (i.app (op ⦋0⦌)) := by
  let E : B.Subcomplex :=
    { obj := fun m ↦ Set.ofPred fun σ ↦ ∀ j : Fin (m.unop.len + 1),
        B.map (SimplexCategory.const ⦋0⦌ m.unop j).op σ ∈ Set.range (i.app (op ⦋0⦌))
      map := fun {m₁ m₂} f σ hσ j ↦ by
        rw [← sset_map_comp_apply, ← Quiver.Hom.op_unop f, ← op_comp]
        have hcomp : SimplexCategory.const ⦋0⦌ m₂.unop j ≫ f.unop =
            SimplexCategory.const ⦋0⦌ m₁.unop (f.unop.toOrderHom j) := by
          ext a : 3; rfl
        rw [hcomp]
        exact hσ (f.unop.toOrderHom j) }
  have hE_if : innerFibrations E.ι := by
    intro X Y j hj
    rw [innerHornInclusions_eq_iSup] at hj
    simp only [MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨k, hk0, hkn⟩⟩ := hj
    refine ⟨fun {u v} sq ↦ ?_⟩
    have hfull : SSet.yonedaEquiv v ∈ E.obj (op ⦋n + 2⦌) := by
      intro a
      have hmem : (stdSimplex.obj₀Equiv.symm a : (Δ[n + 2] : SSet.{u}) _⦋0⦌) ∈
          (horn (n + 2) k).obj (op ⦋0⦌) := by
        rw [mem_horn_iff_notMem_range]
        -- Since `n + 3 ≥ 3`, there is a vertex `l : Fin (n + 3)` distinct from both `k` and `a`.
        have hex : ∃ l : Fin (n + 3), l ≠ k ∧ l ≠ a := by
          by_cases h0 : (0 : Fin (n + 3)) ≠ a
          · exact ⟨0, Fin.ne_of_lt hk0, h0⟩
          · by_cases hlast : Fin.last (n + 2) ≠ a
            · exact ⟨Fin.last (n + 2), Fin.ne_of_gt hkn, hlast⟩
            · push Not at h0 hlast
              exact absurd (h0.trans hlast.symm) (by intro h; have := congrArg Fin.val h; omega)
        obtain ⟨l, hlk, hla⟩ := hex
        refine ⟨l, hlk, ?_⟩
        rintro ⟨t, ht⟩
        exact hla (by simpa [stdSimplex.obj₀Equiv, stdSimplex.const] using ht.symm)
      have hpt : B.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a).op (SSet.yonedaEquiv v) =
          v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a) := by
        have hx : (stdSimplex.obj₀Equiv.symm a : (Δ[n + 2] : SSet.{u}) _⦋0⦌) =
            (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a).op
              (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)) := by
          apply stdSimplex.ext; intro j; fin_cases j; rfl
        rw [hx]
        exact (sset_nat_apply v (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a).op _).symm
      rw [hpt]
      have hw : (u.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm a, hmem⟩).1 =
          v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a) := by
        simpa [sset_map_comp_apply] using
          ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) ⟨stdSimplex.obj₀Equiv.symm a, hmem⟩
      rw [← hw]
      have hprop := (u.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm a, hmem⟩).2 (0 : Fin 1)
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
        ext t : 3; fin_cases t; rfl
      simpa [hid] using hprop
    have hrange : Subcomplex.range v ≤ E := by
      rintro ⟨m⟩ _ ⟨x, rfl⟩
      induction m using SimplexCategory.rec with | _ m =>
      have hx : x = (Δ[n + 2] : SSet.{u}).map (stdSimplex.objEquiv x).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)) := by
        apply stdSimplex.ext; intro j; rfl
      change v.app (op ⦋m⦌) x ∈ E.obj (op ⦋m⦌)
      rw [hx, sset_nat_apply v]
      exact E.map _ hfull
    refine ⟨⟨⟨E.lift v hrange, ?_, Subcomplex.lift_ι v hrange⟩⟩⟩
    apply (cancel_mono E.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, sq.w]
  have hrange_i : Subcomplex.range i ≤ E := by
    rintro ⟨m⟩ _ ⟨x, rfl⟩
    intro j
    refine ⟨A.map (SimplexCategory.const ⦋0⦌ m j).op x, ?_⟩
    exact sset_nat_apply i (SimplexCategory.const ⦋0⦌ m j).op x
  have sq : CommSq (E.lift i hrange_i) i E.ι (𝟙 B) :=
    ⟨by rw [Subcomplex.lift_ι, Category.comp_id]⟩
  have : sq.HasLift := (hi E.ι hE_if).sq_hasLift sq
  intro b
  have hb := (sq.lift.app (op ⦋0⦌) b).2 (0 : Fin 1)
  have hsec : (sq.lift.app (op ⦋0⦌) b).1 = b := by
    have h := ConcreteCategory.congr_hom (congr_app sq.fac_right (op ⦋0⦌)) b
    change (E.ι.app (op ⦋0⦌)) ((sq.lift.app (op ⦋0⦌)) b) = b at h
    exact h
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
    ext t : 3; fin_cases t; rfl
  simpa [hsec, hid] using hb

/-! ### 2. Left mapping space fibrations, pullbacks, and fiber invariance -/

/-- If `q : C ⟶ D` is an inner fibration, then `leftMappingSpacePostcomp q a x` is a left
fibration. -/
theorem leftFibrations_leftMappingSpacePostcomp {C D : SSet.{u}} (q : C ⟶ D)
    (hq : innerFibrations q) (a x : C _⦋0⦌) :
    leftFibrations (leftMappingSpacePostcomp q a x) := by
  let a' : (Δ[0] : SSet.{u}) ⟶ C := SSet.const a
  let qa' : (Δ[0] : SSet.{u}) ⟶ D := SSet.const (q.app (op ⦋0⦌) a)
  let x' : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let qx' : (Δ[0] : SSet.{u}) ⟶ D := SSet.const (q.app (op ⦋0⦌) x)
  have hqa : a' ≫ q = qa' := SSet.const_comp a q
  have hqx : x' ≫ q = qx' := SSet.const_comp x q
  have : SSet.InnerFibration q := (SSet.innerFibration_iff q).2 hq
  let i0 : (⊥_ SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := initial.to (Δ[0] : SSet.{u})
  let r := simplicialUndercategoryRelativeComparison i0 a' q
  have hr_lf : leftFibrations r :=
    (isLeftFibration_iff_leftFibrations r).1
      (isLeftFibration_simplicialUndercategoryRelativeComparison i0 a' q)
  have : IsIso (simplicialUndercategoryProjection (i0 ≫ a')) :=
    isIso_simplicialUndercategoryProjection_of_isInitial (initialIsInitial (C := SSet.{u})) (i0 ≫ a')
  have : IsIso (simplicialUndercategoryProjection (i0 ≫ a' ≫ q)) :=
    isIso_simplicialUndercategoryProjection_of_isInitial (initialIsInitial (C := SSet.{u})) (i0 ≫ a' ≫ q)
  let eC : simplicialUndercategory (i0 ≫ a') ≅ C :=
    asIso (simplicialUndercategoryProjection (i0 ≫ a'))
  let eD : simplicialUndercategory (i0 ≫ a' ≫ q) ≅ D :=
    asIso (simplicialUndercategoryProjection (i0 ≫ a' ≫ q))
  -- Pull back `r : C_{a/} ⟶ C_{⊥/} ×_{D_{⊥/}} D_{q(a)/}` along `D_{q(a)/} ×_D {q(x)}`.
  let j : pullback (simplicialUndercategoryProjection (a' ≫ q)) qx' ⟶
      relativeSimplicialUndercategory i0 a' q :=
    pullback.lift
      (pullback.snd _ _ ≫ x' ≫ eC.inv)
      (pullback.fst _ _)
      (by
        apply (cancel_mono eD.hom).1
        simp only [eD, asIso_hom, Category.assoc, simplicialUndercategoryChange_projection,
          Category.comp_id]
        rw [← Category.assoc eC.inv, show eC.inv ≫ simplicialUndercategoryProjection (i0 ≫ a') = 𝟙 C
          from eC.inv_hom_id, Category.id_comp, hqx, pullback.condition])
  let f : pullback (simplicialUndercategoryProjection a') x' ⟶
      pullback (simplicialUndercategoryProjection (a' ≫ q)) qx' :=
    pullback.lift
      (pullback.fst _ _ ≫ simplicialUndercategoryChange a' (𝟙 (Δ[0] : SSet.{u})) q
        (by rw [Category.id_comp]))
      (pullback.snd _ _)
      (by
        rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
          pullback.condition, Category.assoc, hqx])
  have hj_fst : j ≫ pullback.fst _ _ = pullback.snd _ _ ≫ x' ≫ eC.inv := pullback.lift_fst _ _ _
  have hj_snd : j ≫ pullback.snd _ _ = pullback.fst _ _ := pullback.lift_snd _ _ _
  have hf_fst : f ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ simplicialUndercategoryChange a' (𝟙 (Δ[0] : SSet.{u})) q
        (by rw [Category.id_comp]) := pullback.lift_fst _ _ _
  have hf_snd : f ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hsq : IsPullback (pullback.fst (simplicialUndercategoryProjection a') x') f r j := by
    refine ⟨⟨by
      apply pullback.hom_ext
      · rw [Category.assoc, simplicialUndercategoryRelativeComparison_fst, Category.assoc, hj_fst]
        apply (cancel_mono eC.hom).1
        simp only [eC, asIso_hom, Category.assoc, simplicialUndercategoryChange_projection,
          Category.comp_id]
        rw [show eC.inv ≫ simplicialUndercategoryProjection (i0 ≫ a') = 𝟙 C from eC.inv_hom_id,
          Category.comp_id, ← Category.assoc, hf_snd, pullback.condition]
      · rw [Category.assoc, simplicialUndercategoryRelativeComparison_snd, Category.assoc, hj_snd,
          hf_fst]⟩,
      ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ pullback.lift s.fst (s.snd ≫ pullback.snd _ _) (by
          have hc := congrArg (· ≫ pullback.fst _ _ ≫ eC.hom) s.condition
          have hL : (s.fst ≫ r) ≫ pullback.fst _ _ ≫ eC.hom =
              s.fst ≫ simplicialUndercategoryProjection a' := by
            rw [Category.assoc, ← Category.assoc r, simplicialUndercategoryRelativeComparison_fst]
            simp only [eC, asIso_hom, simplicialUndercategoryChange_projection, Category.comp_id]
          have hR : (s.snd ≫ j) ≫ pullback.fst _ _ ≫ eC.hom =
              (s.snd ≫ pullback.snd _ _) ≫ x' := by
            rw [Category.assoc, ← Category.assoc j, hj_fst,
              Category.assoc, Category.assoc, eC.inv_hom_id, Category.comp_id, Category.assoc]
          exact hL.symm.trans (hc.trans hR)))
        (fun s ↦ pullback.lift_fst _ _ _)
        (fun s ↦ by
          apply pullback.hom_ext
          · rw [Category.assoc, hf_fst, ← Category.assoc, pullback.lift_fst]
            have hc := congrArg (· ≫ pullback.snd _ _) s.condition
            have hL : (s.fst ≫ r) ≫ pullback.snd _ _ =
                s.fst ≫ simplicialUndercategoryChange a' (𝟙 (Δ[0] : SSet.{u})) q
                  (by rw [Category.id_comp]) := by
              rw [Category.assoc, simplicialUndercategoryRelativeComparison_snd]
            have hR : (s.snd ≫ j) ≫ pullback.snd _ _ = s.snd ≫ pullback.fst _ _ := by
              rw [Category.assoc, hj_snd]
            exact hL.symm.trans (hc.trans hR)
          · rw [Category.assoc, hf_snd, pullback.lift_snd])
        (fun s m hm₁ hm₂ ↦ by
          apply pullback.hom_ext
          · rw [pullback.lift_fst]; exact hm₁
          · rw [pullback.lift_snd]
            have := congrArg (· ≫ pullback.snd _ _) hm₂
            rw [Category.assoc, hf_snd] at this
            exact this)⟩⟩
  have hf_lf : leftFibrations f := leftFibrations.of_isPullback hsq hr_lf
  -- Compare `f` with `leftMappingSpacePostcomp q a x` via `simplicialUndercategoryPointFiberIsoLeftMappingSpace`.
  let e₁ : pullback (simplicialUndercategoryProjection a') x' ≅ leftMappingSpace a x :=
    simplicialUndercategoryPointFiberIsoLeftMappingSpace a x
  let e₂₀ : pullback (simplicialUndercategoryProjection (a' ≫ q)) qx' ≅
      pullback (simplicialUndercategoryProjection qa') qx' :=
    eqToIso (by rw [hqa])
  let e₂ : pullback (simplicialUndercategoryProjection (a' ≫ q)) qx' ≅
      leftMappingSpace (q.app (op ⦋0⦌) a) (q.app (op ⦋0⦌) x) :=
    e₂₀ ≪≫
      simplicialUndercategoryPointFiberIsoLeftMappingSpace (q.app (op ⦋0⦌) a) (q.app (op ⦋0⦌) x)
  have hcomm : e₁.inv ≫ f ≫ e₂.hom = leftMappingSpacePostcomp q a x := by
    have hpost := simplicialUndercategoryPointFiberIsoLeftMappingSpace_postcomp q a x
    rw [Iso.inv_comp_eq]
    have hfeq_aux : ∀ (r' : (Δ[0] : SSet.{u}) ⟶ D) (hr' : a' ≫ q = r'),
        f ≫ (eqToIso (by rw [hr']) : pullback (simplicialUndercategoryProjection (a' ≫ q)) qx' ≅
          pullback (simplicialUndercategoryProjection r') qx').hom =
        simplicialUndercategoryFiberChange a' (𝟙 (Δ[0] : SSet.{u})) q
          (by rw [Category.id_comp, hr']) x' hqx := by
      rintro _ rfl
      apply pullback.hom_ext
      · simp [hf_fst, simplicialUndercategoryFiberChange_fst]
      · simp [hf_snd, simplicialUndercategoryFiberChange_snd]
    dsimp only [e₁, e₂, e₂₀, Iso.trans_hom]
    rw [← Category.assoc, hfeq_aux qa' hqa]
    exact hpost
  have earr : Arrow.mk f ≅ Arrow.mk (leftMappingSpacePostcomp q a x) :=
    Arrow.isoMk e₁ e₂ (by dsimp only [Arrow.mk_hom]; rw [← hcomm, Iso.hom_inv_id_assoc])
  exact (leftFibrations.arrow_mk_iso_iff earr).1 hf_lf

/-- `leftMappingSpace` preserves pullbacks: for a pullback square `P = X ×_Z Y`, the induced
square of left mapping spaces is a pullback square. -/
theorem isPullback_leftMappingSpacePostcomp_of_isPullback {P X Y Z : SSet.{u}}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback p₁ p₂ f g) (u v : P _⦋0⦌) :
    IsPullback
      (leftMappingSpacePostcomp p₁ u v)
      (leftMappingSpacePostcomp p₂ u v)
      (leftMappingSpacePostcomp f (p₁.app (op ⦋0⦌) u) (p₁.app (op ⦋0⦌) v))
      (leftMappingSpacePostcomp g (p₂.app (op ⦋0⦌) u) (p₂.app (op ⦋0⦌) v) ≫
        eqToHom (by
          have hu : f.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) u) = g.app (op ⦋0⦌) (p₂.app (op ⦋0⦌) u) := by
            simpa [sset_map_comp_apply] using ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) u
          have hv : f.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) v) = g.app (op ⦋0⦌) (p₂.app (op ⦋0⦌) v) := by
            simpa [sset_map_comp_apply] using ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v
          rw [hu, hv])) := by
  have hu : f.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) u) = g.app (op ⦋0⦌) (p₂.app (op ⦋0⦌) u) := by
    simpa [sset_map_comp_apply] using ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) u
  have hv : f.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) v) = g.app (op ⦋0⦌) (p₂.app (op ⦋0⦌) v) := by
    simpa [sset_map_comp_apply] using ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v
  -- First prove `IsPullback` for the undercategory point fibers using `simplicialUndercategoryHomEquiv`.
  let uP : (Δ[0] : SSet.{u}) ⟶ P := SSet.const u
  let vP : (Δ[0] : SSet.{u}) ⟶ P := SSet.const v
  let uX : (Δ[0] : SSet.{u}) ⟶ X := SSet.const (p₁.app (op ⦋0⦌) u)
  let vX : (Δ[0] : SSet.{u}) ⟶ X := SSet.const (p₁.app (op ⦋0⦌) v)
  let uY : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const (p₂.app (op ⦋0⦌) u)
  let vY : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const (p₂.app (op ⦋0⦌) v)
  let uZ : (Δ[0] : SSet.{u}) ⟶ Z := SSet.const (f.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) u))
  let vZ : (Δ[0] : SSet.{u}) ⟶ Z := SSet.const (f.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) v))
  let FP := pullback (simplicialUndercategoryProjection uP) vP
  let FX := pullback (simplicialUndercategoryProjection uX) vX
  let FY := pullback (simplicialUndercategoryProjection uY) vY
  let FZ := pullback (simplicialUndercategoryProjection uZ) vZ
  let mp₁ : FP ⟶ FX := pullback.lift
    (pullback.fst _ _ ≫ simplicialUndercategoryChange uP (𝟙 (Δ[0] : SSet.{u})) p₁
      (by rw [Category.id_comp, SSet.const_comp]))
    (pullback.snd _ _)
    (by
      rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
        pullback.condition, Category.assoc, SSet.const_comp])
  let mp₂ : FP ⟶ FY := pullback.lift
    (pullback.fst _ _ ≫ simplicialUndercategoryChange uP (𝟙 (Δ[0] : SSet.{u})) p₂
      (by rw [Category.id_comp, SSet.const_comp]))
    (pullback.snd _ _)
    (by
      rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
        pullback.condition, Category.assoc, SSet.const_comp])
  let mf : FX ⟶ FZ := pullback.lift
    (pullback.fst _ _ ≫ simplicialUndercategoryChange uX (𝟙 (Δ[0] : SSet.{u})) f
      (by rw [Category.id_comp, SSet.const_comp]))
    (pullback.snd _ _)
    (by
      rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
        pullback.condition, Category.assoc, SSet.const_comp])
  let mg : FY ⟶ FZ := pullback.lift
    (pullback.fst _ _ ≫ simplicialUndercategoryChange uY (𝟙 (Δ[0] : SSet.{u})) g
      (by rw [Category.id_comp, SSet.const_comp, ← hu]))
    (pullback.snd _ _)
    (by
      rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
        pullback.condition, Category.assoc, SSet.const_comp, ← hv])
  -- Helper: compute the join map of `simplicialUndercategoryChange`.
  have hjoin_change : ∀ {A B : SSet.{u}} (aA : (Δ[0] : SSet.{u}) ⟶ A) (aB : (Δ[0] : SSet.{u}) ⟶ B)
      (hAB : A ⟶ B) (heq : 𝟙 (Δ[0] : SSet.{u}) ≫ aA ≫ hAB = aB)
      {T : SSet.{u}} (k : T ⟶ simplicialUndercategory aA),
      (simplicialUndercategoryHomEquiv aB T
        (k ≫ simplicialUndercategoryChange aA (𝟙 (Δ[0] : SSet.{u})) hAB heq)).val =
        (simplicialUndercategoryHomEquiv aA T k).val ≫ hAB := by
    intro A B aA aB hAB heq T k
    rw [simplicialUndercategoryHomEquiv_change]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hpbF : IsPullback mp₁ mp₂ mf mg := by
    refine ⟨⟨by
      apply pullback.hom_ext
      · apply (simplicialUndercategoryHomEquiv uZ FP).injective
        apply Subtype.ext
        simp only [mp₁, mp₂, mf, mg, Category.assoc, pullback.lift_fst]
        rw [← Category.assoc (pullback.lift _ _ _), pullback.lift_fst, Category.assoc,
          ← Category.assoc (pullback.lift _ _ _), pullback.lift_fst, Category.assoc]
        rw [← Category.assoc, hjoin_change, hjoin_change, ← Category.assoc, hjoin_change,
          hjoin_change, Category.assoc, Category.assoc, sq.w]
      · simp [mp₁, mp₂, mf, mg]⟩,
      ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ by
          let mX := (simplicialUndercategoryHomEquiv uX s.pt (s.fst ≫ pullback.fst _ _)).val
          let mY := (simplicialUndercategoryHomEquiv uY s.pt (s.snd ≫ pullback.fst _ _)).val
          have hm_eq : mX ≫ f = mY ≫ g := by
            have hc := congrArg (· ≫ pullback.fst _ _) s.condition
            simp only [mf, mg, Category.assoc, pullback.lift_fst] at hc
            have hc' := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv uZ s.pt k).val) hc
            dsimp only [mX, mY]
            have h1 := hjoin_change uX uZ f (by rw [Category.id_comp, SSet.const_comp])
              (s.fst ≫ pullback.fst _ _)
            have h2 := hjoin_change uY uZ g (by rw [Category.id_comp, SSet.const_comp, ← hu])
              (s.snd ≫ pullback.fst _ _)
            rw [Category.assoc] at h1 h2
            exact h1.symm.trans (hc'.trans h2)
          let mP := sq.lift mX mY hm_eq
          have hmP_inl : simplicialJoinInl (Δ[0] : SSet.{u}) s.pt ≫ mP = uP := by
            apply sq.hom_ext
            · rw [Category.assoc, sq.lift_fst]
              exact (simplicialUndercategoryHomEquiv uX s.pt (s.fst ≫ pullback.fst _ _)).2.trans
                (SSet.const_comp u p₁).symm
            · rw [Category.assoc, sq.lift_snd]
              exact (simplicialUndercategoryHomEquiv uY s.pt (s.snd ≫ pullback.fst _ _)).2.trans
                (SSet.const_comp u p₂).symm
          let kP : s.pt ⟶ simplicialUndercategory uP :=
            (simplicialUndercategoryHomEquiv uP s.pt).symm ⟨mP, hmP_inl⟩
          have hsnd_eq : s.fst ≫ pullback.snd _ _ = s.snd ≫ pullback.snd _ _ := by
            have hc := congrArg (· ≫ pullback.snd _ _) s.condition
            simpa [mf, mg, Category.assoc] using hc
          refine pullback.lift kP (s.fst ≫ pullback.snd _ _) ?_
          rw [simplicialUndercategoryProjection_homEquiv]
          have hkP : (simplicialUndercategoryHomEquiv uP s.pt kP).val = mP :=
            congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryHomEquiv uP s.pt) ⟨mP, hmP_inl⟩)
          rw [hkP]
          apply sq.hom_ext
          · rw [Category.assoc, sq.lift_fst, Category.assoc, SSet.const_comp]
            have h1 := simplicialUndercategoryProjection_homEquiv uX (s.fst ≫ pullback.fst _ _)
            rw [← h1, Category.assoc, pullback.condition, Category.assoc]
          · rw [Category.assoc, sq.lift_snd, Category.assoc, SSet.const_comp, hsnd_eq]
            have h2 := simplicialUndercategoryProjection_homEquiv uY (s.snd ≫ pullback.fst _ _)
            rw [← h2, Category.assoc, pullback.condition, Category.assoc])
        (fun s ↦ by
          apply pullback.hom_ext
          · apply (simplicialUndercategoryHomEquiv uX s.pt).injective
            apply Subtype.ext
            simp only [mp₁, Category.assoc, pullback.lift_fst]
            rw [← Category.assoc, pullback.lift_fst, hjoin_change]
            simp only [Equiv.apply_symm_apply]
            exact sq.lift_fst _ _ _
          · simp only [mp₁, Category.assoc, pullback.lift_snd])
        (fun s ↦ by
          apply pullback.hom_ext
          · apply (simplicialUndercategoryHomEquiv uY s.pt).injective
            apply Subtype.ext
            simp only [mp₂, Category.assoc, pullback.lift_fst]
            rw [← Category.assoc, pullback.lift_fst, hjoin_change]
            simp only [Equiv.apply_symm_apply]
            exact sq.lift_snd _ _ _
          · simp only [mp₂, Category.assoc, pullback.lift_snd]
            have hc := congrArg (· ≫ pullback.snd _ _) s.condition
            simpa [mf, mg, Category.assoc] using hc)
        (fun s m hm₁ hm₂ ↦ by
          apply pullback.hom_ext
          · apply (simplicialUndercategoryHomEquiv uP s.pt).injective
            apply Subtype.ext
            rw [pullback.lift_fst]
            simp only [Equiv.apply_symm_apply]
            apply sq.hom_ext
            · rw [sq.lift_fst]
              have h1 := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv uX s.pt
                (k ≫ pullback.fst _ _)).val) hm₁
              simp only [mp₁, Category.assoc, pullback.lift_fst] at h1
              rw [← Category.assoc, hjoin_change] at h1
              exact h1
            · rw [sq.lift_snd]
              have h2 := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv uY s.pt
                (k ≫ pullback.fst _ _)).val) hm₂
              simp only [mp₂, Category.assoc, pullback.lift_fst] at h2
              rw [← Category.assoc, hjoin_change] at h2
              exact h2
          · rw [pullback.lift_snd]
            have h1 := congrArg (· ≫ pullback.snd _ _) hm₁
            simpa [mp₁, Category.assoc] using h1)⟩⟩
  -- Transport `hpbF` along `simplicialUndercategoryPointFiberIsoLeftMappingSpace`.
  let eP : FP ≅ leftMappingSpace u v :=
    simplicialUndercategoryPointFiberIsoLeftMappingSpace u v
  let eX : FX ≅ leftMappingSpace (p₁.app (op ⦋0⦌) u) (p₁.app (op ⦋0⦌) v) :=
    simplicialUndercategoryPointFiberIsoLeftMappingSpace (p₁.app (op ⦋0⦌) u) (p₁.app (op ⦋0⦌) v)
  let eY : FY ≅ leftMappingSpace (p₂.app (op ⦋0⦌) u) (p₂.app (op ⦋0⦌) v) :=
    simplicialUndercategoryPointFiberIsoLeftMappingSpace (p₂.app (op ⦋0⦌) u) (p₂.app (op ⦋0⦌) v)
  let eZ : FZ ≅ leftMappingSpace
      (f.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) u)) (f.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) v)) :=
    simplicialUndercategoryPointFiberIsoLeftMappingSpace
      (f.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) u)) (f.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) v))
  have hcomp_iso : ∀ {A B : SSet.{u}} (h : A ⟶ B) (a b : A _⦋0⦌),
      (pullback.lift
        (pullback.fst _ _ ≫ simplicialUndercategoryChange (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A)
          (𝟙 (Δ[0] : SSet.{u})) h (by rw [Category.id_comp, SSet.const_comp]))
        (pullback.snd _ _)
        (by
          rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
            pullback.condition, Category.assoc, SSet.const_comp]) :
        pullback (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A))
          (SSet.const b : (Δ[0] : SSet.{u}) ⟶ A) ⟶
        pullback (simplicialUndercategoryProjection
            (SSet.const (h.app (op ⦋0⦌) a) : (Δ[0] : SSet.{u}) ⟶ B))
          (SSet.const (h.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ B)) ≫
      (simplicialUndercategoryPointFiberIsoLeftMappingSpace
        (h.app (op ⦋0⦌) a) (h.app (op ⦋0⦌) b)).hom =
      (simplicialUndercategoryPointFiberIsoLeftMappingSpace a b).hom ≫
        leftMappingSpacePostcomp h a b := by
    intro A B h a b
    have hp := simplicialUndercategoryPointFiberIsoLeftMappingSpace_postcomp h a b
    have heq : (pullback.lift
        (pullback.fst _ _ ≫ simplicialUndercategoryChange (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A)
          (𝟙 (Δ[0] : SSet.{u})) h (by rw [Category.id_comp, SSet.const_comp]))
        (pullback.snd _ _)
        (by
          rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
            pullback.condition, Category.assoc, SSet.const_comp]) :
        pullback (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A))
          (SSet.const b : (Δ[0] : SSet.{u}) ⟶ A) ⟶
        pullback (simplicialUndercategoryProjection
            (SSet.const (h.app (op ⦋0⦌) a) : (Δ[0] : SSet.{u}) ⟶ B))
          (SSet.const (h.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ B)) =
        simplicialUndercategoryFiberChange (SSet.const a) (𝟙 (Δ[0] : SSet.{u})) h
          (by rw [Category.id_comp, SSet.const_comp]) (SSet.const b) (SSet.const_comp b h) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, simplicialUndercategoryFiberChange_fst]
      · rw [pullback.lift_snd, simplicialUndercategoryFiberChange_snd]
    rw [heq]
    exact hp
  refine IsPullback.of_iso hpbF eP eX eY eZ ?_ ?_ ?_ ?_
  · exact hcomp_iso p₁ u v
  · exact hcomp_iso p₂ u v
  · exact hcomp_iso f (p₁.app (op ⦋0⦌) u) (p₁.app (op ⦋0⦌) v)
  · have hgy_aux : ∀ (z₁ z₂ : Z _⦋0⦌) (hz₁ : z₁ = g.app (op ⦋0⦌) (p₂.app (op ⦋0⦌) u))
        (hz₂ : z₂ = g.app (op ⦋0⦌) (p₂.app (op ⦋0⦌) v)),
        (pullback.lift
          (pullback.fst _ _ ≫ simplicialUndercategoryChange uY (𝟙 (Δ[0] : SSet.{u})) g
            (by rw [Category.id_comp, SSet.const_comp, ← hz₁]))
          (pullback.snd _ _)
          (by rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
            pullback.condition, Category.assoc, SSet.const_comp, ← hz₂]) :
          FY ⟶ pullback (simplicialUndercategoryProjection (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ Z))
            (SSet.const z₂ : (Δ[0] : SSet.{u}) ⟶ Z)) ≫
        (simplicialUndercategoryPointFiberIsoLeftMappingSpace z₁ z₂).hom =
        eY.hom ≫ leftMappingSpacePostcomp g (p₂.app (op ⦋0⦌) u) (p₂.app (op ⦋0⦌) v) ≫
          eqToHom (by rw [hz₁, hz₂]) := by
      rintro _ _ rfl rfl
      simpa [eY, uY, vY] using hcomp_iso g (p₂.app (op ⦋0⦌) u) (p₂.app (op ⦋0⦌) v)
    simpa [Category.assoc] using
      hgy_aux (f.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) u)) (f.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) v)) hu hv

/-- Every vertex of a contractible Kan complex is final (hence its inclusion is right anodyne). -/
theorem isFinal_of_trivialKanFibrations_terminal {K : SSet.{u}}
    (hK : trivialKanFibrations (terminal.from K)) (x : K _⦋0⦌) : IsFinal K x := by
  have hK_rlp : (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from K) :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸ hK
  intro n f _
  have sq : CommSq f (boundary (n + 1)).ι (terminal.from K) (terminal.from (Δ[n + 1] : SSet.{u})) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have : sq.HasLift := (hK_rlp _ inferInstance).sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left⟩

/-- For a left fibration `f : A ⟶ B` over a Kan complex `B` and an edge `γ : Δ[1] ⟶ B`,
the fibers of `f` over the two endpoints of `γ` have equivalent weak contractibility. -/
theorem isWeaklyContractible_fiber_iff_of_edge_leftFibration {A B : SSet.{u}} [B.KanComplex]
    {f : A ⟶ B} (hf : leftFibrations f) (γ : (Δ[1] : SSet.{u}) ⟶ B) :
    IsWeaklyContractible (pullback f (stdSimplex.δ (1 : Fin 2) ≫ γ)) ↔
      IsWeaklyContractible (pullback f (stdSimplex.δ (0 : Fin 2) ≫ γ)) := by
  have hf_kan : HomotopicalAlgebra.Fibration f :=
    fibration_of_isLeftFibration_of_kanComplex f ((isLeftFibration_iff_leftFibrations f).2 hf)
  have hf_rf : rightFibrations f := by
    rw [← isRightFibration_iff_rightFibrations]
    intro n k _
    have ha : SSet.anodyneExtensions (horn (n + 1) k).ι := SSet.anodyneExtensions.horn_ι k
    rw [SSet.anodyneExtensions_eq_llp_rlp] at ha
    exact ha f ((SSet.modelCategoryQuillen.fibration_iff f).1 hf_kan)
  let fγ : pullback f γ ⟶ Δ[1] := pullback.snd f γ
  have hfγ_lf : leftFibrations fγ := leftFibrations.of_isPullback (IsPullback.of_hasPullback f γ) hf
  have hfγ_rf : rightFibrations fγ :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback f γ) hf_rf
  have hsq0 : IsPullback
      (pullback.fst fγ (stdSimplex.δ (1 : Fin 2)) ≫ pullback.fst f γ)
      (pullback.snd fγ (stdSimplex.δ (1 : Fin 2))) f (stdSimplex.δ (1 : Fin 2) ≫ γ) :=
    (IsPullback.of_hasPullback fγ (stdSimplex.δ (1 : Fin 2))).paste_horiz
      (IsPullback.of_hasPullback f γ)
  have hsq1 : IsPullback
      (pullback.fst fγ (stdSimplex.δ (0 : Fin 2)) ≫ pullback.fst f γ)
      (pullback.snd fγ (stdSimplex.δ (0 : Fin 2))) f (stdSimplex.δ (0 : Fin 2) ≫ γ) :=
    (IsPullback.of_hasPullback fγ (stdSimplex.δ (0 : Fin 2))).paste_horiz
      (IsPullback.of_hasPullback f γ)
  have h0_la : leftAnodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    have h := leftAnodyneExtensions_initialVertex.{u} 1
    have heq : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := stdSimplex.δ_one_eq_const
    rwa [heq]
  have h1_ra : rightAnodyneExtensions (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    -- `stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]` is isomorphic as an arrow to the right horn `(horn 1 1).ι`.
    let e : (Δ[0] : SSet.{u}) ≅ (horn 1 (1 : Fin 2) : SSet.{u}) :=
      { hom :=
          { app := fun m ↦ TypeCat.ofHom fun x ↦ ⟨(stdSimplex.δ (0 : Fin 2)).app m x, by
              cases m with | op m =>
              induction m using SimplexCategory.rec with | _ m =>
              rw [mem_horn_iff_notMem_range]
              refine ⟨0, by decide, ?_⟩
              rintro ⟨j, hj⟩
              have hval : ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋m⦌) x) j = 1 := by
                rw [stdSimplex.δ_zero_eq_const]; rfl
              rw [hval] at hj
              exact absurd hj (by decide)⟩
            naturality := fun _ _ _ ↦ by ext x; apply Subtype.ext; exact sset_nat_apply _ _ x }
        inv := stdSimplex.isTerminalObj₀.from _
        hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by
          ext m ⟨x, hx⟩
          cases m with | op m =>
          induction m using SimplexCategory.rec with | _ m =>
          apply Subtype.ext
          apply stdSimplex.ext; intro j
          rw [mem_horn_iff_notMem_range] at hx
          obtain ⟨l, hl, hlr⟩ := hx
          have hl0 : l = 0 := by fin_cases l; rfl; exact absurd rfl hl
          subst hl0
          have hne : x j ≠ 0 := fun h ↦ hlr ⟨j, h⟩
          have hx1 : x j = 1 := by generalize x j = v at hne ⊢; fin_cases v; exact absurd rfl hne; rfl
          have hval : ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋m⦌)
              ((stdSimplex.isTerminalObj₀.from (horn 1 (1 : Fin 2) : SSet.{u})).app (op ⦋m⦌) ⟨x, hx⟩)) j = 1 := by
            rw [stdSimplex.δ_zero_eq_const]; rfl
          exact hval.trans hx1.symm }
    have earr : Arrow.mk (horn 1 (1 : Fin 2)).ι ≅ Arrow.mk (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
      Arrow.isoMk e.symm (Iso.refl _) (by
        dsimp only [Arrow.mk_hom, Iso.symm_hom, Iso.refl_hom]
        rw [Category.comp_id]; apply (Iso.cancel_iso_hom_left e _ _).1
        rw [Iso.hom_inv_id_assoc]; rfl)
    intro _ _ q hq
    have : HasLiftingProperty (horn 1 (1 : Fin 2)).ι q :=
      ((isRightFibration_iff_rightFibrations q).2 hq) 0 (1 : Fin 2) (by decide)
    exact HasLiftingProperty.of_arrow_iso_left earr q
  have hw0 := HigherAlgebra.SimplicialSet.simplicialGeometricWeakEquivalences_of_isPullback_leftAnodyne
    (IsPullback.of_hasPullback fγ (stdSimplex.δ (1 : Fin 2))) hfγ_rf h0_la
  have hw1 := HigherAlgebra.SimplicialSet.simplicialGeometricWeakEquivalences_of_isPullback_rightAnodyne
    (IsPullback.of_hasPullback fγ (stdSimplex.δ (0 : Fin 2))) hfγ_lf h1_ra
  exact (isWeaklyContractible_iff_of_iso hsq0.isoPullback.symm).trans
    ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hw0).trans
      ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hw1).symm.trans
        (isWeaklyContractible_iff_of_iso hsq1.isoPullback)))

/-! ### 3. Helpers for Proposition B.3.2 (factorization, face equivalences, and `Λ[2, 0]`) -/

/-- A left fibration whose fibers over all 0-simplices are weakly contractible is a trivial Kan
fibration. -/
theorem trivialKanFibrations_of_leftFibrations_of_contractibleFibers {A B : SSet.{u}}
    {f : A ⟶ B} (hf : leftFibrations f)
    (hfib : ∀ b : B _⦋0⦌, IsWeaklyContractible (pullback f (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))) :
    trivialKanFibrations f := by
  let _ := (exists_covariantModelCategory B).choose
  have hC := (exists_covariantModelCategory B).choose_spec.2.2.1
  have hW := (exists_covariantModelCategory B).choose_spec.2.2.2.1
  have hF := (exists_covariantModelCategory B).choose_spec.2.2.2.2.1
  let fO : Over.mk f ⟶ Over.mk (𝟙 B) := Over.homMk f (Category.comp_id _)
  have hfO_cov : covariantHEquivalences B fO := by
    refine (covariantHEquivalences_iff_geometric_vertexFibres fO hf
      (leftFibrations.of_isIso (𝟙 B))).2 fun b ↦ ?_
    have hpb_id : IsPullback b (𝟙 (Δ[0] : SSet.{u})) (𝟙 B) b :=
      IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
    have hb_wc : IsWeaklyContractible (pullback (𝟙 B) b) :=
      (isWeaklyContractible_iff_of_iso hpb_id.isoPullback).1 (isWeaklyContractible_stdSimplex ⦋0⦌)
    have hfb_wc : IsWeaklyContractible (pullback f b) := by
      have hb_eq : b = SSet.const (SSet.yonedaEquiv b) := by
        apply SSet.yonedaEquiv.injective
        change SSet.yonedaEquiv b = B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (SSet.yonedaEquiv b)
        have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext a : 3; fin_cases a; rfl
        rw [h, op_id, sset_map_id_apply]
      rw [hb_eq]; exact hfib (SSet.yonedaEquiv b)
    exact simplicialGeometricWeakEquivalences_of_isWeaklyContractible _ hfb_wc hb_wc
  have : WeakEquivalence fO := (weakEquivalence_iff _).2 (hW.symm ▸ hfO_cov)
  have : Fibration fO := (fibration_iff _).2 (hF.symm ▸
    covariantHFibrations_terminal_of_leftFibrations (Over.mk f) hf)
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro X Y i hi
  refine ⟨fun {u v} sq ↦ ?_⟩
  let iO : Over.mk (i ≫ v) ⟶ Over.mk v := Over.homMk i rfl
  have : Cofibration iO := (cofibration_iff _).2 (hC.symm ▸ (covariantCofibrations_iff iO).2 hi)
  have sqO : CommSq (Over.homMk u sq.w : Over.mk (i ≫ v) ⟶ Over.mk f) iO fO
      (Over.homMk v (Category.comp_id _) : Over.mk v ⟶ Over.mk (𝟙 B)) :=
    ⟨Over.OverMorphism.ext (by simp [iO, fO, sq.w])⟩
  exact ⟨⟨⟨sqO.lift.left, congrArg Over.Hom.left sqO.fac_left,
    congrArg Over.Hom.left sqO.fac_right⟩⟩⟩

/-- Every morphism in `SSet` factors as an inner anodyne extension followed by an inner
fibration. -/
theorem exists_innerAnodyne_innerFibration_factorization {A B : SSet.{u}} (f : A ⟶ B) :
    ∃ (Z : SSet.{u}) (i : A ⟶ Z) (q : Z ⟶ B),
      i ≫ q = f ∧ SSet.innerAnodyneExtensions i ∧ innerFibrations q := by
  let Idx := ULift.{u} (Σ n : ℕ, { k : Fin (n + 3) // 0 < k ∧ k < Fin.last (n + 2) })
  let J : MorphismProperty SSet.{u} :=
    MorphismProperty.ofHoms (fun (idx : Idx) ↦ (horn (idx.down.1 + 2) idx.down.2.1).ι)
  have hJ_eq : SSet.innerHornInclusions.{u} = J := by
    ext X Y g
    rw [innerHornInclusions_eq_iSup]
    simp only [MorphismProperty.iSup_iff, J]
    constructor
    · rintro ⟨n, h⟩
      rcases h with ⟨k, hk0, hkn⟩
      exact MorphismProperty.ofHoms.mk (i := (ULift.up ⟨n, ⟨k, hk0, hkn⟩⟩ : Idx))
    · intro h
      cases h with
      | mk idx =>
        exact ⟨idx.down.1, MorphismProperty.ofHoms.mk idx.down.2⟩
  have hsmall : MorphismProperty.IsSmall.{u} (SSet.innerHornInclusions.{u}) := by
    rw [hJ_eq]; exact MorphismProperty.isSmall_ofHoms _
  obtain ⟨d⟩ : Nonempty (MorphismProperty.MapFactorizationData
      (HigherToposTheory.weakSaturation.{u} SSet.innerHornInclusions.{u})
      SSet.innerHornInclusions.{u}.rlp f) :=
    let := HigherToposTheory.hasFunctorialFactorization_smallObject SSet.innerHornInclusions.{u}
    ⟨MorphismProperty.factorizationData _ _ f⟩
  refine ⟨d.Z, d.i, d.p, d.fac, ?_, d.hp⟩
  rw [innerAnodyneExtensions_eq_weakSaturation]
  exact d.hi

/-- The preimage of a face `stdSimplex.face T` of `Δ[2]` under `p : M ⟶ Δ[2]` is a full
subcategory of `M`. -/
theorem preimage_face_eq_fullSubcategory {M : SSet.{u}} (p : M ⟶ Δ[2])
    (T : Finset (Fin 3)) :
    (stdSimplex.face T).preimage p =
      fullSubcategory M (fun x ↦ stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) (HomotopyCategory.objEquiv x)) ∈ T) := by
  ext ⟨m⟩ x
  induction m using SimplexCategory.rec with | _ m =>
  change p.app (op ⦋m⦌) x ∈ (stdSimplex.face T).obj (op ⦋m⦌) ↔
    x ∈ (fullSubcategory M _).obj (op ⦋m⦌)
  rw [stdSimplex.mem_face_iff, mem_fullSubcategory_obj]
  constructor
  · intro h φ
    have hφ : φ = SimplexCategory.const ⦋0⦌ ⦋m⦌ (φ.toOrderHom 0) := by
      ext a : 3; fin_cases a; rfl
    have hj : p.app (op ⦋0⦌) (M.map φ.op x) =
        (Δ[2] : SSet.{u}).map φ.op (p.app (op ⦋m⦌) x) := sset_nat_apply p φ.op x
    change stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) (HomotopyCategory.objEquiv
      (HomotopyCategory.objEquiv.symm (M.map φ.op x)))) ∈ T
    rw [Equiv.apply_symm_apply, hj, hφ]
    exact h (φ.toOrderHom 0)
  · intro h j
    have hj := h (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)
    change stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) (HomotopyCategory.objEquiv
      (HomotopyCategory.objEquiv.symm (M.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x)))) ∈ T at hj
    rw [Equiv.apply_symm_apply, sset_nat_apply p (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x] at hj
    exact hj

/-- Functoriality of `leftMappingSpacePostcomp` under composition of simplicial maps. -/
theorem leftMappingSpacePostcomp_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x y : A _⦋0⦌) :
    leftMappingSpacePostcomp (f ≫ g) x y =
      leftMappingSpacePostcomp f x y ≫
        leftMappingSpacePostcomp g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
  have h1 := simplicialUndercategoryPointFiberIsoLeftMappingSpace_postcomp f x y
  have h2 := simplicialUndercategoryPointFiberIsoLeftMappingSpace_postcomp g
    (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  have h12 := simplicialUndercategoryPointFiberIsoLeftMappingSpace_postcomp (f ≫ g) x y
  apply (Iso.cancel_iso_hom_left (simplicialUndercategoryPointFiberIsoLeftMappingSpace x y) _ _).1
  rw [← h12, ← Category.assoc, ← h1, Category.assoc, ← h2, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · have hfst_fg := simplicialUndercategoryFiberChange_fst (SSet.const x) (𝟙 (Δ[0] : SSet.{u}))
      (f ≫ g) (by rw [Category.id_comp, SSet.const_comp]) (SSet.const y)
      (by rw [SSet.const_comp])
    have hfst_f := simplicialUndercategoryFiberChange_fst (SSet.const x) (𝟙 (Δ[0] : SSet.{u}))
      f (by rw [Category.id_comp, SSet.const_comp]) (SSet.const y)
      (by rw [SSet.const_comp])
    have hfst_g : simplicialUndercategoryFiberChange (SSet.const (f.app (op ⦋0⦌) x))
        (𝟙 (Δ[0] : SSet.{u})) g (by rw [Category.id_comp, SSet.const_comp]; rfl)
        (SSet.const (f.app (op ⦋0⦌) y)) (by rw [SSet.const_comp]; rfl) ≫
        pullback.fst (simplicialUndercategoryProjection (SSet.const ((f ≫ g).app (op ⦋0⦌) x)))
          (SSet.const ((f ≫ g).app (op ⦋0⦌) y)) =
        pullback.fst _ _ ≫ simplicialUndercategoryChange (SSet.const (f.app (op ⦋0⦌) x))
          (𝟙 (Δ[0] : SSet.{u})) g (by rw [Category.id_comp, SSet.const_comp]; rfl) :=
      simplicialUndercategoryFiberChange_fst _ _ _ _ _ _
    have hmid : simplicialUndercategoryFiberChange (SSet.const x) (𝟙 (Δ[0] : SSet.{u})) f
        (by rw [Category.id_comp, SSet.const_comp]) (SSet.const y) (by rw [SSet.const_comp]) ≫
        (pullback.fst (simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) x)))
          (SSet.const (f.app (op ⦋0⦌) y)) ≫
          simplicialUndercategoryChange (SSet.const (f.app (op ⦋0⦌) x)) (𝟙 (Δ[0] : SSet.{u})) g
            (by rw [Category.id_comp, SSet.const_comp])) =
        (pullback.fst (simplicialUndercategoryProjection (SSet.const x)) (SSet.const y) ≫
          simplicialUndercategoryChange (SSet.const x) (𝟙 (Δ[0] : SSet.{u})) f
            (by rw [Category.id_comp, SSet.const_comp])) ≫
          simplicialUndercategoryChange (SSet.const (f.app (op ⦋0⦌) x)) (𝟙 (Δ[0] : SSet.{u})) g
            (by rw [Category.id_comp, SSet.const_comp]) := by
      rw [← Category.assoc, hfst_f]
    apply (simplicialUndercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [hfst_fg, Category.assoc, hfst_g, hmid]
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
      simplicialUndercategoryHomEquiv_change]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  · have hsnd_g : simplicialUndercategoryFiberChange (SSet.const (f.app (op ⦋0⦌) x))
        (𝟙 (Δ[0] : SSet.{u})) g (by rw [Category.id_comp, SSet.const_comp]; rfl)
        (SSet.const (f.app (op ⦋0⦌) y)) (by rw [SSet.const_comp]; rfl) ≫
        pullback.snd (simplicialUndercategoryProjection (SSet.const ((f ≫ g).app (op ⦋0⦌) x)))
          (SSet.const ((f ≫ g).app (op ⦋0⦌) y)) =
        pullback.snd _ _ :=
      simplicialUndercategoryFiberChange_snd _ _ _ _ _ _
    rw [simplicialUndercategoryFiberChange_snd, Category.assoc, hsnd_g,
      simplicialUndercategoryFiberChange_snd]

/-- If a map `q : M' ⟶ M` over `Δ[2]` restricts to a categorical equivalence over a face `T` of
`Δ[2]`, then `leftMappingSpacePostcomp q x y` has a simplicial homotopy inverse for all vertices
`x, y` lying over `T`. -/
theorem hasSimplicialHomotopyInverse_leftMappingSpacePostcomp_of_face_equiv
    {M' M : SSet.{u}} [M'.Quasicategory] [M.Quasicategory]
    {p : M ⟶ Δ[2]} {q : M' ⟶ M} {T : Finset (Fin 3)}
    (hqT : SSet.categoricalEquivalences
      (((stdSimplex.face T).preimage p).lift
        (((stdSimplex.face T).preimage (q ≫ p)).ι ≫ q) (by
          rintro ⟨m⟩ _ ⟨x, rfl⟩
          exact x.2)))
    (x y : M' _⦋0⦌)
    (hx : stdSimplex.obj₀Equiv ((q ≫ p).app (op ⦋0⦌) x) ∈ T)
    (hy : stdSimplex.obj₀Equiv ((q ≫ p).app (op ⦋0⦌) y) ∈ T) :
    HasSimplicialHomotopyInverse (leftMappingSpacePostcomp q x y) := by
  let S' := (stdSimplex.face T).preimage (q ≫ p)
  let S := (stdSimplex.face T).preimage p
  have hS'_eq := preimage_face_eq_fullSubcategory (q ≫ p) T
  have hS_eq := preimage_face_eq_fullSubcategory p T
  have : (S' : SSet.{u}).Quasicategory := by
    dsimp only [S']; rw [hS'_eq]; exact fullSubcategory_quasicategory _
  have : (S : SSet.{u}).Quasicategory := by
    dsimp only [S]; rw [hS_eq]; exact fullSubcategory_quasicategory _
  have hS'_ff : SimplicialMap.IsFullyFaithful S'.ι := by
    dsimp only [S']; rw [hS'_eq]; exact isFullyFaithful_fullSubcategory_ι _
  have hS_ff : SimplicialMap.IsFullyFaithful S.ι := by
    dsimp only [S]; rw [hS_eq]; exact isFullyFaithful_fullSubcategory_ι _
  have hx' : x ∈ S'.obj (op ⦋0⦌) := by
    change (q ≫ p).app (op ⦋0⦌) x ∈ (stdSimplex.face T).obj (op ⦋0⦌)
    rw [stdSimplex.mem_face_iff]; intro i; fin_cases i; exact hx
  have hy' : y ∈ S'.obj (op ⦋0⦌) := by
    change (q ≫ p).app (op ⦋0⦌) y ∈ (stdSimplex.face T).obj (op ⦋0⦌)
    rw [stdSimplex.mem_face_iff]; intro i; fin_cases i; exact hy
  let x₀ : (S' : SSet.{u}) _⦋0⦌ := ⟨x, hx'⟩
  let y₀ : (S' : SSet.{u}) _⦋0⦌ := ⟨y, hy'⟩
  let qT : (S' : SSet.{u}) ⟶ (S : SSet.{u}) :=
    S.lift (S'.ι ≫ q) (by rintro ⟨m⟩ _ ⟨z, rfl⟩; exact z.2)
  have hqT_ff : SimplicialMap.IsFullyFaithful qT :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap qT).2
      ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse qT).1 hqT).2
  have h1 : HasSimplicialHomotopyInverse (leftMappingSpacePostcomp S'.ι x₀ y₀) :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp S'.ι).1
      hS'_ff x₀ y₀
  have h2 : HasSimplicialHomotopyInverse (leftMappingSpacePostcomp qT x₀ y₀) :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp qT).1
      hqT_ff x₀ y₀
  have h3 : HasSimplicialHomotopyInverse
      (leftMappingSpacePostcomp S.ι (qT.app (op ⦋0⦌) x₀) (qT.app (op ⦋0⦌) y₀)) :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp S.ι).1
      hS_ff (qT.app (op ⦋0⦌) x₀) (qT.app (op ⦋0⦌) y₀)
  have hsq : leftMappingSpacePostcomp S'.ι x₀ y₀ ≫ leftMappingSpacePostcomp q x y =
      leftMappingSpacePostcomp qT x₀ y₀ ≫
        leftMappingSpacePostcomp S.ι (qT.app (op ⦋0⦌) x₀) (qT.app (op ⦋0⦌) y₀) := by
    have hcomm : S'.ι ≫ q = qT ≫ S.ι := (Subcomplex.lift_ι _ _).symm
    have hL : leftMappingSpacePostcomp S'.ι x₀ y₀ ≫ leftMappingSpacePostcomp q x y =
        leftMappingSpacePostcomp (S'.ι ≫ q) x₀ y₀ :=
      (leftMappingSpacePostcomp_comp S'.ι q x₀ y₀).symm
    have hR : leftMappingSpacePostcomp qT x₀ y₀ ≫
        leftMappingSpacePostcomp S.ι (qT.app (op ⦋0⦌) x₀) (qT.app (op ⦋0⦌) y₀) =
        leftMappingSpacePostcomp (qT ≫ S.ι) x₀ y₀ :=
      (leftMappingSpacePostcomp_comp qT S.ι x₀ y₀).symm
    have hcongr : ∀ {f g : (S' : SSet.{u}) ⟶ M} (h : f = g),
        HEq (leftMappingSpacePostcomp f x₀ y₀) (leftMappingSpacePostcomp g x₀ y₀) := by
      rintro f _ rfl; exact HEq.rfl
    exact hL.trans ((eq_of_heq (hcongr hcomm)).trans hR.symm)
  have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex x₀ y₀
  have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex x y
  have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex
    (S'.ι.app (op ⦋0⦌) x₀) (S'.ι.app (op ⦋0⦌) y₀)
  have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex
    (qT.app (op ⦋0⦌) x₀) (qT.app (op ⦋0⦌) y₀)
  have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex
    (S.ι.app (op ⦋0⦌) (qT.app (op ⦋0⦌) x₀)) (S.ι.app (op ⦋0⦌) (qT.app (op ⦋0⦌) y₀))
  have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex
    (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)
  have h1' : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (leftMappingSpacePostcomp S'.ι x₀ y₀)) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h1
  have h2' : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (leftMappingSpacePostcomp qT x₀ y₀)) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h2
  have h3' : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (leftMappingSpacePostcomp S.ι (qT.app (op ⦋0⦌) x₀) (qT.app (op ⦋0⦌) y₀))) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h3
  have hcomp : LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (leftMappingSpacePostcomp S'.ι x₀ y₀) ≫
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (leftMappingSpacePostcomp q x y) =
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (leftMappingSpacePostcomp qT x₀ y₀) ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (leftMappingSpacePostcomp S.ι (qT.app (op ⦋0⦌) x₀) (qT.app (op ⦋0⦌) y₀)) := by
    have hL : LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (leftMappingSpacePostcomp S'.ι x₀ y₀ ≫ leftMappingSpacePostcomp q x y) =
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (leftMappingSpacePostcomp S'.ι x₀ y₀) ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (leftMappingSpacePostcomp q x y) :=
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map_comp _ _
    have hR : LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (leftMappingSpacePostcomp qT x₀ y₀ ≫
          leftMappingSpacePostcomp S.ι (qT.app (op ⦋0⦌) x₀) (qT.app (op ⦋0⦌) y₀)) =
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (leftMappingSpacePostcomp qT x₀ y₀) ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (leftMappingSpacePostcomp S.ι (qT.app (op ⦋0⦌) x₀) (qT.app (op ⦋0⦌) y₀)) :=
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map_comp _ _
    exact hL.symm.trans ((congrArg LeanFormalizations.Quasicategories.toKanHomotopyCategory.map hsq).trans hR)
  have hR_iso : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (leftMappingSpacePostcomp qT x₀ y₀) ≫
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (leftMappingSpacePostcomp S.ι (qT.app (op ⦋0⦌) x₀) (qT.app (op ⦋0⦌) y₀))) := inferInstance
  have : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (leftMappingSpacePostcomp S'.ι x₀ y₀) ≫
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (leftMappingSpacePostcomp q x y)) := hcomp ▸ hR_iso
  exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (IsIso.of_isIso_comp_left
      (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (leftMappingSpacePostcomp S'.ι x₀ y₀))
      (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (leftMappingSpacePostcomp q x y)))

/-- If `x` lies over `a` and `y` lies over `b` in `Δ[2]` with `b < a`, then `leftMappingSpace x y`
is empty. -/
theorem isEmpty_leftMappingSpace_of_gt {M : SSet.{u}} (p : M ⟶ Δ[2])
    {x y : M _⦋0⦌} (hgt : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) y) <
      stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) x)) :
    ∀ n, IsEmpty ((leftMappingSpace x y).obj n) := by
  intro ⟨n⟩
  refine ⟨fun σ ↦ ?_⟩
  induction n using SimplexCategory.rec with | _ n =>
  let σ₀ := (leftMappingSpace x y).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ
  let pFst : pullback (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M))
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ M) ⟶
      simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) := pullback.fst _ _
  let v₀ : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌ :=
    pFst.app (op ⦋0⦌)
      ((simplicialUndercategoryPointFiberIsoLeftMappingSpace x y).inv.app (op ⦋0⦌) σ₀)
  let f : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ M :=
    (simplicialUndercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) Δ[0]
      (SSet.const v₀)).val
  let e : (Δ[1] : SSet.{u}) ⟶ Δ[2] := (simplicialJoinStdIso 0 0).inv ≫ f ≫ p
  have h0 : stdSimplex.objEquiv (SSet.yonedaEquiv e) (0 : Fin 2) =
      stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) x) := by
    have hinl := (simplicialUndercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) Δ[0]
      (SSet.const v₀)).2
    have hcomp : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (p.app (op ⦋0⦌) x) := by
      dsimp only [e]
      rw [← Category.assoc, ← Category.assoc]
      have hδ1 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          (simplicialJoinStdIso 0 0).inv = simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        exact congrArg stdSimplex.map (by decide)
      rw [hδ1, hinl, SSet.const_comp]
    have hpt := congrArg (fun k ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv k)) hcomp
    have hL : stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) =
        stdSimplex.objEquiv (SSet.yonedaEquiv e) (0 : Fin 2) := by
      change stdSimplex.obj₀Equiv (e.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map
        (SimplexCategory.δ (1 : Fin 2)).op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) = _
      rw [sset_nat_apply e]; rfl
    have hR : stdSimplex.obj₀Equiv (SSet.yonedaEquiv (SSet.const (p.app (op ⦋0⦌) x) :
        (Δ[0] : SSet.{u}) ⟶ Δ[2])) = stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) x) := rfl
    exact hL.symm.trans (hpt.trans hR)
  have h1 : stdSimplex.objEquiv (SSet.yonedaEquiv e) (1 : Fin 2) =
      stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) y) := by
    have hproj := simplicialUndercategoryProjection_homEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M)
      (SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ _)
    have hpb : (SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ _) ≫
        simplicialUndercategoryProjection (SSet.const x) = SSet.const y := by
      have hv_eq : (SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ _) =
          SSet.const ((simplicialUndercategoryPointFiberIsoLeftMappingSpace x y).inv.app (op ⦋0⦌) σ₀) ≫
            pFst := (SSet.const_comp _ pFst).symm
      rw [hv_eq, Category.assoc]
      dsimp only [pFst]
      rw [pullback.condition, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (_ ≫ pullback.snd _ _) (𝟙 Δ[0]), Category.id_comp]
    have hcomp : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (p.app (op ⦋0⦌) y) := by
      dsimp only [e]
      rw [← Category.assoc, ← Category.assoc]
      have hδ0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          (simplicialJoinStdIso 0 0).inv = simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        exact congrArg stdSimplex.map (by decide)
      rw [hδ0, ← hproj, hpb, SSet.const_comp]
    have hpt := congrArg (fun k ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv k)) hcomp
    have hL : stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) =
        stdSimplex.objEquiv (SSet.yonedaEquiv e) (1 : Fin 2) := by
      change stdSimplex.obj₀Equiv (e.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map
        (SimplexCategory.δ (0 : Fin 2)).op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) = _
      rw [sset_nat_apply e]; rfl
    have hR : stdSimplex.obj₀Equiv (SSet.yonedaEquiv (SSet.const (p.app (op ⦋0⦌) y) :
        (Δ[0] : SSet.{u}) ⟶ Δ[2])) = stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) y) := rfl
    exact hL.symm.trans (hpt.trans hR)
  have hmono : stdSimplex.objEquiv (SSet.yonedaEquiv e) (0 : Fin 2) ≤
      stdSimplex.objEquiv (SSet.yonedaEquiv e) (1 : Fin 2) :=
    (stdSimplex.objEquiv (SSet.yonedaEquiv e)).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  rw [h0, h1] at hmono
  exact not_lt.mpr hmono hgt

/-- For `p : M ⟶ Δ[2]`, a vertex `E` of `M`, and a vertex `a` of `M_{/E}`, the middle fiber
`(M_{/E})_{a/} ×_{Δ[2]} {1}` over the middle vertex `1` of `Δ[2]`. -/
def MiddleSliceFiber {M : SSet.{u}} (p : M ⟶ Δ[2]) (E : M _⦋0⦌)
    (a : (simplicialOvercategory (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌) : SSet.{u} :=
  pullback
    (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _) ≫
      simplicialOvercategoryProjection (SSet.const E) ≫ p)
    (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2])

/-- Inclusion of the `2`-face (`01`-edge) into `Λ[2, 0]`. -/
def horn20Face2 : (Δ[1] : SSet.{u}) ⟶ (horn 2 (0 : Fin 3) : SSet.{u}) :=
  (horn 2 (0 : Fin 3)).lift (stdSimplex.δ (2 : Fin 3)) (by
    rintro ⟨k⟩ _ ⟨y, rfl⟩
    induction k using SimplexCategory.rec with | _ k =>
    rw [mem_horn_iff_notMem_range]
    refine ⟨2, by decide, ?_⟩
    rintro ⟨j, hj⟩
    have hv : ((stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]).app (op ⦋k⦌) y) j =
        Fin.succAbove (2 : Fin 3) (y j) := rfl
    rw [hv] at hj; generalize y j = v at hj; fin_cases v <;> exact absurd hj (by decide))

/-- Inclusion of the `1`-face (`02`-edge) into `Λ[2, 0]`. -/
def horn20Face1 : (Δ[1] : SSet.{u}) ⟶ (horn 2 (0 : Fin 3) : SSet.{u}) :=
  (horn 2 (0 : Fin 3)).lift (stdSimplex.δ (1 : Fin 3)) (by
    rintro ⟨k⟩ _ ⟨y, rfl⟩
    induction k using SimplexCategory.rec with | _ k =>
    rw [mem_horn_iff_notMem_range]
    refine ⟨1, by decide, ?_⟩
    rintro ⟨j, hj⟩
    have hv : ((stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]).app (op ⦋k⦌) y) j =
        Fin.succAbove (1 : Fin 3) (y j) := rfl
    rw [hv] at hj; generalize y j = v at hj; fin_cases v <;> exact absurd hj (by decide))

def horn20Proj₂ {m : ℕ} (x : (Δ[2] : SSet.{u}) _⦋m⦌)
    (hx : ∀ j : Fin (m + 1), x j ≠ 2) : (Δ[1] : SSet.{u}) _⦋m⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun j ↦ ⟨(x j).val, by
      have h := hx j; generalize x j = v at h ⊢; fin_cases v <;> simp_all⟩,
    fun i j hij ↦ (stdSimplex.objEquiv x).toOrderHom.monotone hij⟩)

def horn20Proj₁ {m : ℕ} (x : (Δ[2] : SSet.{u}) _⦋m⦌) : (Δ[1] : SSet.{u}) _⦋m⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun j ↦ if (x j).val = 0 then 0 else 1, by
    intro i j hij
    have hm : (x i).val ≤ (x j).val := (stdSimplex.objEquiv x).toOrderHom.monotone hij
    dsimp only
    split_ifs
    · exact le_rfl
    · decide
    · omega
    · exact le_rfl⟩)

/-- Constructing a map out of `Λ[2, 0]` from two edges `f₂, f₁ : Δ[1] ⟶ X` sharing vertex `0`. -/
def horn20Desc {X : SSet.{u}} (f₂ f₁ : (Δ[1] : SSet.{u}) ⟶ X)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ f₂ = stdSimplex.δ (1 : Fin 2) ≫ f₁) :
    (horn 2 (0 : Fin 3) : SSet.{u}) ⟶ X := by
  have hagree : ∀ {m : ℕ} (x : (Δ[2] : SSet.{u}) _⦋m⦌)
      (h2 : ∀ j, x j ≠ 2) (h1 : ∀ j, x j ≠ 1),
      f₂.app (op ⦋m⦌) (horn20Proj₂ x h2) = f₁.app (op ⦋m⦌) (horn20Proj₁ x) := by
    intro m x h2 h1
    have hconst : horn20Proj₂ x h2 = (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋m⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)) := by
      apply stdSimplex.ext; intro j
      have hx0 : x j = 0 := by
        have a := h2 j; have b := h1 j; generalize x j = v at a b ⊢; fin_cases v <;> simp_all
      apply Fin.ext
      change (x j).val = (((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋m⦌) _) j).val
      rw [hx0, stdSimplex.δ_one_eq_const]; rfl
    have hconst1 : horn20Proj₁ x = (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋m⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)) := by
      apply stdSimplex.ext; intro j
      have hx0 : x j = 0 := by
        have a := h2 j; have b := h1 j; generalize x j = v at a b ⊢; fin_cases v <;> simp_all
      change (if (x j).val = 0 then 0 else 1) =
        ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋m⦌) _) j
      rw [hx0, stdSimplex.δ_one_eq_const]; rfl
    rw [hconst, hconst1]
    simpa [sset_map_comp_apply] using
      ConcreteCategory.congr_hom (congr_app h0 (op ⦋m⦌))
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0))
  have hor : ∀ {m : ℕ} (x : (Δ[2] : SSet.{u}) _⦋m⦌),
      x ∈ (horn 2 (0 : Fin 3)).obj (op ⦋m⦌) → (∀ j, x j ≠ 2) ∨ (∀ j, x j ≠ 1) := by
    intro m x hx
    rw [mem_horn_iff_notMem_range] at hx
    obtain ⟨l, hl, hlr⟩ := hx
    fin_cases l
    · exact absurd rfl hl
    · exact Or.inr fun j hj ↦ hlr ⟨j, hj⟩
    · exact Or.inl fun j hj ↦ hlr ⟨j, hj⟩
  refine
    { app := fun m ↦ by
        cases m with | op m =>
        induction m using SimplexCategory.rec with | _ m =>
        exact TypeCat.ofHom fun ⟨x, hx⟩ ↦
          if h2 : ∀ j, x j ≠ 2 then f₂.app (op ⦋m⦌) (horn20Proj₂ x h2)
          else f₁.app (op ⦋m⦌) (horn20Proj₁ x)
      naturality := fun {m₁ m₂} φ ↦ by
        cases m₁ with | op m₁ =>
        cases m₂ with | op m₂ =>
        induction m₁ using SimplexCategory.rec with | _ m₁ =>
        induction m₂ using SimplexCategory.rec with | _ m₂ =>
        ext ⟨x, hx⟩
        change (if h2 : ∀ j, ((Δ[2] : SSet.{u}).map φ x) j ≠ 2 then _ else _) =
          X.map φ (if h2 : ∀ j, x j ≠ 2 then _ else _)
        split_ifs with h2φ h2x h2x
        · rw [← sset_nat_apply f₂]
          congr 1
        · have h1x : ∀ j, x j ≠ 1 := (hor x hx).resolve_left h2x
          have h1φ : ∀ j, ((Δ[2] : SSet.{u}).map φ x) j ≠ 1 := fun j ↦ h1x (φ.unop.toOrderHom j)
          rw [hagree _ h2φ h1φ, ← sset_nat_apply f₁]
          congr 1
        · exact absurd (fun j ↦ h2x (φ.unop.toOrderHom j)) h2φ
        · rw [← sset_nat_apply f₁]
          congr 1 }

theorem horn20Face2_comp_horn20Desc {X : SSet.{u}} (f₂ f₁ : (Δ[1] : SSet.{u}) ⟶ X)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ f₂ = stdSimplex.δ (1 : Fin 2) ≫ f₁) :
    horn20Face2 ≫ horn20Desc f₂ f₁ h0 = f₂ := by
  ext ⟨m⟩ y
  induction m using SimplexCategory.rec with | _ m =>
  change (if h2 : ∀ j, ((horn20Face2.app (op ⦋m⦌) y).1) j ≠ 2 then _ else _) = f₂.app (op ⦋m⦌) y
  have h2 : ∀ j, ((horn20Face2.app (op ⦋m⦌) y).1) j ≠ 2 := by
    intro j
    have hv : ((horn20Face2.app (op ⦋m⦌) y).1) j = Fin.succAbove (2 : Fin 3) (y j) := rfl
    rw [hv]; generalize y j = v; fin_cases v <;> decide
  split_ifs
  congr 1; apply stdSimplex.ext; intro j; apply Fin.ext
  have hv : ((horn20Face2.app (op ⦋m⦌) y).1) j = Fin.succAbove (2 : Fin 3) (y j) := rfl
  change (((horn20Face2.app (op ⦋m⦌) y).1) j).val = (y j).val
  rw [hv]; generalize y j = v; fin_cases v <;> decide

theorem horn20Face1_comp_horn20Desc {X : SSet.{u}} (f₂ f₁ : (Δ[1] : SSet.{u}) ⟶ X)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ f₂ = stdSimplex.δ (1 : Fin 2) ≫ f₁) :
    horn20Face1 ≫ horn20Desc f₂ f₁ h0 = f₁ := by
  ext ⟨m⟩ y
  induction m using SimplexCategory.rec with | _ m =>
  change (if h2 : ∀ j, ((horn20Face1.app (op ⦋m⦌) y).1) j ≠ 2 then _ else _) = f₁.app (op ⦋m⦌) y
  split_ifs with h2
  · have hy0 : ∀ j, y j = 0 := by
      intro j
      have hv : ((horn20Face1.app (op ⦋m⦌) y).1) j = Fin.succAbove (1 : Fin 3) (y j) := rfl
      have := h2 j; rw [hv] at this
      generalize y j = v at this ⊢; fin_cases v; rfl; exact absurd rfl this
    have heq : y = (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋m⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)) := by
      apply stdSimplex.ext; intro j; rw [hy0 j, stdSimplex.δ_one_eq_const]; rfl
    have heq2 : horn20Proj₂ ((horn20Face1.app (op ⦋m⦌) y).1) h2 = y := by
      apply stdSimplex.ext; intro j; apply Fin.ext
      have hv : ((horn20Face1.app (op ⦋m⦌) y).1) j = Fin.succAbove (1 : Fin 3) (y j) := rfl
      change (((horn20Face1.app (op ⦋m⦌) y).1) j).val = (y j).val
      rw [hv, hy0 j]; rfl
    change f₂.app (op ⦋m⦌) (horn20Proj₂ ((horn20Face1.app (op ⦋m⦌) y).1) h2) = f₁.app (op ⦋m⦌) y
    rw [heq2, heq]
    simpa [sset_map_comp_apply] using
      ConcreteCategory.congr_hom (congr_app h0 (op ⦋m⦌))
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0))
  · congr 1; apply stdSimplex.ext; intro j
    have hv : ((horn20Face1.app (op ⦋m⦌) y).1) j = Fin.succAbove (1 : Fin 3) (y j) := rfl
    change (if (((horn20Face1.app (op ⦋m⦌) y).1) j).val = 0 then 0 else 1) = y j
    rw [hv]; generalize y j = v; fin_cases v <;> decide

/-! ### 4. Proof of Proposition B.3.2 (`isFlatOverTriangle_id_iff_middleSliceFiber`) -/

/-- A 0-simplex viewed as a map from `Δ[0]`. -/
abbrev ptMap {X : SSet.{u}} (x : X _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x

/-- `SSet.yonedaEquiv (SSet.const x) = x` for any 0-simplex `x`. -/
theorem yonedaEquiv_const_eq {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) = x := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext a : 3; fin_cases a; rfl
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [h, op_id, sset_map_id_apply]

/-- Lift of a map to a subcomplex preimage. -/
def subcomplexPreimageLift {X Y : SSet.{u}} (A : Y.Subcomplex) (f : X ⟶ Y) :
    (A.preimage f : SSet.{u}) ⟶ (A : SSet.{u}) :=
  A.lift ((A.preimage f).ι ≫ f) (by rintro ⟨m⟩ _ ⟨x, rfl⟩; exact x.2)

theorem subcomplexPreimageLift_ι {X Y : SSet.{u}} (A : Y.Subcomplex) (f : X ⟶ Y) :
    subcomplexPreimageLift A f ≫ A.ι = (A.preimage f).ι ≫ f :=
  Subcomplex.lift_ι _ _

theorem isPullback_subcomplex_preimage {X Y : SSet.{u}} (A : Y.Subcomplex) (f : X ⟶ Y) :
    IsPullback (A.preimage f).ι (subcomplexPreimageLift A f) f A.ι := by
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (A.preimage f).ι (subcomplexPreimageLift A f) (subcomplexPreimageLift_ι A f).symm)
    fun s ↦ ?_)
  have hrange : Subcomplex.range s.fst ≤ A.preimage f := by
    rintro ⟨m⟩ _ ⟨z, rfl⟩
    change f.app (op m) (s.fst.app (op m) z) ∈ A.obj (op m)
    have hc := ConcreteCategory.congr_hom (congr_app s.condition (op m)) z
    change f.app (op m) (s.fst.app (op m) z) = (s.snd.app (op m) z).1 at hc
    rw [hc]; exact (s.snd.app (op m) z).2
  refine ⟨(A.preimage f).lift s.fst hrange, Subcomplex.lift_ι _ _, ?_, fun hm _ ↦ ?_⟩
  · apply (cancel_mono A.ι).1
    change (A.preimage f).lift s.fst hrange ≫ subcomplexPreimageLift A f ≫ A.ι = s.snd ≫ A.ι
    rw [subcomplexPreimageLift_ι, ← Category.assoc, Subcomplex.lift_ι]
    exact s.condition
  · apply (cancel_mono (A.preimage f).ι).1
    rw [Subcomplex.lift_ι]
    exact hm

/-- If `y` is final in `C` and belongs to a full subcategory `fullSubcategory C P`,
then `y` is final in `fullSubcategory C P`. -/
theorem isFinal_fullSubcategory_of_isFinal {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {y : C _⦋0⦌} (hy : IsFinal C y)
    (hmem : y ∈ (fullSubcategory C P).obj (op ⦋0⦌)) :
    IsFinal (fullSubcategory C P : SSet.{u}) ⟨y, hmem⟩ := by
  intro n f hf
  obtain ⟨g, hg⟩ := hy n (f ≫ (fullSubcategory C P).ι) (congrArg Subtype.val hf)
  have hrange : Subcomplex.range g ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have hv : v ∈ (boundary (n + 1)).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]; trivial
    have hcomp := ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌)) ⟨v, hv⟩
    change g.app (op ⦋0⦌) v = (f.app (op ⦋0⦌) ⟨v, hv⟩).1 at hcomp
    rw [hcomp]
    exact (mem_fullSubcategory_obj_zero P _).1 (f.app (op ⦋0⦌) ⟨v, hv⟩).2
  refine ⟨(fullSubcategory C P).lift g hrange, ?_⟩
  apply (cancel_mono (fullSubcategory C P).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hg]

/-- If `x` is initial in `C` and belongs to a full subcategory `fullSubcategory C P`,
then `x` is initial in `fullSubcategory C P`. -/
theorem isInitial_fullSubcategory_of_isInitial {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {x : C _⦋0⦌} (hx : IsInitial C x)
    (hmem : x ∈ (fullSubcategory C P).obj (op ⦋0⦌)) :
    IsInitial (fullSubcategory C P : SSet.{u}) ⟨x, hmem⟩ := by
  intro n f hf
  have hf' : (f ≫ SSet.opFunctor.map (fullSubcategory C P).ι).app (op ⦋0⦌)
      (LeanFormalizations.Quasicategories.boundaryLastVertex n) = opObjEquiv.symm x := by
    change (SSet.opFunctor.map (fullSubcategory C P).ι).app (op ⦋0⦌)
      (f.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n)) = _
    rw [hf]; rfl
  obtain ⟨g, hg⟩ := hx n (f ≫ SSet.opFunctor.map (fullSubcategory C P).ι) hf'
  let g_op : (Δ[n + 1] : SSet.{u}).op ⟶ C :=
    SSet.opFunctor.map g ≫ (SSet.opEquivalence.unitIso.inv.app C)
  have hg_range : Subcomplex.range g_op ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have hv : opObjEquiv v ∈ (boundary (n + 1)).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]; trivial
    have hcomp := ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌)) ⟨opObjEquiv v, hv⟩
    have hv_eq : opObjEquiv.symm (g_op.app (op ⦋0⦌) v) = g.app (op ⦋0⦌) (opObjEquiv v) := by
      change opObjEquiv.symm ((SSet.opEquivalence.unitIso.inv.app C).app (op ⦋0⦌)
        ((SSet.opFunctor.map g).app (op ⦋0⦌) v)) = _
      rfl
    have heq : g_op.app (op ⦋0⦌) v = (opObjEquiv (f.app (op ⦋0⦌) ⟨opObjEquiv v, hv⟩)).1 := by
      apply opObjEquiv.symm.injective
      rw [hv_eq]
      exact hcomp
    rw [heq]
    exact (mem_fullSubcategory_obj_zero P _).1 (opObjEquiv (f.app (op ⦋0⦌) ⟨opObjEquiv v, hv⟩)).2
  let g' : (Δ[n + 1] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}).op :=
    (SSet.opEquivalence.unitIso.hom.app (Δ[n + 1] : SSet.{u})) ≫
      SSet.opFunctor.map ((fullSubcategory C P).lift g_op hg_range)
  have hg'_ι : g' ≫ SSet.opFunctor.map (fullSubcategory C P).ι = g := by
    ext ⟨m⟩ y
    rfl
  refine ⟨g', ?_⟩
  have : Mono (SSet.opFunctor.map (fullSubcategory C P).ι) :=
    inferInstanceAs (Mono (SSet.opEquivalence.functor.map (fullSubcategory C P).ι))
  apply (cancel_mono (SSet.opFunctor.map (fullSubcategory C P).ι)).1
  rw [Category.assoc, hg'_ι, hg]

/-- If `g : A ⟶ B` is a left fibration over a contractible Kan complex `B`, then for any vertex
`b : B _⦋0⦌`, the fiber `pullback g (const b)` is weakly contractible iff `A` is. -/
theorem isWeaklyContractible_fiber_iff_of_contractibleBase {A B : SSet.{u}} {g : A ⟶ B}
    (hg : leftFibrations g) (hB : trivialKanFibrations (terminal.from B)) (b : B _⦋0⦌) :
    IsWeaklyContractible (pullback g (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) ↔
      IsWeaklyContractible A := by
  have hb_ra : rightAnodyneExtensions (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) :=
    (isFinal_of_trivialKanFibrations_terminal hB b).rightAnodyneExtensions_point
  have hw := HigherAlgebra.SimplicialSet.simplicialGeometricWeakEquivalences_of_isPullback_rightAnodyne
    (IsPullback.of_hasPullback g (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) hg hb_ra
  exact isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hw

/-- Transport `IsFinal` across an isomorphism of simplicial sets. -/
theorem isFinal_of_iso {A B : SSet.{u}} (e : A ≅ B) {y : A _⦋0⦌}
    (hy : IsFinal A y) : IsFinal B (e.hom.app (op ⦋0⦌) y) := by
  intro n f hf
  obtain ⟨g, hg⟩ := hy n (f ≫ e.inv) (by
    change e.inv.app (op ⦋0⦌) (f.app (op ⦋0⦌) _) = y
    rw [hf]
    exact ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op ⦋0⦌)) y)
  refine ⟨g ≫ e.hom, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Transport `IsInitial` across an isomorphism of simplicial sets. -/
theorem isInitial_of_iso {A B : SSet.{u}} (e : A ≅ B) {x : A _⦋0⦌}
    (hx : IsInitial A x) : IsInitial B (e.hom.app (op ⦋0⦌) x) :=
  isFinal_of_iso (SSet.opFunctor.mapIso e) hx

/-- The canonical identity vertex in `simplicialOvercategory (const E)` is final and projects
to `E`. -/
def overIdVertex {M : SSet.{u}} (E : M _⦋0⦌) :
    (simplicialOvercategory (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌ :=
  (simplicialOvercategoryIsoShared (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)).inv.app (op ⦋0⦌)
    (pointOvercategoryIdentity E)

theorem overIdVertex_projection {M : SSet.{u}} (E : M _⦋0⦌) :
    (simplicialOvercategoryProjection (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)).app (op ⦋0⦌)
      (overIdVertex E) = E := by
  have h1 := ConcreteCategory.congr_hom
    (congr_app (simplicialOvercategoryIsoShared_projection (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M))
      (op ⦋0⦌)) (overIdVertex E)
  have h2 : (simplicialOvercategoryIsoShared (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)).hom.app
      (op ⦋0⦌) (overIdVertex E) = pointOvercategoryIdentity E :=
    ConcreteCategory.congr_hom (congr_app (simplicialOvercategoryIsoShared _).inv_hom_id (op ⦋0⦌)) _
  have h4 : (leftJoinExtensionsProjection (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)).app (op ⦋0⦌)
      (pointOvercategoryIdentity E) = E := by
    have h3 := congrArg SSet.yonedaEquiv (pointOvercategoryIdentity_comp_projection E)
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_const_eq, yonedaEquiv_const_eq] at h3
    exact h3
  rw [← h1]
  change (leftJoinExtensionsProjection _).app (op ⦋0⦌)
    ((simplicialOvercategoryIsoShared _).hom.app (op ⦋0⦌) (overIdVertex E)) = E
  rw [h2]; exact h4

theorem isFinal_overIdVertex {M : SSet.{u}} [M.Quasicategory] (E : M _⦋0⦌) :
    IsFinal (simplicialOvercategory (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)) (overIdVertex E) :=
  isFinal_of_iso (simplicialOvercategoryIsoShared (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)).symm
    (isFinal_pointOvercategoryIdentity E)

/-- The canonical identity vertex in `simplicialUndercategory (const a)` is initial and projects
to `a`. -/
def underIdVertex {M : SSet.{u}} (a : M _⦋0⦌) :
    (simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌ :=
  (simplicialUndercategoryIsoShared (SSet.const a : (Δ[0] : SSet.{u}) ⟶ M)).inv.app (op ⦋0⦌)
    (pointUndercategoryIdentity a)

theorem underIdVertex_projection {M : SSet.{u}} (a : M _⦋0⦌) :
    (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ M)).app (op ⦋0⦌)
      (underIdVertex a) = a := by
  have h1 := ConcreteCategory.congr_hom
    (congr_app (simplicialUndercategoryIsoShared_projection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ M))
      (op ⦋0⦌)) (underIdVertex a)
  have h2 : (simplicialUndercategoryIsoShared (SSet.const a : (Δ[0] : SSet.{u}) ⟶ M)).hom.app
      (op ⦋0⦌) (underIdVertex a) = pointUndercategoryIdentity a :=
    ConcreteCategory.congr_hom (congr_app (simplicialUndercategoryIsoShared _).inv_hom_id (op ⦋0⦌)) _
  have h4 : (joinExtensionsProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ M)).app (op ⦋0⦌)
      (pointUndercategoryIdentity a) = a := by
    have h3 := congrArg SSet.yonedaEquiv (pointUndercategoryIdentity_comp_projection a)
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_const_eq, yonedaEquiv_const_eq] at h3
    exact h3
  rw [← h1]
  change (joinExtensionsProjection _).app (op ⦋0⦌)
    ((simplicialUndercategoryIsoShared _).hom.app (op ⦋0⦌) (underIdVertex a)) = a
  rw [h2]; exact h4

theorem isInitial_underIdVertex {M : SSet.{u}} [M.Quasicategory] (a : M _⦋0⦌) :
    IsInitial (simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ M)) (underIdVertex a) :=
  isInitial_of_iso (simplicialUndercategoryIsoShared (SSet.const a : (Δ[0] : SSet.{u}) ⟶ M)).symm
    (isInitial_pointUndercategoryIdentity a)

/-- For a vertex `E ∈ M` and a vertex `a ∈ M_{/E}` projecting to `C ∈ M`, the corresponding
0-simplex of `leftMappingSpace C E`. -/
private def overVertexToLeftMap {M : SSet.{u}} (E : M _⦋0⦌)
    (a : (simplicialOvercategory (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌) :
    (leftMappingSpace ((simplicialOvercategoryProjection (SSet.const E)).app (op ⦋0⦌) a) E) _⦋0⦌ := by
  let C := (simplicialOvercategoryProjection (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)).app (op ⦋0⦌) a
  let f : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ M :=
    (simplicialOvercategoryHomEquiv (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M) Δ[0] (SSet.const a)).val
  have hinl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ f = SSet.const C := by
    have hproj := simplicialOvercategoryProjection_homEquiv (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)
      (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)
    exact hproj.symm.trans (SSet.const_comp a _)
  have hinr : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ f = SSet.const E :=
    (simplicialOvercategoryHomEquiv (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M) Δ[0] (SSet.const a)).2
  let v : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const C : (Δ[0] : SSet.{u}) ⟶ M) :=
    (simplicialUndercategoryHomEquiv (SSet.const C : (Δ[0] : SSet.{u}) ⟶ M) Δ[0]).symm ⟨f, hinl⟩
  have hv_proj : v ≫ simplicialUndercategoryProjection (SSet.const C : (Δ[0] : SSet.{u}) ⟶ M) =
      SSet.const E := by
    rw [simplicialUndercategoryProjection_homEquiv]
    change simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      ((simplicialUndercategoryHomEquiv _ Δ[0]) ((simplicialUndercategoryHomEquiv _ Δ[0]).symm ⟨f, hinl⟩)).val = _
    rw [Equiv.apply_symm_apply]
    exact hinr
  let pt : (Δ[0] : SSet.{u}) ⟶ pullback (simplicialUndercategoryProjection (SSet.const C))
      (SSet.const E) :=
    pullback.lift v (𝟙 Δ[0]) (by rw [hv_proj, Category.id_comp])
  exact (simplicialUndercategoryPointFiberIsoLeftMappingSpace C E).hom.app (op ⦋0⦌)
    (SSet.yonedaEquiv pt)

/-- Every vertex of `leftMappingSpace C E` arises as `overVertexToLeftMap` of a vertex `a ∈ M_{/E}`
projecting to `C`. -/
private theorem exists_overVertex_of_leftMap {M : SSet.{u}} (C E : M _⦋0⦌)
    (u : (leftMappingSpace C E) _⦋0⦌) :
    ∃ (a : (simplicialOvercategory (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌)
      (hC : (simplicialOvercategoryProjection (SSet.const E)).app (op ⦋0⦌) a = C),
      hC ▸ overVertexToLeftMap E a = u := by
  let pt : (pullback (simplicialUndercategoryProjection (SSet.const C : (Δ[0] : SSet.{u}) ⟶ M))
      (SSet.const E)) _⦋0⦌ :=
    (simplicialUndercategoryPointFiberIsoLeftMappingSpace C E).inv.app (op ⦋0⦌) u
  let v : (simplicialUndercategory (SSet.const C : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌ :=
    (pullback.fst (simplicialUndercategoryProjection (SSet.const C)) (SSet.const E)).app (op ⦋0⦌) pt
  let f : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ M :=
    (simplicialUndercategoryHomEquiv (SSet.const C : (Δ[0] : SSet.{u}) ⟶ M) Δ[0] (SSet.const v)).val
  have hinl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ f = SSet.const C :=
    (simplicialUndercategoryHomEquiv (SSet.const C : (Δ[0] : SSet.{u}) ⟶ M) Δ[0] (SSet.const v)).2
  have hinr : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ f = SSet.const E := by
    rw [← simplicialUndercategoryProjection_homEquiv (SSet.const C : (Δ[0] : SSet.{u}) ⟶ M)
      (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)]
    have hv_eq : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) =
        SSet.const pt ≫ pullback.fst _ _ := (SSet.const_comp pt _).symm
    rw [hv_eq, Category.assoc, pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ pullback.snd _ _) (𝟙 Δ[0]), Category.id_comp]
  let aHom : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M) :=
    (simplicialOvercategoryHomEquiv (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M) Δ[0]).symm ⟨f, hinr⟩
  let a : (simplicialOvercategory (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌ :=
    SSet.yonedaEquiv aHom
  have haHom : SSet.const a = aHom := by
    apply SSet.yonedaEquiv.injective
    exact yonedaEquiv_const_eq a
  have hC : (simplicialOvercategoryProjection (SSet.const E)).app (op ⦋0⦌) a = C := by
    have hcomp : aHom ≫ simplicialOvercategoryProjection (SSet.const E) = SSet.const C := by
      rw [simplicialOvercategoryProjection_homEquiv]
      change simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        ((simplicialOvercategoryHomEquiv _ Δ[0]) ((simplicialOvercategoryHomEquiv _ Δ[0]).symm ⟨f, hinr⟩)).val = _
      rw [Equiv.apply_symm_apply]; exact hinl
    have h1 := congrArg SSet.yonedaEquiv (haHom.symm ▸ hcomp)
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_const_eq, yonedaEquiv_const_eq] at h1
    exact h1
  refine ⟨a, hC, ?_⟩
  -- Compare via `simplicialUndercategoryPointFiberIsoLeftMappingSpace` and `pullback.hom_ext`.
  have hu_eq : ∀ (C' : M _⦋0⦌) (h : C' = C) (x : (leftMappingSpace C' E) _⦋0⦌),
      (h ▸ x = u) ↔
        HEq ((simplicialUndercategoryPointFiberIsoLeftMappingSpace C' E).inv.app (op ⦋0⦌) x) pt := by
    rintro C' rfl x
    constructor
    · intro hx; subst hx; exact HEq.rfl
    · intro hx
      have h' := eq_of_heq hx
      have := congrArg ((simplicialUndercategoryPointFiberIsoLeftMappingSpace C' E).hom.app (op ⦋0⦌)) h'
      simpa [pt] using this
  rw [hu_eq _ hC]
  dsimp only [overVertexToLeftMap]
  have hcancel : ∀ (C' : M _⦋0⦌) (y : (pullback (simplicialUndercategoryProjection
      (SSet.const C' : (Δ[0] : SSet.{u}) ⟶ M)) (SSet.const E)) _⦋0⦌),
      (simplicialUndercategoryPointFiberIsoLeftMappingSpace C' E).inv.app (op ⦋0⦌)
        ((simplicialUndercategoryPointFiberIsoLeftMappingSpace C' E).hom.app (op ⦋0⦌) y) = y := by
    intro C' y
    exact ConcreteCategory.congr_hom
      (congr_app (simplicialUndercategoryPointFiberIsoLeftMappingSpace C' E).hom_inv_id (op ⦋0⦌)) y
  rw [hcancel]
  -- Reduce HEq on 0-simplices of pullbacks over `C' = C`.
  have hheq : ∀ (C' : M _⦋0⦌) (h : C' = C)
      (pt' : (pullback (simplicialUndercategoryProjection (SSet.const C' : (Δ[0] : SSet.{u}) ⟶ M))
        (SSet.const E)) _⦋0⦌),
      ((simplicialUndercategoryHomEquiv (SSet.const C' : (Δ[0] : SSet.{u}) ⟶ M) Δ[0]
        (SSet.const ((pullback.fst (simplicialUndercategoryProjection
          (SSet.const C' : (Δ[0] : SSet.{u}) ⟶ M)) (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)).app
            (op ⦋0⦌) pt') : (Δ[0] : SSet.{u}) ⟶ _)).val = f) →
      HEq pt' pt := by
    rintro C' rfl pt' hf'
    apply heq_of_eq
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply (simplicialUndercategoryHomEquiv (SSet.const C' : (Δ[0] : SSet.{u}) ⟶ M) Δ[0]).injective
      apply Subtype.ext
      have hL : SSet.yonedaEquiv.symm pt' ≫ pullback.fst _ _ =
          SSet.const ((pullback.fst (simplicialUndercategoryProjection (ptMap C')) (ptMap E)).app (op ⦋0⦌) pt') := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      have hR : SSet.yonedaEquiv.symm pt ≫ pullback.fst _ _ = SSet.const v := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      rw [hL, hR]
      exact hf'
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  apply hheq _ hC
  let C_a := (simplicialOvercategoryProjection (SSet.const E)).app (op ⦋0⦌) a
  have hfst : (pullback.fst (simplicialUndercategoryProjection (SSet.const C_a)) (SSet.const E)).app
      (op ⦋0⦌) (SSet.yonedaEquiv (pullback.lift
        ((simplicialUndercategoryHomEquiv (SSet.const C_a) Δ[0]).symm
          ⟨(simplicialOvercategoryHomEquiv (SSet.const E) Δ[0] (SSet.const a)).val, by
            have hproj := simplicialOvercategoryProjection_homEquiv (SSet.const E) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)
            exact hproj.symm.trans (SSet.const_comp a _)⟩) (𝟙 Δ[0]) (by
          rw [simplicialUndercategoryProjection_homEquiv, Category.id_comp, Equiv.apply_symm_apply]
          exact (simplicialOvercategoryHomEquiv (SSet.const E) Δ[0] (SSet.const a)).2))) =
      SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv (SSet.const C_a) Δ[0]).symm
        ⟨(simplicialOvercategoryHomEquiv (SSet.const E) Δ[0] (SSet.const a)).val, by
          have hproj := simplicialOvercategoryProjection_homEquiv (SSet.const E) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)
          exact hproj.symm.trans (SSet.const_comp a _)⟩) := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
  have hconst_y : ∀ {X : SSet.{u}} (k : (Δ[0] : SSet.{u}) ⟶ X),
      SSet.const (SSet.yonedaEquiv k) = k :=
    fun k ↦ SSet.yonedaEquiv.injective (yonedaEquiv_const_eq _)
  change ((simplicialUndercategoryHomEquiv (ptMap C_a) Δ[0])
    (SSet.const ((pullback.fst (simplicialUndercategoryProjection (ptMap C_a)) (ptMap E)).app
      (op ⦋0⦌) _))).val = f
  rw [hfst, hconst_y, Equiv.apply_symm_apply]
  change ((simplicialOvercategoryHomEquiv (ptMap E) Δ[0]) (SSet.const a)).val = f
  rw [haHom, Equiv.apply_symm_apply]

/-- Given `E_M ∈ M`, `a ∈ M_{/E_M}`, and a 0-simplex `u₁_ae` of `leftMappingSpace a (overIdVertex E_M)`
in `M_{/E_M}`, there is an edge in `leftMappingSpace (π₁ a) E_M` from `π₁(u₁_ae)` to
`overVertexToLeftMap E_M a`. -/
private theorem exists_edge_leftMappingSpace_of_over {M : SSet.{u}} (E_M : M _⦋0⦌)
    (a : (simplicialOvercategory (ptMap E_M)) _⦋0⦌)
    (u₁_ae : (leftMappingSpace a (overIdVertex E_M)) _⦋0⦌)
    (u₀_ae : (leftMappingSpace ((simplicialOvercategoryProjection (ptMap E_M)).app (op ⦋0⦌) a) E_M) _⦋0⦌)
    (hu₀ : HEq ((leftMappingSpacePostcomp (simplicialOvercategoryProjection (ptMap E_M)) a
      (overIdVertex E_M)).app (op ⦋0⦌) u₁_ae) u₀_ae) :
    ∃ γ : (Δ[1] : SSet.{u}) ⟶
        leftMappingSpace ((simplicialOvercategoryProjection (ptMap E_M)).app (op ⦋0⦌) a) E_M,
      stdSimplex.δ (1 : Fin 2) ≫ γ = SSet.const u₀_ae ∧
      stdSimplex.δ (0 : Fin 2) ≫ γ = SSet.const (overVertexToLeftMap E_M a) := by
  let M₁ := simplicialOvercategory (ptMap E_M)
  let π₁ : M₁ ⟶ M := simplicialOvercategoryProjection (ptMap E_M)
  let e₁ : M₁ _⦋0⦌ := overIdVertex E_M
  have he₁_proj : π₁.app (op ⦋0⦌) e₁ = E_M := overIdVertex_projection E_M
  let pt₁ := (simplicialUndercategoryPointFiberIsoLeftMappingSpace a e₁).inv.app (op ⦋0⦌) u₁_ae
  let v₁ := (pullback.fst (simplicialUndercategoryProjection (SSet.const a)) (SSet.const e₁)).app
    (op ⦋0⦌) pt₁
  let g₁ : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ M₁ :=
    (simplicialUndercategoryHomEquiv (SSet.const a : (Δ[0] : SSet.{u}) ⟶ M₁) Δ[0]
      (SSet.const v₁)).val
  have hg₁_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ g₁ = SSet.const a :=
    (simplicialUndercategoryHomEquiv (SSet.const a) Δ[0] (SSet.const v₁)).2
  have hg₁_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ g₁ = SSet.const e₁ := by
    rw [← simplicialUndercategoryProjection_homEquiv (SSet.const a) (SSet.const v₁ : (Δ[0] : SSet.{u}) ⟶ _)]
    have hv₁_eq : (SSet.const v₁ : (Δ[0] : SSet.{u}) ⟶ _) = SSet.const pt₁ ≫ pullback.fst _ _ :=
      (SSet.const_comp pt₁ _).symm
    rw [hv₁_eq, Category.assoc, pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ pullback.snd _ _) (𝟙 Δ[0]), Category.id_comp]
  let edge₁ : (Δ[1] : SSet.{u}) ⟶ M₁ := (simplicialJoinStdIso 0 0).inv ≫ g₁
  have hedge₁_0 : stdSimplex.δ (1 : Fin 2) ≫ edge₁ = SSet.const a := by
    dsimp only [edge₁]
    rw [← Category.assoc]
    have hδ1 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (simplicialJoinStdIso 0 0).inv = simplicialJoinInl Δ[0] Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]; exact congrArg stdSimplex.map (by decide)
    rw [hδ1, hg₁_inl]
  have hedge₁_1 : stdSimplex.δ (0 : Fin 2) ≫ edge₁ = SSet.const e₁ := by
    dsimp only [edge₁]
    rw [← Category.assoc]
    have hδ0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (simplicialJoinStdIso 0 0).inv = simplicialJoinInr Δ[0] Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]; exact congrArg stdSimplex.map (by decide)
    rw [hδ0, hg₁_inr]
  let σ : (Δ[2] : SSet.{u}) ⟶ M :=
    (simplicialJoinStdIso 1 0).inv ≫
      (simplicialOvercategoryHomEquiv (SSet.const E_M) Δ[1] edge₁).val
  -- Show `(simplicialOvercategoryHomEquiv (const E_M) Δ[0] (const e₁)).val = const E_M`.
  have he₁_const : (simplicialOvercategoryHomEquiv (SSet.const E_M) Δ[0]
      (SSet.const e₁)).val = SSet.const E_M := by
    have hsh := simplicialOvercategoryIsoShared_homEquiv (SSet.const E_M) (SSet.const e₁ : (Δ[0] : SSet.{u}) ⟶ _)
    have h1 : (SSet.const e₁ : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const E_M)) ≫
        (simplicialOvercategoryIsoShared (SSet.const E_M)).hom =
        SSet.yonedaEquiv.symm (pointOvercategoryIdentity E_M) := by
      rw [SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_const_eq, Equiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom
        (congr_app (simplicialOvercategoryIsoShared (SSet.const E_M)).inv_hom_id (op ⦋0⦌)) _
    rw [← hsh]
    erw [h1]
    let eAdj := (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction
      (Δ[0] : SSet.{u})).homEquiv Δ[0] (Under.mk (SSet.const E_M))
    let aId := eAdj.symm (SSet.yonedaEquiv.symm (pointOvercategoryIdentity E_M))
    have heq := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right
      aId (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    change ((eAdj aId).app _ (SSet.yonedaEquiv (𝟙 Δ[0]))).right = _ at heq
    rw [show eAdj aId = SSet.yonedaEquiv.symm (pointOvercategoryIdentity E_M) from
      eAdj.apply_symm_apply _] at heq
    have happ : (SSet.yonedaEquiv.symm (pointOvercategoryIdentity E_M)).app (op ⦋0⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = pointOvercategoryIdentity E_M := by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    rw [Equiv.symm_apply_apply] at heq
    erw [happ] at heq
    have hmapId : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (CategoryTheory.Prod.mkHom (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0])) = 𝟙 _ :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _
    erw [hmapId, Category.id_comp] at heq
    exact heq.symm.trans (LeanFormalizations.Quasicategories.pointOvercategoryIdentity_right E_M)
  have hσ_2 : stdSimplex.δ (2 : Fin 3) ≫ σ = edge₁ ≫ π₁ := by
    dsimp only [σ]
    rw [← Category.assoc, simplicialOvercategoryProjection_homEquiv]
    congr 1
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
    exact congrArg stdSimplex.map (by decide)
  have hσ_1 : stdSimplex.δ (1 : Fin 3) ≫ σ =
      (simplicialJoinStdIso 0 0).inv ≫
        (simplicialOvercategoryHomEquiv (SSet.const E_M) Δ[0] (SSet.const a)).val := by
    have hnat := simplicialOvercategoryHomEquiv_naturality (SSet.const E_M)
      (stdSimplex.δ (1 : Fin 2)) edge₁
    rw [hedge₁_0] at hnat
    dsimp only [σ]
    have hδ : (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
        (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (stdSimplex.δ (1 : Fin 2)) (𝟙 Δ[0])) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have hnatJ := simplicialJoinStdIso_naturality (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hnatJ
      change _ = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) (𝟙 Δ[0])) ≫
          (simplicialJoinStdIso (0 + 1) 0).hom
      rw [hnatJ, Iso.inv_hom_id_assoc]
      exact congrArg stdSimplex.map (by decide)
    rw [← Category.assoc, hδ, Category.assoc, hnat]
  have hσ_0 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.const E_M := by
    have hnat := simplicialOvercategoryHomEquiv_naturality (SSet.const E_M)
      (stdSimplex.δ (0 : Fin 2)) edge₁
    rw [hedge₁_1] at hnat
    have h1 : stdSimplex.δ (0 : Fin 3) ≫ σ =
        (simplicialJoinStdIso 0 0).inv ≫
          (simplicialOvercategoryHomEquiv (SSet.const E_M) Δ[0] (SSet.const e₁)).val := by
      dsimp only [σ]
      have hδ : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
          (simplicialJoinStdIso 1 0).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (stdSimplex.δ (0 : Fin 2)) (𝟙 Δ[0])) := by
        rw [Iso.comp_inv_eq, Category.assoc]
        have hnatJ := simplicialJoinStdIso_naturality (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
        rw [CategoryTheory.Functor.map_id] at hnatJ
        change _ = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) (𝟙 Δ[0])) ≫
            (simplicialJoinStdIso (0 + 1) 0).hom
        rw [hnatJ, Iso.inv_hom_id_assoc]
        exact congrArg stdSimplex.map (by decide)
      rw [← Category.assoc, hδ, Category.assoc, hnat]
    rw [h1, he₁_const, SSet.comp_const]
  -- View `σ` via `simplicialJoinStdIso 0 1` as a map `Δ[0] ⋆ Δ[1] ⟶ M` with `inl = const (π₁ a)`
  -- and `inr = const E_M`, yielding `γ : Δ[1] ⟶ leftMappingSpace (π₁ a) E_M`!
  let mσ : simplicialJoin (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ⟶ M :=
    (simplicialJoinStdIso 0 1).hom ≫ σ
  have hmσ_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ mσ =
      SSet.const (π₁.app (op ⦋0⦌) a) := by
    dsimp only [mσ]
    rw [← Category.assoc, simplicialJoinStdIso_inl]
    have hfac : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      change stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← stdSimplex.map_comp]; exact congrArg stdSimplex.map (by decide)
    rw [hfac, Category.assoc, hσ_2, ← Category.assoc, hedge₁_0, SSet.const_comp]
  have hmσ_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ mσ =
      SSet.const E_M := by
    dsimp only [mσ]
    rw [← Category.assoc, simplicialJoinStdIso_inr]
    have hfac : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) =
        stdSimplex.δ (0 : Fin 3) := congrArg stdSimplex.map (by decide)
    rw [hfac, hσ_0]
  let γ_u : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const (π₁.app (op ⦋0⦌) a)) :=
    (simplicialUndercategoryHomEquiv (SSet.const (π₁.app (op ⦋0⦌) a)) Δ[1]).symm ⟨mσ, hmσ_inl⟩
  have hγ_u_proj : γ_u ≫ simplicialUndercategoryProjection (SSet.const (π₁.app (op ⦋0⦌) a)) =
      SSet.const E_M := by
    rw [simplicialUndercategoryProjection_homEquiv]
    change simplicialJoinInr Δ[0] Δ[1] ≫
      ((simplicialUndercategoryHomEquiv _ Δ[1])
        ((simplicialUndercategoryHomEquiv _ Δ[1]).symm ⟨mσ, hmσ_inl⟩)).val = _
    rw [Equiv.apply_symm_apply]; exact hmσ_inr
  let γ_pb : (Δ[1] : SSet.{u}) ⟶
      pullback (simplicialUndercategoryProjection (SSet.const (π₁.app (op ⦋0⦌) a)))
        (SSet.const E_M) :=
    pullback.lift γ_u (stdSimplex.isTerminalObj₀.from Δ[1])
      (by rw [hγ_u_proj, SSet.comp_const])
  let γ : (Δ[1] : SSet.{u}) ⟶ leftMappingSpace (π₁.app (op ⦋0⦌) a) E_M :=
    γ_pb ≫ (simplicialUndercategoryPointFiberIsoLeftMappingSpace (π₁.app (op ⦋0⦌) a) E_M).hom
  refine ⟨γ, ?_, ?_⟩
  · apply (Iso.cancel_iso_hom_right _ _
      (simplicialUndercategoryPointFiberIsoLeftMappingSpace (π₁.app (op ⦋0⦌) a) E_M).symm).1
    dsimp only [γ]
    rw [Category.assoc, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply (simplicialUndercategoryHomEquiv (SSet.const (π₁.app (op ⦋0⦌) a)) Δ[0]).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality]
      dsimp only [γ_u]
      rw [Equiv.apply_symm_apply]
      have hL : simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (𝟙 Δ[0]) (stdSimplex.δ (1 : Fin 2))) ≫ mσ =
          g₁ ≫ π₁ := by
        dsimp only [mσ]
        have hnatJ := simplicialJoinStdIso_naturality (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
        rw [CategoryTheory.Functor.map_id] at hnatJ
        change simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (𝟙 Δ[0]) (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)))) ≫
          (simplicialJoinStdIso 0 (0 + 1)).hom ≫ σ = g₁ ≫ π₁
        rw [← Category.assoc, hnatJ, Category.assoc]
        have hmap : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) =
            stdSimplex.δ (2 : Fin 3) := congrArg stdSimplex.map (by decide)
        rw [hmap, hσ_2]
        dsimp only [edge₁]; rw [← Category.assoc, Iso.hom_inv_id_assoc]
      rw [hL]
      -- Compute RHS via `simplicialUndercategoryPointFiberIsoLeftMappingSpace_postcomp`.
      have hR_eq : ∀ (E' : M _⦋0⦌) (hE' : π₁.app (op ⦋0⦌) e₁ = E')
          (w : (leftMappingSpace (π₁.app (op ⦋0⦌) a) E') _⦋0⦌),
          HEq ((leftMappingSpacePostcomp π₁ a e₁).app (op ⦋0⦌) u₁_ae) w →
          (ptMap w ≫
            (simplicialUndercategoryPointFiberIsoLeftMappingSpace (π₁.app (op ⦋0⦌) a) E').inv ≫
              pullback.fst _ _) =
          (ptMap pt₁ ≫ pullback.fst _ _ ≫
            simplicialUndercategoryChange (SSet.const a) (𝟙 Δ[0]) π₁
              (by rw [Category.id_comp, SSet.const_comp])) := by
        rintro _ rfl w hw
        cases eq_of_heq hw
        have hnat := simplicialUndercategoryPointFiberIsoLeftMappingSpace_postcomp π₁ a e₁
        have hinv : leftMappingSpacePostcomp π₁ a e₁ ≫
            (simplicialUndercategoryPointFiberIsoLeftMappingSpace (π₁.app (op ⦋0⦌) a)
              (π₁.app (op ⦋0⦌) e₁)).inv =
            (simplicialUndercategoryPointFiberIsoLeftMappingSpace a e₁).inv ≫
              simplicialUndercategoryFiberChange (SSet.const a) (𝟙 Δ[0]) π₁
                (by rw [Category.id_comp, SSet.const_comp]) (SSet.const e₁)
                (by rw [SSet.const_comp]) := by
          rw [Iso.comp_inv_eq, Category.assoc]
          exact (Iso.eq_inv_comp _).2 hnat.symm
        calc ptMap ((leftMappingSpacePostcomp π₁ a e₁).app (op ⦋0⦌) u₁_ae) ≫
              (simplicialUndercategoryPointFiberIsoLeftMappingSpace
                (π₁.app (op ⦋0⦌) a) (π₁.app (op ⦋0⦌) e₁)).inv ≫ pullback.fst _ _
            = (ptMap u₁_ae ≫ leftMappingSpacePostcomp π₁ a e₁ ≫
                (simplicialUndercategoryPointFiberIsoLeftMappingSpace
                  (π₁.app (op ⦋0⦌) a) (π₁.app (op ⦋0⦌) e₁)).inv) ≫ pullback.fst _ _ := by
              dsimp only [ptMap]
              rw [← SSet.const_comp u₁_ae]
              simp only [Category.assoc]
          _ = (ptMap u₁_ae ≫ (simplicialUndercategoryPointFiberIsoLeftMappingSpace a e₁).inv) ≫
                (simplicialUndercategoryFiberChange (SSet.const a) (𝟙 Δ[0]) π₁
                  (by rw [Category.id_comp, SSet.const_comp]) (SSet.const e₁)
                  (by rw [SSet.const_comp]) ≫ pullback.fst _ _) := by
              simp only [hinv, Category.assoc]
          _ = _ := by
              dsimp only [ptMap]
              rw [SSet.const_comp u₁_ae, simplicialUndercategoryFiberChange_fst]
      rw [Category.assoc, hR_eq E_M he₁_proj u₀_ae hu₀, ← Category.assoc,
        simplicialUndercategoryHomEquiv_change]
      dsimp only [ptMap]
      rw [SSet.const_comp pt₁]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, v₁, g₁]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply (Iso.cancel_iso_hom_right _ _
      (simplicialUndercategoryPointFiberIsoLeftMappingSpace (π₁.app (op ⦋0⦌) a) E_M).symm).1
    dsimp only [γ, overVertexToLeftMap]
    rw [Category.assoc, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]
    rw [SSet.const_comp]
    have hcancel_ov : ∀ y, (simplicialUndercategoryPointFiberIsoLeftMappingSpace
        (π₁.app (op ⦋0⦌) a) E_M).inv.app (op ⦋0⦌)
          ((simplicialUndercategoryPointFiberIsoLeftMappingSpace
            (π₁.app (op ⦋0⦌) a) E_M).hom.app (op ⦋0⦌) y) = y := fun y ↦
      ConcreteCategory.congr_hom
        (congr_app (simplicialUndercategoryPointFiberIsoLeftMappingSpace
          (π₁.app (op ⦋0⦌) a) E_M).hom_inv_id (op ⦋0⦌)) y
    rw [hcancel_ov]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply (simplicialUndercategoryHomEquiv (SSet.const (π₁.app (op ⦋0⦌) a)) Δ[0]).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality]
      dsimp only [γ_u]
      rw [Equiv.apply_symm_apply]
      have hL : simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (𝟙 Δ[0]) (stdSimplex.δ (0 : Fin 2))) ≫ mσ =
          (simplicialOvercategoryHomEquiv (SSet.const E_M) Δ[0] (SSet.const a)).val := by
        dsimp only [mσ]
        have hnatJ := simplicialJoinStdIso_naturality (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
        rw [CategoryTheory.Functor.map_id] at hnatJ
        change simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (𝟙 Δ[0]) (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)))) ≫
          (simplicialJoinStdIso 0 (0 + 1)).hom ≫ σ = _
        rw [← Category.assoc, hnatJ, Category.assoc]
        have hmap : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) =
            stdSimplex.δ (1 : Fin 3) := congrArg stdSimplex.map (by decide)
        rw [hmap, hσ_1, Iso.hom_inv_id_assoc]
      rw [hL]
      have hR_fst : ∀ (f : (Δ[0] : SSet.{u}) ⟶
          simplicialUndercategory (ptMap (π₁.app (op ⦋0⦌) a)))
          (w : f ≫ simplicialUndercategoryProjection (ptMap (π₁.app (op ⦋0⦌) a)) =
            𝟙 Δ[0] ≫ ptMap E_M),
          (ptMap (SSet.yonedaEquiv (pullback.lift f (𝟙 Δ[0]) w))) ≫ pullback.fst _ _ = f := by
        intro f w
        have h1 : ptMap (SSet.yonedaEquiv (pullback.lift f (𝟙 Δ[0]) w)) =
            pullback.lift f (𝟙 Δ[0]) w :=
          SSet.yonedaEquiv.injective (yonedaEquiv_const_eq _)
        rw [h1, pullback.lift_fst]
      rw [hR_fst, Equiv.apply_symm_apply]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Existence of a 0-simplex in a pullback of simplicial sets from compatible 0-simplices. -/
private theorem exists_pullback_vertex {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (x : X _⦋0⦌) (y : Y _⦋0⦌) (h : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) y) :
    ∃ z : (pullback f g) _⦋0⦌,
      (pullback.fst f g).app (op ⦋0⦌) z = x ∧ (pullback.snd f g).app (op ⦋0⦌) z = y := by
  let zHom : (Δ[0] : SSet.{u}) ⟶ pullback f g :=
    pullback.lift (ptMap x) (ptMap y) (by rw [SSet.const_comp, SSet.const_comp, h])
  refine ⟨SSet.yonedaEquiv zHom, ?_, ?_⟩
  · have := SSet.yonedaEquiv_comp zHom (pullback.fst f g)
    rw [pullback.lift_fst, yonedaEquiv_const_eq] at this; exact this.symm
  · have := SSet.yonedaEquiv_comp zHom (pullback.snd f g)
    rw [pullback.lift_snd, yonedaEquiv_const_eq] at this; exact this.symm

/-- Base-change invariance of fibers of `leftMappingSpacePostcomp` across any pullback square. -/
private theorem isWeaklyContractible_leftMappingSpace_fiber_of_isPullback
    {P X Y Z : SSet.{u}} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback p₁ p₂ f g) (u v : P _⦋0⦌)
    (x₀ y₀ : X _⦋0⦌) (hx : p₁.app (op ⦋0⦌) u = x₀) (hy : p₁.app (op ⦋0⦌) v = y₀)
    (uY vY : Y _⦋0⦌) (huY : p₂.app (op ⦋0⦌) u = uY) (hvY : p₂.app (op ⦋0⦌) v = vY)
    (wP : (leftMappingSpace (p₂.app (op ⦋0⦌) u) (p₂.app (op ⦋0⦌) v)) _⦋0⦌)
    (wY : (leftMappingSpace uY vY) _⦋0⦌) (hwPY : HEq wP wY)
    (wZ : (leftMappingSpace (f.app (op ⦋0⦌) x₀) (f.app (op ⦋0⦌) y₀)) _⦋0⦌)
    (hwYZ : HEq ((leftMappingSpacePostcomp g uY vY).app (op ⦋0⦌) wY) wZ) :
    IsWeaklyContractible (pullback (leftMappingSpacePostcomp p₂ u v) (ptMap wP)) ↔
      IsWeaklyContractible (pullback (leftMappingSpacePostcomp f x₀ y₀) (ptMap wZ)) := by
  subst hx; subst hy; subst huY; subst hvY
  cases eq_of_heq hwPY
  have hu : f.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) u) = g.app (op ⦋0⦌) (p₂.app (op ⦋0⦌) u) := by
    simpa [sset_map_comp_apply] using ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) u
  have hv : f.app (op ⦋0⦌) (p₁.app (op ⦋0⦌) v) = g.app (op ⦋0⦌) (p₂.app (op ⦋0⦌) v) := by
    simpa [sset_map_comp_apply] using ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v
  have hpb := isPullback_leftMappingSpacePostcomp_of_isPullback sq u v
  have hpaste : IsPullback
      (pullback.fst (leftMappingSpacePostcomp p₂ u v) (ptMap wP) ≫ leftMappingSpacePostcomp p₁ u v)
      (pullback.snd (leftMappingSpacePostcomp p₂ u v) (ptMap wP))
      (leftMappingSpacePostcomp f (p₁.app (op ⦋0⦌) u) (p₁.app (op ⦋0⦌) v))
      (ptMap wP ≫ leftMappingSpacePostcomp g (p₂.app (op ⦋0⦌) u) (p₂.app (op ⦋0⦌) v) ≫
        eqToHom (by rw [hu, hv])) :=
    (IsPullback.of_hasPullback _ _).paste_horiz hpb
  have heq_wZ : ((leftMappingSpacePostcomp g (p₂.app (op ⦋0⦌) u) (p₂.app (op ⦋0⦌) v) ≫
      eqToHom (by rw [hu, hv])).app (op ⦋0⦌) wP) = wZ := by
    apply eq_of_heq
    have htr : ∀ {a b a' b' : Z _⦋0⦌} (ha : a = a') (hb : b = b')
        (z : (leftMappingSpace a b) _⦋0⦌),
        HEq ((eqToHom (by rw [ha, hb]) : leftMappingSpace a b ⟶ leftMappingSpace a' b').app (op ⦋0⦌) z) z := by
      rintro a b _ _ rfl rfl z; exact HEq.rfl
    exact (htr hu.symm hv.symm _).trans hwYZ
  have hconst : ptMap wP ≫ leftMappingSpacePostcomp g (p₂.app (op ⦋0⦌) u) (p₂.app (op ⦋0⦌) v) ≫
      eqToHom (by rw [hu, hv]) = ptMap wZ := by
    rw [SSet.const_comp, heq_wZ]
  rw [hconst] at hpaste
  exact isWeaklyContractible_iff_of_iso hpaste.isoPullback

/-- Step (C) of Proposition B.3.2: reduce `leftMappingSpace c'₂ e'₂` in `M'₂` to `MiddleSliceFiber`. -/
private theorem flatRecognition_stepC {M M' : SSet.{u}} (p : M ⟶ Δ[2])
    (hp : innerFibrations p)
    (i : ((horn 2 (1 : Fin 3)).preimage p : SSet.{u}) ⟶ M') (q : M' ⟶ M)
    (hiq : i ≫ q = ((horn 2 (1 : Fin 3)).preimage p).ι)
    (hi_anod : SSet.innerAnodyneExtensions i) (hq_ifib : innerFibrations q)
    (hq_bij : Function.Bijective (q.app (op ⦋0⦌)))
    (E_M : M _⦋0⦌) (hEM : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) E_M) = 2)
    (a : (simplicialOvercategory (ptMap E_M)) _⦋0⦌)
    (ha : stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection (ptMap E_M) ≫ p).app (op ⦋0⦌) a) = 0)
    (e₂ : (simplicialUndercategory (ptMap a)) _⦋0⦌)
    (he₂_proj : (simplicialUndercategoryProjection (ptMap a)).app (op ⦋0⦌) e₂ = overIdVertex E_M)
    (c'₂ e'₂ : (pullback (pullback.snd q (simplicialOvercategoryProjection (ptMap E_M)))
      (simplicialUndercategoryProjection (ptMap a))) _⦋0⦌)
    (hc'₂_q₂ : (pullback.snd (pullback.snd q (simplicialOvercategoryProjection (ptMap E_M)))
      (simplicialUndercategoryProjection (ptMap a))).app (op ⦋0⦌) c'₂ = underIdVertex a)
    (he'₂_q₂ : (pullback.snd (pullback.snd q (simplicialOvercategoryProjection (ptMap E_M)))
      (simplicialUndercategoryProjection (ptMap a))).app (op ⦋0⦌) e'₂ = e₂) :
    IsWeaklyContractible (leftMappingSpace c'₂ e'₂) ↔
      IsWeaklyContractible (MiddleSliceFiber p E_M a) := by
  have : InnerFibration p := (innerFibration_iff p).2 hp
  have : M.Quasicategory := quasicategory_of_innerFibration p
  have : InnerFibration q := (innerFibration_iff q).2 hq_ifib
  have : M'.Quasicategory := quasicategory_of_innerFibration q
  let i₀ : ((horn 2 (1 : Fin 3)).preimage p : SSet.{u}) ⟶ M := ((horn 2 (1 : Fin 3)).preimage p).ι
  let M₁ := simplicialOvercategory (ptMap E_M)
  let π₁ : M₁ ⟶ M := simplicialOvercategoryProjection (ptMap E_M)
  have hπ₁_irf : IsRightFibration π₁ := isRightFibration_simplicialOvercategoryProjection (ptMap E_M)
  have hπ₁_cart : IsCartesianFibration π₁ := IsRightFibration.isCartesianFibration hπ₁_irf
  have hπ₁_ifib : innerFibrations π₁ := by
    intro A B j hj; rw [innerHornInclusions_eq_iSup] at hj
    simp only [MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨k, hk0, _⟩⟩ := hj; exact hπ₁_irf (n + 1) k hk0
  have : InnerFibration π₁ := (innerFibration_iff π₁).2 hπ₁_ifib
  have : M₁.Quasicategory := quasicategory_of_innerFibration π₁
  let M'₁ := pullback q π₁
  let q₁ : M'₁ ⟶ M₁ := pullback.snd q π₁
  let r₁ : M'₁ ⟶ M' := pullback.fst q π₁
  have hq₁_ifib : innerFibrations q₁ := innerFibrations.of_isPullback (IsPullback.of_hasPullback q π₁) hq_ifib
  have : InnerFibration q₁ := (innerFibration_iff q₁).2 hq₁_ifib
  have : M'₁.Quasicategory := quasicategory_of_innerFibration q₁
  let e₁ : M₁ _⦋0⦌ := overIdVertex E_M
  have he₁_proj : π₁.app (op ⦋0⦌) e₁ = E_M := overIdVertex_projection E_M
  have he₁_fin : IsFinal M₁ e₁ := isFinal_overIdVertex E_M
  let M₂ := simplicialUndercategory (ptMap a)
  let π₂ : M₂ ⟶ M₁ := simplicialUndercategoryProjection (ptMap a)
  have hπ₂_ilf : IsLeftFibration π₂ := isLeftFibration_simplicialUndercategoryProjection (ptMap a)
  have hπ₂_lf : leftFibrations π₂ := (isLeftFibration_iff_leftFibrations π₂).1 hπ₂_ilf
  have hπ₂_ifib : innerFibrations π₂ := by
    intro A B j hj; rw [innerHornInclusions_eq_iSup] at hj
    simp only [MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨k, _, hkn⟩⟩ := hj; exact hπ₂_ilf (n + 1) k hkn
  have : InnerFibration π₂ := (innerFibration_iff π₂).2 hπ₂_ifib
  have : M₂.Quasicategory := quasicategory_of_innerFibration π₂
  let M'₂ := pullback q₁ π₂
  let q₂ : M'₂ ⟶ M₂ := pullback.snd q₁ π₂
  let r₂ : M'₂ ⟶ M'₁ := pullback.fst q₁ π₂
  have hq₂_ifib : innerFibrations q₂ := innerFibrations.of_isPullback (IsPullback.of_hasPullback q₁ π₂) hq₁_ifib
  have : InnerFibration q₂ := (innerFibration_iff q₂).2 hq₂_ifib
  have : M'₂.Quasicategory := quasicategory_of_innerFibration q₂
  let c₂ : M₂ _⦋0⦌ := underIdVertex a
  have hc₂_proj : π₂.app (op ⦋0⦌) c₂ = a := underIdVertex_projection a
  have hc₂_init : IsInitial M₂ c₂ := isInitial_underIdVertex a
  have he₂_fin : IsFinal M₂ e₂ :=
    isFinal_simplicialUndercategory_of_isFinal_projection (ptMap a) e₂ (he₂_proj.symm ▸ he₁_fin)
  let p₂ : M₂ ⟶ Δ[2] := π₂ ≫ π₁ ≫ p
  let X₁_sub : M₁.Subcomplex := ((horn 2 (1 : Fin 3)).preimage p).preimage π₁
  let X₂_sub : M₂.Subcomplex := X₁_sub.preimage π₂
  let pX₂ : (X₂_sub : SSet.{u}) ⟶ (horn 2 (1 : Fin 3) : SSet.{u}) :=
    subcomplexPreimageLift X₁_sub π₂ ≫
      subcomplexPreimageLift ((horn 2 (1 : Fin 3)).preimage p) π₁ ≫
        subcomplexPreimageLift (horn 2 (1 : Fin 3)) p
  have hpX₂_ι : pX₂ ≫ (horn 2 (1 : Fin 3)).ι = X₂_sub.ι ≫ p₂ := by
    calc pX₂ ≫ (horn 2 (1 : Fin 3)).ι
        = subcomplexPreimageLift X₁_sub π₂ ≫
            subcomplexPreimageLift ((horn 2 (1 : Fin 3)).preimage p) π₁ ≫
              (subcomplexPreimageLift (horn 2 (1 : Fin 3)) p ≫ (horn 2 (1 : Fin 3)).ι) := by
          simp only [pX₂, Category.assoc]
      _ = subcomplexPreimageLift X₁_sub π₂ ≫
            (subcomplexPreimageLift ((horn 2 (1 : Fin 3)).preimage p) π₁ ≫
              ((horn 2 (1 : Fin 3)).preimage p).ι) ≫ p := by
          rw [subcomplexPreimageLift_ι, Category.assoc]
      _ = (subcomplexPreimageLift X₁_sub π₂ ≫ X₁_sub.ι) ≫ π₁ ≫ p := by
          rw [subcomplexPreimageLift_ι, Category.assoc, Category.assoc]
      _ = X₂_sub.ι ≫ p₂ := by rw [subcomplexPreimageLift_ι, Category.assoc]
  -- Pull back `i : X₀ ⟶ M'` along `π₁` (Cartesian fib), then `π₂` (left fib), to get `f₂ : X₂_sub ⟶ M'₂`.
  let f₁ : (X₁_sub : SSet.{u}) ⟶ M'₁ :=
    pullback.lift
      (subcomplexPreimageLift ((horn 2 (1 : Fin 3)).preimage p) π₁ ≫ i)
      X₁_sub.ι
      (by
        rw [Category.assoc, hiq]
        exact (subcomplexPreimageLift_ι ((horn 2 (1 : Fin 3)).preimage p) π₁).symm)
  have hf₁_pb : IsPullback f₁ (subcomplexPreimageLift ((horn 2 (1 : Fin 3)).preimage p) π₁)
      r₁ i := by
    have hcomp : IsPullback X₁_sub.ι (subcomplexPreimageLift ((horn 2 (1 : Fin 3)).preimage p) π₁)
        π₁ i₀ := isPullback_subcomplex_preimage ((horn 2 (1 : Fin 3)).preimage p) π₁
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback q π₁).flip
    have hf₁_snd : f₁ ≫ pullback.snd q π₁ = X₁_sub.ι := pullback.lift_snd _ _ _
    rw [hf₁_snd, hiq]
    exact hcomp
  have hf₁_ce : SSet.categoricalEquivalences f₁ := by
    have hr₁_cart : IsCartesianFibration r₁ :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q π₁).flip hπ₁_cart
    have hce := (hr₁_cart.isCategoricalEquivalence_pullback_fst
      (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hi_anod)).categoricalEquivalences
    exact (SSet.categoricalEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk hf₁_pb.isoPullback (Iso.refl _) (by simp))).2 hce
  let f₂ : (X₂_sub : SSet.{u}) ⟶ M'₂ :=
    pullback.lift
      (subcomplexPreimageLift X₁_sub π₂ ≫ f₁)
      X₂_sub.ι
      (by
        rw [Category.assoc]
        have hf₁_snd : f₁ ≫ q₁ = X₁_sub.ι := pullback.lift_snd _ _ _
        rw [hf₁_snd]
        exact (subcomplexPreimageLift_ι X₁_sub π₂).symm)
  have hf₂_pb : IsPullback f₂ (subcomplexPreimageLift X₁_sub π₂) r₂ f₁ := by
    have hcomp : IsPullback X₂_sub.ι (subcomplexPreimageLift X₁_sub π₂) π₂ X₁_sub.ι :=
      isPullback_subcomplex_preimage X₁_sub π₂
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback q₁ π₂).flip
    have hf₁_snd : f₁ ≫ q₁ = X₁_sub.ι := pullback.lift_snd _ _ _
    have hf₂_snd : f₂ ≫ pullback.snd q₁ π₂ = X₂_sub.ι := pullback.lift_snd _ _ _
    rw [hf₂_snd, hf₁_snd]
    exact hcomp
  have hf₂_ce : SSet.categoricalEquivalences f₂ := by
    have hr₂_lf : leftFibrations r₂ :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback q₁ π₂).flip hπ₂_lf
    have hce := (isCategoricalEquivalence_pullback_fst_of_leftFibration
      ((isLeftFibration_iff_leftFibrations r₂).2 hr₂_lf)
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f₁).2 hf₁_ce)).categoricalEquivalences
    exact (SSet.categoricalEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk hf₂_pb.isoPullback (Iso.refl _) (by simp))).2 hce
  -- `q₂` is injective on 0-simplices (since `q` is).
  have hq₂_inj : Function.Injective (q₂.app (op ⦋0⦌)) := by
    intro x y hxy
    have hq₁_inj : Function.Injective (q₁.app (op ⦋0⦌)) := by
      intro x₁ y₁ h₁
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        apply hq_bij.1
        have hc1 := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := q) (g := π₁)) (op ⦋0⦌)) x₁
        have hc2 := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := q) (g := π₁)) (op ⦋0⦌)) y₁
        have hL1 : q.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x₁ ≫ r₁)) =
            (pullback.fst q π₁ ≫ q).app (op ⦋0⦌) x₁ := by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
        have hL2 : q.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm y₁ ≫ r₁)) =
            (pullback.fst q π₁ ≫ q).app (op ⦋0⦌) y₁ := by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
        rw [hL1, hL2, hc1, hc2]
        change π₁.app (op ⦋0⦌) (q₁.app (op ⦋0⦌) x₁) = π₁.app (op ⦋0⦌) (q₁.app (op ⦋0⦌) y₁)
        rw [h₁]
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        exact h₁
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      apply hq₁_inj
      have hc1 := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := q₁) (g := π₂)) (op ⦋0⦌)) x
      have hc2 := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := q₁) (g := π₂)) (op ⦋0⦌)) y
      have hL1 : q₁.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ r₂)) =
          (pullback.fst q₁ π₂ ≫ q₁).app (op ⦋0⦌) x := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      have hL2 : q₁.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm y ≫ r₂)) =
          (pullback.fst q₁ π₂ ≫ q₁).app (op ⦋0⦌) y := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      rw [hL1, hL2, hc1, hc2]
      change π₂.app (op ⦋0⦌) (q₂.app (op ⦋0⦌) x) = π₂.app (op ⦋0⦌) (q₂.app (op ⦋0⦌) y)
      rw [hxy]
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hxy
  -- Identify the `0,1`, `1,2`, and `1` faces of `X₂_sub` with those of `M₂`.
  have hc₂_p₂ : stdSimplex.obj₀Equiv (p₂.app (op ⦋0⦌) c₂) = 0 := by
    change stdSimplex.obj₀Equiv ((π₁ ≫ p).app (op ⦋0⦌) (π₂.app (op ⦋0⦌) c₂)) = 0
    rw [hc₂_proj]; exact ha
  have he₂_p₂ : stdSimplex.obj₀Equiv (p₂.app (op ⦋0⦌) e₂) = 2 := by
    change stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) (π₁.app (op ⦋0⦌) (π₂.app (op ⦋0⦌) e₂))) = 2
    rw [he₂_proj, he₁_proj]; exact hEM
  let hface_iso : ∀ (T : Finset (Fin 3)), stdSimplex.face T ≤ horn 2 (1 : Fin 3) →
      (((stdSimplex.face T).preimage (pX₂ ≫ (horn 2 (1 : Fin 3)).ι) : SSet.{u}) ≅
        ((stdSimplex.face T).preimage p₂ : SSet.{u})) := fun T hT ↦
    { hom := { app := fun m ↦ TypeCat.ofHom fun x ↦ ⟨x.1.1, by
                 have hx : (pX₂ ≫ (horn 2 (1 : Fin 3)).ι).app m x.1 ∈ (stdSimplex.face T).obj m := x.2
                 rwa [ConcreteCategory.congr_hom (congr_app hpX₂_ι m) x.1] at hx⟩
               naturality := fun _ _ _ ↦ rfl }
      inv := { app := fun m ↦ TypeCat.ofHom fun x ↦ ⟨⟨x.1, hT m x.2⟩, by
                 change (pX₂ ≫ (horn 2 (1 : Fin 3)).ι).app m ⟨x.1, hT m x.2⟩ ∈ (stdSimplex.face T).obj m
                 rw [ConcreteCategory.congr_hom (congr_app hpX₂_ι m) ⟨x.1, hT m x.2⟩]
                 exact x.2⟩
               naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := by ext m x; rfl
      inv_hom_id := by ext m x; rfl }
  have hT01_le : stdSimplex.face ({0, 1} : Finset (Fin 3)) ≤ horn 2 (1 : Fin 3) := by
    rintro ⟨m⟩ x hx; induction m using SimplexCategory.rec with | _ m =>
    rw [stdSimplex.mem_face_iff] at hx; rw [mem_horn_iff_notMem_range]
    refine ⟨2, by decide, ?_⟩; rintro ⟨j, hj⟩; have := hx j; rw [hj] at this; simp at this
  have hT12_le : stdSimplex.face ({1, 2} : Finset (Fin 3)) ≤ horn 2 (1 : Fin 3) := by
    rintro ⟨m⟩ x hx; induction m using SimplexCategory.rec with | _ m =>
    rw [stdSimplex.mem_face_iff] at hx; rw [mem_horn_iff_notMem_range]
    refine ⟨0, by decide, ?_⟩; rintro ⟨j, hj⟩; have := hx j; rw [hj] at this; simp at this
  have hT1_le : stdSimplex.face ({1} : Finset (Fin 3)) ≤ horn 2 (1 : Fin 3) :=
    le_trans (fun ⟨m⟩ x hx ↦ by
      induction m using SimplexCategory.rec with | _ m =>
      rw [stdSimplex.mem_face_iff] at hx ⊢; intro j; simp [hx j]) hT01_le
  have hc₂_mem01 : p₂.app (op ⦋0⦌) c₂ ∈ (stdSimplex.face ({0, 1} : Finset (Fin 3))).obj (op ⦋0⦌) := by
    rw [stdSimplex.mem_face_iff]; intro j; fin_cases j
    change (p₂.app (op ⦋0⦌) c₂) (0 : Fin 1) ∈ ({0, 1} : Finset (Fin 3))
    have h0 : (p₂.app (op ⦋0⦌) c₂) (0 : Fin 1) = 0 := hc₂_p₂
    rw [h0]; decide
  have he₂_mem12 : p₂.app (op ⦋0⦌) e₂ ∈ (stdSimplex.face ({1, 2} : Finset (Fin 3))).obj (op ⦋0⦌) := by
    rw [stdSimplex.mem_face_iff]; intro j; fin_cases j
    change (p₂.app (op ⦋0⦌) e₂) (0 : Fin 1) ∈ ({1, 2} : Finset (Fin 3))
    have h2 : (p₂.app (op ⦋0⦌) e₂) (0 : Fin 1) = 2 := he₂_p₂
    rw [h2]; decide
  let cX : ((stdSimplex.face ({0, 1} : Finset (Fin 3))).preimage (pX₂ ≫ (horn 2 1).ι) : SSet.{u}) _⦋0⦌ :=
    (hface_iso {0, 1} hT01_le).inv.app (op ⦋0⦌) ⟨c₂, hc₂_mem01⟩
  let eX : ((stdSimplex.face ({1, 2} : Finset (Fin 3))).preimage (pX₂ ≫ (horn 2 1).ι) : SSet.{u}) _⦋0⦌ :=
    (hface_iso {1, 2} hT12_le).inv.app (op ⦋0⦌) ⟨e₂, he₂_mem12⟩
  have hcX_la : leftAnodyneExtensions (SSet.const cX : (Δ[0] : SSet.{u}) ⟶ _) := by
    have hinitM : IsInitial ((stdSimplex.face ({0, 1} : Finset (Fin 3))).preimage p₂ : SSet.{u})
        ⟨c₂, hc₂_mem01⟩ := by
      have heq := preimage_face_eq_fullSubcategory p₂ ({0, 1} : Finset (Fin 3))
      have hmem : c₂ ∈ (fullSubcategory M₂ (fun x ↦
          stdSimplex.obj₀Equiv (p₂.app (op ⦋0⦌) (HomotopyCategory.objEquiv x)) ∈
            ({0, 1} : Finset (Fin 3)))).obj (op ⦋0⦌) := by
        rw [← heq]; exact hc₂_mem01
      exact isInitial_of_iso (Subcomplex.eqToIso heq.symm)
        (isInitial_fullSubcategory_of_isInitial _ hc₂_init hmem)
    have hinitX : IsInitial _ cX :=
      isInitial_of_iso (hface_iso {0, 1} hT01_le).symm hinitM
    exact hinitX.leftAnodyneExtensions_point
  have heX_ra : rightAnodyneExtensions (SSet.const eX : (Δ[0] : SSet.{u}) ⟶ _) := by
    have hfinM : IsFinal ((stdSimplex.face ({1, 2} : Finset (Fin 3))).preimage p₂ : SSet.{u})
        ⟨e₂, he₂_mem12⟩ := by
      have heq := preimage_face_eq_fullSubcategory p₂ ({1, 2} : Finset (Fin 3))
      have hmem : e₂ ∈ (fullSubcategory M₂ (fun x ↦
          stdSimplex.obj₀Equiv (p₂.app (op ⦋0⦌) (HomotopyCategory.objEquiv x)) ∈
            ({1, 2} : Finset (Fin 3)))).obj (op ⦋0⦌) := by
        rw [← heq]; exact he₂_mem12
      exact isFinal_of_iso (Subcomplex.eqToIso heq.symm)
        (isFinal_fullSubcategory_of_isFinal _ he₂_fin hmem)
    have hfinX : IsFinal _ eX :=
      isFinal_of_iso (hface_iso {1, 2} hT12_le).symm hfinM
    exact hfinX.rightAnodyneExtensions_point
  have hf₂_cX : f₂.app (op ⦋0⦌) cX.1 = c'₂ := by
    apply hq₂_inj
    have hsnd : f₂ ≫ q₂ = X₂_sub.ι := pullback.lift_snd _ _ _
    have h1 := ConcreteCategory.congr_hom (congr_app hsnd (op ⦋0⦌)) cX.1
    exact h1.trans hc'₂_q₂.symm
  have hf₂_eX : f₂.app (op ⦋0⦌) eX.1 = e'₂ := by
    apply hq₂_inj
    have hsnd : f₂ ≫ q₂ = X₂_sub.ι := pullback.lift_snd _ _ _
    have h1 := ConcreteCategory.congr_hom (congr_app hsnd (op ⦋0⦌)) eX.1
    exact h1.trans he'₂_q₂.symm
  have hB37 := isWeaklyContractible_leftMappingSpace_of_hornTwoOne pX₂ f₂ hf₂_ce cX hcX_la eX heX_ra
  rw [hf₂_cX, hf₂_eX] at hB37
  -- Identify `((stdSimplex.face {1}).preimage p₂)` with `MiddleSliceFiber p E_M a`.
  have hmid_iso : ((stdSimplex.face ({1} : Finset (Fin 3))).preimage p₂ : SSet.{u}) ≅
      MiddleSliceFiber p E_M a := by
    have hpb_mid : IsPullback ((stdSimplex.face ({1} : Finset (Fin 3))).preimage p₂).ι
        (stdSimplex.isTerminalObj₀.from _) p₂
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
      have hsq := isPullback_subcomplex_preimage (stdSimplex.face ({1} : Finset (Fin 3))) p₂
      let e1 : (stdSimplex.face ({1} : Finset (Fin 3)) : SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
        { hom := stdSimplex.isTerminalObj₀.from _
          inv := (stdSimplex.face ({1} : Finset (Fin 3))).lift
            (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) (by
              rintro ⟨m⟩ _ ⟨x, rfl⟩
              induction m using SimplexCategory.rec with | _ m =>
              rw [stdSimplex.mem_face_iff]; intro j
              change (1 : Fin 3) ∈ ({1} : Finset (Fin 3)); decide)
          hom_inv_id := by
            ext ⟨m⟩ ⟨x, hx⟩
            induction m using SimplexCategory.rec with | _ m =>
            apply Subtype.ext; apply stdSimplex.ext; intro j
            rw [stdSimplex.mem_face_iff] at hx
            have hj := hx j; simp at hj; exact hj.symm
          inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
      exact IsPullback.of_iso hsq (Iso.refl _) (Iso.refl _) e1 (Iso.refl _)
        (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
        (by
          apply (Iso.cancel_iso_hom_left e1.symm _ _).1
          rw [Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id]
          dsimp only [e1]
          exact Subcomplex.lift_ι _ _)
    exact hpb_mid.isoPullback
  exact hB37.trans ((isWeaklyContractible_iff_of_iso (hface_iso {1} hT1_le)).trans
    (isWeaklyContractible_iff_of_iso hmid_iso))

private theorem flatRecognition_fiber_iff {M M' : SSet.{u}} (p : M ⟶ Δ[2])
    (hp : innerFibrations p)
    (i : ((horn 2 (1 : Fin 3)).preimage p : SSet.{u}) ⟶ M') (q : M' ⟶ M)
    (hiq : i ≫ q = ((horn 2 (1 : Fin 3)).preimage p).ι)
    (hi_anod : SSet.innerAnodyneExtensions i) (hq_ifib : innerFibrations q)
    (hq_bij : Function.Bijective (q.app (op ⦋0⦌)))
    (E : M' _⦋0⦌) (hEM : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) (q.app (op ⦋0⦌) E)) = 2)
    (a : (simplicialOvercategory (SSet.const (q.app (op ⦋0⦌) E) : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌)
    (ha : stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection (SSet.const (q.app (op ⦋0⦌) E)) ≫ p).app (op ⦋0⦌) a) = 0)
    (C : M' _⦋0⦌) (hC : (simplicialOvercategoryProjection (ptMap (q.app (op ⦋0⦌) E))).app (op ⦋0⦌) a = q.app (op ⦋0⦌) C) :
    IsWeaklyContractible (pullback (leftMappingSpacePostcomp q C E)
      (ptMap (hC ▸ overVertexToLeftMap (q.app (op ⦋0⦌) E) a))) ↔
    IsWeaklyContractible (MiddleSliceFiber p (q.app (op ⦋0⦌) E) a) := by
  have : InnerFibration p := (innerFibration_iff p).2 hp
  have : M.Quasicategory := quasicategory_of_innerFibration p
  have : InnerFibration q := (innerFibration_iff q).2 hq_ifib
  have : M'.Quasicategory := quasicategory_of_innerFibration q
  let i₀ : ((horn 2 (1 : Fin 3)).preimage p : SSet.{u}) ⟶ M := ((horn 2 (1 : Fin 3)).preimage p).ι
  let E_M : M _⦋0⦌ := q.app (op ⦋0⦌) E
  -- First base change along the right fibration `π₁ : M₁ = M_{/E_M} ⟶ M`.
  let M₁ := simplicialOvercategory (ptMap E_M)
  let π₁ : M₁ ⟶ M := simplicialOvercategoryProjection (ptMap E_M)
  have hπ₁_irf : IsRightFibration π₁ :=
    isRightFibration_simplicialOvercategoryProjection (ptMap E_M)
  have hπ₁_rf : rightFibrations π₁ :=
    (isRightFibration_iff_rightFibrations π₁).1 hπ₁_irf
  have hπ₁_cart : IsCartesianFibration π₁ :=
    IsRightFibration.isCartesianFibration hπ₁_irf
  have hπ₁_ifib : innerFibrations π₁ := by
    intro A B j hj
    rw [innerHornInclusions_eq_iSup] at hj
    simp only [MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨k, hk0, _⟩⟩ := hj
    exact hπ₁_irf (n + 1) k hk0
  have : InnerFibration π₁ := (innerFibration_iff π₁).2 hπ₁_ifib
  have : M₁.Quasicategory := quasicategory_of_innerFibration π₁
  let M'₁ := pullback q π₁
  let q₁ : M'₁ ⟶ M₁ := pullback.snd q π₁
  let r₁ : M'₁ ⟶ M' := pullback.fst q π₁
  have hq₁_ifib : innerFibrations q₁ :=
    innerFibrations.of_isPullback (IsPullback.of_hasPullback q π₁) hq_ifib
  have : InnerFibration q₁ := (innerFibration_iff q₁).2 hq₁_ifib
  have : M'₁.Quasicategory := quasicategory_of_innerFibration q₁
  let e₁ : M₁ _⦋0⦌ := overIdVertex E_M
  have he₁_proj : π₁.app (op ⦋0⦌) e₁ = E_M := overIdVertex_projection E_M
  have he₁_fin : IsFinal M₁ e₁ := isFinal_overIdVertex E_M
  -- Lift `(C, a)` and `(E, e₁)` to vertices `a'` and `e'₁` of `M'₁`.
  obtain ⟨a', ha'_r₁, ha'_q₁⟩ := exists_pullback_vertex q π₁ C a hC.symm
  obtain ⟨e'₁, he'₁_r₁, he'₁_q₁⟩ := exists_pullback_vertex q π₁ E e₁ he₁_proj.symm
  -- Second base change along the left fibration `π₂ : M₂ = (M₁)_{a/} ⟶ M₁`.
  let M₂ := simplicialUndercategory (ptMap a)
  let π₂ : M₂ ⟶ M₁ := simplicialUndercategoryProjection (ptMap a)
  have hπ₂_ilf : IsLeftFibration π₂ :=
    isLeftFibration_simplicialUndercategoryProjection (ptMap a)
  have hπ₂_lf : leftFibrations π₂ :=
    (isLeftFibration_iff_leftFibrations π₂).1 hπ₂_ilf
  have hπ₂_ifib : innerFibrations π₂ := by
    intro A B j hj
    rw [innerHornInclusions_eq_iSup] at hj
    simp only [MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨k, _, hkn⟩⟩ := hj
    exact hπ₂_ilf (n + 1) k hkn
  have : InnerFibration π₂ := (innerFibration_iff π₂).2 hπ₂_ifib
  have : M₂.Quasicategory := quasicategory_of_innerFibration π₂
  let M'₂ := pullback q₁ π₂
  let q₂ : M'₂ ⟶ M₂ := pullback.snd q₁ π₂
  let r₂ : M'₂ ⟶ M'₁ := pullback.fst q₁ π₂
  have hq₂_ifib : innerFibrations q₂ :=
    innerFibrations.of_isPullback (IsPullback.of_hasPullback q₁ π₂) hq₁_ifib
  have : InnerFibration q₂ := (innerFibration_iff q₂).2 hq₂_ifib
  have : M'₂.Quasicategory := quasicategory_of_innerFibration q₂
  let c₂ : M₂ _⦋0⦌ := underIdVertex a
  have hc₂_proj : π₂.app (op ⦋0⦌) c₂ = a := underIdVertex_projection a
  have hc₂_init : IsInitial M₂ c₂ := isInitial_underIdVertex a
  -- Pick an edge `u₁ : a ⟶ e₁` in `M₁` (exists since `e₁` is final in `M₁`), which gives a
  -- vertex `e₂ ∈ M₂` projecting to `e₁`.
  have he₁_nonempty : Nonempty ((leftMappingSpace a e₁) _⦋0⦌) := by
    have htk : trivialKanFibrations (simplicialOvercategoryProjection (ptMap e₁)) :=
      (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection e₁).1 he₁_fin
    have hfib_tk : trivialKanFibrations (pullback.snd (simplicialOvercategoryProjection (ptMap e₁))
        (ptMap a)) :=
      trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _) htk
    have hsurj := trivialKanFibrations_surjective_app hfib_tk (op ⦋0⦌)
    obtain ⟨y, _⟩ := hsurj (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    let a₁ := (pullback.fst (simplicialOvercategoryProjection (ptMap e₁)) (ptMap a)).app (op ⦋0⦌) y
    have ha₁ : (simplicialOvercategoryProjection (ptMap e₁)).app (op ⦋0⦌) a₁ = a := by
      have hcond := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := simplicialOvercategoryProjection (ptMap e₁))
          (g := ptMap a)) (op ⦋0⦌)) y
      simpa [a₁, ptMap] using hcond
    exact ⟨ha₁ ▸ overVertexToLeftMap e₁ a₁⟩
  obtain ⟨u₁⟩ := he₁_nonempty
  obtain ⟨e₂, he₂_proj⟩ : ∃ e₂ : M₂ _⦋0⦌, π₂.app (op ⦋0⦌) e₂ = e₁ := by
    refine ⟨(pullback.fst (simplicialUndercategoryProjection (ptMap a)) (ptMap e₁)).app (op ⦋0⦌)
      ((simplicialUndercategoryPointFiberIsoLeftMappingSpace a e₁).inv.app (op ⦋0⦌) u₁), ?_⟩
    have hcond := ConcreteCategory.congr_hom
      (congr_app (pullback.condition (f := π₂) (g := ptMap e₁)) (op ⦋0⦌))
      ((simplicialUndercategoryPointFiberIsoLeftMappingSpace a e₁).inv.app (op ⦋0⦌) u₁)
    simpa [ptMap] using hcond
  have he₂_fin : IsFinal M₂ e₂ :=
    isFinal_simplicialUndercategory_of_isFinal_projection (ptMap a) e₂ (he₂_proj.symm ▸ he₁_fin)
  -- Lift `(a', c₂)` and `(e'₁, e₂)` to vertices `c'₂` and `e'₂` of `M'₂`.
  obtain ⟨c'₂, hc'₂_r₂, hc'₂_q₂⟩ := exists_pullback_vertex q₁ π₂ a' c₂ (ha'_q₁.trans hc₂_proj.symm)
  obtain ⟨e'₂, he'₂_r₂, he'₂_q₂⟩ := exists_pullback_vertex q₁ π₂ e'₁ e₂ (he'₁_q₁.trans he₂_proj.symm)
  -- Pick a vertex `u₂` of `leftMappingSpace c₂ e₂` (contractible since `c₂` is initial in `M₂`)
  -- and note its images `u₁' := π₂(u₂)` and `u₀' := π₁(u₁')`.
  have hc₂_tk : trivialKanFibrations (terminal.from (leftMappingSpace c₂ e₂)) :=
    (isInitial_iff_trivialKanFibrations_leftMappingSpace c₂).1 hc₂_init e₂
  have hu₂_ne : Nonempty ((leftMappingSpace c₂ e₂) _⦋0⦌) := by
    have hsurj := trivialKanFibrations_surjective_app hc₂_tk (op ⦋0⦌)
    obtain ⟨y, _⟩ := hsurj ((terminal.from (Δ[0] : SSet.{u})).app (op ⦋0⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
    exact ⟨y⟩
  obtain ⟨u₂⟩ := hu₂_ne
  -- Define opaque transported vertices `u₂_raw`, `u₁_ae`, `u₀_ae`, `u₀_q` with `HEq` witnesses.
  obtain ⟨u₂_raw, hu₂_heq⟩ : ∃ w : (leftMappingSpace (q₂.app (op ⦋0⦌) c'₂) (q₂.app (op ⦋0⦌) e'₂)) _⦋0⦌,
      HEq w u₂ := by
    refine ⟨hc'₂_q₂.symm ▸ he'₂_q₂.symm ▸ u₂, ?_⟩
    have htr : ∀ {x y x' y' : M₂ _⦋0⦌} (hx : x = x') (hy : y = y')
        (z : (leftMappingSpace x y) _⦋0⦌),
        HEq (hx ▸ hy ▸ z : (leftMappingSpace x' y') _⦋0⦌) z := by
      rintro x y _ _ rfl rfl z; exact HEq.rfl
    exact htr hc'₂_q₂.symm he'₂_q₂.symm u₂
  obtain ⟨u₁_ae, hu₁_heq⟩ : ∃ w : (leftMappingSpace a e₁) _⦋0⦌,
      HEq ((leftMappingSpacePostcomp π₂ c₂ e₂).app (op ⦋0⦌) u₂) w := by
    refine ⟨hc₂_proj ▸ he₂_proj ▸ (leftMappingSpacePostcomp π₂ c₂ e₂).app (op ⦋0⦌) u₂, ?_⟩
    have htr : ∀ {x y x' y' : M₁ _⦋0⦌} (hx : x = x') (hy : y = y')
        (z : (leftMappingSpace x y) _⦋0⦌),
        HEq z (hx ▸ hy ▸ z : (leftMappingSpace x' y') _⦋0⦌) := by
      rintro x y _ _ rfl rfl z; exact HEq.rfl
    exact htr hc₂_proj he₂_proj _
  obtain ⟨u₁_at_a', hu₁_a'_heq⟩ : ∃ w : (leftMappingSpace (q₁.app (op ⦋0⦌) a') (q₁.app (op ⦋0⦌) e'₁)) _⦋0⦌,
      HEq w u₁_ae := by
    refine ⟨ha'_q₁.symm ▸ he'₁_q₁.symm ▸ u₁_ae, ?_⟩
    have htr : ∀ {x y x' y' : M₁ _⦋0⦌} (hx : x = x') (hy : y = y')
        (z : (leftMappingSpace x y) _⦋0⦌),
        HEq (hx ▸ hy ▸ z : (leftMappingSpace x' y') _⦋0⦌) z := by
      rintro x y _ _ rfl rfl z; exact HEq.rfl
    exact htr ha'_q₁.symm he'₁_q₁.symm u₁_ae
  obtain ⟨u₀_ae, hu₀_ae_heq⟩ : ∃ w : (leftMappingSpace (π₁.app (op ⦋0⦌) a) E_M) _⦋0⦌,
      HEq ((leftMappingSpacePostcomp π₁ a e₁).app (op ⦋0⦌) u₁_ae) w := by
    refine ⟨he₁_proj ▸ (leftMappingSpacePostcomp π₁ a e₁).app (op ⦋0⦌) u₁_ae, ?_⟩
    have htr : ∀ {x y y' : M _⦋0⦌} (hy : y = y') (z : (leftMappingSpace x y) _⦋0⦌),
        HEq z (hy ▸ z : (leftMappingSpace x y') _⦋0⦌) := by
      rintro x y _ rfl z; exact HEq.rfl
    exact htr he₁_proj _
  -- Step (A): Connect `u₀_ae` to `overVertexToLeftMap E_M a` by an edge in `leftMappingSpace`.
  have hstepA : IsWeaklyContractible (pullback (leftMappingSpacePostcomp q C E)
      (ptMap (hC ▸ overVertexToLeftMap E_M a))) ↔
      IsWeaklyContractible (pullback (leftMappingSpacePostcomp q C E)
        (ptMap (hC ▸ u₀_ae))) := by
    obtain ⟨γ, hγ1, hγ0⟩ := exists_edge_leftMappingSpace_of_over E_M a u₁_ae u₀_ae hu₀_ae_heq
    have hlf_q := leftFibrations_leftMappingSpacePostcomp q hq_ifib C E
    have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex
      (q.app (op ⦋0⦌) C) (q.app (op ⦋0⦌) E)
    let eCE : leftMappingSpace (π₁.app (op ⦋0⦌) a) E_M ≅
        leftMappingSpace (q.app (op ⦋0⦌) C) E_M :=
      eqToIso (by rw [hC])
    have hγ1' : stdSimplex.δ (1 : Fin 2) ≫ (γ ≫ eCE.hom) = SSet.const (hC ▸ u₀_ae) := by
      rw [← Category.assoc, hγ1, SSet.const_comp]
      congr 1
      have htr : ∀ (ca : M _⦋0⦌) (hca : ca = q.app (op ⦋0⦌) C)
          (z : (leftMappingSpace ca E_M) _⦋0⦌),
          (eqToIso (by rw [hca]) : leftMappingSpace ca E_M ≅
            leftMappingSpace (q.app (op ⦋0⦌) C) E_M).hom.app (op ⦋0⦌) z = hca ▸ z := by
        rintro _ rfl z; rfl
      exact htr (π₁.app (op ⦋0⦌) a) hC u₀_ae
    have hγ0' : stdSimplex.δ (0 : Fin 2) ≫ (γ ≫ eCE.hom) =
        SSet.const (hC ▸ overVertexToLeftMap E_M a) := by
      rw [← Category.assoc, hγ0, SSet.const_comp]
      congr 1
      have htr : ∀ (ca : M _⦋0⦌) (hca : ca = q.app (op ⦋0⦌) C)
          (z : (leftMappingSpace ca E_M) _⦋0⦌),
          (eqToIso (by rw [hca]) : leftMappingSpace ca E_M ≅
            leftMappingSpace (q.app (op ⦋0⦌) C) E_M).hom.app (op ⦋0⦌) z = hca ▸ z := by
        rintro _ rfl z; rfl
      exact htr (π₁.app (op ⦋0⦌) a) hC (overVertexToLeftMap E_M a)
    have hiff := isWeaklyContractible_fiber_iff_of_edge_leftFibration hlf_q (γ ≫ eCE.hom)
    have hpb_eq : ∀ {A B : SSet.{u}} (f : A ⟶ B) {g₁ g₂ : (Δ[0] : SSet.{u}) ⟶ B}
        [I₁ : HasPullback f g₁] [I₂ : HasPullback f g₂], g₁ = g₂ →
        (IsWeaklyContractible (@pullback _ _ _ _ _ f g₁ I₁) ↔
         IsWeaklyContractible (@pullback _ _ _ _ _ f g₂ I₂)) := by
      rintro A B f g _ I₁ I₂ rfl
      let _ := I₂
      exact isWeaklyContractible_iff_of_iso (IsPullback.isoPullback (by
        let _ := I₁; exact IsPullback.of_hasPullback f g))
    exact (hpb_eq (leftMappingSpacePostcomp q C E) hγ0').symm.trans
      (hiff.symm.trans (hpb_eq (leftMappingSpacePostcomp q C E) hγ1'))
  -- Step (B): Pullback squares identify the fibers at `u₀_ae`, `u₁_at_a'`, `u₂_raw`,
  -- and contractibility of `leftMappingSpace c₂ e₂` removes the base!
  have hstepB : IsWeaklyContractible (pullback (leftMappingSpacePostcomp q C E)
      (ptMap (hC ▸ u₀_ae))) ↔
      IsWeaklyContractible (leftMappingSpace c'₂ e'₂) := by
    have hu₀_tr : HEq ((leftMappingSpacePostcomp π₁ a e₁).app (op ⦋0⦌) u₁_ae) (hC ▸ u₀_ae) := by
      have htr : ∀ {x x' y : M _⦋0⦌} (hx : x = x') (z : (leftMappingSpace x y) _⦋0⦌),
          HEq z (hx ▸ z : (leftMappingSpace x' y) _⦋0⦌) := by
        rintro x _ y rfl z; exact HEq.rfl
      exact hu₀_ae_heq.trans (htr hC u₀_ae)
    have h1 := (isWeaklyContractible_leftMappingSpace_fiber_of_isPullback
      (IsPullback.of_hasPullback q π₁) a' e'₁ C E ha'_r₁ he'₁_r₁ a e₁ ha'_q₁ he'₁_q₁
      u₁_at_a' u₁_ae hu₁_a'_heq (hC ▸ u₀_ae) hu₀_tr).symm
    have h2 := (isWeaklyContractible_leftMappingSpace_fiber_of_isPullback
      (IsPullback.of_hasPullback q₁ π₂) c'₂ e'₂ a' e'₁ hc'₂_r₂ he'₂_r₂ c₂ e₂ hc'₂_q₂ he'₂_q₂
      u₂_raw u₂ hu₂_heq u₁_at_a' (hu₁_heq.trans hu₁_a'_heq.symm)).symm
    have h3 : IsWeaklyContractible (pullback (leftMappingSpacePostcomp q₂ c'₂ e'₂)
          (ptMap u₂_raw)) ↔
        IsWeaklyContractible (leftMappingSpace c'₂ e'₂) := by
      have hlf₂ := leftFibrations_leftMappingSpacePostcomp q₂ hq₂_ifib c'₂ e'₂
      have hbase_tk : trivialKanFibrations
          (terminal.from (leftMappingSpace (q₂.app (op ⦋0⦌) c'₂) (q₂.app (op ⦋0⦌) e'₂))) := by
        rw [hc'₂_q₂, he'₂_q₂]; exact hc₂_tk
      exact isWeaklyContractible_fiber_iff_of_contractibleBase hlf₂ hbase_tk u₂_raw
    exact h1.trans (h2.trans h3)
  -- Step (C): Apply `isWeaklyContractible_leftMappingSpace_of_hornTwoOne` to `X₂ ⟶ M'₂`!
  have hstepC := flatRecognition_stepC p hp i q hiq hi_anod hq_ifib hq_bij E_M hEM a ha e₂ he₂_proj c'₂ e'₂ hc'₂_q₂ he'₂_q₂
  exact hstepA.trans (hstepB.trans hstepC)

/-- **Higher Algebra, Proposition B.3.2.**
An inner fibration `p : M ⟶ Δ[2]` is flat over `𝟙 Δ[2]` if and only if for every vertex
`E ∈ M` lying over `2 ∈ Δ[2]` and every vertex `a ∈ M_{/E}` lying over `0 ∈ Δ[2]`, the middle
slice fiber `MiddleSliceFiber p E a = ((M_{/E})_{a/}) ×_{Δ[2]} {1}` is weakly contractible. -/
theorem isFlatOverTriangle_id_iff_middleSliceFiber {M : SSet.{u}} (p : M ⟶ Δ[2])
    (hp : innerFibrations p) :
    IsFlatOverTriangle p (𝟙 Δ[2]) ↔
      ∀ (E : M _⦋0⦌), stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) E) = 2 →
      ∀ (a : (simplicialOvercategory (SSet.const E : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌),
        stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection (SSet.const E) ≫ p).app (op ⦋0⦌) a) = 0 →
        IsWeaklyContractible (MiddleSliceFiber p E a) := by
  have : InnerFibration p := (innerFibration_iff p).2 hp
  have : M.Quasicategory := quasicategory_of_innerFibration p
  -- Step 1: Identify `IsFlatOverTriangle p (𝟙 Δ[2])` with `categoricalEquivalences i₀`,
  -- where `i₀ : (horn 2 1).preimage p ⟶ M`, and factor `i₀ = i ≫ q` (inner anodyne + inner fib).
  let X₀ : SSet.{u} := ((horn 2 (1 : Fin 3)).preimage p : SSet.{u})
  let i₀ : X₀ ⟶ M := ((horn 2 (1 : Fin 3)).preimage p).ι
  have hi₀_pb : IsPullback i₀ (subcomplexPreimageLift (horn 2 (1 : Fin 3)) p)
      p (horn 2 (1 : Fin 3)).ι :=
    isPullback_subcomplex_preimage (horn 2 (1 : Fin 3)) p
  have hflat_iff_i₀ : IsFlatOverTriangle p (𝟙 Δ[2]) ↔ SSet.categoricalEquivalences i₀ := by
    rw [isFlatOverTriangle_id_iff_pullback_fst]
    exact (SSet.categoricalEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk hi₀_pb.isoPullback (Iso.refl M) (by simp))).symm
  obtain ⟨M', i, q, hiq, hi_anod, hq_ifib⟩ := exists_innerAnodyne_innerFibration_factorization i₀
  have : InnerFibration q := (innerFibration_iff q).2 hq_ifib
  have : M'.Quasicategory := quasicategory_of_innerFibration q
  have hi_ce : SSet.categoricalEquivalences i :=
    (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hi_anod).categoricalEquivalences
  have hflat_iff_q : IsFlatOverTriangle p (𝟙 Δ[2]) ↔ SSet.categoricalEquivalences q := by
    rw [hflat_iff_i₀, ← hiq]
    exact ⟨fun h ↦ SSet.categoricalEquivalences.of_precomp i q hi_ce h,
      fun h ↦ SSet.categoricalEquivalences.comp_mem _ _ hi_ce h⟩
  -- `i₀` is bijective on 0-simplices since all vertices of `Δ[2]` lie in `Λ[2, 1]`.
  have hi₀_surj : Function.Surjective (i₀.app (op ⦋0⦌)) := by
    intro y
    refine ⟨⟨y, ?_⟩, rfl⟩
    change p.app (op ⦋0⦌) y ∈ (horn 2 (1 : Fin 3)).obj (op ⦋0⦌)
    rw [mem_horn_iff_notMem_range]
    generalize hv : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) y) = v
    fin_cases v
    · refine ⟨2, by decide, ?_⟩; rintro ⟨j, hj⟩; fin_cases j
      have h0 : ((p.app (op ⦋0⦌) y) (0 : Fin 1)) = 0 := hv
      exact absurd (h0.symm.trans hj) (by decide)
    · refine ⟨0, by decide, ?_⟩; rintro ⟨j, hj⟩; fin_cases j
      have h0 : ((p.app (op ⦋0⦌) y) (0 : Fin 1)) = 1 := hv
      exact absurd (h0.symm.trans hj) (by decide)
    · refine ⟨0, by decide, ?_⟩; rintro ⟨j, hj⟩; fin_cases j
      have h0 : ((p.app (op ⦋0⦌) y) (0 : Fin 1)) = 2 := hv
      exact absurd (h0.symm.trans hj) (by decide)
  have hi₀_inj : Function.Injective (i₀.app (op ⦋0⦌)) := fun _ _ h ↦ Subtype.ext h
  have hi_surj : Function.Surjective (i.app (op ⦋0⦌)) :=
    surjective_app_zero_of_innerAnodyneExtensions hi_anod
  have hq_bij : Function.Bijective (q.app (op ⦋0⦌)) := by
    refine ⟨fun x₁ x₂ hq ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨z₁, rfl⟩ := hi_surj x₁
      obtain ⟨z₂, rfl⟩ := hi_surj x₂
      have h1 : i₀.app (op ⦋0⦌) z₁ = q.app (op ⦋0⦌) (i.app (op ⦋0⦌) z₁) := by
        rw [← hiq]; rfl
      have h2 : i₀.app (op ⦋0⦌) z₂ = q.app (op ⦋0⦌) (i.app (op ⦋0⦌) z₂) := by
        rw [← hiq]; rfl
      have hz := hi₀_inj (h1.trans (hq.trans h2.symm))
      rw [hz]
    · obtain ⟨z, rfl⟩ := hi₀_surj y
      exact ⟨i.app (op ⦋0⦌) z, by rw [← hiq]; rfl⟩
  -- Step 2: `q` is a categorical equivalence over the faces `{0, 1}` (sieve) and `{1, 2}` (cosieve).
  have hq_face : ∀ (T : Finset (Fin 3)),
      (T = {0, 1} ∨ T = {1, 2}) →
      SSet.categoricalEquivalences
        (((stdSimplex.face T).preimage p).lift
          (((stdSimplex.face T).preimage (q ≫ p)).ι ≫ q) (by rintro ⟨m⟩ _ ⟨x, rfl⟩; exact x.2)) := by
    intro T hT
    let S_M := (stdSimplex.face T).preimage p
    let S_M' := (stdSimplex.face T).preimage (q ≫ p)
    let S_X := (stdSimplex.face T).preimage (i₀ ≫ p)
    let qT : (S_M' : SSet.{u}) ⟶ (S_M : SSet.{u}) :=
      S_M.lift (S_M'.ι ≫ q) (by rintro ⟨m⟩ _ ⟨x, rfl⟩; exact x.2)
    let iT : (S_X : SSet.{u}) ⟶ (S_M' : SSet.{u}) :=
      S_M'.lift (S_X.ι ≫ i) (by
        rintro ⟨m⟩ _ ⟨x, rfl⟩
        change (i ≫ q ≫ p).app (op m) x.1 ∈ (stdSimplex.face T).obj (op m)
        rw [← Category.assoc, hiq]; exact x.2)
    have hSX_eq : S_X = S_M'.preimage i := by
      ext ⟨m⟩ x
      change (i₀ ≫ p).app (op m) x ∈ (stdSimplex.face T).obj (op m) ↔
        (i ≫ q ≫ p).app (op m) x ∈ (stdSimplex.face T).obj (op m)
      rw [← Category.assoc, hiq]
    have hiT_pb : IsPullback S_X.ι iT i S_M'.ι := by
      have hsq := isPullback_subcomplex_preimage S_M' i
      let e := Subcomplex.eqToIso hSX_eq
      refine IsPullback.of_iso hsq e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [e]) ?_ (by simp) (by simp)
      simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
      apply (cancel_mono S_M'.ι).1
      rw [Category.assoc, Subcomplex.lift_ι, subcomplexPreimageLift_ι, ← Category.assoc]
      congr 1
    have hiT_anod : SSet.innerAnodyneExtensions iT := by
      let fO : Over.mk i ⟶ Over.mk (𝟙 M') := Over.homMk i (Category.comp_id i)
      have hfO_iso : Arrow.mk ((Over.pullback S_M'.ι).map fO).left ≅ Arrow.mk iT := by
        refine Arrow.isoMk hiT_pb.isoPullback.symm (asIso (pullback.snd (𝟙 M') S_M'.ι)) ?_
        simp only [Arrow.mk_hom, Iso.symm_hom, asIso_hom, fO, Over.pullback_map_left]
        exact hiT_pb.isoPullback_inv_snd.trans (pullback.lift_snd _ _ _).symm
      rcases hT with rfl | rfl
      · have hT_eq : ({0, 1} : Finset (Fin 3)) = Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 1) := by decide
        have hsieve : IsSieve S_M' := by
          dsimp only [S_M']; rw [hT_eq]
          exact (isSieve_stdSimplex_face_compl_last (1 : Fin 3)).preimage (q ≫ p)
        exact (SSet.innerAnodyneExtensions.arrow_mk_iso_iff hfO_iso).1
          (innerAnodyneExtensions_overPullback_of_isSieve hsieve fO hi_anod)
      · have hT_eq : ({1, 2} : Finset (Fin 3)) = Finset.univ.filter (fun j : Fin 3 ↦ (1 : Fin 3) ≤ j) := by decide
        have hcosieve : IsCosieve S_M' := by
          dsimp only [S_M']; rw [hT_eq]
          exact (isCosieve_stdSimplex_face_compl_first (1 : Fin 3)).preimage (q ≫ p)
        exact (SSet.innerAnodyneExtensions.arrow_mk_iso_iff hfO_iso).1
          (innerAnodyneExtensions_overPullback_of_isCosieve hcosieve fO hi_anod)
    have hiT_ce : SSet.categoricalEquivalences iT :=
      (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hiT_anod).categoricalEquivalences
    -- `iT ≫ qT` is an isomorphism since `stdSimplex.face T ≤ horn 2 1`.
    have hT_le : stdSimplex.face T ≤ horn 2 (1 : Fin 3) := by
      rintro ⟨m⟩ x hx
      induction m using SimplexCategory.rec with | _ m =>
      rw [stdSimplex.mem_face_iff] at hx
      rw [mem_horn_iff_notMem_range]
      rcases hT with rfl | rfl
      · refine ⟨2, by decide, ?_⟩
        rintro ⟨j, hj⟩
        have := hx j; rw [hj] at this; simp at this
      · refine ⟨0, by decide, ?_⟩
        rintro ⟨j, hj⟩
        have := hx j; rw [hj] at this; simp at this
    let invT : (S_M : SSet.{u}) ⟶ (S_X : SSet.{u}) :=
      { app := fun m ↦ TypeCat.ofHom fun ⟨y, hy⟩ ↦ ⟨⟨y, hT_le m hy⟩, hy⟩
        naturality := fun _ _ _ ↦ rfl }
    have hcomp_iso : IsIso (iT ≫ qT) :=
      ⟨⟨invT,
        by
          ext ⟨m⟩ ⟨⟨y, hy₁⟩, hy₂⟩
          apply Subtype.ext; apply Subtype.ext
          exact ConcreteCategory.congr_hom (congr_app hiq (op m)) ⟨y, hy₁⟩,
        by
          ext ⟨m⟩ ⟨y, hy⟩
          apply Subtype.ext
          exact ConcreteCategory.congr_hom (congr_app hiq (op m)) ⟨y, hT_le (op m) hy⟩⟩⟩
    have hcomp_ce : SSet.categoricalEquivalences (iT ≫ qT) :=
      SSet.categoricalEquivalences.of_isIso (iT ≫ qT)
    exact SSet.categoricalEquivalences.of_precomp iT qT hiT_ce hcomp_ce
  -- Step 3: Reduce `categoricalEquivalences q` to weak contractibility of fibers of
  -- `leftMappingSpacePostcomp q C E` for `C` over `0` and `E` over `2`.
  have hq_ce_iff : SSet.categoricalEquivalences q ↔
      ∀ (C E : M' _⦋0⦌),
        stdSimplex.obj₀Equiv ((q ≫ p).app (op ⦋0⦌) C) = 0 →
        stdSimplex.obj₀Equiv ((q ≫ p).app (op ⦋0⦌) E) = 2 →
        ∀ u : (leftMappingSpace (q.app (op ⦋0⦌) C) (q.app (op ⦋0⦌) E)) _⦋0⦌,
          IsWeaklyContractible (pullback (leftMappingSpacePostcomp q C E) (ptMap u)) := by
    have hff_iff : SSet.categoricalEquivalences q ↔
        ∀ C E : M' _⦋0⦌, HasSimplicialHomotopyInverse (leftMappingSpacePostcomp q C E) := by
      rw [categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse,
        ← SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap,
        SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp]
      refine and_iff_right ⟨fun y ↦ ?_⟩
      obtain ⟨x, hx⟩ := hq_bij.2 (HomotopyCategory.objEquiv y)
      refine ⟨HomotopyCategory.objEquiv.symm x, ⟨eqToIso ?_⟩⟩
      change HomotopyCategory.objEquiv.symm (q.app (op ⦋0⦌) x) = y
      rw [hx]; exact Equiv.symm_apply_apply _ y
    rw [hff_iff]
    have hpair_iff : ∀ (C E : M' _⦋0⦌),
        HasSimplicialHomotopyInverse (leftMappingSpacePostcomp q C E) ↔
          ∀ u : (leftMappingSpace (q.app (op ⦋0⦌) C) (q.app (op ⦋0⦌) E)) _⦋0⦌,
            IsWeaklyContractible (pullback (leftMappingSpacePostcomp q C E) (ptMap u)) := by
      intro C E
      have hlf := leftFibrations_leftMappingSpacePostcomp q hq_ifib C E
      have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex C E
      have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex
        (q.app (op ⦋0⦌) C) (q.app (op ⦋0⦌) E)
      have htk_iff : HasSimplicialHomotopyInverse (leftMappingSpacePostcomp q C E) ↔
          trivialKanFibrations (leftMappingSpacePostcomp q C E) := by
        constructor
        · intro hh
          have : HomotopicalAlgebra.Fibration (leftMappingSpacePostcomp q C E) :=
            fibration_of_isLeftFibration_of_kanComplex _
              ((isLeftFibration_iff_leftFibrations _).2 hlf)
          obtain ⟨s, ⟨h₁⟩, ⟨h₂⟩⟩ := hh
          rw [trivialKanFibrations_eq_rlp_monomorphisms]
          exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ s h₁ h₂
        · intro htk
          exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1
            ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
              (simplicialGeometricWeakEquivalences_of_trivialKanFibrations htk))
      rw [htk_iff]
      constructor
      · intro htk u
        have hpb_tk : trivialKanFibrations
            (pullback.snd (leftMappingSpacePostcomp q C E) (ptMap u)) :=
          trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _) htk
        exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
          (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hpb_tk)).2
          (isWeaklyContractible_stdSimplex ⦋0⦌)
      · exact trivialKanFibrations_of_leftFibrations_of_contractibleFibers hlf
    constructor
    · intro h C E _ _ u
      exact (hpair_iff C E).1 (h C E) u
    · intro h C E
      generalize hC : stdSimplex.obj₀Equiv ((q ≫ p).app (op ⦋0⦌) C) = a
      generalize hE : stdSimplex.obj₀Equiv ((q ≫ p).app (op ⦋0⦌) E) = b
      have hEmpt : b < a → HasSimplicialHomotopyInverse (leftMappingSpacePostcomp q C E) := by
        intro hlt
        have he1 := isEmpty_leftMappingSpace_of_gt (q ≫ p) (hC.symm ▸ hE.symm ▸ hlt)
        have he2 := isEmpty_leftMappingSpace_of_gt p
          (show stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) (q.app (op ⦋0⦌) E)) <
            stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) (q.app (op ⦋0⦌) C)) by
            exact hC.symm ▸ hE.symm ▸ hlt)
        have : IsIso (leftMappingSpacePostcomp q C E) := by
          refine ⟨⟨{ app := fun n ↦ TypeCat.ofHom fun x ↦ (he2 n).elim x
                     naturality := fun _ _ _ ↦ by ext x; exact (he2 _).elim x },
            by ext n x; exact (he1 n).elim x,
            by ext n x; exact (he2 n).elim x⟩⟩
        have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex C E
        have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex
          (q.app (op ⦋0⦌) C) (q.app (op ⦋0⦌) E)
        exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1
          inferInstance
      fin_cases a <;> fin_cases b
      · exact hasSimplicialHomotopyInverse_leftMappingSpacePostcomp_of_face_equiv
          (hq_face {0, 1} (Or.inl rfl)) C E (by rw [hC]; decide) (by rw [hE]; decide)
      · exact hasSimplicialHomotopyInverse_leftMappingSpacePostcomp_of_face_equiv
          (hq_face {0, 1} (Or.inl rfl)) C E (by rw [hC]; decide) (by rw [hE]; decide)
      · exact (hpair_iff C E).2 (h C E hC hE)
      · exact hEmpt (by decide)
      · exact hasSimplicialHomotopyInverse_leftMappingSpacePostcomp_of_face_equiv
          (hq_face {0, 1} (Or.inl rfl)) C E (by rw [hC]; decide) (by rw [hE]; decide)
      · exact hasSimplicialHomotopyInverse_leftMappingSpacePostcomp_of_face_equiv
          (hq_face {1, 2} (Or.inr rfl)) C E (by rw [hC]; decide) (by rw [hE]; decide)
      · exact hEmpt (by decide)
      · exact hEmpt (by decide)
      · exact hasSimplicialHomotopyInverse_leftMappingSpacePostcomp_of_face_equiv
          (hq_face {1, 2} (Or.inr rfl)) C E (by rw [hC]; decide) (by rw [hE]; decide)
  -- Step 4: apply `flatRecognition_fiber_iff`.
  have hfiber_iff := flatRecognition_fiber_iff p hp i q hiq hi_anod hq_ifib hq_bij
  -- Combine Steps 1, 3, and 4!
  rw [hflat_iff_q, hq_ce_iff]
  constructor
  · intro h E_M hEM a ha
    obtain ⟨E, hE⟩ := hq_bij.2 E_M
    subst hE
    obtain ⟨C, hC⟩ := hq_bij.2 ((simplicialOvercategoryProjection (SSet.const (q.app (op ⦋0⦌) E))).app (op ⦋0⦌) a)
    have hC0 : stdSimplex.obj₀Equiv ((q ≫ p).app (op ⦋0⦌) C) = 0 := by
      change stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) (q.app (op ⦋0⦌) C)) = 0
      rw [hC]; exact ha
    have hE2 : stdSimplex.obj₀Equiv ((q ≫ p).app (op ⦋0⦌) E) = 2 := hEM
    exact (hfiber_iff E hEM a ha C hC.symm).1 (h C E hC0 hE2 _)
  · intro h C E hC0 hE2 u
    obtain ⟨a, ha_proj, ha_u⟩ := exists_overVertex_of_leftMap (q.app (op ⦋0⦌) C) (q.app (op ⦋0⦌) E) u
    have ha0 : stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection
        (SSet.const (q.app (op ⦋0⦌) E)) ≫ p).app (op ⦋0⦌) a) = 0 := by
      change stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) ((simplicialOvercategoryProjection _).app (op ⦋0⦌) a)) = 0
      rw [ha_proj]; exact hC0
    have := (hfiber_iff E hE2 a ha0 C ha_proj).2 (h (q.app (op ⦋0⦌) E) hE2 a ha0)
    rwa [ha_u] at this

end

end HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
