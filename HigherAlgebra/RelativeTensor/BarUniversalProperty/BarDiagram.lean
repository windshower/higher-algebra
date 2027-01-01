module

public import HigherAlgebra.RelativeTensor.BarUniversalProperty.Defs
public import HigherAlgebra.Fibrations.CocartesianArrows
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.NerveCriterion
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import HigherToposTheory.Chapter1.CofibrantFunctorRepresentation
import HigherToposTheory.Chapter2.CartesianFibrationEquivalence
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.NerveCartesianFibrations
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# The Bar coCartesian fibration `ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ → N(Δ)^op`

This module establishes the fibration-theoretic structure of `q : barTotal ⟶ deltaOpNerve`:

* `rCircObj q_M` and `mCircObj q_N` are isomorphic to `cocartesianArrows q_M rGammaNerve` and
  `cocartesianArrows q_N gammaNerve`, respectively;
* `barProj : barTotal ⟶ deltaOpNerve` is a coCartesian fibration whose coCartesian edges are
  detected by their projections to `rCircObj q_M` and `mCircObj q_N` (equivalently, by `rCircAtZero`
  and `mCircAtZero`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open Ch04S08S04I001Helpers Ch04S08S04I002Helpers Ch04S08S04I003Helpers Ch04S08S04I010Helpers
open scoped Simplicial

universe u

namespace HigherAlgebra.RelativeTensor.BarUniversalProperty

/-! ### Auxiliary pullback and nerve-edge helpers -/

private noncomputable def pullbackSndEqIso {X Y Z : SSet.{u}} (f : X ⟶ Z) {g₁ g₂ : Y ⟶ Z}
    (h : g₁ = g₂) : pullback f g₁ ≅ pullback f g₂ := by
  subst h
  exact Iso.refl _

private theorem pullbackSndEqIso_hom_fst {X Y Z : SSet.{u}} (f : X ⟶ Z) {g₁ g₂ : Y ⟶ Z}
    (h : g₁ = g₂) : (pullbackSndEqIso f h).hom ≫ pullback.fst f g₂ = pullback.fst f g₁ := by
  subst h
  exact Category.id_comp _

private theorem pullbackSndEqIso_hom_snd {X Y Z : SSet.{u}} (f : X ⟶ Z) {g₁ g₂ : Y ⟶ Z}
    (h : g₁ = g₂) : (pullbackSndEqIso f h).hom ≫ pullback.snd f g₂ = pullback.snd f g₁ := by
  subst h
  exact Category.id_comp _

private theorem nerveEdge_comp_nerveMap {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) {x y : C} (f : x ⟶ y) :
    nerveEdge f ≫ nerveMap F = nerveEdge (F.map f) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have h1 : SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f :=
    Equiv.apply_symm_apply _ _
  have h2 : SSet.yonedaEquiv (nerveEdge (F.map f)) = ComposableArrows.mk₁ (F.map f) :=
    Equiv.apply_symm_apply _ _
  rw [h1, h2]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
  · fin_cases i <;> rfl
  · match i, hi with
    | 0, _ =>
      change F.map f = eqToHom rfl ≫ F.map f ≫ eqToHom rfl
      simp

private theorem isCocartesianEdge_of_comp_inner {X Y Z : SSet.{u}}
    (q : X ⟶ Y) [InnerFibration q] (r : Y ⟶ Z)
    {e : (Δ[1] : SSet.{u}) ⟶ X} (h : IsCocartesianEdge (q ≫ r) e)
    (h' : IsCocartesianEdge r (e ≫ q)) : IsCocartesianEdge q e := by
  have : InnerFibration (opFunctor.map q) := (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations q).1
      (mem_innerFibrations q))
  refine isCartesianEdge_of_isCartesianEdge_comp (opFunctor.map q) (opFunctor.map r) _ ?_ ?_
  · rwa [← LeanFormalizations.Quasicategories.opEdgeMap_comp]
  · rwa [← Functor.map_comp]

/-! ### `rCircObj` and `mCircObj` as `cocartesianArrows` -/

private theorem exists_rmNerve_inert_cocartesian {M_tens : SSet.{u}} [M_tens.Quasicategory]
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsCocartesianFibration q_M)
    {k : SimplexCategory} {e : (Δ[1] : SSet.{u}) ⟶ M_tens}
    (he : e ≫ q_M = nerveEdge (rGammaComponent.{u} k)) :
    IsInertEdge (q_M ≫ rmNerveProj) e ↔ IsCocartesianEdge q_M e := by
  have hin : isInertFin (RMOperators.projection.map (rGammaComponent.{u} k)) :=
    isInertFin_rGammaComponent k
  have hsc : RMOperators.projection.IsStronglyCocartesian
      (RMOperators.projection.map (rGammaComponent.{u} k)) (rGammaComponent.{u} k) :=
    rmOperators_isStronglyCocartesian_of_isInert _ hin
  have hcoc_rm : IsCocartesianEdge rmNerveProj (e ≫ q_M) := by
    rw [he]
    have h := (isCocartesianLift_nerveMap (F := RMOperators.projection) (h := hsc)
      (rGammaComponent.{u} k) (RMOperators.projection.map (rGammaComponent.{u} k))).2
    simpa [nerveEdge] using h
  have : InnerFibration (q_M ≫ rmNerveProj) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory (q_M ≫ rmNerveProj)).2 inferInstance
  constructor
  · rintro ⟨-, hcomp⟩
    exact Operads.isCocartesianEdge_of_comp_of_exists_lift q_M rmNerveProj hq_M e hcomp
      ⟨e ≫ q_M, rfl, rfl, hcoc_rm⟩
  · intro hc
    refine ⟨⟨_, _, RMOperators.projection.map (rGammaComponent.{u} k), ?_, hin⟩,
      Operads.isCocartesianEdge_comp q_M rmNerveProj e hc hcoc_rm⟩
    rw [← Category.assoc, he]
    exact nerveEdge_comp_nerveMap RMOperators.projection (rGammaComponent.{u} k)

private theorem exists_lmNerve_inert_cocartesian {N_tens : SSet.{u}} [N_tens.Quasicategory]
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsCocartesianFibration q_N)
    {k : SimplexCategory} {e : (Δ[1] : SSet.{u}) ⟶ N_tens}
    (he : e ≫ q_N = nerveEdge (gammaComponent.{u} k)) :
    IsInertEdge (q_N ≫ lmNerveProj) e ↔ IsCocartesianEdge q_N e := by
  have hin : isInertFin (LMOperators.projection.map (gammaComponent.{u} k)) :=
    isInertFin_gammaComponent k
  have hsc : LMOperators.projection.IsStronglyCocartesian
      (LMOperators.projection.map (gammaComponent.{u} k)) (gammaComponent.{u} k) :=
    lmOperators_isStronglyCocartesian_of_isInert _ hin
  have hcoc_lm : IsCocartesianEdge lmNerveProj (e ≫ q_N) := by
    rw [he]
    have h := (isCocartesianLift_nerveMap (F := LMOperators.projection) (h := hsc)
      (gammaComponent.{u} k) (LMOperators.projection.map (gammaComponent.{u} k))).2
    simpa [nerveEdge] using h
  have : InnerFibration (q_N ≫ lmNerveProj) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory (q_N ≫ lmNerveProj)).2 inferInstance
  constructor
  · rintro ⟨-, hcomp⟩
    exact Operads.isCocartesianEdge_of_comp_of_exists_lift q_N lmNerveProj hq_N e hcomp
      ⟨e ≫ q_N, rfl, rfl, hcoc_lm⟩
  · intro hc
    refine ⟨⟨_, _, LMOperators.projection.map (gammaComponent.{u} k), ?_, hin⟩,
      Operads.isCocartesianEdge_comp q_N lmNerveProj e hc hcoc_lm⟩
    rw [← Category.assoc, he]
    exact nerveEdge_comp_nerveMap LMOperators.projection (gammaComponent.{u} k)

private theorem rGammaNerve_vertex_edge (s : deltaOpNerve.{u} _⦋0⦌) :
    lift (SSet.const s) (𝟙 (Δ[1] : SSet.{u})) ≫ rGammaNerve =
      nerveEdge (rGammaComponent.{u} (deltaObj (s.obj 0))) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have h2 : SSet.yonedaEquiv (nerveEdge (rGammaComponent.{u} (deltaObj (s.obj 0)))) =
      ComposableArrows.mk₁ (rGammaComponent.{u} (deltaObj (s.obj 0))) :=
    Equiv.apply_symm_apply _ _
  rw [h2]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
  · fin_cases i <;> rfl
  · match i, hi with
    | 0, _ =>
      change rcutFunctor.map (s.map (homOfLE (Nat.le_refl 0))) ≫
          rGammaNat.app (s.obj 0) =
        eqToHom rfl ≫ rGammaComponent (deltaObj (s.obj 0)) ≫ eqToHom rfl
      erw [s.map_id 0]
      rw [rcutFunctor.map_id]
      simp [rGammaNat]
      exact Category.id_comp _

private theorem gammaNerve_vertex_edge (s : deltaOpNerve.{u} _⦋0⦌) :
    lift (SSet.const s) (𝟙 (Δ[1] : SSet.{u})) ≫ gammaNerve =
      nerveEdge (gammaComponent.{u} (deltaObj (s.obj 0))) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have h2 : SSet.yonedaEquiv (nerveEdge (gammaComponent.{u} (deltaObj (s.obj 0)))) =
      ComposableArrows.mk₁ (gammaComponent.{u} (deltaObj (s.obj 0))) :=
    Equiv.apply_symm_apply _ _
  rw [h2]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
  · fin_cases i <;> rfl
  · match i, hi with
    | 0, _ =>
      change lcutFunctor.map (s.map (homOfLE (Nat.le_refl 0))) ≫
          gammaNat.app (s.obj 0) =
        eqToHom rfl ≫ gammaComponent (deltaObj (s.obj 0)) ≫ eqToHom rfl
      erw [s.map_id 0]
      rw [lcutFunctor.map_id]
      simp [gammaNat]
      exact Category.id_comp _

private theorem rCirc_cocartesian_of_mem {M_tens : SSet.{u}} [M_tens.Quasicategory]
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsCocartesianFibration q_M) {k : SimplexCategory}
    (x : (rCircObj q_M).obj (op k)) (v : (stdSimplex.obj k : SSet.{u}) _⦋0⦌) :
    IsCocartesianEdge q_M (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ x.1.hom) := by
  have hconst : (SSet.const v : (Δ[1] : SSet.{u}) ⟶ stdSimplex.obj k) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm v := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hover : (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ x.1.hom) ≫ q_M =
      nerveEdge (rGammaComponent.{u} (deltaObj ((x.1.base.app (op ⦋0⦌) v).obj 0))) := by
    rw [Category.assoc, x.1.over_rgamma, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
    exact rGammaNerve_vertex_edge _
  have hv := x.2 (SSet.yonedaEquiv.symm v)
  rw [← hconst] at hv
  exact (exists_rmNerve_inert_cocartesian hq_M hover).1 hv

private noncomputable def rCircLiftSimplex {M_tens : SSet.{u}} [M_tens.Quasicategory]
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsCocartesianFibration q_M) {k : SimplexCategory}
    (x : (rCircObj q_M).obj (op k)) :
    (stdSimplex.obj k : SSet.{u}) ⟶ cocartesianArrows q_M rGammaNerve :=
  (cocartesianArrows.exists_lift x.1.base x.1.hom x.1.over_rgamma
    (rCirc_cocartesian_of_mem hq_M x)).choose

private theorem rCircLiftSimplex_base {M_tens : SSet.{u}} [M_tens.Quasicategory]
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsCocartesianFibration q_M) {k : SimplexCategory}
    (x : (rCircObj q_M).obj (op k)) :
    rCircLiftSimplex hq_M x ≫ cocartesianArrows.base q_M rGammaNerve = x.1.base :=
  (cocartesianArrows.exists_lift x.1.base x.1.hom x.1.over_rgamma
    (rCirc_cocartesian_of_mem hq_M x)).choose_spec.1

private theorem rCircLiftSimplex_arrow {M_tens : SSet.{u}} [M_tens.Quasicategory]
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsCocartesianFibration q_M) {k : SimplexCategory}
    (x : (rCircObj q_M).obj (op k)) :
    rCircLiftSimplex hq_M x ▷ (Δ[1] : SSet.{u}) ≫ cocartesianArrows.arrow q_M rGammaNerve =
      x.1.hom :=
  (cocartesianArrows.exists_lift x.1.base x.1.hom x.1.over_rgamma
    (rCirc_cocartesian_of_mem hq_M x)).choose_spec.2

private theorem mCirc_cocartesian_of_mem {N_tens : SSet.{u}} [N_tens.Quasicategory]
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsCocartesianFibration q_N) {k : SimplexCategory}
    (x : (mCircObj q_N).obj (op k)) (v : (stdSimplex.obj k : SSet.{u}) _⦋0⦌) :
    IsCocartesianEdge q_N (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ x.1.hom) := by
  have hconst : (SSet.const v : (Δ[1] : SSet.{u}) ⟶ stdSimplex.obj k) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm v := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hover : (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ x.1.hom) ≫ q_N =
      nerveEdge (gammaComponent.{u} (deltaObj ((x.1.base.app (op ⦋0⦌) v).obj 0))) := by
    rw [Category.assoc, x.1.over_gamma, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
    exact gammaNerve_vertex_edge _
  have hv := x.2 (SSet.yonedaEquiv.symm v)
  rw [← hconst] at hv
  exact (exists_lmNerve_inert_cocartesian hq_N hover).1 hv

private noncomputable def mCircLiftSimplex {N_tens : SSet.{u}} [N_tens.Quasicategory]
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsCocartesianFibration q_N) {k : SimplexCategory}
    (x : (mCircObj q_N).obj (op k)) :
    (stdSimplex.obj k : SSet.{u}) ⟶ cocartesianArrows q_N gammaNerve :=
  (cocartesianArrows.exists_lift x.1.base x.1.hom x.1.over_gamma
    (mCirc_cocartesian_of_mem hq_N x)).choose

private theorem mCircLiftSimplex_base {N_tens : SSet.{u}} [N_tens.Quasicategory]
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsCocartesianFibration q_N) {k : SimplexCategory}
    (x : (mCircObj q_N).obj (op k)) :
    mCircLiftSimplex hq_N x ≫ cocartesianArrows.base q_N gammaNerve = x.1.base :=
  (cocartesianArrows.exists_lift x.1.base x.1.hom x.1.over_gamma
    (mCirc_cocartesian_of_mem hq_N x)).choose_spec.1

private theorem mCircLiftSimplex_arrow {N_tens : SSet.{u}} [N_tens.Quasicategory]
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsCocartesianFibration q_N) {k : SimplexCategory}
    (x : (mCircObj q_N).obj (op k)) :
    mCircLiftSimplex hq_N x ▷ (Δ[1] : SSet.{u}) ≫ cocartesianArrows.arrow q_N gammaNerve =
      x.1.hom :=
  (cocartesianArrows.exists_lift x.1.base x.1.hom x.1.over_gamma
    (mCirc_cocartesian_of_mem hq_N x)).choose_spec.2

/-- Canonical isomorphism `rCircObj q_M ≅ cocartesianArrows q_M rGammaNerve` when `q_M` is a
coCartesian fibration. -/
noncomputable def rCircIsoCocartesianArrows {M_tens : SSet.{u}} [M_tens.Quasicategory]
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsCocartesianFibration q_M) :
    rCircObj q_M ≅ cocartesianArrows q_M rGammaNerve where
  hom :=
    { app n := match n with
        | op _ => ↾fun x ↦ SSet.yonedaEquiv (rCircLiftSimplex hq_M x)
      naturality m n s := ConcreteCategory.hom_ext _ _ fun x ↦ by
        cases m with | op m =>
        cases n with | op n =>
        let g : n ⟶ m := s.unop
        have hs : s = g.op := rfl
        rw [hs]
        change SSet.yonedaEquiv (rCircLiftSimplex hq_M ((rCircObj q_M).map g.op x)) =
          (cocartesianArrows q_M rGammaNerve).map g.op (SSet.yonedaEquiv (rCircLiftSimplex hq_M x))
        rw [SSet.yonedaEquiv_naturality]
        congr 1
        apply cocartesianArrows.hom_ext
        · rw [rCircLiftSimplex_base, Category.assoc, rCircLiftSimplex_base]; rfl
        · rw [rCircLiftSimplex_arrow, comp_whiskerRight, Category.assoc, rCircLiftSimplex_arrow]; rfl }
  inv :=
    { app n := match n with
        | op k => ↾fun y ↦
          let f : (stdSimplex.obj k : SSet.{u}) ⟶ cocartesianArrows q_M rGammaNerve :=
            SSet.yonedaEquiv.symm y
          ⟨{ base := f ≫ cocartesianArrows.base q_M rGammaNerve
             hom := (f ▷ (Δ[1] : SSet.{u})) ≫ cocartesianArrows.arrow q_M rGammaNerve
             over_rgamma := by
               rw [Category.assoc, cocartesianArrows.arrow_comp, ← comp_whiskerRight_assoc] },
           fun v ↦ by
            let v₀ : (stdSimplex.obj k : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv v
            have hv : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v = SSet.const v₀ := by
              have hv0 : v = SSet.const v₀ := by
                rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
              rw [hv0, SSet.comp_const]
            have hfac : lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v)
                (𝟙 (Δ[1] : SSet.{u})) ≫ (f ▷ (Δ[1] : SSet.{u})) =
                lift (SSet.const (f.app (op ⦋0⦌) v₀)) (𝟙 (Δ[1] : SSet.{u})) := by
              apply CartesianMonoidalCategory.hom_ext
              · simp [hv, SSet.const_comp]
              · simp
            have hover : (lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v)
                (𝟙 (Δ[1] : SSet.{u})) ≫ (f ▷ (Δ[1] : SSet.{u})) ≫
                  cocartesianArrows.arrow q_M rGammaNerve) ≫ q_M =
                nerveEdge (rGammaComponent.{u}
                  (deltaObj (((f ≫ cocartesianArrows.base q_M rGammaNerve).app (op ⦋0⦌) v₀).obj 0))) := by
              rw [← Category.assoc, hfac, Category.assoc, cocartesianArrows.arrow_comp,
                ← Category.assoc, lift_whiskerRight, SSet.const_comp]
              exact rGammaNerve_vertex_edge _
            refine (exists_rmNerve_inert_cocartesian hq_M hover).2 ?_
            rw [← Category.assoc, hfac]
            exact cocartesianArrows.isCocartesianEdge_arrow q_M rGammaNerve _⟩
      naturality m n s := ConcreteCategory.hom_ext _ _ fun y ↦ by
        cases m with | op m =>
        cases n with | op n =>
        let g : n ⟶ m := s.unop
        have hs : s = g.op := rfl
        rw [hs]
        apply Subtype.ext
        have hy : SSet.yonedaEquiv.symm ((cocartesianArrows q_M rGammaNerve).map g.op y) =
            SSet.stdSimplex.map g ≫ SSet.yonedaEquiv.symm y := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        apply RCircAmbientSimplex.ext
        · change SSet.yonedaEquiv.symm ((cocartesianArrows q_M rGammaNerve).map g.op y) ≫ _ = _
          rw [hy, Category.assoc]; rfl
        · change (SSet.yonedaEquiv.symm ((cocartesianArrows q_M rGammaNerve).map g.op y) ▷ _) ≫ _ = _
          rw [hy, comp_whiskerRight, Category.assoc]; rfl }
  hom_inv_id := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    cases n with | op k =>
    apply Subtype.ext
    apply RCircAmbientSimplex.ext
    · change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (rCircLiftSimplex hq_M x)) ≫ _ = _
      rw [Equiv.symm_apply_apply, rCircLiftSimplex_base]; rfl
    · change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (rCircLiftSimplex hq_M x)) ▷ _) ≫ _ = _
      rw [Equiv.symm_apply_apply, rCircLiftSimplex_arrow]; rfl)
  inv_hom_id := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun y ↦ by
    cases n with | op k =>
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (rCircLiftSimplex hq_M _)) = _
    rw [Equiv.symm_apply_apply]
    apply cocartesianArrows.hom_ext
    · exact rCircLiftSimplex_base hq_M _
    · exact rCircLiftSimplex_arrow hq_M _)

/-- Canonical isomorphism `mCircObj q_N ≅ cocartesianArrows q_N gammaNerve` when `q_N` is a
coCartesian fibration. -/
noncomputable def mCircIsoCocartesianArrows {N_tens : SSet.{u}} [N_tens.Quasicategory]
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsCocartesianFibration q_N) :
    mCircObj q_N ≅ cocartesianArrows q_N gammaNerve where
  hom :=
    { app n := match n with
        | op _ => ↾fun x ↦ SSet.yonedaEquiv (mCircLiftSimplex hq_N x)
      naturality m n s := ConcreteCategory.hom_ext _ _ fun x ↦ by
        cases m with | op m =>
        cases n with | op n =>
        let g : n ⟶ m := s.unop
        have hs : s = g.op := rfl
        rw [hs]
        change SSet.yonedaEquiv (mCircLiftSimplex hq_N ((mCircObj q_N).map g.op x)) =
          (cocartesianArrows q_N gammaNerve).map g.op (SSet.yonedaEquiv (mCircLiftSimplex hq_N x))
        rw [SSet.yonedaEquiv_naturality]
        congr 1
        apply cocartesianArrows.hom_ext
        · rw [mCircLiftSimplex_base, Category.assoc, mCircLiftSimplex_base]; rfl
        · rw [mCircLiftSimplex_arrow, comp_whiskerRight, Category.assoc, mCircLiftSimplex_arrow]; rfl }
  inv :=
    { app n := match n with
        | op k => ↾fun y ↦
          let f : (stdSimplex.obj k : SSet.{u}) ⟶ cocartesianArrows q_N gammaNerve :=
            SSet.yonedaEquiv.symm y
          ⟨{ base := f ≫ cocartesianArrows.base q_N gammaNerve
             hom := (f ▷ (Δ[1] : SSet.{u})) ≫ cocartesianArrows.arrow q_N gammaNerve
             over_gamma := by
               rw [Category.assoc, cocartesianArrows.arrow_comp, ← comp_whiskerRight_assoc] },
           fun v ↦ by
            let v₀ : (stdSimplex.obj k : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv v
            have hv : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v = SSet.const v₀ := by
              have hv0 : v = SSet.const v₀ := by
                rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
              rw [hv0, SSet.comp_const]
            have hfac : lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v)
                (𝟙 (Δ[1] : SSet.{u})) ≫ (f ▷ (Δ[1] : SSet.{u})) =
                lift (SSet.const (f.app (op ⦋0⦌) v₀)) (𝟙 (Δ[1] : SSet.{u})) := by
              apply CartesianMonoidalCategory.hom_ext
              · simp [hv, SSet.const_comp]
              · simp
            have hover : (lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v)
                (𝟙 (Δ[1] : SSet.{u})) ≫ (f ▷ (Δ[1] : SSet.{u})) ≫
                  cocartesianArrows.arrow q_N gammaNerve) ≫ q_N =
                nerveEdge (gammaComponent.{u}
                  (deltaObj (((f ≫ cocartesianArrows.base q_N gammaNerve).app (op ⦋0⦌) v₀).obj 0))) := by
              rw [← Category.assoc, hfac, Category.assoc, cocartesianArrows.arrow_comp,
                ← Category.assoc, lift_whiskerRight, SSet.const_comp]
              exact gammaNerve_vertex_edge _
            refine (exists_lmNerve_inert_cocartesian hq_N hover).2 ?_
            rw [← Category.assoc, hfac]
            exact cocartesianArrows.isCocartesianEdge_arrow q_N gammaNerve _⟩
      naturality m n s := ConcreteCategory.hom_ext _ _ fun y ↦ by
        cases m with | op m =>
        cases n with | op n =>
        let g : n ⟶ m := s.unop
        have hs : s = g.op := rfl
        rw [hs]
        apply Subtype.ext
        have hy : SSet.yonedaEquiv.symm ((cocartesianArrows q_N gammaNerve).map g.op y) =
            SSet.stdSimplex.map g ≫ SSet.yonedaEquiv.symm y := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        apply MCircAmbientSimplex.ext
        · change SSet.yonedaEquiv.symm ((cocartesianArrows q_N gammaNerve).map g.op y) ≫ _ = _
          rw [hy, Category.assoc]; rfl
        · change (SSet.yonedaEquiv.symm ((cocartesianArrows q_N gammaNerve).map g.op y) ▷ _) ≫ _ = _
          rw [hy, comp_whiskerRight, Category.assoc]; rfl }
  hom_inv_id := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    cases n with | op k =>
    apply Subtype.ext
    apply MCircAmbientSimplex.ext
    · change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (mCircLiftSimplex hq_N x)) ≫ _ = _
      rw [Equiv.symm_apply_apply, mCircLiftSimplex_base]; rfl
    · change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (mCircLiftSimplex hq_N x)) ▷ _) ≫ _ = _
      rw [Equiv.symm_apply_apply, mCircLiftSimplex_arrow]; rfl)
  inv_hom_id := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun y ↦ by
    cases n with | op k =>
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (mCircLiftSimplex hq_N _)) = _
    rw [Equiv.symm_apply_apply]
    apply cocartesianArrows.hom_ext
    · exact mCircLiftSimplex_base hq_N _
    · exact mCircLiftSimplex_arrow hq_N _)

/-- `rCircIsoCocartesianArrows` intertwines `rCircToCCirc ≫ cCircProj` with `cocartesianArrows.base`. -/
theorem rCircIsoCocartesianArrows_base {M_tens : SSet.{u}} [M_tens.Quasicategory]
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsCocartesianFibration q_M) :
    (rCircIsoCocartesianArrows hq_M).hom ≫ cocartesianArrows.base q_M rGammaNerve =
      rCircToCCirc q_M ≫ cCircProj (pullback.snd q_M inclAssocRM) := by
  rw [rCircToCCirc_comp_proj]
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  cases n with | op k =>
  change (cocartesianArrows.base q_M rGammaNerve).app (op k)
      (SSet.yonedaEquiv (rCircLiftSimplex hq_M x)) = SSet.yonedaEquiv x.1.base
  rw [← SSet.yonedaEquiv_comp, rCircLiftSimplex_base]

/-- `mCircIsoCocartesianArrows` intertwines `mCircToCCirc ≫ cCircProj` with `cocartesianArrows.base`. -/
theorem mCircIsoCocartesianArrows_base {N_tens : SSet.{u}} [N_tens.Quasicategory]
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsCocartesianFibration q_N) :
    (mCircIsoCocartesianArrows hq_N).hom ≫ cocartesianArrows.base q_N gammaNerve =
      mCircToCCirc q_N ≫ cCircProj (pullback.snd q_N inclAssocLM) := by
  rw [mCircToCCirc_comp_proj]
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  cases n with | op k =>
  change (cocartesianArrows.base q_N gammaNerve).app (op k)
      (SSet.yonedaEquiv (mCircLiftSimplex hq_N x)) = SSet.yonedaEquiv x.1.base
  rw [← SSet.yonedaEquiv_comp, mCircLiftSimplex_base]

/-- `rCircIsoCocartesianArrows` intertwines `rCircAtZero` with `ι₀ ≫ cocartesianArrows.arrow`. -/
theorem rCircIsoCocartesianArrows_atZero {M_tens : SSet.{u}} [M_tens.Quasicategory]
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsCocartesianFibration q_M) :
    (rCircIsoCocartesianArrows hq_M).hom ≫ ι₀ ≫ cocartesianArrows.arrow q_M rGammaNerve =
      rCircAtZero q_M := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  cases n with | op k =>
  change (ι₀ ≫ cocartesianArrows.arrow q_M rGammaNerve).app (op k)
      (SSet.yonedaEquiv (rCircLiftSimplex hq_M x)) =
    SSet.yonedaEquiv (lift (𝟙 _) (SSet.const deltaOneVertex0) ≫ x.1.hom)
  rw [← SSet.yonedaEquiv_comp]
  congr 1
  rw [← Category.assoc, ← ι₀_comp, Category.assoc, rCircLiftSimplex_arrow]
  rfl

/-- `mCircIsoCocartesianArrows` intertwines `mCircAtZero` with `ι₀ ≫ cocartesianArrows.arrow`. -/
theorem mCircIsoCocartesianArrows_atZero {N_tens : SSet.{u}} [N_tens.Quasicategory]
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsCocartesianFibration q_N) :
    (mCircIsoCocartesianArrows hq_N).hom ≫ ι₀ ≫ cocartesianArrows.arrow q_N gammaNerve =
      mCircAtZero q_N := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  cases n with | op k =>
  change (ι₀ ≫ cocartesianArrows.arrow q_N gammaNerve).app (op k)
      (SSet.yonedaEquiv (mCircLiftSimplex hq_N x)) =
    SSet.yonedaEquiv (lift (𝟙 _) (SSet.const deltaOneVertex0) ≫ x.1.hom)
  rw [← SSet.yonedaEquiv_comp]
  congr 1
  rw [← Category.assoc, ← ι₀_comp, Category.assoc, mCircLiftSimplex_arrow]
  rfl

/-! ### Pullback of coCartesian fibrations over a common coCartesian fibration -/

/-- Pullback of two coCartesian fibrations along categorical fibrations preserving coCartesian edges
is a coCartesian fibration, with coCartesian edges detected on the two factors. -/
theorem isCocartesianFibration_pullback_over {R L C S : SSet.{u}} [S.Quasicategory]
    {p_R : R ⟶ S} {p_L : L ⟶ S} {p_C : C ⟶ S} {f : R ⟶ C} {g : L ⟶ C}
    (hp_R : IsCocartesianFibration p_R) (hp_L : IsCocartesianFibration p_L)
    (hp_C : IsCocartesianFibration p_C)
    (hf_over : f ≫ p_C = p_R) (hg_over : g ≫ p_C = p_L)
    (hf_cat : categoricalFibrations f)
    (hf_coc : ∀ e : (Δ[1] : SSet.{u}) ⟶ R, IsCocartesianEdge p_R e → IsCocartesianEdge p_C (e ≫ f))
    (hg_coc : ∀ e : (Δ[1] : SSet.{u}) ⟶ L, IsCocartesianEdge p_L e → IsCocartesianEdge p_C (e ≫ g)) :
    let q : pullback f g ⟶ S := pullback.fst f g ≫ p_R
    IsCocartesianFibration q ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ pullback f g,
        IsCocartesianEdge q e ↔
          IsCocartesianEdge p_R (e ≫ pullback.fst f g) ∧
            IsCocartesianEdge p_L (e ≫ pullback.snd f g) := by
  intro q
  have hq_eq : q = pullback.snd f g ≫ p_L := by
    dsimp only [q]
    rw [← hf_over, ← Category.assoc, pullback.condition, Category.assoc, hg_over]
  have hf_inn : InnerFibration f :=
    SimplicialMap.IsCategoricalFibration.innerFibration
      ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations f).2 hf_cat)
  have hp_R_inn : InnerFibration p_R :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge p_R).1 hp_R).1
  have hp_L_inn : InnerFibration p_L :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge p_L).1 hp_L).1
  have hp_C_inn : InnerFibration p_C :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge p_C).1 hp_C).1
  have : R.Quasicategory := quasicategory_of_innerFibration p_R
  have : L.Quasicategory := quasicategory_of_innerFibration p_L
  have : C.Quasicategory := quasicategory_of_innerFibration p_C
  have hsnd_inn : InnerFibration (pullback.snd f g) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (.of_hasPullback f g)
      (mem_innerFibrations f))
  have hq_inn : InnerFibration q := by
    rw [hq_eq]
    exact (innerFibration_iff _).2 (innerFibrations.comp_mem _ _ (mem_innerFibrations _)
      (mem_innerFibrations _))
  have : (pullback f g).Quasicategory := quasicategory_of_innerFibration q
  -- Sufficient condition for an edge of `pullback f g` to be `q`-coCartesian.
  have hcoc_of : ∀ e : (Δ[1] : SSet.{u}) ⟶ pullback f g,
      IsCocartesianEdge p_R (e ≫ pullback.fst f g) →
      IsCocartesianEdge p_L (e ≫ pullback.snd f g) →
      IsCocartesianEdge q e := by
    intro e heR heL
    have heF : IsCocartesianEdge f (e ≫ pullback.fst f g) :=
      isCocartesianEdge_of_comp_inner f p_C (hf_over.symm ▸ heR) (hf_coc _ heR)
    refine (isCocartesianEdge_iff_hasLift_firstOuterHorn q e).2 fun n a b sq ha ↦ ?_
    have sqL : CommSq (a ≫ pullback.snd f g) (horn (0 + n + 2) 0).ι p_L b :=
      ⟨by rw [Category.assoc, ← hq_eq, sq.w]⟩
    have haL : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫
        a ≫ pullback.snd f g = e ≫ pullback.snd f g := by
      rw [← Category.assoc, ha]
    obtain ⟨l, hl₁, hl₂⟩ :=
      ((isCocartesianEdge_iff_hasLift_firstOuterHorn p_L (e ≫ pullback.snd f g)).1 heL n
        sqL haL).exists_lift
    have sqR : CommSq (a ≫ pullback.fst f g) (horn (0 + n + 2) 0).ι f (l ≫ g) :=
      ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, ← hl₁, Category.assoc]⟩
    have haR : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫
        a ≫ pullback.fst f g = e ≫ pullback.fst f g := by
      rw [← Category.assoc, ha]
    obtain ⟨r, hr₁, hr₂⟩ :=
      ((isCocartesianEdge_iff_hasLift_firstOuterHorn f (e ≫ pullback.fst f g)).1 heF n
        sqR haR).exists_lift
    refine CommSq.HasLift.mk' ⟨pullback.lift r l hr₂, pullback.hom_ext ?_ ?_, ?_⟩
    · rw [Category.assoc, pullback.lift_fst, hr₁]
    · rw [Category.assoc, pullback.lift_snd, hl₁]
    · rw [hq_eq, ← Category.assoc, pullback.lift_snd, hl₂]
  -- Existence of coCartesian lifts along `q`.
  have hlift : ∀ (α : (Δ[1] : SSet.{u}) ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ pullback f g),
      x ≫ q = stdSimplex.δ (1 : Fin 2) ≫ α →
      ∃ e : (Δ[1] : SSet.{u}) ⟶ pullback f g,
        stdSimplex.δ (1 : Fin 2) ≫ e = x ∧ e ≫ q = α ∧
          IsCocartesianEdge p_R (e ≫ pullback.fst f g) ∧
          IsCocartesianEdge p_L (e ≫ pullback.snd f g) := by
    intro α x hx
    obtain ⟨_, hL⟩ := (isCocartesianFibration_iff_exists_isCocartesianEdge p_L).1 hp_L
    obtain ⟨_, hR⟩ := (isCocartesianFibration_iff_exists_isCocartesianEdge p_R).1 hp_R
    obtain ⟨eL, heL0, heLp, heLc⟩ := hL α (x ≫ pullback.snd f g) (by
      rw [Category.assoc, ← hq_eq, hx])
    obtain ⟨eR', heR'0, heR'p, heR'c⟩ := hR α (x ≫ pullback.fst f g) (by
      rw [Category.assoc, hx])
    have hsrc_eq : C.δ 1 (SSet.yonedaEquiv (eL ≫ g)) = C.δ 1 (SSet.yonedaEquiv (eR' ≫ f)) := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (eL ≫ g) = stdSimplex.δ (1 : Fin 2) ≫ (eR' ≫ f) := by
        rw [← Category.assoc, heL0, ← Category.assoc, heR'0, Category.assoc, Category.assoc,
          pullback.condition]
      change C.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv (eL ≫ g)) =
        C.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv (eR' ≫ f))
      rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality]
      exact congrArg SSet.yonedaEquiv h1
    have hbase_eq : (eR' ≫ f) ≫ p_C = (eL ≫ g) ≫ p_C := by
      rw [Category.assoc, hf_over, heR'p, Category.assoc, hg_over, heLp]
    let eR'_edge : Edge (C.δ 1 (SSet.yonedaEquiv (eR' ≫ f)))
        (C.δ 0 (SSet.yonedaEquiv (eR' ≫ f))) := Edge.mk' (SSet.yonedaEquiv (eR' ≫ f))
    let eL_edge : Edge (C.δ 1 (SSet.yonedaEquiv (eR' ≫ f)))
        (C.δ 0 (SSet.yonedaEquiv (eL ≫ g))) :=
      Edge.mk (SSet.yonedaEquiv (eL ≫ g)) hsrc_eq rfl
    obtain ⟨u_e, hu_inv, ⟨τ⟩, -⟩ :=
      exists_invStruct_of_isCocartesianEdge (p := p_C) eR'_edge eL_edge
        (by
          change IsCocartesianEdge p_C (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (eR' ≫ f)))
          rw [Equiv.symm_apply_apply]; exact hf_coc _ heR'c)
        (by
          change IsCocartesianEdge p_C (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (eL ≫ g)))
          rw [Equiv.symm_apply_apply]; exact hg_coc _ heLc)
        (by
          change p_C.app (op ⦋1⦌) (SSet.yonedaEquiv (eR' ≫ f)) =
            p_C.app (op ⦋1⦌) (SSet.yonedaEquiv (eL ≫ g))
          rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hbase_eq])
    obtain ⟨_, hf_iso⟩ :=
      (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges f).1
        ((categoricalFibrations_iff_quasicategoryIsofibrations f).1 hf_cat)
    have hu_src : (stdSimplex.δ (0 : Fin 2) ≫ eR') ≫ f =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm u_e.edge := by
      apply SSet.yonedaEquiv.injective
      rw [Category.assoc, u_e.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
      change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ eR' ≫ f) = _
      rw [← SSet.yonedaEquiv_naturality]
      rfl
    obtain ⟨w, hw0, hwf, hw_inv⟩ := hf_iso (stdSimplex.δ (0 : Fin 2) ≫ eR')
      (SSet.yonedaEquiv.symm u_e.edge) hu_src
      ⟨hu_inv.some.ofEq (Equiv.apply_symm_apply _ _).symm⟩
    let σ_base : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm τ.simplex
    have hσ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ_base = eR' ≫ f := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂]
      exact Equiv.symm_apply_apply _ _
    have hσ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ_base = w ≫ f := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀, hwf]
    have hσ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ_base = eL ≫ g := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₁]
      exact Equiv.symm_apply_apply _ _
    obtain ⟨a, ha₂, ha₀⟩ := horn₂₁.isPushout.exists_desc eR' w hw0.symm
    have sqτ : CommSq a (horn 2 1).ι f σ_base := ⟨by
      apply horn₂₁.isPushout.hom_ext
      · rw [← Category.assoc, ha₂, ← Category.assoc, horn.ι_ι, hσ₂]
      · rw [← Category.assoc, ha₀, ← Category.assoc, horn.ι_ι, hσ₀]⟩
    obtain ⟨lτ⟩ := ((mem_innerFibrations f _
      (innerHornInclusions.intro (1 : Fin 3) (by decide) (by decide))).sq_hasLift sqτ).exists_lift
    let eR : (Δ[1] : SSet.{u}) ⟶ R := stdSimplex.δ (1 : Fin 3) ≫ lτ.l
    have heR_f : eR ≫ f = eL ≫ g := by
      dsimp only [eR]
      rw [Category.assoc, lτ.fac_right, hσ₁]
    have heR_d2 : stdSimplex.δ (2 : Fin 3) ≫ lτ.l = eR' := by
      rw [← horn.ι_ι_assoc (1 : Fin 3) (2 : Fin 3) (by decide), lτ.fac_left, ha₂]
    have heR_d0 : stdSimplex.δ (0 : Fin 3) ≫ lτ.l = w := by
      rw [← horn.ι_ι_assoc (1 : Fin 3) (0 : Fin 3) (by decide), lτ.fac_left, ha₀]
    have heR_src : stdSimplex.δ (1 : Fin 2) ≫ eR = x ≫ pullback.fst f g := by
      change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (Fin.castSucc (1 : Fin 2)) ≫ lτ.l = _
      rw [← stdSimplex.δ_comp_δ_assoc (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl lτ.l]
      change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ lτ.l = _
      rw [heR_d2, heR'0]
    have hw_coc : IsCocartesianEdge p_R w :=
      (isCocartesianEdge_iff_shared _ _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p_R w hw_inv)
    have heR_coc : IsCocartesianEdge p_R eR := by
      have htri := LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
        p_R lτ.l ((isCocartesianEdge_iff_shared _ _).1 (heR_d2.symm ▸ heR'c))
      exact (isCocartesianEdge_iff_shared _ _).2 (htri.1
        ((isCocartesianEdge_iff_shared _ _).1 (heR_d0.symm ▸ hw_coc)))
    refine ⟨pullback.lift eR eL heR_f, pullback.hom_ext ?_ ?_, ?_, ?_, ?_⟩
    · rw [Category.assoc, pullback.lift_fst, heR_src]
    · rw [Category.assoc, pullback.lift_snd, heL0]
    · rw [hq_eq, ← Category.assoc, pullback.lift_snd, heLp]
    · rw [pullback.lift_fst]; exact heR_coc
    · rw [pullback.lift_snd]; exact heLc
  have hq_coc : IsCocartesianFibration q :=
    (isCocartesianFibration_iff_exists_isCocartesianEdge q).2
      ⟨hq_inn, fun α x hx ↦ by
        obtain ⟨e, he0, hep, heR, heL⟩ := hlift α x hx
        exact ⟨e, he0, hep, hcoc_of e heR heL⟩⟩
  refine ⟨hq_coc, fun e ↦ ⟨fun he ↦ ?_, fun ⟨heR, heL⟩ ↦ hcoc_of e heR heL⟩⟩
  obtain ⟨e', he'0, he'p, he'R, he'L⟩ := hlift (e ≫ q) (stdSimplex.δ (1 : Fin 2) ≫ e) (by
    rw [Category.assoc])
  have he'_coc : IsCocartesianEdge q e' := hcoc_of e' he'R he'L
  have hsrc_e : (pullback f g).δ 1 (SSet.yonedaEquiv e) =
      (pullback f g).δ 1 (SSet.yonedaEquiv e') := by
    change (pullback f g).map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv e) =
      (pullback f g).map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv e')
    rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality]
    exact congrArg SSet.yonedaEquiv he'0.symm
  let e'_edge : Edge ((pullback f g).δ 1 (SSet.yonedaEquiv e'))
      ((pullback f g).δ 0 (SSet.yonedaEquiv e')) := Edge.mk' (SSet.yonedaEquiv e')
  let e_edge : Edge ((pullback f g).δ 1 (SSet.yonedaEquiv e'))
      ((pullback f g).δ 0 (SSet.yonedaEquiv e)) :=
    Edge.mk (SSet.yonedaEquiv e) hsrc_e rfl
  obtain ⟨k, hk_inv, ⟨τ⟩, -⟩ := exists_invStruct_of_isCocartesianEdge (p := q) e'_edge e_edge
    (by
      change IsCocartesianEdge q (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e'))
      rw [Equiv.symm_apply_apply]; exact he'_coc)
    (by
      change IsCocartesianEdge q (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e))
      rw [Equiv.symm_apply_apply]; exact he)
    (by
      change q.app (op ⦋1⦌) (SSet.yonedaEquiv e') = q.app (op ⦋1⦌) (SSet.yonedaEquiv e)
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, he'p])
  constructor
  · have htri := LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
      p_R (SSet.yonedaEquiv.symm τ.simplex ≫ pullback.fst f g) (by
        rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂]
        change LeanFormalizations.Quasicategories.IsCocartesianEdge p_R
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e') ≫ pullback.fst f g)
        rw [Equiv.symm_apply_apply]
        exact (isCocartesianEdge_iff_shared _ _).1 he'R)
    have hkR : IsCocartesianEdge p_R (stdSimplex.δ (0 : Fin 3) ≫
        SSet.yonedaEquiv.symm τ.simplex ≫ pullback.fst f g) := by
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀]
      have hinvR : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm k.edge ≫
          pullback.fst f g))).InvStruct :=
        (hk_inv.some.map (pullback.fst f g)).ofEq (by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
      exact (isCocartesianEdge_iff_shared _ _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p_R _ ⟨hinvR⟩)
    have hlong := htri.1 ((isCocartesianEdge_iff_shared _ _).1 hkR)
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₁] at hlong
    change LeanFormalizations.Quasicategories.IsCocartesianEdge p_R
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e) ≫ pullback.fst f g) at hlong
    rw [Equiv.symm_apply_apply] at hlong
    exact (isCocartesianEdge_iff_shared _ _).2 hlong
  · have htri := LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
      p_L (SSet.yonedaEquiv.symm τ.simplex ≫ pullback.snd f g) (by
        rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂]
        change LeanFormalizations.Quasicategories.IsCocartesianEdge p_L
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e') ≫ pullback.snd f g)
        rw [Equiv.symm_apply_apply]
        exact (isCocartesianEdge_iff_shared _ _).1 he'L)
    have hkL : IsCocartesianEdge p_L (stdSimplex.δ (0 : Fin 3) ≫
        SSet.yonedaEquiv.symm τ.simplex ≫ pullback.snd f g) := by
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀]
      have hinvL : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm k.edge ≫
          pullback.snd f g))).InvStruct :=
        (hk_inv.some.map (pullback.snd f g)).ofEq (by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
      exact (isCocartesianEdge_iff_shared _ _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p_L _ ⟨hinvL⟩)
    have hlong := htri.1 ((isCocartesianEdge_iff_shared _ _).1 hkL)
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₁] at hlong
    change LeanFormalizations.Quasicategories.IsCocartesianEdge p_L
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e) ≫ pullback.snd f g) at hlong
    rw [Equiv.symm_apply_apply] at hlong
    exact (isCocartesianEdge_iff_shared _ _).2 hlong

/-! ### Applying the general result to `barProj` -/

/-- `cCircMap π hπ` is a trivial Kan fibration whenever `π` is. -/
theorem trivialKanFibrations_cCircMap {C₁ C₂ : SSet.{u}} {p₁ : C₁ ⟶ assocNerve.{u}}
    {p₂ : C₂ ⟶ assocNerve.{u}} {π : C₁ ⟶ C₂} (hπ : π ≫ p₂ = p₁)
    (hπ_tk : IsTrivialKanFibration π) :
    trivialKanFibrations (cCircMap π hπ) := by
  have hπ' : trivialKanFibrations π := (trivialKanFibrations_iff π).2 hπ_tk
  have hsq : IsPullback (pullback.fst p₁ cutNerve) (cCircMap π hπ) π (pullback.fst p₂ cutNerve) := by
    refine IsPullback.mk' (by rw [cCircMap, pullback.lift_fst])
      (fun {T} a b h1 h2 ↦ pullback.hom_ext h1 (by
        have := congrArg (· ≫ cCircProj p₂) h2
        simpa [Category.assoc, cCircMap_comp_proj] using this))
      fun {T} a b h ↦ ⟨pullback.lift a (b ≫ cCircProj p₂) (by
        rw [← hπ, ← Category.assoc, h, Category.assoc, pullback.condition, ← Category.assoc]),
        pullback.lift_fst _ _ _,
        pullback.hom_ext (by rw [Category.assoc, cCircMap, pullback.lift_fst, pullback.lift_fst_assoc, h])
          (by rw [Category.assoc, cCircMap_comp_proj, pullback.lift_snd])⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hπ' ⊢
  exact MorphismProperty.of_isPullback hsq hπ'

/-- `rCircToCCircVia` is a categorical fibration over `deltaOpNerve` preserving coCartesian edges. -/
theorem rCircToCCircVia_properties {C_tens M_tens : SSet.{u}} [C_tens.Quasicategory]
    [M_tens.Quasicategory] {p_C : C_tens ⟶ assocNerve.{u}} (hp_C : IsCocartesianFibration p_C)
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsCocartesianFibration q_M)
    {π_M : pullback q_M inclAssocRM ⟶ C_tens}
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (hπ_M_tk : IsTrivialKanFibration π_M) :
    IsCocartesianFibration (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C) ∧
    categoricalFibrations (rCircToCCircVia q_M π_M hπ_M) ∧
    (∀ e : (Δ[1] : SSet.{u}) ⟶ rCircObj q_M,
      IsCocartesianEdge (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C) e ↔
        IsCocartesianEdge q_M (e ≫ rCircAtZero q_M)) ∧
    (∀ e : (Δ[1] : SSet.{u}) ⟶ rCircObj q_M,
      IsCocartesianEdge (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C) e →
        IsCocartesianEdge (cCircProj p_C) (e ≫ rCircToCCircVia q_M π_M hπ_M)) := by
  have hbase_eq : rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C =
      (rCircIsoCocartesianArrows hq_M).hom ≫ cocartesianArrows.base q_M rGammaNerve := by
    rw [rCircToCCircVia, Category.assoc, cCircMap_comp_proj, rCircIsoCocartesianArrows_base]
  have htarget_iso : ∃ e_pb : pullback q_M (ι₁ ≫ rGammaNerve) ≅
      cCircObj (pullback.snd q_M inclAssocRM),
      (rCircIsoCocartesianArrows hq_M).hom ≫ cocartesianArrows.target q_M rGammaNerve ≫ e_pb.hom =
        rCircToCCirc q_M ∧
      e_pb.hom ≫ cCircProj (pullback.snd q_M inclAssocRM) = pullback.snd q_M (ι₁ ≫ rGammaNerve) := by
    let e1 : pullback q_M (ι₁ ≫ rGammaNerve) ≅ pullback q_M (cutNerve ≫ inclAssocRM) :=
      pullbackSndEqIso q_M rGammaNerve_at_one
    let e2 : pullback q_M (cutNerve ≫ inclAssocRM) ≅ cCircObj (pullback.snd q_M inclAssocRM) :=
      { hom := pullback.lift
          (pullback.lift (pullback.fst q_M (cutNerve ≫ inclAssocRM))
            (pullback.snd q_M (cutNerve ≫ inclAssocRM) ≫ cutNerve)
            (by rw [pullback.condition, Category.assoc]))
          (pullback.snd q_M (cutNerve ≫ inclAssocRM))
          (by simp)
        inv := pullback.lift
          (pullback.fst _ _ ≫ pullback.fst q_M inclAssocRM)
          (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
                Category.assoc])
        hom_inv_id := pullback.hom_ext
          (by simp [Category.assoc]) (by simp)
        inv_hom_id := pullback.hom_ext
          (pullback.hom_ext (by simp [Category.assoc]) (by simp [pullback.condition]))
          (by simp) }
    have he1_fst : e1.hom ≫ pullback.fst q_M (cutNerve ≫ inclAssocRM) =
        pullback.fst q_M (ι₁ ≫ rGammaNerve) :=
      pullbackSndEqIso_hom_fst q_M rGammaNerve_at_one
    have he1_snd : e1.hom ≫ pullback.snd q_M (cutNerve ≫ inclAssocRM) =
        pullback.snd q_M (ι₁ ≫ rGammaNerve) :=
      pullbackSndEqIso_hom_snd q_M rGammaNerve_at_one
    refine ⟨e1 ≪≫ e2, ?_, ?_⟩
    · apply pullback.hom_ext
      · apply pullback.hom_ext
        · have htarget_fst : (rCircIsoCocartesianArrows hq_M).hom ≫
              cocartesianArrows.target q_M rGammaNerve ≫ pullback.fst q_M (ι₁ ≫ rGammaNerve) =
              (rCircSubcomplex q_M).ι ≫ rCircAmbientToBase q_M ≫
                pullback.fst q_M (cutNerve ≫ inclAssocRM) := by
            rw [cocartesianArrows.target_fst, rCircAmbientToBase, pullback.lift_fst]
            refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
            cases m with | op l =>
            change (ι₁ ≫ cocartesianArrows.arrow q_M rGammaNerve).app (op l)
                (SSet.yonedaEquiv (rCircLiftSimplex hq_M y)) =
              SSet.yonedaEquiv (lift (𝟙 _) (SSet.const deltaOneVertex1) ≫ y.1.hom)
            rw [← SSet.yonedaEquiv_comp]
            congr 1
            rw [← Category.assoc, ← ι₁_comp, Category.assoc, rCircLiftSimplex_arrow]
            rfl
          simp only [Iso.trans_hom, Category.assoc, e2, pullback.lift_fst, he1_fst, rCircToCCirc]
          exact htarget_fst
        · have hsnd_eq : (rCircIsoCocartesianArrows hq_M).hom ≫
              cocartesianArrows.target q_M rGammaNerve ≫ (e1 ≪≫ e2).hom ≫
              pullback.fst _ _ ≫ pullback.snd q_M inclAssocRM =
              (rCircIsoCocartesianArrows hq_M).hom ≫
              cocartesianArrows.base q_M rGammaNerve ≫ cutNerve := by
            simp only [Iso.trans_hom, Category.assoc, e2, pullback.lift_fst_assoc, pullback.lift_snd]
            rw [← Category.assoc e1.hom, he1_snd, ← Category.assoc (cocartesianArrows.target _ _),
              cocartesianArrows.target_snd]
          have hrhs_eq : rCircToCCirc q_M ≫ pullback.fst _ _ ≫ pullback.snd q_M inclAssocRM =
              rCircToCCirc q_M ≫ cCircProj (pullback.snd q_M inclAssocRM) ≫ cutNerve := by
            rw [pullback.condition]
          simp only [Category.assoc]
          rw [hsnd_eq, hrhs_eq, ← Category.assoc, rCircIsoCocartesianArrows_base hq_M,
            Category.assoc]
      · simp only [Iso.trans_hom, Category.assoc, e2, pullback.lift_snd, he1_snd,
          cocartesianArrows.target_snd]
        exact rCircIsoCocartesianArrows_base hq_M
    · simp only [Iso.trans_hom, Category.assoc, e2, cCircProj, pullback.lift_snd, he1_snd]
  obtain ⟨e_pb, he_pb, he_pb_proj⟩ := htarget_iso
  have hcoc_base : IsCocartesianFibration (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C) := by
    rw [hbase_eq]
    exact (HigherToposTheory.CartesianIntervalCorrespondence.isCocartesianFibration_iff_of_equivalence_over
      _ _
      ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
        (cocartesianArrows.isCocartesianFibration_base (H := rGammaNerve) hq_M).isCategoricalFibration)
      (categoricalFibrations.comp_mem _ _ (categoricalFibrations.of_isIso _)
        ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
          (cocartesianArrows.isCocartesianFibration_base (H := rGammaNerve) hq_M).isCategoricalFibration))
      (categoricalEquivalences.of_isIso _)).2
      (cocartesianArrows.isCocartesianFibration_base hq_M)
  have htk := trivialKanFibrations_cCircMap hπ_M hπ_M_tk
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences] at htk
  have hcat_via : categoricalFibrations (rCircToCCircVia q_M π_M hπ_M) := by
    rw [rCircToCCircVia, ← he_pb]
    exact categoricalFibrations.comp_mem _ _
      (categoricalFibrations.comp_mem _ _ (categoricalFibrations.of_isIso _)
        (categoricalFibrations.comp_mem _ _
          (cocartesianArrows.categoricalFibrations_target (H := rGammaNerve) hq_M)
          (categoricalFibrations.of_isIso _)))
      htk.1
  have hedge_iff : ∀ e : (Δ[1] : SSet.{u}) ⟶ rCircObj q_M,
      IsCocartesianEdge (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C) e ↔
        IsCocartesianEdge q_M (e ≫ rCircAtZero q_M) := by
    intro e
    rw [hbase_eq,
      HigherToposTheory.CartesianIntervalCorrespondence.isCocartesianEdge_iff_of_equivalence_over
        _ _
        ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
          (cocartesianArrows.isCocartesianFibration_base (H := rGammaNerve) hq_M).isCategoricalFibration)
        (categoricalFibrations.comp_mem _ _ (categoricalFibrations.of_isIso _)
          ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
            (cocartesianArrows.isCocartesianFibration_base (H := rGammaNerve) hq_M).isCategoricalFibration))
        (categoricalEquivalences.of_isIso _),
      cocartesianArrows.isCocartesianEdge_base_iff hq_M,
      Category.assoc, rCircIsoCocartesianArrows_atZero hq_M]
  refine ⟨hcoc_base, hcat_via, hedge_iff, fun e he ↦ ?_⟩
  have h1 : IsCocartesianEdge (cocartesianArrows.base q_M rGammaNerve)
      (e ≫ (rCircIsoCocartesianArrows hq_M).hom) := by
    rw [cocartesianArrows.isCocartesianEdge_base_iff hq_M, Category.assoc,
      rCircIsoCocartesianArrows_atZero hq_M]
    exact (hedge_iff e).1 he
  have h2 := cocartesianArrows.isCocartesianEdge_comp_target hq_M _ h1
  have hpC_coc : IsCocartesianFibration (cCircProj p_C) :=
    HigherToposTheory.isCocartesianFibration_of_isPullback (.of_hasPullback p_C cutNerve) hp_C
  have hpb_coc : IsCocartesianFibration (pullback.snd q_M (ι₁ ≫ rGammaNerve)) :=
    HigherToposTheory.isCocartesianFibration_of_isPullback (.of_hasPullback q_M _) hq_M
  have hproj_eq : (e_pb.hom ≫ cCircMap π_M hπ_M) ≫ cCircProj p_C =
      pullback.snd q_M (ι₁ ≫ rGammaNerve) := by
    rw [Category.assoc, cCircMap_comp_proj, he_pb_proj]
  have h3 := (HigherToposTheory.CartesianIntervalCorrespondence.isCocartesianEdge_iff_of_equivalence_over
    (e_pb.hom ≫ cCircMap π_M hπ_M) (cCircProj p_C)
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 hpC_coc.isCategoricalFibration)
    (hproj_eq.symm ▸ (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
      hpb_coc.isCategoricalFibration)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) htk.2)
    ((e ≫ (rCircIsoCocartesianArrows hq_M).hom) ≫ cocartesianArrows.target q_M rGammaNerve)).1
    (hproj_eq.symm ▸ h2)
  have hcomp : ((e ≫ (rCircIsoCocartesianArrows hq_M).hom) ≫
      cocartesianArrows.target q_M rGammaNerve) ≫ e_pb.hom ≫ cCircMap π_M hπ_M =
      e ≫ rCircToCCircVia q_M π_M hπ_M := by
    rw [rCircToCCircVia, ← he_pb]
    simp only [Category.assoc]
  rwa [hcomp] at h3

/-- `mCircToCCircVia` is a categorical fibration over `deltaOpNerve` preserving coCartesian edges. -/
theorem mCircToCCircVia_properties {C_tens N_tens : SSet.{u}} [C_tens.Quasicategory]
    [N_tens.Quasicategory] {p_C : C_tens ⟶ assocNerve.{u}} (hp_C : IsCocartesianFibration p_C)
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsCocartesianFibration q_N)
    {π_N : pullback q_N inclAssocLM ⟶ C_tens}
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM)
    (hπ_N_tk : IsTrivialKanFibration π_N) :
    IsCocartesianFibration (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C) ∧
    categoricalFibrations (mCircToCCircVia q_N π_N hπ_N) ∧
    (∀ e : (Δ[1] : SSet.{u}) ⟶ mCircObj q_N,
      IsCocartesianEdge (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C) e ↔
        IsCocartesianEdge q_N (e ≫ mCircAtZero q_N)) ∧
    (∀ e : (Δ[1] : SSet.{u}) ⟶ mCircObj q_N,
      IsCocartesianEdge (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C) e →
        IsCocartesianEdge (cCircProj p_C) (e ≫ mCircToCCircVia q_N π_N hπ_N)) := by
  have hbase_eq : mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C =
      (mCircIsoCocartesianArrows hq_N).hom ≫ cocartesianArrows.base q_N gammaNerve := by
    rw [mCircToCCircVia, Category.assoc, cCircMap_comp_proj, mCircIsoCocartesianArrows_base]
  have htarget_iso : ∃ e_pb : pullback q_N (ι₁ ≫ gammaNerve) ≅
      cCircObj (pullback.snd q_N inclAssocLM),
      (mCircIsoCocartesianArrows hq_N).hom ≫ cocartesianArrows.target q_N gammaNerve ≫ e_pb.hom =
        mCircToCCirc q_N ∧
      e_pb.hom ≫ cCircProj (pullback.snd q_N inclAssocLM) = pullback.snd q_N (ι₁ ≫ gammaNerve) := by
    let e1 : pullback q_N (ι₁ ≫ gammaNerve) ≅ pullback q_N (cutNerve ≫ inclAssocLM) :=
      pullbackSndEqIso q_N gammaNerve_at_one
    let e2 : pullback q_N (cutNerve ≫ inclAssocLM) ≅ cCircObj (pullback.snd q_N inclAssocLM) :=
      { hom := pullback.lift
          (pullback.lift (pullback.fst q_N (cutNerve ≫ inclAssocLM))
            (pullback.snd q_N (cutNerve ≫ inclAssocLM) ≫ cutNerve)
            (by rw [pullback.condition, Category.assoc]))
          (pullback.snd q_N (cutNerve ≫ inclAssocLM))
          (by simp)
        inv := pullback.lift
          (pullback.fst _ _ ≫ pullback.fst q_N inclAssocLM)
          (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
                Category.assoc])
        hom_inv_id := pullback.hom_ext
          (by simp [Category.assoc]) (by simp)
        inv_hom_id := pullback.hom_ext
          (pullback.hom_ext (by simp [Category.assoc]) (by simp [pullback.condition]))
          (by simp) }
    have he1_fst : e1.hom ≫ pullback.fst q_N (cutNerve ≫ inclAssocLM) =
        pullback.fst q_N (ι₁ ≫ gammaNerve) :=
      pullbackSndEqIso_hom_fst q_N gammaNerve_at_one
    have he1_snd : e1.hom ≫ pullback.snd q_N (cutNerve ≫ inclAssocLM) =
        pullback.snd q_N (ι₁ ≫ gammaNerve) :=
      pullbackSndEqIso_hom_snd q_N gammaNerve_at_one
    refine ⟨e1 ≪≫ e2, ?_, ?_⟩
    · apply pullback.hom_ext
      · apply pullback.hom_ext
        · have htarget_fst : (mCircIsoCocartesianArrows hq_N).hom ≫
              cocartesianArrows.target q_N gammaNerve ≫ pullback.fst q_N (ι₁ ≫ gammaNerve) =
              (mCircSubcomplex q_N).ι ≫ mCircAmbientToBase q_N ≫
                pullback.fst q_N (cutNerve ≫ inclAssocLM) := by
            rw [cocartesianArrows.target_fst, mCircAmbientToBase, pullback.lift_fst]
            refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
            cases m with | op l =>
            change (ι₁ ≫ cocartesianArrows.arrow q_N gammaNerve).app (op l)
                (SSet.yonedaEquiv (mCircLiftSimplex hq_N y)) =
              SSet.yonedaEquiv (lift (𝟙 _) (SSet.const deltaOneVertex1) ≫ y.1.hom)
            rw [← SSet.yonedaEquiv_comp]
            congr 1
            rw [← Category.assoc, ← ι₁_comp, Category.assoc, mCircLiftSimplex_arrow]
            rfl
          simp only [Iso.trans_hom, Category.assoc, e2, pullback.lift_fst, he1_fst, mCircToCCirc]
          exact htarget_fst
        · have hsnd_eq : (mCircIsoCocartesianArrows hq_N).hom ≫
              cocartesianArrows.target q_N gammaNerve ≫ (e1 ≪≫ e2).hom ≫
              pullback.fst _ _ ≫ pullback.snd q_N inclAssocLM =
              (mCircIsoCocartesianArrows hq_N).hom ≫
              cocartesianArrows.base q_N gammaNerve ≫ cutNerve := by
            simp only [Iso.trans_hom, Category.assoc, e2, pullback.lift_fst_assoc, pullback.lift_snd]
            rw [← Category.assoc e1.hom, he1_snd, ← Category.assoc (cocartesianArrows.target _ _),
              cocartesianArrows.target_snd]
          have hrhs_eq : mCircToCCirc q_N ≫ pullback.fst _ _ ≫ pullback.snd q_N inclAssocLM =
              mCircToCCirc q_N ≫ cCircProj (pullback.snd q_N inclAssocLM) ≫ cutNerve := by
            rw [pullback.condition]
          simp only [Category.assoc]
          rw [hsnd_eq, hrhs_eq, ← Category.assoc, mCircIsoCocartesianArrows_base hq_N,
            Category.assoc]
      · simp only [Iso.trans_hom, Category.assoc, e2, pullback.lift_snd, he1_snd,
          cocartesianArrows.target_snd]
        exact mCircIsoCocartesianArrows_base hq_N
    · simp only [Iso.trans_hom, Category.assoc, e2, cCircProj, pullback.lift_snd, he1_snd]
  obtain ⟨e_pb, he_pb, he_pb_proj⟩ := htarget_iso
  have hcoc_base : IsCocartesianFibration (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C) := by
    rw [hbase_eq]
    exact (HigherToposTheory.CartesianIntervalCorrespondence.isCocartesianFibration_iff_of_equivalence_over
      _ _
      ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
        (cocartesianArrows.isCocartesianFibration_base (H := gammaNerve) hq_N).isCategoricalFibration)
      (categoricalFibrations.comp_mem _ _ (categoricalFibrations.of_isIso _)
        ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
          (cocartesianArrows.isCocartesianFibration_base (H := gammaNerve) hq_N).isCategoricalFibration))
      (categoricalEquivalences.of_isIso _)).2
      (cocartesianArrows.isCocartesianFibration_base hq_N)
  have htk := trivialKanFibrations_cCircMap hπ_N hπ_N_tk
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences] at htk
  have hcat_via : categoricalFibrations (mCircToCCircVia q_N π_N hπ_N) := by
    rw [mCircToCCircVia, ← he_pb]
    exact categoricalFibrations.comp_mem _ _
      (categoricalFibrations.comp_mem _ _ (categoricalFibrations.of_isIso _)
        (categoricalFibrations.comp_mem _ _
          (cocartesianArrows.categoricalFibrations_target (H := gammaNerve) hq_N)
          (categoricalFibrations.of_isIso _)))
      htk.1
  have hedge_iff : ∀ e : (Δ[1] : SSet.{u}) ⟶ mCircObj q_N,
      IsCocartesianEdge (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C) e ↔
        IsCocartesianEdge q_N (e ≫ mCircAtZero q_N) := by
    intro e
    rw [hbase_eq,
      HigherToposTheory.CartesianIntervalCorrespondence.isCocartesianEdge_iff_of_equivalence_over
        _ _
        ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
          (cocartesianArrows.isCocartesianFibration_base (H := gammaNerve) hq_N).isCategoricalFibration)
        (categoricalFibrations.comp_mem _ _ (categoricalFibrations.of_isIso _)
          ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
            (cocartesianArrows.isCocartesianFibration_base (H := gammaNerve) hq_N).isCategoricalFibration))
        (categoricalEquivalences.of_isIso _),
      cocartesianArrows.isCocartesianEdge_base_iff hq_N,
      Category.assoc, mCircIsoCocartesianArrows_atZero hq_N]
  refine ⟨hcoc_base, hcat_via, hedge_iff, fun e he ↦ ?_⟩
  have h1 : IsCocartesianEdge (cocartesianArrows.base q_N gammaNerve)
      (e ≫ (mCircIsoCocartesianArrows hq_N).hom) := by
    rw [cocartesianArrows.isCocartesianEdge_base_iff hq_N, Category.assoc,
      mCircIsoCocartesianArrows_atZero hq_N]
    exact (hedge_iff e).1 he
  have h2 := cocartesianArrows.isCocartesianEdge_comp_target hq_N _ h1
  have hpC_coc : IsCocartesianFibration (cCircProj p_C) :=
    HigherToposTheory.isCocartesianFibration_of_isPullback (.of_hasPullback p_C cutNerve) hp_C
  have hpb_coc : IsCocartesianFibration (pullback.snd q_N (ι₁ ≫ gammaNerve)) :=
    HigherToposTheory.isCocartesianFibration_of_isPullback (.of_hasPullback q_N _) hq_N
  have hproj_eq : (e_pb.hom ≫ cCircMap π_N hπ_N) ≫ cCircProj p_C =
      pullback.snd q_N (ι₁ ≫ gammaNerve) := by
    rw [Category.assoc, cCircMap_comp_proj, he_pb_proj]
  have h3 := (HigherToposTheory.CartesianIntervalCorrespondence.isCocartesianEdge_iff_of_equivalence_over
    (e_pb.hom ≫ cCircMap π_N hπ_N) (cCircProj p_C)
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 hpC_coc.isCategoricalFibration)
    (hproj_eq.symm ▸ (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
      hpb_coc.isCategoricalFibration)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) htk.2)
    ((e ≫ (mCircIsoCocartesianArrows hq_N).hom) ≫ cocartesianArrows.target q_N gammaNerve)).1
    (hproj_eq.symm ▸ h2)
  have hcomp : ((e ≫ (mCircIsoCocartesianArrows hq_N).hom) ≫
      cocartesianArrows.target q_N gammaNerve) ≫ e_pb.hom ≫ cCircMap π_N hπ_N =
      e ≫ mCircToCCircVia q_N π_N hπ_N := by
    rw [mCircToCCircVia, ← he_pb]
    simp only [Category.assoc]
  rwa [hcomp] at h3

/-- `barProj : barTotal ⟶ deltaOpNerve` is a coCartesian fibration, and its coCartesian edges are
precisely those whose evaluations at `0` in `M_tens` and `N_tens` are coCartesian. -/
theorem isCocartesianFibration_barProj {C_tens M_tens N_tens : SSet.{u}} [C_tens.Quasicategory]
    [M_tens.Quasicategory] [N_tens.Quasicategory]
    {p_C : C_tens ⟶ assocNerve.{u}} (hp_C : IsCocartesianFibration p_C)
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsCocartesianFibration q_M)
    {π_M : pullback q_M inclAssocRM ⟶ C_tens} (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (hπ_M_tk : IsTrivialKanFibration π_M)
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsCocartesianFibration q_N)
    {π_N : pullback q_N inclAssocLM ⟶ C_tens} (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM)
    (hπ_N_tk : IsTrivialKanFibration π_N) :
    IsCocartesianFibration (barProj q_M π_M hπ_M q_N π_N hπ_N) ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ barTotal q_M π_M hπ_M q_N π_N hπ_N,
        IsCocartesianEdge (barProj q_M π_M hπ_M q_N π_N hπ_N) e ↔
          IsCocartesianEdge q_M (e ≫ pullback.fst _ _ ≫ rCircAtZero q_M) ∧
            IsCocartesianEdge q_N (e ≫ pullback.snd _ _ ≫ mCircAtZero q_N) := by
  obtain ⟨hR_coc, hR_cat, hR_iff, hR_pres⟩ := rCircToCCircVia_properties hp_C hq_M hπ_M hπ_M_tk
  obtain ⟨hL_coc, -, hL_iff, hL_pres⟩ := mCircToCCircVia_properties hp_C hq_N hπ_N hπ_N_tk
  have hpC_coc : IsCocartesianFibration (cCircProj p_C) :=
    HigherToposTheory.isCocartesianFibration_of_isPullback (.of_hasPullback p_C cutNerve) hp_C
  obtain ⟨hpb_coc, hpb_iff⟩ := isCocartesianFibration_pullback_over
    hR_coc hL_coc hpC_coc rfl rfl hR_cat hR_pres hL_pres
  refine ⟨hpb_coc, fun e ↦ ?_⟩
  change IsCocartesianEdge (pullback.fst _ _ ≫ rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C) e ↔ _
  rw [hpb_iff e, hR_iff, hL_iff, Category.assoc, Category.assoc]

/-- `barTotal` is a quasicategory whenever `p_C`, `q_M`, `q_N` are coCartesian fibrations and
`π_M`, `π_N` are trivial Kan fibrations. -/
theorem quasicategory_barTotal {C_tens M_tens N_tens : SSet.{u}} [C_tens.Quasicategory]
    [M_tens.Quasicategory] [N_tens.Quasicategory]
    {p_C : C_tens ⟶ assocNerve.{u}} (hp_C : IsCocartesianFibration p_C)
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsCocartesianFibration q_M)
    {π_M : pullback q_M inclAssocRM ⟶ C_tens} (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (hπ_M_tk : IsTrivialKanFibration π_M)
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsCocartesianFibration q_N)
    {π_N : pullback q_N inclAssocLM ⟶ C_tens} (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM)
    (hπ_N_tk : IsTrivialKanFibration π_N) :
    (barTotal q_M π_M hπ_M q_N π_N hπ_N).Quasicategory := by
  have h := (isCocartesianFibration_barProj hp_C hq_M hπ_M hπ_M_tk hq_N hπ_N hπ_N_tk).1
  have : InnerFibration (barProj q_M π_M hπ_M q_N π_N hπ_N) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 h).1
  exact quasicategory_of_innerFibration (barProj q_M π_M hπ_M q_N π_N hπ_N)

/-! ### `Assoc^⊗`, `RM^⊗`, and `LM^⊗` as ∞-operads and their direct sums -/

private theorem exists_eq_some_fin' {M N : FinitePointed.{u}} (f : M ⟶ N)
    {x : Option (ULift.{u} (Fin M.arity))} {i : ULift.{u} (Fin N.arity)}
    (h : f.toFun x = some i) : ∃ j, x = some j := by
  cases x with
  | none => exact absurd (h.symm.trans f.map_point) (Option.some_ne_none i)
  | some j => exact ⟨j, rfl⟩

private theorem isInertFin_iff_isInert {M N : FinitePointed.{u}} (f : M ⟶ N) :
    isInertFin f ↔ HigherAlgebra.FinitePointed.IsInert f :=
  Iff.rfl

private theorem ρFin_eq_ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
    ρFin N i = HigherAlgebra.FinitePointed.ρ N i := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => rfl
  | some a => rfl

private theorem isFiberwiseOrder_of_isInert {M N : FinitePointed.{u}} (f : M ⟶ N)
    (hf : isInertFin f) :
    Ch04S08S04I001Helpers.IsFiberwiseOrder f
      (fun a b ↦ a = b ∧ ∃ i, f.toFun (some a) = some i) :=
  ⟨fun _ _ ⟨h, i, hi⟩ ↦ ⟨i, hi, h ▸ hi⟩,
   fun _ i hi ↦ ⟨rfl, i, hi⟩,
   fun _ _ _ h h' ↦ ⟨h.1.trans h'.1, h.2⟩,
   fun _ _ h _ ↦ h.1,
   fun _ _ i ha hb ↦ .inl ⟨Option.some.inj ((hf i).unique ha hb), i, ha⟩⟩

/-- Lift of an inert morphism in `AssocOperators`. -/
private def assocOfInert {M N : FinitePointed.{u}} (f : M ⟶ N) (hf : isInertFin f) :
    AssocOperators.of M ⟶ AssocOperators.of N :=
  ⟨(f, fun a b ↦ a = b ∧ ∃ i, f.toFun (some a) = some i), isFiberwiseOrder_of_isInert f hf⟩

/-- `assocNerveProj : N(Assoc^⊗) ⟶ N(Fin_*)` is an ∞-operad. -/
theorem isInfinityOperad_assocNerveProj :
    HigherAlgebra.Operad.IsInfinityOperad assocNerveProj.{u} := by
  refine isInfinityOperad_nerveMap AssocOperators.projection
    (fun a N f hf ↦ ?_) (fun b ↦ ?_) (fun N z hz ↦ ?_)
  · cases a with | of M =>
    exact ⟨AssocOperators.of N, assocOfInert f hf,
      AssocOperators.isStronglyCocartesian_of_isInert (assocOfInert f hf) hf⟩
  · cases b with | of M =>
    refine ⟨fun _ ↦ AssocOperators.of (FinitePointed.obj 1),
      fun i ↦ assocOfInert (HigherAlgebra.FinitePointed.ρ M i)
        (HigherAlgebra.FinitePointed.isInert_ρ M i),
      fun i ↦ AssocOperators.isStronglyCocartesian_of_isInert
        (assocOfInert (HigherAlgebra.FinitePointed.ρ M i)
          (HigherAlgebra.FinitePointed.isInert_ρ M i))
        (show isInertFin (HigherAlgebra.FinitePointed.ρ M i) from
          HigherAlgebra.FinitePointed.isInert_ρ M i),
      fun a f g hg ↦ ?_⟩
    have hg_map (i) : (g i).1.1 = f ≫ HigherAlgebra.FinitePointed.ρ M i :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ AssocOperators.projection a _ _ (g i) (hg i)).symm
    have hg' (i x j) : (g i).1.1.toFun (some x) = some j ↔ f.toFun (some x) = some i := by
      rw [hg_map]
      exact HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff f i j _
    have rel {i x y} (h : (g i).1.2 x y) :
        f.toFun (some x) = some i ∧ f.toFun (some y) = some i := by
      obtain ⟨j, hx, hy⟩ := (g i).2.1 x y h
      exact ⟨(hg' i x j).1 hx, (hg' i y j).1 hy⟩
    have uniq {i j x} (h : f.toFun (some x) = some i) (h' : f.toFun (some x) = some j) : i = j :=
      Option.some.inj (h.symm.trans h')
    have hρself (i j) : (HigherAlgebra.FinitePointed.ρ M i).toFun (some i) = some j :=
      (HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 M) i j _).2 rfl
    let h : a ⟶ AssocOperators.of M :=
      ⟨(f, fun x y ↦ ∃ i, (g i).1.2 x y),
       fun x y ⟨i, hi⟩ ↦ ⟨i, rel hi⟩,
       fun x i hx ↦ ⟨i, (g i).2.2.1 x ⟨0⟩ ((hg' i x _).2 hx)⟩,
       fun x y z ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
         obtain rfl := uniq (rel hi).2 (rel hj).1
         exact ⟨i, (g i).2.2.2.1 _ _ _ hi hj⟩,
       fun x y ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
         obtain rfl := uniq (rel hi).2 (rel hj).1
         exact (g i).2.2.2.2.1 _ _ hi hj,
       fun x y i hx hy ↦
         ((g i).2.2.2.2.2 x y ⟨0⟩ ((hg' i x _).2 hx) ((hg' i y _).2 hy)).imp
           (⟨i, ·⟩) (⟨i, ·⟩)⟩
    refine ⟨h, ⟨IsHomLift.map (p := AssocOperators.projection) h, fun i ↦
      AssocOperators.hom_ext (hg_map i).symm fun x y ↦ ⟨?_, fun hxy ↦ ?_⟩⟩,
      fun h' ⟨h₁, h₂⟩ ↦ AssocOperators.hom_ext
        (@IsHomLift.eq_of_isHomLift _ _ _ _ AssocOperators.projection a _ f h' h₁).symm
        fun x y ↦ ?_⟩
    · rintro ⟨i', j', hx, -, ⟨rfl, l, hl⟩, hh⟩
      obtain ⟨j, hj⟩ := hh rfl
      obtain rfl := uniq (rel hj).1 hx
      obtain rfl : j = i :=
        Option.some.inj ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 M) i l _).1 hl)
      exact hj
    · exact ⟨i, i, (rel hxy).1, (rel hxy).2, ⟨rfl, ⟨0⟩, hρself i _⟩, fun _ ↦ ⟨i, hxy⟩⟩
    · change h'.1.2 x y ↔ ∃ i, (g i).1.2 x y
      refine ⟨fun hxy ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
      · obtain ⟨i, hx, hy⟩ := h'.2.1 x y hxy
        refine ⟨i, ?_⟩
        rw [← h₂ i]
        exact ⟨i, i, hx, hy, ⟨rfl, ⟨0⟩, hρself i _⟩, fun _ ↦ hxy⟩
      · rw [← h₂ i] at hi
        obtain ⟨_, _, -, -, hij, hh⟩ := hi
        exact hh hij.1
  · have hz' : z = fun _ ↦ AssocOperators.of (FinitePointed.obj 1) := by
      funext i
      cases hzi : z i with | of S =>
      have : S = FinitePointed.obj 1 := by simpa [AssocOperators.projection, hzi] using hz i
      subst this; rfl
    subst hz'
    exact ⟨AssocOperators.of N,
      fun i ↦ assocOfInert (HigherAlgebra.FinitePointed.ρ N i)
        (HigherAlgebra.FinitePointed.isInert_ρ N i),
      rfl,
      fun i ↦ AssocOperators.isStronglyCocartesian_of_isInert
        (assocOfInert (HigherAlgebra.FinitePointed.ρ N i)
          (HigherAlgebra.FinitePointed.isInert_ρ N i))
        (show isInertFin (HigherAlgebra.FinitePointed.ρ N i) from
          HigherAlgebra.FinitePointed.isInert_ρ N i)⟩

/-- `rmNerveProj : N(RM^⊗) ⟶ N(Fin_*)` is an ∞-operad. -/
theorem isInfinityOperad_rmNerveProj :
    HigherAlgebra.Operad.IsInfinityOperad rmNerveProj.{u} := by
  let mkInert : ∀ (a : RMOperators.{u}) (N : FinitePointed.{u}) (f : a.1 ⟶ N)
      (hf : isInertFin f) (c : ULift.{u} (Fin N.arity) → ModuleColor.{u})
      (hc : ∀ x i, f.toFun (some x) = some i → a.2 x = c i),
      a ⟶ (⟨N, c⟩ : RMOperators.{u}) := fun a N f hf c hc ↦
    ⟨(f, fun x y ↦ x = y ∧ ∃ i, f.toFun (some x) = some i),
     isFiberwiseOrder_of_isInert f hf, fun j ↦ by
       obtain ⟨x0, hx0, -⟩ := hf j
       obtain ⟨a0, rfl⟩ := exists_eq_some_fin' f hx0
       have ha0 : a.2 a0 = c j := hc a0 j hx0
       refine ⟨fun hcj i hi ↦ (hc i j hi).trans hcj, fun hcj ↦
         ⟨a0, hx0, ha0.trans hcj,
          fun i hi _ ↦ Option.some.inj ((hf j).unique hi hx0),
          fun i hi ↦ ⟨(Option.some.inj ((hf j).unique hi hx0)).symm, j, hx0⟩⟩⟩⟩
  refine isInfinityOperad_nerveMap RMOperators.projection
    (fun a N f hf ↦ ?_) (fun b ↦ ?_) (fun N z hz ↦ ?_)
  · choose s hs using fun i ↦ show ∃ x, f.toFun (some x) = some i from by
      obtain ⟨x, hx, -⟩ := hf i; obtain ⟨x, rfl⟩ := exists_eq_some_fin' f hx; exact ⟨x, hx⟩
    let b : RMOperators.{u} := ⟨N, fun i ↦ a.2 (s i)⟩
    let φ : a ⟶ b := mkInert a N f hf (fun i ↦ a.2 (s i)) fun x i hx ↦
      congrArg a.2 (Option.some.inj ((hf i).unique hx (hs i)))
    exact ⟨b, φ, rmOperators_isStronglyCocartesian_of_isInert φ (show isInertFin f from hf)⟩
  · let z : ULift.{u} (Fin b.1.arity) → RMOperators.{u} :=
      fun i ↦ ⟨FinitePointed.obj 1, fun _ ↦ b.2 i⟩
    let e : ∀ i, b ⟶ z i := fun i ↦
      mkInert b (FinitePointed.obj 1) (HigherAlgebra.FinitePointed.ρ b.1 i)
        (HigherAlgebra.FinitePointed.isInert_ρ b.1 i) (fun _ ↦ b.2 i) fun x j hx ↦ by
          have : x = i := Option.some.inj
            ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 b.1) i j _).1 hx)
          rw [this]
    refine ⟨z, e, fun i ↦ rmOperators_isStronglyCocartesian_of_isInert (e i)
      (show isInertFin (HigherAlgebra.FinitePointed.ρ b.1 i) from
        HigherAlgebra.FinitePointed.isInert_ρ b.1 i), fun a f g hg ↦ ?_⟩
    have hg_map (i) : (g i).1.1 = f ≫ HigherAlgebra.FinitePointed.ρ b.1 i :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ RMOperators.projection a _ _ (g i) (hg i)).symm
    have hg' (i x j) : (g i).1.1.toFun (some x) = some j ↔ f.toFun (some x) = some i := by
      rw [hg_map]
      exact HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff f i j _
    have rel {i x y} (h : (g i).1.2 x y) :
        f.toFun (some x) = some i ∧ f.toFun (some y) = some i := by
      obtain ⟨j, hx, hy⟩ := (g i).2.1.1 x y h
      exact ⟨(hg' i x j).1 hx, (hg' i y j).1 hy⟩
    have uniq {i j x} (h : f.toFun (some x) = some i) (h' : f.toFun (some x) = some j) : i = j :=
      Option.some.inj (h.symm.trans h')
    have hρself (i j) : (HigherAlgebra.FinitePointed.ρ b.1 i).toFun (some i) = some j :=
      (HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 b.1) i j _).2 rfl
    let h : a ⟶ b :=
      ⟨(f, fun x y ↦ ∃ i, (g i).1.2 x y),
       ⟨fun x y ⟨i, hi⟩ ↦ ⟨i, rel hi⟩,
        fun x i hx ↦ ⟨i, (g i).2.1.2.1 x ⟨0⟩ ((hg' i x _).2 hx)⟩,
        fun x y w ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
          obtain rfl := uniq (rel hi).2 (rel hj).1
          exact ⟨i, (g i).2.1.2.2.1 _ _ _ hi hj⟩,
        fun x y ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
          obtain rfl := uniq (rel hi).2 (rel hj).1
          exact (g i).2.1.2.2.2.1 _ _ hi hj,
        fun x y i hx hy ↦
          ((g i).2.1.2.2.2.2 x y ⟨0⟩ ((hg' i x _).2 hx) ((hg' i y _).2 hy)).imp
            (⟨i, ·⟩) (⟨i, ·⟩)⟩,
       fun j ↦
         ⟨fun hbj x hx ↦ ((g j).2.2 ⟨0⟩).1 hbj x ((hg' j x ⟨0⟩).2 hx),
          fun hbj ↦ by
            obtain ⟨x0, hx0, hcx0, hx0u, hx0min⟩ := ((g j).2.2 ⟨0⟩).2 hbj
            exact ⟨x0, (hg' j x0 ⟨0⟩).1 hx0, hcx0,
              fun x hx hcx ↦ hx0u x ((hg' j x ⟨0⟩).2 hx) hcx,
              fun x hx ↦ ⟨j, hx0min x ((hg' j x ⟨0⟩).2 hx)⟩⟩⟩⟩
    refine ⟨h, ⟨IsHomLift.map (p := RMOperators.projection) h, fun i ↦
      RMOperators.hom_ext (hg_map i).symm fun x y ↦ ⟨?_, fun hxy ↦ ?_⟩⟩,
      fun h' ⟨h₁, h₂⟩ ↦ RMOperators.hom_ext
        (@IsHomLift.eq_of_isHomLift _ _ _ _ RMOperators.projection a b f h' h₁).symm
        fun x y ↦ ?_⟩
    · rintro ⟨i', j', hx, -, ⟨rfl, l, hl⟩, hh⟩
      obtain ⟨j, hj⟩ := hh rfl
      obtain rfl := uniq (rel hj).1 hx
      obtain rfl : j = i :=
        Option.some.inj ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 b.1) i l _).1 hl)
      exact hj
    · exact ⟨i, i, (rel hxy).1, (rel hxy).2, ⟨rfl, ⟨0⟩, hρself i _⟩, fun _ ↦ ⟨i, hxy⟩⟩
    · change h'.1.2 x y ↔ ∃ i, (g i).1.2 x y
      refine ⟨fun hxy ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
      · obtain ⟨i, hx, hy⟩ := h'.2.1.1 x y hxy
        refine ⟨i, ?_⟩
        rw [← h₂ i]
        exact ⟨i, i, hx, hy, ⟨rfl, ⟨0⟩, hρself i _⟩, fun _ ↦ hxy⟩
      · rw [← h₂ i] at hi
        obtain ⟨_, _, -, -, hij, hh⟩ := hi
        exact hh hij.1
  · let colorAtOne : ∀ (X : RMOperators.{u}), X.1 = FinitePointed.obj 1 → ModuleColor.{u} :=
      fun X hX ↦ match X, hX with | ⟨_, c⟩, rfl => c ⟨0⟩
    let b : RMOperators.{u} := ⟨N, fun i ↦ colorAtOne (z i) (hz i)⟩
    have hcol : ∀ (X : RMOperators.{u}) (hX : X.1 = FinitePointed.obj 1)
        (c' : ULift.{u} (Fin 1) → ModuleColor.{u}), X = ⟨FinitePointed.obj 1, c'⟩ →
        c' ⟨0⟩ = colorAtOne X hX := by
      rintro _ _ c' rfl; rfl
    have hz_eq (i) : z i = ⟨FinitePointed.obj 1, fun _ ↦ b.2 i⟩ := by
      have hzi_proj : (z i).1 = FinitePointed.obj 1 := hz i
      rcases hzi : z i with ⟨S, c⟩
      have hS : S = FinitePointed.obj 1 := by simpa [hzi] using hzi_proj
      subst hS
      refine Sigma.ext rfl (heq_of_eq (funext fun x ↦ ?_))
      have hx : x = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
      subst hx
      exact hcol (z i) (hz i) c hzi
    let e : ∀ i, b ⟶ z i := fun i ↦
      mkInert b (FinitePointed.obj 1) (HigherAlgebra.FinitePointed.ρ N i)
        (HigherAlgebra.FinitePointed.isInert_ρ N i) (fun _ ↦ b.2 i) (fun x j hx ↦ by
          have : x = i := Option.some.inj
            ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).1 hx)
          rw [this]) ≫ eqToHom (hz_eq i).symm
    refine ⟨b, e, rfl, fun i ↦ ?_⟩
    have hsc : ∀ (Z : RMOperators.{u}) (hZ : Z = ⟨FinitePointed.obj 1, fun _ ↦ b.2 i⟩),
        RMOperators.projection.IsStronglyCocartesian (HigherAlgebra.FinitePointed.ρ N i)
          (mkInert b (FinitePointed.obj 1) (HigherAlgebra.FinitePointed.ρ N i)
            (HigherAlgebra.FinitePointed.isInert_ρ N i) (fun _ ↦ b.2 i) (fun x j hx ↦ by
              have : x = i := Option.some.inj
                ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).1 hx)
              rw [this]) ≫ eqToHom hZ.symm) := by
      rintro _ rfl
      have h1 : mkInert b (FinitePointed.obj 1) (HigherAlgebra.FinitePointed.ρ N i)
          (HigherAlgebra.FinitePointed.isInert_ρ N i) (fun _ ↦ b.2 i) (fun x j hx ↦ by
            have : x = i := Option.some.inj
              ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).1 hx)
            rw [this]) ≫ eqToHom (Eq.symm (Eq.refl _)) =
          mkInert b (FinitePointed.obj 1) (HigherAlgebra.FinitePointed.ρ N i)
          (HigherAlgebra.FinitePointed.isInert_ρ N i) (fun _ ↦ b.2 i) (fun x j hx ↦ by
            have : x = i := Option.some.inj
              ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).1 hx)
            rw [this]) := Category.comp_id _
      exact h1.symm ▸ rmOperators_isStronglyCocartesian_of_isInert
        (mkInert b (FinitePointed.obj 1) (HigherAlgebra.FinitePointed.ρ N i)
          (HigherAlgebra.FinitePointed.isInert_ρ N i) (fun _ ↦ b.2 i) (fun x j hx ↦ by
            have : x = i := Option.some.inj
              ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).1 hx)
            rw [this]))
        (show isInertFin (HigherAlgebra.FinitePointed.ρ N i) from
          HigherAlgebra.FinitePointed.isInert_ρ N i)
    exact hsc (z i) (hz_eq i)

/-- `lmNerveProj : N(LM^⊗) ⟶ N(Fin_*)` is an ∞-operad. -/
theorem isInfinityOperad_lmNerveProj :
    HigherAlgebra.Operad.IsInfinityOperad lmNerveProj.{u} := by
  let mkInert : ∀ (a : LMOperators.{u}) (N : FinitePointed.{u}) (f : a.1 ⟶ N)
      (hf : isInertFin f) (c : ULift.{u} (Fin N.arity) → ModuleColor.{u})
      (hc : ∀ x i, f.toFun (some x) = some i → a.2 x = c i),
      a ⟶ (⟨N, c⟩ : LMOperators.{u}) := fun a N f hf c hc ↦
    ⟨(f, fun x y ↦ x = y ∧ ∃ i, f.toFun (some x) = some i),
     isFiberwiseOrder_of_isInert f hf, fun j ↦ by
       obtain ⟨x0, hx0, -⟩ := hf j
       obtain ⟨a0, rfl⟩ := exists_eq_some_fin' f hx0
       have ha0 : a.2 a0 = c j := hc a0 j hx0
       refine ⟨fun hcj i hi ↦ (hc i j hi).trans hcj, fun hcj ↦
         ⟨a0, hx0, ha0.trans hcj,
          fun i hi _ ↦ Option.some.inj ((hf j).unique hi hx0),
          fun i hi ↦ ⟨Option.some.inj ((hf j).unique hi hx0), j, hi⟩⟩⟩⟩
  refine isInfinityOperad_nerveMap LMOperators.projection
    (fun a N f hf ↦ ?_) (fun b ↦ ?_) (fun N z hz ↦ ?_)
  · choose s hs using fun i ↦ show ∃ x, f.toFun (some x) = some i from by
      obtain ⟨x, hx, -⟩ := hf i; obtain ⟨x, rfl⟩ := exists_eq_some_fin' f hx; exact ⟨x, hx⟩
    let b : LMOperators.{u} := ⟨N, fun i ↦ a.2 (s i)⟩
    let φ : a ⟶ b := mkInert a N f hf (fun i ↦ a.2 (s i)) fun x i hx ↦
      congrArg a.2 (Option.some.inj ((hf i).unique hx (hs i)))
    exact ⟨b, φ, lmOperators_isStronglyCocartesian_of_isInert φ (show isInertFin f from hf)⟩
  · let z : ULift.{u} (Fin b.1.arity) → LMOperators.{u} :=
      fun i ↦ ⟨FinitePointed.obj 1, fun _ ↦ b.2 i⟩
    let e : ∀ i, b ⟶ z i := fun i ↦
      mkInert b (FinitePointed.obj 1) (HigherAlgebra.FinitePointed.ρ b.1 i)
        (HigherAlgebra.FinitePointed.isInert_ρ b.1 i) (fun _ ↦ b.2 i) fun x j hx ↦ by
          have : x = i := Option.some.inj
            ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 b.1) i j _).1 hx)
          rw [this]
    refine ⟨z, e, fun i ↦ lmOperators_isStronglyCocartesian_of_isInert (e i)
      (show isInertFin (HigherAlgebra.FinitePointed.ρ b.1 i) from
        HigherAlgebra.FinitePointed.isInert_ρ b.1 i), fun a f g hg ↦ ?_⟩
    have hg_map (i) : (g i).1.1 = f ≫ HigherAlgebra.FinitePointed.ρ b.1 i :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ LMOperators.projection a _ _ (g i) (hg i)).symm
    have hg' (i x j) : (g i).1.1.toFun (some x) = some j ↔ f.toFun (some x) = some i := by
      rw [hg_map]
      exact HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff f i j _
    have rel {i x y} (h : (g i).1.2 x y) :
        f.toFun (some x) = some i ∧ f.toFun (some y) = some i := by
      obtain ⟨j, hx, hy⟩ := (g i).2.1.1 x y h
      exact ⟨(hg' i x j).1 hx, (hg' i y j).1 hy⟩
    have uniq {i j x} (h : f.toFun (some x) = some i) (h' : f.toFun (some x) = some j) : i = j :=
      Option.some.inj (h.symm.trans h')
    have hρself (i j) : (HigherAlgebra.FinitePointed.ρ b.1 i).toFun (some i) = some j :=
      (HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 b.1) i j _).2 rfl
    let h : a ⟶ b :=
      ⟨(f, fun x y ↦ ∃ i, (g i).1.2 x y),
       ⟨fun x y ⟨i, hi⟩ ↦ ⟨i, rel hi⟩,
        fun x i hx ↦ ⟨i, (g i).2.1.2.1 x ⟨0⟩ ((hg' i x _).2 hx)⟩,
        fun x y w ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
          obtain rfl := uniq (rel hi).2 (rel hj).1
          exact ⟨i, (g i).2.1.2.2.1 _ _ _ hi hj⟩,
        fun x y ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
          obtain rfl := uniq (rel hi).2 (rel hj).1
          exact (g i).2.1.2.2.2.1 _ _ hi hj,
        fun x y i hx hy ↦
          ((g i).2.1.2.2.2.2 x y ⟨0⟩ ((hg' i x _).2 hx) ((hg' i y _).2 hy)).imp
            (⟨i, ·⟩) (⟨i, ·⟩)⟩,
       fun j ↦
         ⟨fun hbj x hx ↦ ((g j).2.2 ⟨0⟩).1 hbj x ((hg' j x ⟨0⟩).2 hx),
          fun hbj ↦ by
            obtain ⟨x0, hx0, hcx0, hx0u, hx0max⟩ := ((g j).2.2 ⟨0⟩).2 hbj
            exact ⟨x0, (hg' j x0 ⟨0⟩).1 hx0, hcx0,
              fun x hx hcx ↦ hx0u x ((hg' j x ⟨0⟩).2 hx) hcx,
              fun x hx ↦ ⟨j, hx0max x ((hg' j x ⟨0⟩).2 hx)⟩⟩⟩⟩
    refine ⟨h, ⟨IsHomLift.map (p := LMOperators.projection) h, fun i ↦
      LMOperators.hom_ext (hg_map i).symm fun x y ↦ ⟨?_, fun hxy ↦ ?_⟩⟩,
      fun h' ⟨h₁, h₂⟩ ↦ LMOperators.hom_ext
        (@IsHomLift.eq_of_isHomLift _ _ _ _ LMOperators.projection a b f h' h₁).symm
        fun x y ↦ ?_⟩
    · rintro ⟨i', j', hx, -, ⟨rfl, l, hl⟩, hh⟩
      obtain ⟨j, hj⟩ := hh rfl
      obtain rfl := uniq (rel hj).1 hx
      obtain rfl : j = i :=
        Option.some.inj ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 b.1) i l _).1 hl)
      exact hj
    · exact ⟨i, i, (rel hxy).1, (rel hxy).2, ⟨rfl, ⟨0⟩, hρself i _⟩, fun _ ↦ ⟨i, hxy⟩⟩
    · change h'.1.2 x y ↔ ∃ i, (g i).1.2 x y
      refine ⟨fun hxy ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
      · obtain ⟨i, hx, hy⟩ := h'.2.1.1 x y hxy
        refine ⟨i, ?_⟩
        rw [← h₂ i]
        exact ⟨i, i, hx, hy, ⟨rfl, ⟨0⟩, hρself i _⟩, fun _ ↦ hxy⟩
      · rw [← h₂ i] at hi
        obtain ⟨_, _, -, -, hij, hh⟩ := hi
        exact hh hij.1
  · let colorAtOne : ∀ (X : LMOperators.{u}), X.1 = FinitePointed.obj 1 → ModuleColor.{u} :=
      fun X hX ↦ match X, hX with | ⟨_, c⟩, rfl => c ⟨0⟩
    let b : LMOperators.{u} := ⟨N, fun i ↦ colorAtOne (z i) (hz i)⟩
    have hcol : ∀ (X : LMOperators.{u}) (hX : X.1 = FinitePointed.obj 1)
        (c' : ULift.{u} (Fin 1) → ModuleColor.{u}), X = ⟨FinitePointed.obj 1, c'⟩ →
        c' ⟨0⟩ = colorAtOne X hX := by
      rintro _ _ c' rfl; rfl
    have hz_eq (i) : z i = ⟨FinitePointed.obj 1, fun _ ↦ b.2 i⟩ := by
      have hzi_proj : (z i).1 = FinitePointed.obj 1 := hz i
      rcases hzi : z i with ⟨S, c⟩
      have hS : S = FinitePointed.obj 1 := by simpa [hzi] using hzi_proj
      subst hS
      refine Sigma.ext rfl (heq_of_eq (funext fun x ↦ ?_))
      have hx : x = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
      subst hx
      exact hcol (z i) (hz i) c hzi
    let e : ∀ i, b ⟶ z i := fun i ↦
      mkInert b (FinitePointed.obj 1) (HigherAlgebra.FinitePointed.ρ N i)
        (HigherAlgebra.FinitePointed.isInert_ρ N i) (fun _ ↦ b.2 i) (fun x j hx ↦ by
          have : x = i := Option.some.inj
            ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).1 hx)
          rw [this]) ≫ eqToHom (hz_eq i).symm
    refine ⟨b, e, rfl, fun i ↦ ?_⟩
    have hsc : ∀ (Z : LMOperators.{u}) (hZ : Z = ⟨FinitePointed.obj 1, fun _ ↦ b.2 i⟩),
        LMOperators.projection.IsStronglyCocartesian (HigherAlgebra.FinitePointed.ρ N i)
          (mkInert b (FinitePointed.obj 1) (HigherAlgebra.FinitePointed.ρ N i)
            (HigherAlgebra.FinitePointed.isInert_ρ N i) (fun _ ↦ b.2 i) (fun x j hx ↦ by
              have : x = i := Option.some.inj
                ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).1 hx)
              rw [this]) ≫ eqToHom hZ.symm) := by
      rintro _ rfl
      have h1 : mkInert b (FinitePointed.obj 1) (HigherAlgebra.FinitePointed.ρ N i)
          (HigherAlgebra.FinitePointed.isInert_ρ N i) (fun _ ↦ b.2 i) (fun x j hx ↦ by
            have : x = i := Option.some.inj
              ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).1 hx)
            rw [this]) ≫ eqToHom (Eq.symm (Eq.refl _)) =
          mkInert b (FinitePointed.obj 1) (HigherAlgebra.FinitePointed.ρ N i)
          (HigherAlgebra.FinitePointed.isInert_ρ N i) (fun _ ↦ b.2 i) (fun x j hx ↦ by
            have : x = i := Option.some.inj
              ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).1 hx)
            rw [this]) := Category.comp_id _
      exact h1.symm ▸ lmOperators_isStronglyCocartesian_of_isInert
        (mkInert b (FinitePointed.obj 1) (HigherAlgebra.FinitePointed.ρ N i)
          (HigherAlgebra.FinitePointed.isInert_ρ N i) (fun _ ↦ b.2 i) (fun x j hx ↦ by
            have : x = i := Option.some.inj
              ((HigherAlgebra.FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).1 hx)
            rw [this]))
        (show isInertFin (HigherAlgebra.FinitePointed.ρ N i) from
          HigherAlgebra.FinitePointed.isInert_ρ N i)
    exact hsc (z i) (hz_eq i)

/-- Direct-sum characterization in `Assoc^⊗`. -/
theorem isDirectSum_assocNerveProj (n : ℕ) :
    IsDirectSum assocNerveProj.{u}
      (fun _ : ULift.{u} (Fin n) ↦
        ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1)))
      (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n)))
      (fun j ↦ nerve.edgeMk (cutFactorProj n j)) := by
  refine ⟨nerveMap_app_mk₀ AssocOperators.projection _, fun i ↦ ?_⟩
  have hρ : AssocOperators.projection.map (cutFactorProj n i) =
      HigherAlgebra.FinitePointed.ρ (FinitePointed.obj n) i := ρFin_eq_ρ _ i
  have hi : isInertFin (AssocOperators.projection.map (cutFactorProj n i)) :=
    hρ.symm ▸ HigherAlgebra.FinitePointed.isInert_ρ _ i
  rw [← hρ]
  exact isCocartesianLift_nerveMap
    (h := AssocOperators.isStronglyCocartesian_of_isInert (cutFactorProj n i) hi)
    (cutFactorProj n i) _

/-- Direct-sum characterization in `RM^⊗`. -/
theorem isDirectSum_rmNerveProj {A : RMOperators.{u}}
    {c : ULift.{u} (Fin A.1.arity) → ModuleColor.{u}}
    (g : ∀ i, A ⟶ (⟨FinitePointed.obj 1, fun _ ↦ c i⟩ : RMOperators.{u}))
    (hg : ∀ i, RMOperators.projection.map (g i) = ρFin A.1 i) :
    IsDirectSum rmNerveProj.{u}
      (fun i ↦ ComposableArrows.mk₀ (⟨FinitePointed.obj 1, fun _ ↦ c i⟩ : RMOperators.{u}))
      (ComposableArrows.mk₀ A) (fun i ↦ nerve.edgeMk (g i)) := by
  refine ⟨nerveMap_app_mk₀ RMOperators.projection A, fun i ↦ ?_⟩
  have hρ : RMOperators.projection.map (g i) = HigherAlgebra.FinitePointed.ρ A.1 i :=
    (hg i).trans (ρFin_eq_ρ A.1 i)
  have hi : isInertFin (RMOperators.projection.map (g i)) :=
    hρ.symm ▸ HigherAlgebra.FinitePointed.isInert_ρ A.1 i
  rw [← hρ]
  exact isCocartesianLift_nerveMap
    (h := rmOperators_isStronglyCocartesian_of_isInert (g i) hi) (g i) _

/-- Direct-sum characterization in `LM^⊗`. -/
theorem isDirectSum_lmNerveProj {A : LMOperators.{u}}
    {c : ULift.{u} (Fin A.1.arity) → ModuleColor.{u}}
    (g : ∀ i, A ⟶ (⟨FinitePointed.obj 1, fun _ ↦ c i⟩ : LMOperators.{u}))
    (hg : ∀ i, LMOperators.projection.map (g i) = ρFin A.1 i) :
    IsDirectSum lmNerveProj.{u}
      (fun i ↦ ComposableArrows.mk₀ (⟨FinitePointed.obj 1, fun _ ↦ c i⟩ : LMOperators.{u}))
      (ComposableArrows.mk₀ A) (fun i ↦ nerve.edgeMk (g i)) := by
  refine ⟨nerveMap_app_mk₀ LMOperators.projection A, fun i ↦ ?_⟩
  have hρ : LMOperators.projection.map (g i) = HigherAlgebra.FinitePointed.ρ A.1 i :=
    (hg i).trans (ρFin_eq_ρ A.1 i)
  have hi : isInertFin (LMOperators.projection.map (g i)) :=
    hρ.symm ▸ HigherAlgebra.FinitePointed.isInert_ρ A.1 i
  rw [← hρ]
  exact isCocartesianLift_nerveMap
    (h := lmOperators_isStronglyCocartesian_of_isInert (g i) hi) (g i) _

/-! ### Fiber decompositions `q⁻¹{[n]} ≃ ℳ × 𝒞^n × 𝒩` -/

private theorem areHomotopic_piLift' {J : Type u} {A : SSet.{u}} {B : J → SSet.{u}}
    [∀ j, (B j).Quasicategory] {f g : ∀ j, A ⟶ B j} (h : ∀ j, AreHomotopic (f j) (g j)) :
    AreHomotopic (Limits.Pi.lift f) (Limits.Pi.lift g) := by
  have : (∏ᶜ B).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  have := HigherToposTheory.coherentIso_kanComplex.{u}
  have key {Y : SSet.{u}} [Y.Quasicategory] (f g : A ⟶ Y) :=
    HigherToposTheory.areHomotopic_iff_exists_contractibleKanCylinder_hom
      HigherToposTheory.coherentIso_isWeaklyContractible HigherToposTheory.coherentIso_x₀_ne_x₁ f g
  choose H h₀ h₁ using fun j ↦ (key _ _).1 (h j)
  refine (key _ _).2 ⟨Limits.Pi.lift H, Limits.Pi.hom_ext _ _ fun j ↦ ?_,
    Limits.Pi.hom_ext _ _ fun j ↦ ?_⟩
  · rw [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π, h₀]
  · rw [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π, h₁]

private theorem categoricalEquivalences_of_areHomotopic' {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] {f g : A ⟶ B} (h : AreHomotopic f g) (hf : categoricalEquivalences f) :
    categoricalEquivalences g := by
  obtain ⟨k, hfk, hkf⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
  have h1 : AreHomotopic (g ≫ k) (𝟙 A) :=
    (h.symm.comp_right k).trans ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfk)
  have h2 : AreHomotopic (k ≫ g) (𝟙 B) :=
    (h.symm.comp_left k).trans ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hkf)
  exact (SSet.categoricalEquivalences_iff_exists_inverse g).2
    ⟨k, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h2⟩

private theorem categoricalEquivalences_piMap {J : Type u} {A B : J → SSet.{u}}
    [∀ j, (A j).Quasicategory] [∀ j, (B j).Quasicategory]
    {f : ∀ j, A j ⟶ B j} (hf : ∀ j, categoricalEquivalences (f j)) :
    categoricalEquivalences (Limits.Pi.map f) := by
  have : (∏ᶜ A).Quasicategory := HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  have : (∏ᶜ B).Quasicategory := HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  choose g hfg hgf using fun j ↦ (SSet.categoricalEquivalences_iff_exists_inverse (f j)).1 (hf j)
  have h1 : AreHomotopic (Limits.Pi.map f ≫ Limits.Pi.map g) (𝟙 (∏ᶜ A)) := by
    have hl : Limits.Pi.map f ≫ Limits.Pi.map g =
        Limits.Pi.lift fun j ↦ Limits.Pi.π A j ≫ f j ≫ g j :=
      Limits.Pi.hom_ext _ _ fun j ↦ by simp [Category.assoc]
    have hr : 𝟙 (∏ᶜ A) = Limits.Pi.lift fun j ↦ Limits.Pi.π A j ≫ 𝟙 (A j) :=
      Limits.Pi.hom_ext _ _ fun j ↦ by simp
    rw [hl, hr]
    exact areHomotopic_piLift' fun j ↦
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (hfg j)).comp_left _
  have h2 : AreHomotopic (Limits.Pi.map g ≫ Limits.Pi.map f) (𝟙 (∏ᶜ B)) := by
    have hl : Limits.Pi.map g ≫ Limits.Pi.map f =
        Limits.Pi.lift fun j ↦ Limits.Pi.π B j ≫ g j ≫ f j :=
      Limits.Pi.hom_ext _ _ fun j ↦ by simp [Category.assoc]
    have hr : 𝟙 (∏ᶜ B) = Limits.Pi.lift fun j ↦ Limits.Pi.π B j ≫ 𝟙 (B j) :=
      Limits.Pi.hom_ext _ _ fun j ↦ by simp
    rw [hl, hr]
    exact areHomotopic_piLift' fun j ↦
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (hgf j)).comp_left _
  exact (SSet.categoricalEquivalences_iff_exists_inverse _).2
    ⟨Limits.Pi.map g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h2⟩

private theorem areHomotopic_of_comp_right' {A B C : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    [C.Quasicategory] {f g : A ⟶ B} {h : B ⟶ C} (hh : categoricalEquivalences h)
    (heq : AreHomotopic (f ≫ h) (g ≫ h)) : AreHomotopic f g := by
  obtain ⟨k, hhk, -⟩ := (SSet.categoricalEquivalences_iff_exists_inverse h).1 hh
  have h1 : AreHomotopic (h ≫ k) (𝟙 B) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hhk
  have hf : AreHomotopic f ((f ≫ h) ≫ k) := by
    rw [Category.assoc]
    simpa only [Category.comp_id] using (h1.comp_left f).symm
  have hg : AreHomotopic ((g ≫ h) ≫ k) g := by
    rw [Category.assoc]
    simpa only [Category.comp_id] using h1.comp_left g
  exact hf.trans ((heq.comp_right k).trans hg)

/-- Every trivial Kan fibration admits a strict section. -/
private theorem exists_section_of_trivialKanFibrations {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : trivialKanFibrations p) : ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y := by
  have hrlp : MorphismProperty.rlp (MorphismProperty.monomorphisms SSet.{u}) p := by
    rwa [← trivialKanFibrations_eq_rlp_monomorphisms]
  have hmono : MorphismProperty.monomorphisms SSet.{u} (initial.to Y) :=
    MorphismProperty.monomorphisms.infer_property _
  have sq : CommSq (initial.to X) (initial.to Y) p (𝟙 Y) := ⟨initial.hom_ext _ _⟩
  obtain ⟨l⟩ := (hrlp _ hmono).sq_hasLift sq |>.exists_lift
  exact ⟨l.l, l.fac_right⟩

/-- Fiber of `π_M` over `AssocOperators.of (FinitePointed.obj n)` as a map from
`(M_tens)_{ofAssoc ⟨n⟩}` to `(C_tens)_{⟨n⟩}`. -/
private noncomputable def piMFiber {C_tens M_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    {q_M : M_tens ⟶ rmNerve.{u}} (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM) (n : ℕ) :
    strictFiber q_M (ComposableArrows.mk₀ (RMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj n)))) ⟶
      strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) :=
  pullback.lift
    (pullback.lift (pullback.fst q_M _)
      (pullback.snd q_M _ ≫ SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))))
      (by
        rw [pullback.condition, Category.assoc]
        exact congrArg (pullback.snd q_M _ ≫ ·)
          ((SSet.const_comp _ inclAssocRM).symm ▸
            congrArg SSet.const (ComposableArrows.ext₀ rfl).symm)) ≫ π_M)
    (pullback.snd q_M _)
    (by rw [Category.assoc, hπ_M, pullback.lift_snd])

private theorem trivialKanFibrations_piMFiber {C_tens M_tens : SSet.{u}}
    {p_C : C_tens ⟶ assocNerve.{u}} {q_M : M_tens ⟶ rmNerve.{u}}
    {π_M : pullback q_M inclAssocRM ⟶ C_tens}
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM) (hπ_M_tk : IsTrivialKanFibration π_M)
    (n : ℕ) :
    trivialKanFibrations (piMFiber π_M hπ_M n) := by
  have htk : trivialKanFibrations π_M := (trivialKanFibrations_iff π_M).2 hπ_M_tk
  let v : assocNerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))
  let vM : rmNerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (RMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj n)))
  have hv_comp : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}) ≫ inclAssocRM = SSet.const vM :=
    (SSet.const_comp v inclAssocRM).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  have hcond : ∀ s : PullbackCone (pullback.fst p_C (SSet.const v)) π_M,
      (s.snd ≫ pullback.fst q_M inclAssocRM) ≫ q_M =
        (s.fst ≫ pullback.snd p_C (SSet.const v)) ≫ SSet.const vM := fun s ↦ by
    calc (s.snd ≫ pullback.fst q_M inclAssocRM) ≫ q_M
        = s.snd ≫ pullback.snd q_M inclAssocRM ≫ inclAssocRM := by
          rw [Category.assoc, pullback.condition]
      _ = ((s.snd ≫ π_M) ≫ p_C) ≫ inclAssocRM := by
          rw [← hπ_M]; simp only [Category.assoc]
      _ = ((s.fst ≫ pullback.fst p_C (SSet.const v)) ≫ p_C) ≫ inclAssocRM := by
          rw [s.condition]
      _ = (s.fst ≫ pullback.snd p_C (SSet.const v)) ≫ SSet.const v ≫ inclAssocRM := by
          simp only [Category.assoc, pullback.condition]
      _ = _ := by rw [hv_comp]
  let sq : IsPullback (piMFiber π_M hπ_M n)
      (pullback.lift (pullback.fst q_M _) (pullback.snd q_M _ ≫ SSet.const v)
        (by rw [pullback.condition, Category.assoc, hv_comp]))
      (pullback.fst p_C (SSet.const v)) π_M := by
    refine ⟨⟨by dsimp only [piMFiber]; rw [pullback.lift_fst]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ pullback.lift (s.snd ≫ pullback.fst q_M inclAssocRM) (s.fst ≫ pullback.snd p_C _)
        (hcond s))
      (fun s ↦
        have hlif' : pullback.lift (s.snd ≫ pullback.fst q_M inclAssocRM)
            (s.fst ≫ pullback.snd p_C (SSet.const v)) (hcond s) ≫
            pullback.lift (pullback.fst q_M _) (pullback.snd q_M _ ≫ SSet.const v)
              (by rw [pullback.condition, Category.assoc, hv_comp]) = s.snd := by
          apply pullback.hom_ext
          · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
              (pullback.lift_fst _ _ _))
          · calc _ = (pullback.lift _ _ _ ≫ pullback.snd q_M _) ≫ SSet.const v :=
                  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
                    (Category.assoc _ _ _).symm)
              _ = (s.fst ≫ pullback.snd p_C (SSet.const v)) ≫ SSet.const v :=
                  congrArg (· ≫ _) (pullback.lift_snd _ _ _)
              _ = s.fst ≫ pullback.fst p_C (SSet.const v) ≫ p_C :=
                  (Category.assoc _ _ _).trans (congrArg (s.fst ≫ ·) pullback.condition.symm)
              _ = (s.snd ≫ π_M) ≫ p_C :=
                  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p_C) s.condition)
              _ = s.snd ≫ pullback.snd q_M inclAssocRM :=
                  (Category.assoc _ _ _).trans (congrArg (s.snd ≫ ·) hπ_M)
        pullback.hom_ext
          (by
            dsimp only [piMFiber]
            exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
              ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π_M) hlif').trans s.condition.symm))))
          (by dsimp only [piMFiber]; rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]))
      (fun s ↦ by
        apply pullback.hom_ext
        · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
            (pullback.lift_fst _ _ _))
        · calc _ = (pullback.lift _ _ _ ≫ pullback.snd q_M _) ≫ SSet.const v :=
                (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
                  (Category.assoc _ _ _).symm)
            _ = (s.fst ≫ pullback.snd p_C (SSet.const v)) ≫ SSet.const v :=
                congrArg (· ≫ _) (pullback.lift_snd _ _ _)
            _ = s.fst ≫ pullback.fst p_C (SSet.const v) ≫ p_C :=
                (Category.assoc _ _ _).trans (congrArg (s.fst ≫ ·) pullback.condition.symm)
            _ = (s.snd ≫ π_M) ≫ p_C :=
                (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p_C) s.condition)
            _ = s.snd ≫ pullback.snd q_M inclAssocRM :=
                (Category.assoc _ _ _).trans (congrArg (s.snd ≫ ·) hπ_M))
      (fun s m hm₁ hm₂ ↦ pullback.hom_ext
        (by
          have := congrArg (· ≫ pullback.fst q_M inclAssocRM) hm₂
          simpa only [Category.assoc, pullback.lift_fst] using this)
        (by
          have := congrArg (· ≫ pullback.snd p_C (SSet.const v)) hm₁
          dsimp only [piMFiber] at this
          exact (congrArg (m ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
            ((Category.assoc _ _ _).symm.trans (this.trans (pullback.lift_snd _ _ _).symm))))⟩⟩
  exact trivialKanFibrations.of_isPullback sq.flip htk

/-- Fiber of `π_N` over `AssocOperators.of (FinitePointed.obj n)` as a map from
`(N_tens)_{ofAssoc ⟨n⟩}` to `(C_tens)_{⟨n⟩}`. -/
private noncomputable def piNFiber {C_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    {q_N : N_tens ⟶ lmNerve.{u}} (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) (n : ℕ) :
    strictFiber q_N (ComposableArrows.mk₀ (LMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj n)))) ⟶
      strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) :=
  pullback.lift
    (pullback.lift (pullback.fst q_N _)
      (pullback.snd q_N _ ≫ SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))))
      (by
        rw [pullback.condition, Category.assoc]
        exact congrArg (pullback.snd q_N _ ≫ ·)
          ((SSet.const_comp _ inclAssocLM).symm ▸
            congrArg SSet.const (ComposableArrows.ext₀ rfl).symm)) ≫ π_N)
    (pullback.snd q_N _)
    (by rw [Category.assoc, hπ_N, pullback.lift_snd])

private theorem trivialKanFibrations_piNFiber {C_tens N_tens : SSet.{u}}
    {p_C : C_tens ⟶ assocNerve.{u}} {q_N : N_tens ⟶ lmNerve.{u}}
    {π_N : pullback q_N inclAssocLM ⟶ C_tens}
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) (hπ_N_tk : IsTrivialKanFibration π_N)
    (n : ℕ) :
    trivialKanFibrations (piNFiber π_N hπ_N n) := by
  have htk : trivialKanFibrations π_N := (trivialKanFibrations_iff π_N).2 hπ_N_tk
  let v : assocNerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))
  let vN : lmNerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (LMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj n)))
  have hv_comp : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}) ≫ inclAssocLM = SSet.const vN :=
    (SSet.const_comp v inclAssocLM).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  have hcond : ∀ s : PullbackCone (pullback.fst p_C (SSet.const v)) π_N,
      (s.snd ≫ pullback.fst q_N inclAssocLM) ≫ q_N =
        (s.fst ≫ pullback.snd p_C (SSet.const v)) ≫ SSet.const vN := fun s ↦ by
    calc (s.snd ≫ pullback.fst q_N inclAssocLM) ≫ q_N
        = s.snd ≫ pullback.snd q_N inclAssocLM ≫ inclAssocLM := by
          rw [Category.assoc, pullback.condition]
      _ = ((s.snd ≫ π_N) ≫ p_C) ≫ inclAssocLM := by
          rw [← hπ_N]; simp only [Category.assoc]
      _ = ((s.fst ≫ pullback.fst p_C (SSet.const v)) ≫ p_C) ≫ inclAssocLM := by
          rw [s.condition]
      _ = (s.fst ≫ pullback.snd p_C (SSet.const v)) ≫ SSet.const v ≫ inclAssocLM := by
          simp only [Category.assoc, pullback.condition]
      _ = _ := by rw [hv_comp]
  let sq : IsPullback (piNFiber π_N hπ_N n)
      (pullback.lift (pullback.fst q_N _) (pullback.snd q_N _ ≫ SSet.const v)
        (by rw [pullback.condition, Category.assoc, hv_comp]))
      (pullback.fst p_C (SSet.const v)) π_N := by
    refine ⟨⟨by dsimp only [piNFiber]; rw [pullback.lift_fst]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ pullback.lift (s.snd ≫ pullback.fst q_N inclAssocLM) (s.fst ≫ pullback.snd p_C _)
        (hcond s))
      (fun s ↦
        have hlif' : pullback.lift (s.snd ≫ pullback.fst q_N inclAssocLM)
            (s.fst ≫ pullback.snd p_C (SSet.const v)) (hcond s) ≫
            pullback.lift (pullback.fst q_N _) (pullback.snd q_N _ ≫ SSet.const v)
              (by rw [pullback.condition, Category.assoc, hv_comp]) = s.snd := by
          apply pullback.hom_ext
          · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
              (pullback.lift_fst _ _ _))
          · calc _ = (pullback.lift _ _ _ ≫ pullback.snd q_N _) ≫ SSet.const v :=
                  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
                    (Category.assoc _ _ _).symm)
              _ = (s.fst ≫ pullback.snd p_C (SSet.const v)) ≫ SSet.const v :=
                  congrArg (· ≫ _) (pullback.lift_snd _ _ _)
              _ = s.fst ≫ pullback.fst p_C (SSet.const v) ≫ p_C :=
                  (Category.assoc _ _ _).trans (congrArg (s.fst ≫ ·) pullback.condition.symm)
              _ = (s.snd ≫ π_N) ≫ p_C :=
                  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p_C) s.condition)
              _ = s.snd ≫ pullback.snd q_N inclAssocLM :=
                  (Category.assoc _ _ _).trans (congrArg (s.snd ≫ ·) hπ_N)
        pullback.hom_ext
          (by
            dsimp only [piNFiber]
            exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
              ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π_N) hlif').trans s.condition.symm))))
          (by dsimp only [piNFiber]; rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]))
      (fun s ↦ by
        apply pullback.hom_ext
        · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
            (pullback.lift_fst _ _ _))
        · calc _ = (pullback.lift _ _ _ ≫ pullback.snd q_N _) ≫ SSet.const v :=
                (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
                  (Category.assoc _ _ _).symm)
            _ = (s.fst ≫ pullback.snd p_C (SSet.const v)) ≫ SSet.const v :=
                congrArg (· ≫ _) (pullback.lift_snd _ _ _)
            _ = s.fst ≫ pullback.fst p_C (SSet.const v) ≫ p_C :=
                (Category.assoc _ _ _).trans (congrArg (s.fst ≫ ·) pullback.condition.symm)
            _ = (s.snd ≫ π_N) ≫ p_C :=
                (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p_C) s.condition)
            _ = s.snd ≫ pullback.snd q_N inclAssocLM :=
                (Category.assoc _ _ _).trans (congrArg (s.snd ≫ ·) hπ_N))
      (fun s m hm₁ hm₂ ↦ pullback.hom_ext
        (by
          have := congrArg (· ≫ pullback.fst q_N inclAssocLM) hm₂
          simpa only [Category.assoc, pullback.lift_fst] using this)
        (by
          have := congrArg (· ≫ pullback.snd p_C (SSet.const v)) hm₁
          dsimp only [piNFiber] at this
          exact (congrArg (m ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
            ((Category.assoc _ _ _).symm.trans (this.trans (pullback.lift_snd _ _ _).symm))))⟩⟩
  exact trivialKanFibrations.of_isPullback sq.flip htk

/-- `piMFiber` intertwines `q_M`-transports along `ofAssoc.map φ` with `p_C`-transports along `φ`. -/
private theorem areHomotopic_piMFiber_transport {C_tens M_tens : SSet.{u}} [C_tens.Quasicategory]
    [M_tens.Quasicategory] {p_C : C_tens ⟶ assocNerve.{u}} (hp_C : IsCocartesianFibration p_C)
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsCocartesianFibration q_M)
    {π_M : pullback q_M inclAssocRM ⟶ C_tens} (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (hπ_M_tk : IsTrivialKanFibration π_M) {n m : ℕ}
    (φ : AssocOperators.of (FinitePointed.obj n) ⟶ AssocOperators.of (FinitePointed.obj m))
    {gM : strictFiber q_M (ComposableArrows.mk₀ (RMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj n)))) ⟶
      strictFiber q_M (ComposableArrows.mk₀ (RMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj m))))}
    {HM} (hgM : HigherAlgebra.Quasicategory.IsEdgeTransport q_M
      (nerve.edgeMk (RMOperators.ofAssoc.map φ)) gM HM)
    {fC : strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) ⟶
      strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj m)))}
    {HC} (hfC : HigherAlgebra.Quasicategory.IsEdgeTransport p_C (nerve.edgeMk φ) fC HC) :
    AreHomotopic (gM ≫ piMFiber π_M hπ_M m) (piMFiber π_M hπ_M n ≫ fC) := by
  have : InnerFibration p_C :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge p_C).1 hp_C).1
  have : InnerFibration q_M :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge q_M).1 hq_M).1
  have := quasicategory_strictFiber (p := p_C) (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n)))
  have := quasicategory_strictFiber (p := p_C) (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj m)))
  have := quasicategory_strictFiber (p := q_M) (ComposableArrows.mk₀ (RMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj n))))
  have htk_n := trivialKanFibrations_piMFiber hπ_M hπ_M_tk n
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialKanFibrations htk_n
  have hπM_tk : trivialKanFibrations π_M := (trivialKanFibrations_iff π_M).2 hπ_M_tk
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences] at hπM_tk
  have hpb_coc : IsCocartesianFibration (pullback.snd q_M inclAssocRM) :=
    HigherToposTheory.isCocartesianFibration_of_isPullback (.of_hasPullback q_M inclAssocRM) hq_M
  have hEdge_eq : SSet.yonedaEquiv.symm (nerve.edgeMk (RMOperators.ofAssoc.map φ)).edge =
      SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge ≫ inclAssocRM := by
    rw [SSet.yonedaEquiv_symm_comp]
    congr 1
    refine (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)).symm
    match i, hi with
    | 0, _ =>
      change RMOperators.ofAssoc.map φ = eqToHom rfl ≫ RMOperators.ofAssoc.map φ ≫ eqToHom rfl
      simp
  let HM_pb : strictFiber q_M
      (ComposableArrows.mk₀ (RMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj n)))) ⊗
      (Δ[1] : SSet.{u}) ⟶ pullback q_M inclAssocRM :=
    pullback.lift HM (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge)
      (by
        have hcomp := hgM.comp_eq
        change HM ≫ q_M = (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge) ≫ inclAssocRM
        rw [hcomp, Category.assoc, hEdge_eq])
  let H' : strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) ⊗
      (Δ[1] : SSet.{u}) ⟶ C_tens := (σ ▷ (Δ[1] : SSet.{u})) ≫ HM_pb ≫ π_M
  have hv_comp (k : ℕ) : (SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj k))) :
      (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}) ≫ inclAssocRM =
      SSet.const (ComposableArrows.mk₀ (RMOperators.ofAssoc.obj
        (AssocOperators.of (FinitePointed.obj k)))) :=
    (SSet.const_comp _ inclAssocRM).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  have hH' : HigherAlgebra.Quasicategory.IsEdgeTransport p_C (nerve.edgeMk φ)
      (σ ≫ gM ≫ piMFiber π_M hπ_M m) H' := by
    refine ⟨?_, ?_, ?_, fun c ↦ ?_⟩
    · change ι₀ ≫ (σ ▷ (Δ[1] : SSet.{u})) ≫ HM_pb ≫ π_M =
        pullback.fst p_C (SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))))
      have hδ1 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge =
          SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) :=
        (congrArg (· ≫ _) stdSimplex.δ_one_eq_const.symm).trans
          ((nerve.edgeMk φ).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
      have h0 : ι₀ ≫ HM_pb = pullback.lift (pullback.fst q_M _)
          (pullback.snd q_M _ ≫ SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))))
          (by rw [pullback.condition, Category.assoc, hv_comp]) := by
        apply pullback.hom_ext
        · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_fst _ _ _)).trans
            (hgM.ι₀_comp.trans (pullback.lift_fst _ _ _).symm))
        · calc (ι₀ ≫ HM_pb) ≫ pullback.snd q_M inclAssocRM
              = ι₀ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge :=
                (Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) (pullback.lift_snd _ _ _))
            _ = (ι₀ ≫ snd _ _) ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge := (Category.assoc _ _ _).symm
            _ = (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
                  SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge :=
                congrArg (· ≫ _) (ι₀_snd _)
            _ = stdSimplex.isTerminalObj₀.from _ ≫
                  (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge) :=
                Category.assoc _ _ _
            _ = pullback.snd q_M _ ≫ SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) := by
                rw [hδ1]
                exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
            _ = _ := (pullback.lift_snd _ _ _).symm
      calc ι₀ ≫ (σ ▷ (Δ[1] : SSet.{u})) ≫ HM_pb ≫ π_M
          = (ι₀ ≫ σ ▷ (Δ[1] : SSet.{u})) ≫ HM_pb ≫ π_M := (Category.assoc _ _ _).symm
        _ = (σ ≫ ι₀) ≫ HM_pb ≫ π_M := by rw [ι₀_comp]
        _ = σ ≫ (ι₀ ≫ HM_pb) ≫ π_M := by rw [Category.assoc, Category.assoc]
        _ = σ ≫ piMFiber π_M hπ_M n ≫ pullback.fst p_C _ := by
            rw [h0]; exact congrArg (σ ≫ ·) (pullback.lift_fst _ _ _).symm
        _ = (σ ≫ piMFiber π_M hπ_M n) ≫ pullback.fst p_C _ := (Category.assoc _ _ _).symm
        _ = pullback.fst p_C _ := by rw [hσ, Category.id_comp]
    · change ι₁ ≫ (σ ▷ (Δ[1] : SSet.{u})) ≫ HM_pb ≫ π_M =
        (σ ≫ gM ≫ piMFiber π_M hπ_M m) ≫
          pullback.fst p_C (SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj m))))
      have hδ0 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge =
          SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj m))) :=
        (congrArg (· ≫ _) stdSimplex.δ_zero_eq_const.symm).trans
          ((nerve.edgeMk φ).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
      have h1 : ι₁ ≫ HM_pb = gM ≫ pullback.lift (pullback.fst q_M _)
          (pullback.snd q_M _ ≫ SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj m))))
          (by rw [pullback.condition, Category.assoc, hv_comp]) := by
        apply pullback.hom_ext
        · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_fst _ _ _)).trans
            (hgM.ι₁_comp.trans ((congrArg (gM ≫ ·) (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _).symm)))
        · calc (ι₁ ≫ HM_pb) ≫ pullback.snd q_M inclAssocRM
              = ι₁ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge :=
                (Category.assoc _ _ _).trans (congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _))
            _ = (ι₁ ≫ snd _ _) ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge := (Category.assoc _ _ _).symm
            _ = (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
                  SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge :=
                congrArg (· ≫ _) (ι₁_snd _)
            _ = stdSimplex.isTerminalObj₀.from _ ≫
                  (SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge) :=
                Category.assoc _ _ _
            _ = (gM ≫ pullback.snd q_M _) ≫ SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj m))) := by
                rw [hδ0]
                exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
            _ = gM ≫ pullback.snd q_M _ ≫ SSet.const _ := Category.assoc _ _ _
            _ = (gM ≫ pullback.lift _ _ _) ≫ pullback.snd q_M inclAssocRM :=
                (congrArg (gM ≫ ·) (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm
      calc ι₁ ≫ (σ ▷ (Δ[1] : SSet.{u})) ≫ HM_pb ≫ π_M
          = (ι₁ ≫ σ ▷ (Δ[1] : SSet.{u})) ≫ HM_pb ≫ π_M := (Category.assoc _ _ _).symm
        _ = (σ ≫ ι₁) ≫ HM_pb ≫ π_M := by rw [ι₁_comp]
        _ = σ ≫ (ι₁ ≫ HM_pb) ≫ π_M := by rw [Category.assoc, Category.assoc]
        _ = σ ≫ gM ≫ piMFiber π_M hπ_M m ≫ pullback.fst p_C _ := by
            rw [h1, Category.assoc]
            exact congrArg (σ ≫ gM ≫ ·) (pullback.lift_fst _ _ _).symm
        _ = (σ ≫ gM ≫ piMFiber π_M hπ_M m) ≫ pullback.fst p_C _ := by
            simp only [Category.assoc]
    · change ((σ ▷ (Δ[1] : SSet.{u})) ≫ HM_pb ≫ π_M) ≫ p_C =
        snd (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n)))) _ ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge
      calc ((σ ▷ (Δ[1] : SSet.{u})) ≫ HM_pb ≫ π_M) ≫ p_C
          = (σ ▷ (Δ[1] : SSet.{u})) ≫ HM_pb ≫ π_M ≫ p_C := by simp only [Category.assoc]
        _ = (σ ▷ (Δ[1] : SSet.{u})) ≫ HM_pb ≫ pullback.snd q_M inclAssocRM := by rw [hπ_M]
        _ = (σ ▷ (Δ[1] : SSet.{u})) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge :=
            congrArg ((σ ▷ _) ≫ ·) (pullback.lift_snd _ _ _)
        _ = _ := CartesianMonoidalCategory.whiskerRight_snd_assoc σ _ _
    · let c' : (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n)))) _⦋0⦌ := c
      have hcoc_M : IsCocartesianEdge q_M
          (lift (SSet.const (σ.app (op ⦋0⦌) c')) (𝟙 _) ≫ HM) :=
        hgM.isCocartesianEdge (σ.app (op ⦋0⦌) c')
      have hcoc_pb : IsCocartesianEdge (pullback.snd q_M inclAssocRM)
          (lift (SSet.const (σ.app (op ⦋0⦌) c')) (𝟙 _) ≫ HM_pb) := by
        refine (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
          (LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback
            (.of_hasPullback q_M inclAssocRM) _
            ((HigherToposTheory.isCocartesianEdge_iff_shared _ _).1 ?_))
        have hlift_eq : (lift (SSet.const (σ.app (op ⦋0⦌) c')) (𝟙 _) ≫ HM_pb) ≫
            pullback.fst q_M inclAssocRM =
            lift (SSet.const (σ.app (op ⦋0⦌) c')) (𝟙 _) ≫ HM := by
          rw [Category.assoc]; exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)
        rw [hlift_eq]
        exact hcoc_M
      have hcoc_C :=
        (HigherToposTheory.CartesianIntervalCorrespondence.isCocartesianEdge_iff_of_equivalence_over
          π_M p_C
          ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
            hp_C.isCategoricalFibration)
          (hπ_M.symm ▸ (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
            hpb_coc.isCategoricalFibration)
          hπM_tk.2 _).1 (hπ_M.symm ▸ hcoc_pb)
      have hfac : lift (SSet.const c') (𝟙 _) ≫ (σ ▷ (Δ[1] : SSet.{u})) =
          lift (SSet.const (σ.app (op ⦋0⦌) c')) (𝟙 _) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc,
            CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
      change IsCocartesianEdge p_C (lift (SSet.const c') (𝟙 _) ≫ (σ ▷ (Δ[1] : SSet.{u})) ≫ HM_pb ≫ π_M)
      have hrew : lift (SSet.const c') (𝟙 _) ≫ (σ ▷ (Δ[1] : SSet.{u})) ≫ HM_pb ≫ π_M =
          (lift (SSet.const (σ.app (op ⦋0⦌) c')) (𝟙 _) ≫ HM_pb) ≫ π_M := by
        rw [← Category.assoc (lift _ _), hfac, ← Category.assoc]
      rw [hrew]
      exact hcoc_C
  have hhom : AreHomotopic (σ ≫ gM ≫ piMFiber π_M hπ_M m) fC := hH'.areHomotopic hp_C hfC
  have hpi_eq : categoricalEquivalences (piMFiber π_M hπ_M n) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms,
      ← categoricalFibrations_inf_categoricalEquivalences] at htk_n
    exact htk_n.2
  have hpiσ : AreHomotopic (piMFiber π_M hπ_M n ≫ σ) (𝟙 _) :=
    areHomotopic_of_comp_right' hpi_eq
      (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]; exact AreHomotopic.refl _)
  have hleft := hhom.comp_left (piMFiber π_M hπ_M n)
  rw [← Category.assoc] at hleft
  have hcancel := hpiσ.comp_right (gM ≫ piMFiber π_M hπ_M m)
  rw [Category.id_comp] at hcancel
  exact hcancel.symm.trans hleft

/-- `piNFiber` intertwines `q_N`-transports along `ofAssoc.map φ` with `p_C`-transports along `φ`. -/
private theorem areHomotopic_piNFiber_transport {C_tens N_tens : SSet.{u}} [C_tens.Quasicategory]
    [N_tens.Quasicategory] {p_C : C_tens ⟶ assocNerve.{u}} (hp_C : IsCocartesianFibration p_C)
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsCocartesianFibration q_N)
    {π_N : pullback q_N inclAssocLM ⟶ C_tens} (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM)
    (hπ_N_tk : IsTrivialKanFibration π_N) {n m : ℕ}
    (φ : AssocOperators.of (FinitePointed.obj n) ⟶ AssocOperators.of (FinitePointed.obj m))
    {gN : strictFiber q_N (ComposableArrows.mk₀ (LMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj n)))) ⟶
      strictFiber q_N (ComposableArrows.mk₀ (LMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj m))))}
    {HN} (hgN : HigherAlgebra.Quasicategory.IsEdgeTransport q_N
      (nerve.edgeMk (LMOperators.ofAssoc.map φ)) gN HN)
    {fC : strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) ⟶
      strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj m)))}
    {HC} (hfC : HigherAlgebra.Quasicategory.IsEdgeTransport p_C (nerve.edgeMk φ) fC HC) :
    AreHomotopic (gN ≫ piNFiber π_N hπ_N m) (piNFiber π_N hπ_N n ≫ fC) := by
  have : InnerFibration p_C :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge p_C).1 hp_C).1
  have : InnerFibration q_N :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge q_N).1 hq_N).1
  have := quasicategory_strictFiber (p := p_C) (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n)))
  have := quasicategory_strictFiber (p := p_C) (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj m)))
  have := quasicategory_strictFiber (p := q_N) (ComposableArrows.mk₀ (LMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj n))))
  have htk_n := trivialKanFibrations_piNFiber hπ_N hπ_N_tk n
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialKanFibrations htk_n
  have hπN_tk : trivialKanFibrations π_N := (trivialKanFibrations_iff π_N).2 hπ_N_tk
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences] at hπN_tk
  have hpb_coc : IsCocartesianFibration (pullback.snd q_N inclAssocLM) :=
    HigherToposTheory.isCocartesianFibration_of_isPullback (.of_hasPullback q_N inclAssocLM) hq_N
  have hEdge_eq : SSet.yonedaEquiv.symm (nerve.edgeMk (LMOperators.ofAssoc.map φ)).edge =
      SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge ≫ inclAssocLM := by
    rw [SSet.yonedaEquiv_symm_comp]
    congr 1
    refine (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)).symm
    match i, hi with
    | 0, _ =>
      change LMOperators.ofAssoc.map φ = eqToHom rfl ≫ LMOperators.ofAssoc.map φ ≫ eqToHom rfl
      simp
  let HN_pb : strictFiber q_N
      (ComposableArrows.mk₀ (LMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj n)))) ⊗
      (Δ[1] : SSet.{u}) ⟶ pullback q_N inclAssocLM :=
    pullback.lift HN (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge)
      (by
        have hcomp := hgN.comp_eq
        change HN ≫ q_N = (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge) ≫ inclAssocLM
        rw [hcomp, Category.assoc, hEdge_eq])
  let H' : strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) ⊗
      (Δ[1] : SSet.{u}) ⟶ C_tens := (σ ▷ (Δ[1] : SSet.{u})) ≫ HN_pb ≫ π_N
  have hv_comp (k : ℕ) : (SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj k))) :
      (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}) ≫ inclAssocLM =
      SSet.const (ComposableArrows.mk₀ (LMOperators.ofAssoc.obj
        (AssocOperators.of (FinitePointed.obj k)))) :=
    (SSet.const_comp _ inclAssocLM).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  have hH' : HigherAlgebra.Quasicategory.IsEdgeTransport p_C (nerve.edgeMk φ)
      (σ ≫ gN ≫ piNFiber π_N hπ_N m) H' := by
    refine ⟨?_, ?_, ?_, fun c ↦ ?_⟩
    · change ι₀ ≫ (σ ▷ (Δ[1] : SSet.{u})) ≫ HN_pb ≫ π_N =
        pullback.fst p_C (SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))))
      have hδ1 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge =
          SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) :=
        (congrArg (· ≫ _) stdSimplex.δ_one_eq_const.symm).trans
          ((nerve.edgeMk φ).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
      have h0 : ι₀ ≫ HN_pb = pullback.lift (pullback.fst q_N _)
          (pullback.snd q_N _ ≫ SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))))
          (by rw [pullback.condition, Category.assoc, hv_comp]) := by
        apply pullback.hom_ext
        · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_fst _ _ _)).trans
            (hgN.ι₀_comp.trans (pullback.lift_fst _ _ _).symm))
        · calc (ι₀ ≫ HN_pb) ≫ pullback.snd q_N inclAssocLM
              = ι₀ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge :=
                (Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) (pullback.lift_snd _ _ _))
            _ = (ι₀ ≫ snd _ _) ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge := (Category.assoc _ _ _).symm
            _ = (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
                  SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge :=
                congrArg (· ≫ _) (ι₀_snd _)
            _ = stdSimplex.isTerminalObj₀.from _ ≫
                  (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge) :=
                Category.assoc _ _ _
            _ = pullback.snd q_N _ ≫ SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) := by
                rw [hδ1]
                exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
            _ = _ := (pullback.lift_snd _ _ _).symm
      calc ι₀ ≫ (σ ▷ (Δ[1] : SSet.{u})) ≫ HN_pb ≫ π_N
          = (ι₀ ≫ σ ▷ (Δ[1] : SSet.{u})) ≫ HN_pb ≫ π_N := (Category.assoc _ _ _).symm
        _ = (σ ≫ ι₀) ≫ HN_pb ≫ π_N := by rw [ι₀_comp]
        _ = σ ≫ (ι₀ ≫ HN_pb) ≫ π_N := by rw [Category.assoc, Category.assoc]
        _ = σ ≫ piNFiber π_N hπ_N n ≫ pullback.fst p_C _ := by
            rw [h0]; exact congrArg (σ ≫ ·) (pullback.lift_fst _ _ _).symm
        _ = (σ ≫ piNFiber π_N hπ_N n) ≫ pullback.fst p_C _ := (Category.assoc _ _ _).symm
        _ = pullback.fst p_C _ := by rw [hσ, Category.id_comp]
    · change ι₁ ≫ (σ ▷ (Δ[1] : SSet.{u})) ≫ HN_pb ≫ π_N =
        (σ ≫ gN ≫ piNFiber π_N hπ_N m) ≫
          pullback.fst p_C (SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj m))))
      have hδ0 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge =
          SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj m))) :=
        (congrArg (· ≫ _) stdSimplex.δ_zero_eq_const.symm).trans
          ((nerve.edgeMk φ).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
      have h1 : ι₁ ≫ HN_pb = gN ≫ pullback.lift (pullback.fst q_N _)
          (pullback.snd q_N _ ≫ SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj m))))
          (by rw [pullback.condition, Category.assoc, hv_comp]) := by
        apply pullback.hom_ext
        · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_fst _ _ _)).trans
            (hgN.ι₁_comp.trans ((congrArg (gN ≫ ·) (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _).symm)))
        · calc (ι₁ ≫ HN_pb) ≫ pullback.snd q_N inclAssocLM
              = ι₁ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge :=
                (Category.assoc _ _ _).trans (congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _))
            _ = (ι₁ ≫ snd _ _) ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge := (Category.assoc _ _ _).symm
            _ = (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
                  SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge :=
                congrArg (· ≫ _) (ι₁_snd _)
            _ = stdSimplex.isTerminalObj₀.from _ ≫
                  (SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge) :=
                Category.assoc _ _ _
            _ = (gN ≫ pullback.snd q_N _) ≫ SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj m))) := by
                rw [hδ0]
                exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
            _ = gN ≫ pullback.snd q_N _ ≫ SSet.const _ := Category.assoc _ _ _
            _ = (gN ≫ pullback.lift _ _ _) ≫ pullback.snd q_N inclAssocLM :=
                (congrArg (gN ≫ ·) (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm
      calc ι₁ ≫ (σ ▷ (Δ[1] : SSet.{u})) ≫ HN_pb ≫ π_N
          = (ι₁ ≫ σ ▷ (Δ[1] : SSet.{u})) ≫ HN_pb ≫ π_N := (Category.assoc _ _ _).symm
        _ = (σ ≫ ι₁) ≫ HN_pb ≫ π_N := by rw [ι₁_comp]
        _ = σ ≫ (ι₁ ≫ HN_pb) ≫ π_N := by rw [Category.assoc, Category.assoc]
        _ = σ ≫ gN ≫ piNFiber π_N hπ_N m ≫ pullback.fst p_C _ := by
            rw [h1, Category.assoc]
            exact congrArg (σ ≫ gN ≫ ·) (pullback.lift_fst _ _ _).symm
        _ = (σ ≫ gN ≫ piNFiber π_N hπ_N m) ≫ pullback.fst p_C _ := by
            simp only [Category.assoc]
    · change ((σ ▷ (Δ[1] : SSet.{u})) ≫ HN_pb ≫ π_N) ≫ p_C =
        snd (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n)))) _ ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge
      calc ((σ ▷ (Δ[1] : SSet.{u})) ≫ HN_pb ≫ π_N) ≫ p_C
          = (σ ▷ (Δ[1] : SSet.{u})) ≫ HN_pb ≫ π_N ≫ p_C := by simp only [Category.assoc]
        _ = (σ ▷ (Δ[1] : SSet.{u})) ≫ HN_pb ≫ pullback.snd q_N inclAssocLM := by rw [hπ_N]
        _ = (σ ▷ (Δ[1] : SSet.{u})) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge :=
            congrArg ((σ ▷ _) ≫ ·) (pullback.lift_snd _ _ _)
        _ = _ := CartesianMonoidalCategory.whiskerRight_snd_assoc σ _ _
    · let c' : (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n)))) _⦋0⦌ := c
      have hcoc_N : IsCocartesianEdge q_N
          (lift (SSet.const (σ.app (op ⦋0⦌) c')) (𝟙 _) ≫ HN) :=
        hgN.isCocartesianEdge (σ.app (op ⦋0⦌) c')
      have hcoc_pb : IsCocartesianEdge (pullback.snd q_N inclAssocLM)
          (lift (SSet.const (σ.app (op ⦋0⦌) c')) (𝟙 _) ≫ HN_pb) := by
        refine (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
          (LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback
            (.of_hasPullback q_N inclAssocLM) _
            ((HigherToposTheory.isCocartesianEdge_iff_shared _ _).1 ?_))
        have hlift_eq : (lift (SSet.const (σ.app (op ⦋0⦌) c')) (𝟙 _) ≫ HN_pb) ≫
            pullback.fst q_N inclAssocLM =
            lift (SSet.const (σ.app (op ⦋0⦌) c')) (𝟙 _) ≫ HN := by
          rw [Category.assoc]; exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)
        rw [hlift_eq]
        exact hcoc_N
      have hcoc_C :=
        (HigherToposTheory.CartesianIntervalCorrespondence.isCocartesianEdge_iff_of_equivalence_over
          π_N p_C
          ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
            hp_C.isCategoricalFibration)
          (hπ_N.symm ▸ (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
            hpb_coc.isCategoricalFibration)
          hπN_tk.2 _).1 (hπ_N.symm ▸ hcoc_pb)
      have hfac : lift (SSet.const c') (𝟙 _) ≫ (σ ▷ (Δ[1] : SSet.{u})) =
          lift (SSet.const (σ.app (op ⦋0⦌) c')) (𝟙 _) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc,
            CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
      change IsCocartesianEdge p_C (lift (SSet.const c') (𝟙 _) ≫ (σ ▷ (Δ[1] : SSet.{u})) ≫ HN_pb ≫ π_N)
      have hrew : lift (SSet.const c') (𝟙 _) ≫ (σ ▷ (Δ[1] : SSet.{u})) ≫ HN_pb ≫ π_N =
          (lift (SSet.const (σ.app (op ⦋0⦌) c')) (𝟙 _) ≫ HN_pb) ≫ π_N := by
        rw [← Category.assoc (lift _ _), hfac, ← Category.assoc]
      rw [hrew]
      exact hcoc_C
  have hhom : AreHomotopic (σ ≫ gN ≫ piNFiber π_N hπ_N m) fC := hH'.areHomotopic hp_C hfC
  have hpi_eq : categoricalEquivalences (piNFiber π_N hπ_N n) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms,
      ← categoricalFibrations_inf_categoricalEquivalences] at htk_n
    exact htk_n.2
  have hpiσ : AreHomotopic (piNFiber π_N hπ_N n ≫ σ) (𝟙 _) :=
    areHomotopic_of_comp_right' hpi_eq
      (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]; exact AreHomotopic.refl _)
  have hleft := hhom.comp_left (piNFiber π_N hπ_N n)
  rw [← Category.assoc] at hleft
  have hcancel := hpiσ.comp_right (gN ≫ piNFiber π_N hπ_N m)
  rw [Category.id_comp] at hcancel
  exact hcancel.symm.trans hleft

/-- Canonical comparison map `q⁻¹{[n]} ⟶ ∏ (ℳ, 𝒞^n, 𝒩)` built from transports along the
`(n + 2)` inert projections. -/
noncomputable def barFiberComparison {C_tens M_tens N_tens : SSet.{u}}
    {p_C : C_tens ⟶ assocNerve.{u}}
    (q_M : M_tens ⟶ rmNerve.{u}) (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (q_N : N_tens ⟶ lmNerve.{u}) (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) (n : ℕ)
    (fM : strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌)) ⟶
      strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj))
    (fC : ∀ _ : Fin n, strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) ⟶
      strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))))
    (fN : strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌)) ⟶
      strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)) :
    strictFiber (barProj q_M π_M hπ_M q_N π_N hπ_N) (deltaOpVertex n) ⟶
      ∏ᶜ barFactors
        (strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj))
        (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))))
        (strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)) n :=
  Limits.Pi.lift fun i ↦
    if h0 : i.down.1 = 0 then
      barFiberToRCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fM ≫ eqToHom (by simp [barFactors, h0])
    else if hn : i.down.1 = n + 1 then
      barFiberToLCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fN ≫ eqToHom (by simp [barFactors, hn])
    else
      barFiberToCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fC ⟨i.down.1 - 1, by omega⟩ ≫
        eqToHom (by simp [barFactors, h0, hn])

/-- `∏ᶜ barFactors M C N n` is the pullback of `snd : M ⊗ C^n ⟶ C^n` and `fst : C^n ⊗ N ⟶ C^n`. -/
private theorem isPullback_barFactors (M C N : SSet.{u}) (n : ℕ) :
    let Cn := ∏ᶜ fun _ : ULift.{u} (Fin n) ↦ C
    let toMC : (∏ᶜ barFactors M C N n) ⟶ M ⊗ Cn :=
      lift (Limits.Pi.π (barFactors M C N n) ⟨0⟩ ≫ eqToHom (by dsimp only [barFactors]; rfl))
        (Limits.Pi.lift fun j ↦
          Limits.Pi.π (barFactors M C N n) ⟨⟨j.down.1 + 1, by omega⟩⟩ ≫
            eqToHom (by simp [barFactors]; exact fun h ↦ absurd h (Nat.ne_of_lt j.down.2)))
    let toCN : (∏ᶜ barFactors M C N n) ⟶ Cn ⊗ N :=
      lift (Limits.Pi.lift fun j ↦
          Limits.Pi.π (barFactors M C N n) ⟨⟨j.down.1 + 1, by omega⟩⟩ ≫
            eqToHom (by simp [barFactors]; exact fun h ↦ absurd h (Nat.ne_of_lt j.down.2)))
        (Limits.Pi.π (barFactors M C N n) ⟨Fin.last (n + 1)⟩ ≫ eqToHom (by simp [barFactors]))
    IsPullback toMC toCN (snd M Cn) (fst Cn N) := by
  intro Cn toMC toCN
  refine ⟨⟨(CartesianMonoidalCategory.lift_snd _ _).trans
      (CartesianMonoidalCategory.lift_fst _ _).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ Limits.Pi.lift fun i ↦
      if h0 : i.down.1 = 0 then
        s.fst ≫ fst M Cn ≫ eqToHom (by simp [barFactors, h0])
      else if hn : i.down.1 = n + 1 then
        s.snd ≫ snd Cn N ≫ eqToHom (by simp [barFactors, hn])
      else
        s.fst ≫ snd M Cn ≫ Limits.Pi.π (fun _ : ULift.{u} (Fin n) ↦ C) ⟨⟨i.down.1 - 1, by omega⟩⟩ ≫
          eqToHom (by simp [barFactors, h0, hn]))
    (fun s ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [toMC]
        rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
          Limits.Pi.lift_comp_π]
        have h0 : ((⟨0⟩ : ULift.{u} (Fin (n + 2))).down.1 = 0) := rfl
        rw [dite_eq_left h0, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id]
      · apply Limits.Pi.hom_ext; intro j
        have h1 : (j.down.1 + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
        have h2 : (j.down.1 + 1 : ℕ) ≠ n + 1 := fun h ↦ Nat.ne_of_lt j.down.2 (Nat.succ.inj h)
        dsimp only [toMC]
        rw [Category.assoc, Category.assoc, ← Category.assoc (lift _ _),
          CartesianMonoidalCategory.lift_snd, Limits.Pi.lift_comp_π, ← Category.assoc,
          Limits.Pi.lift_comp_π, dite_eq_right h1, dite_eq_right h2]
        have hidx : (⟨⟨j.down.1 + 1 - 1, by omega⟩⟩ : ULift.{u} (Fin n)) = j :=
          ULift.ext (Fin.ext (Nat.add_sub_cancel j.down.1 1))
        simp only [hidx, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
    (fun s ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · apply Limits.Pi.hom_ext; intro j
        have h1 : (j.down.1 + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
        have h2 : (j.down.1 + 1 : ℕ) ≠ n + 1 := fun h ↦ Nat.ne_of_lt j.down.2 (Nat.succ.inj h)
        dsimp only [toCN]
        rw [Category.assoc, Category.assoc, ← Category.assoc (lift _ _),
          CartesianMonoidalCategory.lift_fst, Limits.Pi.lift_comp_π, ← Category.assoc,
          Limits.Pi.lift_comp_π, dite_eq_right h1, dite_eq_right h2]
        have hidx : (⟨⟨j.down.1 + 1 - 1, by omega⟩⟩ : ULift.{u} (Fin n)) = j :=
          ULift.ext (Fin.ext (Nat.add_sub_cancel j.down.1 1))
        rw [hidx, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id, ← Category.assoc (s.fst), s.condition, Category.assoc]
      · have h1 : (Fin.last (n + 1)).1 ≠ 0 := Nat.succ_ne_zero _
        have h2 : (Fin.last (n + 1)).1 = n + 1 := rfl
        dsimp only [toCN]
        rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
          Limits.Pi.lift_comp_π, dite_eq_right h1, dite_eq_left h2]
        simp)
    (fun s m hm₁ hm₂ ↦ by
      apply Limits.Pi.hom_ext; intro i
      rw [Limits.Pi.lift_comp_π]
      by_cases h0 : i.down.1 = 0
      · rw [dite_eq_left h0]
        have hi : i = ⟨0⟩ := ULift.ext (Fin.ext h0)
        subst hi
        have h := congrArg (· ≫ fst M Cn) hm₁
        dsimp only [toMC] at h
        rw [Category.assoc, CartesianMonoidalCategory.lift_fst] at h
        have h' := congrArg (· ≫ eqToHom (by dsimp only [barFactors]; rfl : M = barFactors M C N n ⟨0⟩)) h
        simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h'
      · rw [dite_eq_right h0]
        by_cases hn : i.down.1 = n + 1
        · rw [dite_eq_left hn]
          have hi : i = ⟨Fin.last (n + 1)⟩ := ULift.ext (Fin.ext hn)
          subst hi
          have h := congrArg (· ≫ snd Cn N) hm₂
          dsimp only [toCN] at h
          rw [Category.assoc, CartesianMonoidalCategory.lift_snd] at h
          have h' := congrArg (· ≫ eqToHom (by simp [barFactors] : N = barFactors M C N n ⟨Fin.last (n + 1)⟩)) h
          simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h'
        · rw [dite_eq_right hn]
          let j : ULift.{u} (Fin n) := ⟨⟨i.down.1 - 1, by omega⟩⟩
          have hi : (⟨⟨j.down.1 + 1, by omega⟩⟩ : ULift.{u} (Fin (n + 2))) = i :=
            ULift.ext (Fin.ext (by dsimp [j]; omega))
          have h := congrArg (· ≫ snd M Cn ≫ Limits.Pi.π (fun _ : ULift.{u} (Fin n) ↦ C) j) hm₁
          dsimp only [toMC] at h
          rw [Category.assoc, ← Category.assoc (lift _ _), CartesianMonoidalCategory.lift_snd,
            Limits.Pi.lift_comp_π] at h
          have h' := congrArg (· ≫ eqToHom (by simp [barFactors, h0, hn] : C = barFactors M C N n i)) h
          have hcancel : ∀ (a b : ULift.{u} (Fin (n + 2))) (hab : a = b)
              (h1 : barFactors M C N n a = C) (h2 : C = barFactors M C N n b),
              (m ≫ Limits.Pi.π (barFactors M C N n) a ≫ eqToHom h1) ≫ eqToHom h2 =
                m ≫ Limits.Pi.π (barFactors M C N n) b := by
            rintro a _ rfl h1 h2; simp
          rw [hcancel ⟨⟨j.down.1 + 1, by omega⟩⟩ i hi _ _] at h'
          simpa only [Category.assoc] using h')⟩⟩

private noncomputable def cFibToCut {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u}) (n : ℕ) :
    strictFiber (cCircProj p_C) (deltaOpVertex n) ⟶
      strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst p_C cutNerve) (pullback.snd _ _)
    (by
      rw [Category.assoc, pullback.condition]
      change (pullback.fst _ _ ≫ cCircProj p_C) ≫ cutNerve = _
      rw [pullback.condition, Category.assoc]
      exact congrArg (_ ≫ ·)
        ((SSet.const_comp (deltaOpVertex n) cutNerve).trans
          (congrArg SSet.const (ComposableArrows.ext₀ rfl))))

private theorem isIso_cFibToCut {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u}) (n : ℕ) :
    IsIso (cFibToCut p_C n) := by
  have hv : (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫ cutNerve =
      SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) :=
    (SSet.const_comp (deltaOpVertex n) cutNerve).trans
      (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  let inv : strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) ⟶
      strictFiber (cCircProj p_C) (deltaOpVertex n) :=
    pullback.lift
      (pullback.lift (pullback.fst p_C _) (pullback.snd p_C _ ≫ SSet.const (deltaOpVertex n))
        (by rw [pullback.condition, Category.assoc, hv]))
      (pullback.snd p_C _)
      (by simp [cCircProj])
  refine ⟨⟨inv,
    pullback.hom_ext
      (pullback.hom_ext (by simp [cFibToCut, inv]) (by
        calc ((cFibToCut p_C n ≫ inv) ≫ pullback.fst (cCircProj p_C) _) ≫
              pullback.snd p_C cutNerve
            = cFibToCut p_C n ≫ (inv ≫ pullback.fst (cCircProj p_C) _) ≫
                pullback.snd p_C cutNerve := by simp only [Category.assoc]
          _ = cFibToCut p_C n ≫ pullback.snd p_C _ ≫ SSet.const (deltaOpVertex n) :=
              congrArg (cFibToCut p_C n ≫ ·)
                ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (pullback.lift_snd _ _ _))
          _ = pullback.snd (cCircProj p_C) _ ≫ SSet.const (deltaOpVertex n) := by
              rw [← Category.assoc, cFibToCut, pullback.lift_snd]
          _ = pullback.fst (cCircProj p_C) _ ≫ cCircProj p_C :=
              (pullback.condition (f := cCircProj p_C) (g := SSet.const (deltaOpVertex n))).symm
          _ = (𝟙 _ ≫ pullback.fst (cCircProj p_C) _) ≫ pullback.snd p_C cutNerve := by
              rw [Category.id_comp]))
      (by simp [cFibToCut, inv]),
    pullback.hom_ext (by simp [cFibToCut, inv]) (by simp [cFibToCut, inv])⟩⟩

private noncomputable def rFibMap {C_tens M_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_M : M_tens ⟶ rmNerve.{u}) (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM) (n : ℕ) :
    strictFiber (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C) (deltaOpVertex n) ⟶
      strictFiber (cCircProj p_C) (deltaOpVertex n) :=
  pullback.lift (pullback.fst _ _ ≫ rCircToCCircVia q_M π_M hπ_M) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

private noncomputable def lFibMap {C_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_N : N_tens ⟶ lmNerve.{u}) (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) (n : ℕ) :
    strictFiber (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C) (deltaOpVertex n) ⟶
      strictFiber (cCircProj p_C) (deltaOpVertex n) :=
  pullback.lift (pullback.fst _ _ ≫ mCircToCCircVia q_N π_N hπ_N) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

private noncomputable def sRMap {C_tens M_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_M : M_tens ⟶ rmNerve.{u}) (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM) (n : ℕ) :
    strictFiber (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C) (deltaOpVertex n) ⟶
      strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌)) :=
  pullback.lift (pullback.fst _ _ ≫ rCircAtZero q_M) (pullback.snd _ _)
    (by
      rw [Category.assoc, rCircAtZero_comp, ← Category.assoc (rCircToCCirc q_M),
        ← cCircMap_comp_proj π_M hπ_M]
      change pullback.fst _ _ ≫ (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C) ≫ rcutNerve = _
      rw [← Category.assoc, pullback.condition, Category.assoc]
      exact congrArg (_ ≫ ·)
        ((SSet.const_comp (deltaOpVertex n) rcutNerve).trans
          (congrArg SSet.const (ComposableArrows.ext₀ rfl))))

private noncomputable def sLMap {C_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_N : N_tens ⟶ lmNerve.{u}) (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) (n : ℕ) :
    strictFiber (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C) (deltaOpVertex n) ⟶
      strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌)) :=
  pullback.lift (pullback.fst _ _ ≫ mCircAtZero q_N) (pullback.snd _ _)
    (by
      rw [Category.assoc, mCircAtZero_comp, ← Category.assoc (mCircToCCirc q_N),
        ← cCircMap_comp_proj π_N hπ_N]
      change pullback.fst _ _ ≫ (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C) ≫ lcutNerve = _
      rw [← Category.assoc, pullback.condition, Category.assoc]
      exact congrArg (_ ≫ ·)
        ((SSet.const_comp (deltaOpVertex n) lcutNerve).trans
          (congrArg SSet.const (ComposableArrows.ext₀ rfl))))

private theorem categoricalEquivalences_rCircFiber {C_tens M_tens : SSet.{u}}
    [C_tens.Quasicategory] [M_tens.Quasicategory]
    {p_C : C_tens ⟶ assocNerve.{u}} (hp_C : IsOperadCocartesianFibration assocNerveProj p_C)
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsOperadCocartesianFibration rmNerveProj q_M)
    {π_M : pullback q_M inclAssocRM ⟶ C_tens} (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (hπ_M_tk : IsTrivialKanFibration π_M) (n : ℕ)
    {fM : strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌)) ⟶
      strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj)}
    (hfM : Ch04S08S04I002Helpers.IsEdgeTransport q_M (nerve.edgeMk (rcutModProj n)) fM)
    {fC : ∀ _ : Fin n, strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) ⟶
      strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1)))}
    (hfC : ∀ j, Ch04S08S04I002Helpers.IsEdgeTransport p_C (nerve.edgeMk (cutFactorProj n ⟨j⟩)) (fC j)) :
    categoricalEquivalences
      (lift (sRMap q_M π_M hπ_M n ≫ fM)
        (rFibMap q_M π_M hπ_M n ≫ cFibToCut p_C n ≫
          Limits.Pi.lift fun j : ULift.{u} (Fin n) ↦ fC j.down)) := by
  have hq_M' : HigherAlgebra.Operad.IsInfinityOperad (q_M ≫ rmNerveProj) :=
    isInfinityOperad_of_spec hq_M.2
  have : InnerFibration p_C :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge p_C).1 hp_C.1).1
  have : InnerFibration q_M :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge q_M).1 hq_M.1).1
  let M := strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj)
  let C := strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1)))
  let Cn := ∏ᶜ fun _ : ULift.{u} (Fin n) ↦ C
  have : M.Quasicategory := quasicategory_strictFiber _
  have : C.Quasicategory := quasicategory_strictFiber _
  have : Cn.Quasicategory := HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  have : (M ⊗ Cn).Quasicategory := quasicategory_of_innerFibration (snd M Cn)
  obtain ⟨hR_coc, -, -, -⟩ := rCircToCCircVia_properties hp_C.1 hq_M.1 hπ_M hπ_M_tk
  have : InnerFibration (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hR_coc).1
  let R_n := strictFiber (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C) (deltaOpVertex n)
  have : R_n.Quasicategory := quasicategory_strictFiber _
  let sR := sRMap q_M π_M hπ_M n
  let rFib := rFibMap q_M π_M hπ_M n
  let cProj := cFibToCut p_C n ≫ Limits.Pi.lift fun j : ULift.{u} (Fin n) ↦ fC j.down
  let Φ_R : R_n ⟶ M ⊗ Cn := lift (sR ≫ fM) (rFib ≫ cProj)
  change categoricalEquivalences Φ_R
  have hsR_tk : trivialKanFibrations sR := by
    let v0 := (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫ ι₀ ≫ rGammaNerve
    have hv0 : v0 = SSet.const (ComposableArrows.mk₀ (rcutObj ⦋n⦌)) := by
      dsimp only [v0]
      have hι0 : (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫ ι₀ =
          SSet.const (deltaOpVertex n) ≫ lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex0) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [ι₀]
        · simp only [ι₀, Category.assoc, lift_snd, SSet.comp_const]; rfl
      rw [← Category.assoc, hι0, Category.assoc, rGammaNerve_at_zero, SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    let eR : R_n ≅ strictFiber (cocartesianArrows.base q_M rGammaNerve) (deltaOpVertex n) :=
      { hom := pullback.lift (pullback.fst _ _ ≫ (rCircIsoCocartesianArrows hq_M.1).hom)
          (pullback.snd _ _)
          (by
            rw [Category.assoc, rCircIsoCocartesianArrows_base hq_M.1, ← cCircMap_comp_proj π_M hπ_M]
            exact pullback.condition)
        inv := pullback.lift (pullback.fst _ _ ≫ (rCircIsoCocartesianArrows hq_M.1).inv)
          (pullback.snd _ _)
          (by
            have hbase : (rCircIsoCocartesianArrows hq_M.1).inv ≫
                rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C =
                cocartesianArrows.base q_M rGammaNerve := by
              rw [Iso.inv_comp_eq, rCircToCCircVia, Category.assoc, cCircMap_comp_proj,
                rCircIsoCocartesianArrows_base hq_M.1]
            rw [Category.assoc, hbase, pullback.condition])
        hom_inv_id := pullback.hom_ext (by simp [Category.assoc]) (by simp)
        inv_hom_id := pullback.hom_ext (by simp [Category.assoc]) (by simp) }
    let eSrc : strictFiber (pullback.snd q_M (ι₀ ≫ rGammaNerve)) (deltaOpVertex n) ≅
        strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌)) :=
      pullbackLeftPullbackSndIso q_M (ι₀ ≫ rGammaNerve) (SSet.const (deltaOpVertex n)) ≪≫
        pullbackSndEqIso q_M hv0
    let sR' : strictFiber (cocartesianArrows.base q_M rGammaNerve) (deltaOpVertex n) ⟶
        strictFiber (pullback.snd q_M (ι₀ ≫ rGammaNerve)) (deltaOpVertex n) :=
      pullback.lift (pullback.fst _ _ ≫ cocartesianArrows.source q_M rGammaNerve) (pullback.snd _ _)
        (by rw [Category.assoc, cocartesianArrows.source_snd, pullback.condition])
    have hsR'_pb : IsPullback sR' (pullback.fst _ _) (pullback.fst _ _)
        (cocartesianArrows.source q_M rGammaNerve) := by
      refine ⟨⟨by dsimp only [sR']; rw [pullback.lift_fst]⟩, ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ pullback.lift s.snd (s.fst ≫ pullback.snd _ _)
          (by rw [← cocartesianArrows.source_snd (q := q_M) (H := rGammaNerve),
                ← Category.assoc, ← s.condition, Category.assoc, pullback.condition,
                ← Category.assoc]))
        (fun s ↦ pullback.hom_ext
          (by dsimp only [sR']; rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, ← s.condition])
          (by dsimp only [sR']; rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]))
        (fun s ↦ by simp)
        (fun s m hm₁ hm₂ ↦ pullback.hom_ext (by simpa using hm₂)
          (by simpa only [sR', Category.assoc, pullback.lift_snd] using
            congrArg (· ≫ pullback.snd _ _) hm₁))⟩⟩
    have hsR'_tk : trivialKanFibrations sR' :=
      trivialKanFibrations.of_isPullback hsR'_pb.flip
        (cocartesianArrows.trivialKanFibrations_source hq_M.1)
    have hsR_fac : sR = eR.hom ≫ sR' ≫ eSrc.hom := by
      apply pullback.hom_ext
      · simp only [sR, sRMap, eR, sR', eSrc, Iso.trans_hom, Category.assoc,
          pullbackSndEqIso_hom_fst, pullbackLeftPullbackSndIso_hom_fst,
          pullback.lift_fst, pullback.lift_fst_assoc]
        rw [cocartesianArrows.source_fst, rCircIsoCocartesianArrows_atZero hq_M.1]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have : IsIso eR.hom := Iso.isIso_hom eR
    have : IsIso eSrc.hom := Iso.isIso_hom eSrc
    rw [hsR_fac]
    exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso eR.hom)
      (trivialKanFibrations.comp_mem _ _ hsR'_tk (trivialKanFibrations.of_isIso eSrc.hom))
  obtain ⟨σR, hσR⟩ := exists_section_of_trivialKanFibrations hsR_tk
  have hsR_eq : categoricalEquivalences sR := by
    have h := hsR_tk
    rw [trivialKanFibrations_eq_rlp_monomorphisms,
      ← categoricalFibrations_inf_categoricalEquivalences] at h
    exact h.2
  have hσR_eq : categoricalEquivalences σR :=
    SSet.categoricalEquivalences.of_postcomp σR sR hsR_eq (hσR.symm ▸ categoricalEquivalences.id_mem _)
  have hσR_sR : σR ≫ sR = 𝟙 _ := hσR
  let tR : R_n ⟶ strictFiber q_M
      (ComposableArrows.mk₀ (RMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj n)))) :=
    pullback.lift (pullback.fst _ _ ≫ (rCircIsoCocartesianArrows hq_M.1).hom ≫
        cocartesianArrows.target q_M rGammaNerve ≫ pullback.fst q_M _)
      (pullback.snd _ _)
      (by
        rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition,
          ← Category.assoc (cocartesianArrows.target _ _), cocartesianArrows.target_snd,
          ← Category.assoc (rCircIsoCocartesianArrows hq_M.1).hom,
          rCircIsoCocartesianArrows_base hq_M.1, ← cCircMap_comp_proj π_M hπ_M]
        change pullback.fst _ _ ≫ (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C) ≫
          ι₁ ≫ rGammaNerve = _
        rw [← Category.assoc, pullback.condition, Category.assoc]
        have hι1 : (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫
            ι₁ ≫ rGammaNerve =
            SSet.const (ComposableArrows.mk₀ (RMOperators.ofAssoc.obj
              (AssocOperators.of (FinitePointed.obj n)))) := by
          have h1 : (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫ ι₁ =
              SSet.const (deltaOpVertex n) ≫ lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex1) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [ι₁]
            · simp only [ι₁, Category.assoc, lift_snd, SSet.comp_const]; rfl
          rw [← Category.assoc, h1, Category.assoc, rGammaNerve_at_one, SSet.const_comp]
          exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
        rw [hι1])
  have htR_piM : tR ≫ piMFiber π_M hπ_M n = rFib ≫ cFibToCut p_C n := by
    apply pullback.hom_ext
    · have hvM : (SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) :
          (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}) ≫ inclAssocRM =
          SSet.const (ComposableArrows.mk₀ (RMOperators.ofAssoc.obj
            (AssocOperators.of (FinitePointed.obj n)))) :=
        (SSet.const_comp _ inclAssocRM).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
      have hl : (tR ≫ piMFiber π_M hπ_M n) ≫ pullback.fst p_C _ =
          (tR ≫ pullback.lift (pullback.fst q_M _)
            (pullback.snd q_M _ ≫ SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))))
            (by rw [pullback.condition, Category.assoc, hvM])) ≫ π_M := by
        dsimp only [piMFiber]; rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      have hr : (rFib ≫ cFibToCut p_C n) ≫ pullback.fst p_C _ =
          (pullback.fst _ _ ≫ rCircToCCirc q_M ≫ pullback.fst _ _) ≫ π_M := by
        simp only [rFib, rFibMap, cFibToCut, rCircToCCircVia, cCircMap, Category.assoc,
          pullback.lift_fst, pullback.lift_fst_assoc]
      rw [hl, hr]
      congr 1
      apply pullback.hom_ext
      · simp only [tR, Category.assoc, pullback.lift_fst, rCircToCCirc, rCircAmbientToBase]
        have htarget : (rCircIsoCocartesianArrows hq_M.1).hom ≫
            cocartesianArrows.target q_M rGammaNerve ≫ pullback.fst q_M (ι₁ ≫ rGammaNerve) =
            (rCircSubcomplex q_M).ι ≫ rCircAmbientToBase q_M ≫
              pullback.fst q_M (cutNerve ≫ inclAssocRM) := by
          rw [cocartesianArrows.target_fst, rCircAmbientToBase, pullback.lift_fst]
          refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
          cases m with | op l =>
          change (ι₁ ≫ cocartesianArrows.arrow q_M rGammaNerve).app (op l)
              (SSet.yonedaEquiv (rCircLiftSimplex hq_M.1 y)) =
            SSet.yonedaEquiv (lift (𝟙 _) (SSet.const deltaOneVertex1) ≫ y.1.hom)
          rw [← SSet.yonedaEquiv_comp]
          congr 1
          rw [← Category.assoc, ← ι₁_comp, Category.assoc, rCircLiftSimplex_arrow]
          rfl
        rw [htarget]
        simp [rCircAmbientToBase]
      · simp only [tR, Category.assoc, pullback.lift_snd, rCircToCCirc]
        have hproj : pullback.fst (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C)
              (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫
            (rCircSubcomplex q_M).ι ≫
            rCircAmbientToBase q_M ≫ pullback.snd q_M (cutNerve ≫ inclAssocRM) =
            pullback.snd (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C)
              (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫
            (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) := by
          have := pullback.condition (f := rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C)
            (g := (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}))
          simpa only [rCircToCCircVia, rCircToCCirc, cCircMap, cCircProj, Category.assoc,
            pullback.lift_snd] using this
        have hv_cut : (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫
            cutNerve = SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) :=
          (SSet.const_comp (deltaOpVertex n) cutNerve).trans
            (congrArg SSet.const (ComposableArrows.ext₀ rfl))
        calc pullback.snd (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C)
              (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫
              SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n)))
            = pullback.snd _ _ ≫
                (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫ cutNerve :=
              congrArg (_ ≫ ·) hv_cut.symm
          _ = (pullback.snd _ _ ≫ SSet.const (deltaOpVertex n)) ≫ cutNerve :=
              (Category.assoc _ _ _).symm
          _ = (pullback.fst _ _ ≫ (rCircSubcomplex q_M).ι ≫ rCircAmbientToBase q_M ≫
                pullback.snd q_M (cutNerve ≫ inclAssocRM)) ≫ cutNerve :=
              congrArg (· ≫ cutNerve) hproj.symm
          _ = _ := by simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let HR : strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌)) ⊗ (Δ[1] : SSet.{u}) ⟶ M_tens :=
    ((σR ≫ pullback.fst _ _ ≫ (rCircIsoCocartesianArrows hq_M.1).hom) ▷ (Δ[1] : SSet.{u})) ≫
      cocartesianArrows.arrow q_M rGammaNerve
  have hR_trans : HigherAlgebra.Quasicategory.IsEdgeTransport q_M
      (nerve.edgeMk (rGammaComponent ⦋n⦌)) (σR ≫ tR) HR := by
    refine ⟨?_, ?_, ?_, fun c ↦ ?_⟩
    · change ι₀ ≫
        ((σR ≫ pullback.fst _ _ ≫ (rCircIsoCocartesianArrows hq_M.1).hom) ▷ (Δ[1] : SSet.{u})) ≫
        cocartesianArrows.arrow q_M rGammaNerve = pullback.fst q_M (SSet.const (ComposableArrows.mk₀ _))
      rw [← Category.assoc ι₀, ι₀_comp, Category.assoc, Category.assoc, Category.assoc,
        rCircIsoCocartesianArrows_atZero hq_M.1,
        ← show sR ≫ pullback.fst q_M _ = _ from pullback.lift_fst _ _ _,
        ← Category.assoc, hσR_sR, Category.id_comp]
    · change ι₁ ≫
        ((σR ≫ pullback.fst _ _ ≫ (rCircIsoCocartesianArrows hq_M.1).hom) ▷ (Δ[1] : SSet.{u})) ≫
        cocartesianArrows.arrow q_M rGammaNerve =
        (σR ≫ tR) ≫ pullback.fst q_M (SSet.const (ComposableArrows.mk₀ _))
      rw [← Category.assoc ι₁, ι₁_comp, Category.assoc, Category.assoc, Category.assoc,
        ← cocartesianArrows.target_fst q_M rGammaNerve,
        ← show tR ≫ pullback.fst q_M _ = _ from pullback.lift_fst _ _ _,
        ← Category.assoc]
    · change (((σR ≫ pullback.fst _ _ ≫ (rCircIsoCocartesianArrows hq_M.1).hom) ▷ (Δ[1] : SSet.{u})) ≫
        cocartesianArrows.arrow q_M rGammaNerve) ≫ q_M =
        snd (strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌))) _ ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk (rGammaComponent ⦋n⦌)).edge
      rw [Category.assoc, cocartesianArrows.arrow_comp, ← Category.assoc,
        ← MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc,
        rCircIsoCocartesianArrows_base hq_M.1, ← cCircMap_comp_proj π_M hπ_M]
      have hbase : σR ≫ pullback.fst _ _ ≫ rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C =
          SSet.const (deltaOpVertex n) := by
        rw [pullback.condition, ← Category.assoc, SSet.comp_const]
      rw [show σR ≫ pullback.fst _ _ ≫ rCircToCCirc q_M ≫ cCircMap π_M hπ_M ≫ cCircProj p_C =
          SSet.const (deltaOpVertex n) from hbase]
      have hfac : ((SSet.const (deltaOpVertex n) :
            strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌)) ⟶ deltaOpNerve.{u}) ▷
            (Δ[1] : SSet.{u})) =
          snd _ _ ≫ lift (SSet.const (deltaOpVertex n)) (𝟙 (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.comp_const]
        · simp
      rw [hfac, Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
      match i, hi with
      | 0, _ =>
        change rcutFunctor.map (𝟙 (AsSmall.up.obj (op ⦋n⦌))) ≫ rGammaComponent ⦋n⦌ =
          eqToHom rfl ≫ rGammaComponent ⦋n⦌ ≫ eqToHom rfl
        exact ((congrArg (· ≫ rGammaComponent ⦋n⦌) (rcutFunctor.map_id _)).trans
          (Category.id_comp _)).trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
    · let c' : (strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌))) _⦋0⦌ := c
      change IsCocartesianEdge q_M (lift (SSet.const c') (𝟙 _) ≫
        ((σR ≫ pullback.fst _ _ ≫ (rCircIsoCocartesianArrows hq_M.1).hom) ▷ (Δ[1] : SSet.{u})) ≫
        cocartesianArrows.arrow q_M rGammaNerve)
      rw [← Category.assoc (lift _ _), CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact cocartesianArrows.isCocartesianEdge_arrow q_M rGammaNerve _
  choose gM_j hgM_j using fun j : ULift.{u} (Fin n) ↦
    exists_isEdgeTransport hq_M.1
      (nerve.edgeMk (RMOperators.ofAssoc.map (cutFactorProj n j)))
  choose compH hcompH using fun j : ULift.{u} (Fin n) ↦
    hR_trans.exists_comp
      ((nerve.nonempty_compStruct_iff (rGammaComponent ⦋n⦌)
        (RMOperators.ofAssoc.map (cutFactorProj n j)) _).2 rfl).some
      (hgM_j j).choose_spec
  let rcutColors : ULift.{u} (Fin (n + 1)) → ModuleColor.{u} :=
    fun i ↦ if i.down.1 = 0 then .mod else .alg
  let rcutTargets : ULift.{u} (Fin (n + 1)) → RMOperators.{u} :=
    fun i ↦ ⟨FinitePointed.obj 1, fun _ ↦ rcutColors i⟩
  have hrcutT_mod (i : ULift.{u} (Fin (n + 1))) (h0 : i.down.1 = 0) :
      RMOperators.modObj = rcutTargets i :=
    Sigma.ext rfl (heq_of_eq (funext fun _ ↦ by dsimp [rcutTargets, rcutColors]; rw [ite_eq_left h0]))
  have hrcutT_alg (i : ULift.{u} (Fin (n + 1))) (h0 : i.down.1 ≠ 0) :
      RMOperators.algObj = rcutTargets i :=
    Sigma.ext rfl (heq_of_eq (funext fun _ ↦ by dsimp [rcutTargets, rcutColors]; rw [ite_eq_right h0]))
  let rcutEdges : ∀ i : ULift.{u} (Fin (n + 1)), rcutObj ⦋n⦌ ⟶ rcutTargets i := fun i ↦
    if h0 : i.down.1 = 0 then
      rcutModProj n ≫ eqToHom (hrcutT_mod i h0)
    else
      (rGammaComponent ⦋n⦌ ≫ RMOperators.ofAssoc.map (cutFactorProj n ⟨⟨i.down.1 - 1, by omega⟩⟩)) ≫
        eqToHom (hrcutT_alg i h0)
  have hrcut_ds : IsDirectSum rmNerveProj.{u} (fun i ↦ ComposableArrows.mk₀ (rcutTargets i))
      (ComposableArrows.mk₀ (rcutObj ⦋n⦌)) (fun i ↦ nerve.edgeMk (rcutEdges i)) := by
    have hproj_eqToHom : ∀ {A B : RMOperators.{u}} (h : A = B),
        RMOperators.projection.map (eqToHom h) = eqToHom (congrArg Sigma.fst h) := by
      rintro A _ rfl; rfl
    refine isDirectSum_rmNerveProj (A := rcutObj ⦋n⦌) (c := rcutColors) rcutEdges fun i ↦ ?_
    dsimp only [rcutEdges]
    by_cases h0 : i.down.1 = 0
    · rw [dite_eq_left h0]
      have hi : i = ⟨0⟩ := ULift.ext (Fin.ext h0)
      subst hi
      change RMOperators.projection.map (rcutModProj n) ≫
        RMOperators.projection.map (eqToHom (hrcutT_mod ⟨0⟩ h0)) = _
      rw [hproj_eqToHom, eqToHom_refl]
      exact Category.comp_id _
    · rw [dite_eq_right h0]
      change RMOperators.projection.map (rGammaComponent ⦋n⦌ ≫ _) ≫
        RMOperators.projection.map (eqToHom (hrcutT_alg i h0)) = _
      rw [hproj_eqToHom, eqToHom_refl]
      change (RMOperators.projection.map (rGammaComponent ⦋n⦌ ≫ _) ≫ 𝟙 _) = _
      rw [Category.comp_id]
      apply Pointed.Hom.ext; funext x
      cases x with
      | none => rfl
      | some a =>
        have hi_lt : i.down.1 < n + 1 := i.down.2
        have ha_lt : a.down.1 < n + 1 := a.down.2
        have hi_sub : i.down.1 - 1 < n := by omega
        change (ρFin (FinitePointed.obj n) ⟨⟨i.down.1 - 1, hi_sub⟩⟩).toFun
            ((rGammaComponentFun ⦋n⦌).toFun (some a)) =
          (ρFin (FinitePointed.obj (n + 1)) i).toFun (some a)
        dsimp only [rGammaComponentFun, ρFin]
        by_cases ha : a.down.1 = 0
        · have hne : a ≠ i := fun h ↦ h0 (h ▸ ha)
          rw [dite_eq_left ha]
          exact (ite_eq_right (fun h ↦ by cases h)).trans
            (ite_eq_right (fun h ↦ absurd (Option.some.inj h) hne)).symm
        · have ha_sub : a.down.1 - 1 < n := by omega
          rw [dite_eq_right ha]
          have hiff : (⟨⟨a.down.1 - 1, ha_sub⟩⟩ : ULift.{u} (Fin n)) = ⟨⟨i.down.1 - 1, hi_sub⟩⟩ ↔ a = i := by
            constructor
            · intro h; exact ULift.ext (Fin.ext (by
                have := congrArg (fun z : ULift.{u} (Fin n) ↦ z.down.1) h; dsimp at this; omega))
            · intro h; subst h; rfl
          by_cases h2 : some a = some i
          · have h1 : some (⟨⟨a.down.1 - 1, ha_sub⟩⟩ : ULift.{u} (Fin n)) =
                some ⟨⟨i.down.1 - 1, hi_sub⟩⟩ :=
              congrArg some (hiff.2 (Option.some.inj h2))
            exact (ite_eq_left h1).trans (ite_eq_left h2).symm
          · have h1 : ¬ (some (⟨⟨a.down.1 - 1, ha_sub⟩⟩ : ULift.{u} (Fin n)) =
                some ⟨⟨i.down.1 - 1, hi_sub⟩⟩) :=
              fun h ↦ h2 (congrArg some (hiff.1 (Option.some.inj h)))
            exact (ite_eq_right h1).trans (ite_eq_right h2).symm
  let rcutTrans : ∀ i : ULift.{u} (Fin (n + 1)),
      strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌)) ⟶
        strictFiber q_M (ComposableArrows.mk₀ (rcutTargets i)) := fun i ↦
    if h0 : i.down.1 = 0 then
      fM ≫ eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X)) (hrcutT_mod i h0))
    else
      (σR ≫ tR ≫ gM_j ⟨⟨i.down.1 - 1, by omega⟩⟩) ≫
        eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X)) (hrcutT_alg i h0))
  have hrcutTrans : ∀ i, ∃ H, HigherAlgebra.Quasicategory.IsEdgeTransport q_M
      (nerve.edgeMk (rcutEdges i)) (rcutTrans i) H := fun i ↦ by
    dsimp only [rcutEdges, rcutTrans]
    by_cases h0 : i.down.1 = 0
    · rw [dite_eq_left h0, dite_eq_left h0]
      have hcast : ∀ (T : RMOperators.{u}) (hT : RMOperators.modObj = T),
          ∃ H, HigherAlgebra.Quasicategory.IsEdgeTransport q_M
            (nerve.edgeMk (rcutModProj n ≫ eqToHom hT))
            (fM ≫ eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X)) hT)) H := by
        rintro _ rfl
        simp only [eqToHom_refl, Category.comp_id]
        exact (isEdgeTransport_iff_spec _ _).1 hfM
      exact hcast (rcutTargets i) (hrcutT_mod i h0)
    · rw [dite_eq_right h0, dite_eq_right h0]
      have hj : i.down.1 - 1 < n := by omega
      let j : ULift.{u} (Fin n) := ⟨⟨i.down.1 - 1, hj⟩⟩
      have hcast : ∀ (T : RMOperators.{u}) (hT : RMOperators.algObj = T),
          ∃ H, HigherAlgebra.Quasicategory.IsEdgeTransport q_M
            (nerve.edgeMk ((rGammaComponent ⦋n⦌ ≫
              RMOperators.ofAssoc.map (cutFactorProj n j)) ≫ eqToHom hT))
            ((σR ≫ tR ≫ gM_j j) ≫
              eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X)) hT)) H := by
        rintro _ rfl
        have h1 : (rGammaComponent ⦋n⦌ ≫ RMOperators.ofAssoc.map (cutFactorProj n j)) ≫
            eqToHom rfl = rGammaComponent ⦋n⦌ ≫ RMOperators.ofAssoc.map (cutFactorProj n j) :=
          Category.comp_id _
        have h2 : (σR ≫ tR ≫ gM_j j) ≫
            eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X)) rfl) =
            (σR ≫ tR) ≫ gM_j j :=
          (Category.comp_id _).trans (Category.assoc _ _ _).symm
        exact ⟨compH j, h1.symm ▸ h2.symm ▸ hcompH j⟩
      exact hcast (rcutTargets i) (hrcutT_alg i h0)
  have hlift_eq : categoricalEquivalences (Limits.Pi.lift rcutTrans) :=
    isInfinityOperad_rmNerveProj.categoricalEquivalences_lift hq_M.1 hq_M' hrcut_ds hrcutTrans
  have hpiM1_eq : categoricalEquivalences (piMFiber π_M hπ_M 1) := by
    have h := trivialKanFibrations_piMFiber hπ_M hπ_M_tk 1
    rw [trivialKanFibrations_eq_rlp_monomorphisms,
      ← categoricalFibrations_inf_categoricalEquivalences] at h
    exact h.2
  let targetMap : (∏ᶜ fun i : ULift.{u} (Fin (n + 1)) ↦
      strictFiber q_M (ComposableArrows.mk₀ (rcutTargets i))) ⟶ M ⊗ Cn :=
    lift (Limits.Pi.π _ ⟨0⟩ ≫
        eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X))
          (hrcutT_mod ⟨0⟩ rfl).symm))
      (Limits.Pi.lift fun j : ULift.{u} (Fin n) ↦
        Limits.Pi.π _ ⟨⟨j.down.1 + 1, by omega⟩⟩ ≫
          eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X))
            (hrcutT_alg ⟨⟨j.down.1 + 1, by omega⟩⟩ (Nat.succ_ne_zero _)).symm) ≫
          piMFiber π_M hπ_M 1)
  have htargetMap_eq : categoricalEquivalences targetMap := by
    let targetFactors : ULift.{u} (Fin (n + 1)) → SSet.{u} :=
      fun i ↦ if i.down.1 = 0 then M else C
    let pm : (∏ᶜ fun i : ULift.{u} (Fin (n + 1)) ↦
        strictFiber q_M (ComposableArrows.mk₀ (rcutTargets i))) ⟶ ∏ᶜ targetFactors :=
      Limits.Pi.map fun i ↦
        if h0 : i.down.1 = 0 then
          eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X)) (hrcutT_mod i h0).symm) ≫
            eqToHom (by dsimp only [targetFactors, M]; rw [ite_eq_left h0])
        else
          eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X)) (hrcutT_alg i h0).symm) ≫
            piMFiber π_M hπ_M 1 ≫ eqToHom (by dsimp only [targetFactors, C]; rw [ite_eq_right h0])
    have hpm_eq : categoricalEquivalences pm := by
      have : ∀ i, (strictFiber q_M (ComposableArrows.mk₀ (rcutTargets i))).Quasicategory :=
        fun _ ↦ quasicategory_strictFiber _
      have : ∀ i, (targetFactors i).Quasicategory := fun i ↦ by
        dsimp [targetFactors]; split_ifs <;> infer_instance
      refine categoricalEquivalences_piMap fun i ↦ ?_
      split_ifs with h0
      · exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
          (categoricalEquivalences.of_isIso _)
      · exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
          (categoricalEquivalences.comp_mem _ _ hpiM1_eq (categoricalEquivalences.of_isIso _))
    let eIso : (∏ᶜ targetFactors) ≅ M ⊗ Cn :=
      { hom := lift (Limits.Pi.π targetFactors ⟨0⟩ ≫ eqToHom (by dsimp only [targetFactors]; rfl))
          (Limits.Pi.lift fun j : ULift.{u} (Fin n) ↦
            Limits.Pi.π targetFactors ⟨⟨j.down.1 + 1, by omega⟩⟩ ≫
              eqToHom (by dsimp only [targetFactors]; rw [ite_eq_right (Nat.succ_ne_zero _)]))
        inv := Limits.Pi.lift fun i ↦
          if h0 : i.down.1 = 0 then
            fst M Cn ≫ eqToHom (by dsimp only [targetFactors]; rw [ite_eq_left h0])
          else
            snd M Cn ≫ Limits.Pi.π (fun _ : ULift.{u} (Fin n) ↦ C) ⟨⟨i.down.1 - 1, by omega⟩⟩ ≫
              eqToHom (by dsimp only [targetFactors]; rw [ite_eq_right h0])
        hom_inv_id := Limits.Pi.hom_ext _ _ fun i ↦ by
          simp only [Category.assoc, Category.id_comp, Limits.Pi.lift_comp_π]
          by_cases h0 : i.down.1 = 0
          · rw [dite_eq_left h0]
            have hi : i = ⟨0⟩ := ULift.ext (Fin.ext h0); subst hi
            rw [← Category.assoc (lift _ _), CartesianMonoidalCategory.lift_fst, Category.assoc,
              eqToHom_trans, eqToHom_refl, Category.comp_id]
          · rw [dite_eq_right h0]
            have hi_eq : (i.down.1 - 1) + 1 = i.down.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
            have hi_lt' : (i.down.1 - 1) + 1 < n + 1 := hi_eq.symm ▸ i.down.2
            have hi : (⟨⟨(i.down.1 - 1) + 1, hi_lt'⟩⟩ : ULift.{u} (Fin (n + 1))) = i :=
              ULift.ext (Fin.ext hi_eq)
            have hcancel : ∀ (a b : ULift.{u} (Fin (n + 1))) (hab : a = b)
                (h1 : targetFactors a = C) (h2 : C = targetFactors b),
                (Limits.Pi.π targetFactors a ≫ eqToHom h1) ≫ eqToHom h2 =
                  Limits.Pi.π targetFactors b := by
              rintro a _ rfl h1 h2; simp
            rw [← Category.assoc (lift _ _), CartesianMonoidalCategory.lift_snd,
              Limits.Pi.lift_comp_π_assoc]
            exact hcancel ⟨⟨(i.down.1 - 1) + 1, hi_lt'⟩⟩ i hi _ _
        inv_hom_id := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
              Limits.Pi.lift_comp_π]
            have h0 : ((⟨0⟩ : ULift.{u} (Fin (n + 1))).down.1 = 0) := rfl
            rw [dite_eq_left h0, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
              Category.id_comp]
          · apply Limits.Pi.hom_ext; intro j
            have h1 : (j.down.1 + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
            have hidx : (⟨⟨j.down.1 + 1 - 1, by omega⟩⟩ : ULift.{u} (Fin n)) = j :=
              ULift.ext (Fin.ext (Nat.add_sub_cancel _ 1))
            rw [Category.assoc, Category.assoc, ← Category.assoc (lift _ _),
              CartesianMonoidalCategory.lift_snd, Limits.Pi.lift_comp_π, ← Category.assoc,
              Limits.Pi.lift_comp_π, dite_eq_right h1, hidx, Category.assoc, Category.assoc,
              eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp] }
    have hfac : targetMap = pm ≫ eIso.hom := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [targetMap, eIso]
        rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
          ← Category.assoc, Limits.Pi.map_π]
        have h0 : ((⟨0⟩ : ULift.{u} (Fin (n + 1))).down.1 = 0) := rfl
        rw [dite_eq_left h0, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id]
      · apply Limits.Pi.hom_ext; intro j
        have h1 : (j.down.1 + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
        calc (targetMap ≫ snd M Cn) ≫ Limits.Pi.π _ j
            = Limits.Pi.π _ ⟨⟨j.down.1 + 1, by omega⟩⟩ ≫
                eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X))
                  (hrcutT_alg ⟨⟨j.down.1 + 1, by omega⟩⟩ h1).symm) ≫
                piMFiber π_M hπ_M 1 := by
              dsimp only [targetMap]
              rw [CartesianMonoidalCategory.lift_snd, Limits.Pi.lift_comp_π]
              rfl
          _ = pm ≫ Limits.Pi.π targetFactors ⟨⟨j.down.1 + 1, by omega⟩⟩ ≫
                eqToHom (by dsimp only [targetFactors]; exact ite_eq_right h1) := by
              rw [← Category.assoc pm, Limits.Pi.map_π, dite_eq_right h1]
              have hC : C = targetFactors ⟨⟨j.down.1 + 1, by omega⟩⟩ := by
                dsimp only [targetFactors]; exact (ite_eq_right h1).symm
              have heq : eqToHom hC ≫ eqToHom hC.symm = 𝟙 C := by
                rw [eqToHom_trans, eqToHom_refl]
              exact congrArg (Limits.Pi.π _ _ ≫ eqToHom _ ≫ ·)
                ((Category.comp_id _).symm.trans ((congrArg (piMFiber π_M hπ_M 1 ≫ ·) heq.symm).trans
                  (Category.assoc _ _ _).symm))
          _ = ((pm ≫ eIso.hom) ≫ snd M Cn) ≫ Limits.Pi.π _ j := by
              dsimp only [eIso]
              rw [Category.assoc, Category.assoc, ← Category.assoc (lift _ _),
                CartesianMonoidalCategory.lift_snd, Limits.Pi.lift_comp_π]
    have : IsIso eIso.hom := Iso.isIso_hom eIso
    rw [hfac]
    exact categoricalEquivalences.comp_mem _ _ hpm_eq (categoricalEquivalences.of_isIso _)
  have hcomp_hom : AreHomotopic (Limits.Pi.lift rcutTrans ≫ targetMap) (σR ≫ Φ_R) := by
    have : (strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌))).Quasicategory :=
      quasicategory_strictFiber _
    have hM_hom : AreHomotopic (Limits.Pi.lift rcutTrans ≫ targetMap ≫ fst M Cn)
        (σR ≫ Φ_R ≫ fst M Cn) := by
      have hl : Limits.Pi.lift rcutTrans ≫ targetMap ≫ fst M Cn = fM := by
        dsimp only [targetMap]
        rw [CartesianMonoidalCategory.lift_fst, ← Category.assoc, Limits.Pi.lift_comp_π]
        have h0 : ((⟨0⟩ : ULift.{u} (Fin (n + 1))).down.1 = 0) := rfl
        dsimp only [rcutTrans]
        rw [dite_eq_left h0, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      have hr : σR ≫ Φ_R ≫ fst M Cn = fM := by
        dsimp only [Φ_R]
        rw [CartesianMonoidalCategory.lift_fst, ← Category.assoc, hσR_sR, Category.id_comp]
      rw [hl, hr]
      exact AreHomotopic.refl _
    have hCn_hom : AreHomotopic (Limits.Pi.lift rcutTrans ≫ targetMap ≫ snd M Cn)
        (σR ≫ Φ_R ≫ snd M Cn) := by
      have hl : Limits.Pi.lift rcutTrans ≫ targetMap ≫ snd M Cn =
          Limits.Pi.lift fun j : ULift.{u} (Fin n) ↦
            σR ≫ tR ≫ gM_j j ≫ piMFiber π_M hπ_M 1 := by
        apply Limits.Pi.hom_ext; intro j
        have h1 : (j.down.1 + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
        have hidx : (⟨⟨j.down.1 + 1 - 1, by omega⟩⟩ : ULift.{u} (Fin n)) = j :=
          ULift.ext (Fin.ext (Nat.add_sub_cancel _ 1))
        have hcancel : eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X))
              (hrcutT_alg ⟨⟨j.down.1 + 1, by omega⟩⟩ h1)) ≫
            eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X))
              (hrcutT_alg ⟨⟨j.down.1 + 1, by omega⟩⟩ h1).symm) =
            𝟙 (strictFiber q_M (ComposableArrows.mk₀ RMOperators.algObj)) := by
          rw [eqToHom_trans, eqToHom_refl]
        calc (Limits.Pi.lift rcutTrans ≫ targetMap ≫ snd M Cn) ≫ Limits.Pi.π _ j
            = Limits.Pi.lift rcutTrans ≫ Limits.Pi.π _ ⟨⟨j.down.1 + 1, by omega⟩⟩ ≫
                eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X))
                  (hrcutT_alg ⟨⟨j.down.1 + 1, by omega⟩⟩ h1).symm) ≫
                piMFiber π_M hπ_M 1 := by
              dsimp only [targetMap]
              rw [Category.assoc, Category.assoc, ← Category.assoc (lift _ _),
                CartesianMonoidalCategory.lift_snd, Limits.Pi.lift_comp_π]
          _ = rcutTrans ⟨⟨j.down.1 + 1, by omega⟩⟩ ≫
                eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X))
                  (hrcutT_alg ⟨⟨j.down.1 + 1, by omega⟩⟩ h1).symm) ≫
                piMFiber π_M hπ_M 1 := by
              rw [← Category.assoc, Limits.Pi.lift_comp_π]
          _ = (σR ≫ tR ≫ gM_j j) ≫
                (eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X))
                  (hrcutT_alg ⟨⟨j.down.1 + 1, by omega⟩⟩ h1)) ≫
                eqToHom (congrArg (fun X ↦ strictFiber q_M (ComposableArrows.mk₀ X))
                  (hrcutT_alg ⟨⟨j.down.1 + 1, by omega⟩⟩ h1).symm)) ≫
                piMFiber π_M hπ_M 1 := by
              dsimp only [rcutTrans]; rw [dite_eq_right h1, hidx]
              exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
          _ = σR ≫ tR ≫ gM_j j ≫ piMFiber π_M hπ_M 1 :=
              (congrArg ((σR ≫ tR ≫ gM_j j) ≫ ·)
                ((congrArg (· ≫ piMFiber π_M hπ_M 1) hcancel).trans (Category.id_comp _))).trans
                ((Category.assoc _ _ _).trans (congrArg (σR ≫ ·) (Category.assoc _ _ _)))
          _ = _ := (Limits.Pi.lift_comp_π (fun j ↦ σR ≫ tR ≫ gM_j j ≫ piMFiber π_M hπ_M 1) j).symm
      have hr : σR ≫ Φ_R ≫ snd M Cn =
          Limits.Pi.lift fun j : ULift.{u} (Fin n) ↦
            σR ≫ tR ≫ piMFiber π_M hπ_M n ≫ fC j.down := by
        apply Limits.Pi.hom_ext; intro j
        dsimp only [Φ_R, cProj]
        rw [CartesianMonoidalCategory.lift_snd, Limits.Pi.lift_comp_π, Category.assoc,
          Category.assoc, Category.assoc, Limits.Pi.lift_comp_π, ← Category.assoc rFib,
          ← htR_piM, Category.assoc]
      rw [hl, hr]
      exact areHomotopic_piLift' fun j ↦
        (areHomotopic_piMFiber_transport hp_C.1 hq_M.1 hπ_M hπ_M_tk (cutFactorProj n j)
          (hgM_j j).choose_spec ((isEdgeTransport_iff_spec _ _).1 (hfC j.down)).choose_spec).comp_left
          (σR ≫ tR)
    have := HigherToposTheory.coherentIso_kanComplex.{u}
    have hprod {Y : SSet.{u}} [Y.Quasicategory]
        (f g : strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌)) ⟶ Y) :=
      HigherToposTheory.areHomotopic_iff_exists_contractibleKanCylinder_hom
        HigherToposTheory.coherentIso_isWeaklyContractible HigherToposTheory.coherentIso_x₀_ne_x₁ f g
    obtain ⟨H1, h10, h11⟩ := (hprod _ _).1 hM_hom
    obtain ⟨H2, h20, h21⟩ := (hprod _ _).1 hCn_hom
    refine (hprod _ _).2 ⟨lift H1 H2, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext <;> simp [h10, h20, Category.assoc]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [h11, h21, Category.assoc]
  have hσRΦ_eq : categoricalEquivalences (σR ≫ Φ_R) :=
    have : (strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌))).Quasicategory :=
      quasicategory_strictFiber _
    categoricalEquivalences_of_areHomotopic' hcomp_hom
      (categoricalEquivalences.comp_mem _ _ hlift_eq htargetMap_eq)
  exact SSet.categoricalEquivalences.of_precomp σR Φ_R hσR_eq hσRΦ_eq

private theorem categoricalEquivalences_mCircFiber {C_tens N_tens : SSet.{u}}
    [C_tens.Quasicategory] [N_tens.Quasicategory]
    {p_C : C_tens ⟶ assocNerve.{u}} (hp_C : IsOperadCocartesianFibration assocNerveProj p_C)
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsOperadCocartesianFibration lmNerveProj q_N)
    {π_N : pullback q_N inclAssocLM ⟶ C_tens} (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM)
    (hπ_N_tk : IsTrivialKanFibration π_N) (n : ℕ)
    {fC : ∀ _ : Fin n, strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) ⟶
      strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1)))}
    (hfC : ∀ j, Ch04S08S04I002Helpers.IsEdgeTransport p_C (nerve.edgeMk (cutFactorProj n ⟨j⟩)) (fC j))
    {fN : strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌)) ⟶
      strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)}
    (hfN : Ch04S08S04I002Helpers.IsEdgeTransport q_N (nerve.edgeMk (lcutModProj n)) fN) :
    categoricalEquivalences
      (lift (lFibMap q_N π_N hπ_N n ≫ cFibToCut p_C n ≫
          Limits.Pi.lift fun j : ULift.{u} (Fin n) ↦ fC j.down)
        (sLMap q_N π_N hπ_N n ≫ fN)) := by
  have hq_N' : HigherAlgebra.Operad.IsInfinityOperad (q_N ≫ lmNerveProj) :=
    isInfinityOperad_of_spec hq_N.2
  have : InnerFibration p_C :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge p_C).1 hp_C.1).1
  have : InnerFibration q_N :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge q_N).1 hq_N.1).1
  let C := strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1)))
  let N := strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)
  let Cn := ∏ᶜ fun _ : ULift.{u} (Fin n) ↦ C
  have : C.Quasicategory := quasicategory_strictFiber _
  have : N.Quasicategory := quasicategory_strictFiber _
  have : Cn.Quasicategory := HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  have : (Cn ⊗ N).Quasicategory := quasicategory_of_innerFibration (snd Cn N)
  obtain ⟨hL_coc, -, -, -⟩ := mCircToCCircVia_properties hp_C.1 hq_N.1 hπ_N hπ_N_tk
  have : InnerFibration (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hL_coc).1
  let L_n := strictFiber (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C) (deltaOpVertex n)
  have : L_n.Quasicategory := quasicategory_strictFiber _
  let sL := sLMap q_N π_N hπ_N n
  let lFib := lFibMap q_N π_N hπ_N n
  let cProj := cFibToCut p_C n ≫ Limits.Pi.lift fun j : ULift.{u} (Fin n) ↦ fC j.down
  let Φ_L : L_n ⟶ Cn ⊗ N := lift (lFib ≫ cProj) (sL ≫ fN)
  change categoricalEquivalences Φ_L
  have hsL_tk : trivialKanFibrations sL := by
    let v0 := (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫ ι₀ ≫ gammaNerve
    have hv0 : v0 = SSet.const (ComposableArrows.mk₀ (lcutObj ⦋n⦌)) := by
      dsimp only [v0]
      have hι0 : (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫ ι₀ =
          SSet.const (deltaOpVertex n) ≫ lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex0) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [ι₀]
        · simp only [ι₀, Category.assoc, lift_snd, SSet.comp_const]; rfl
      rw [← Category.assoc, hι0, Category.assoc, gammaNerve_at_zero, SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    let eL : L_n ≅ strictFiber (cocartesianArrows.base q_N gammaNerve) (deltaOpVertex n) :=
      { hom := pullback.lift (pullback.fst _ _ ≫ (mCircIsoCocartesianArrows hq_N.1).hom)
          (pullback.snd _ _)
          (by
            rw [Category.assoc, mCircIsoCocartesianArrows_base hq_N.1, ← cCircMap_comp_proj π_N hπ_N]
            exact pullback.condition)
        inv := pullback.lift (pullback.fst _ _ ≫ (mCircIsoCocartesianArrows hq_N.1).inv)
          (pullback.snd _ _)
          (by
            have hbase : (mCircIsoCocartesianArrows hq_N.1).inv ≫
                mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C =
                cocartesianArrows.base q_N gammaNerve := by
              rw [Iso.inv_comp_eq, mCircToCCircVia, Category.assoc, cCircMap_comp_proj,
                mCircIsoCocartesianArrows_base hq_N.1]
            rw [Category.assoc, hbase, pullback.condition])
        hom_inv_id := pullback.hom_ext (by simp [Category.assoc]) (by simp)
        inv_hom_id := pullback.hom_ext (by simp [Category.assoc]) (by simp) }
    let eSrc : strictFiber (pullback.snd q_N (ι₀ ≫ gammaNerve)) (deltaOpVertex n) ≅
        strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌)) :=
      pullbackLeftPullbackSndIso q_N (ι₀ ≫ gammaNerve) (SSet.const (deltaOpVertex n)) ≪≫
        pullbackSndEqIso q_N hv0
    let sL' : strictFiber (cocartesianArrows.base q_N gammaNerve) (deltaOpVertex n) ⟶
        strictFiber (pullback.snd q_N (ι₀ ≫ gammaNerve)) (deltaOpVertex n) :=
      pullback.lift (pullback.fst _ _ ≫ cocartesianArrows.source q_N gammaNerve) (pullback.snd _ _)
        (by rw [Category.assoc, cocartesianArrows.source_snd, pullback.condition])
    have hsL'_pb : IsPullback sL' (pullback.fst _ _) (pullback.fst _ _)
        (cocartesianArrows.source q_N gammaNerve) := by
      refine ⟨⟨by dsimp only [sL']; rw [pullback.lift_fst]⟩, ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ pullback.lift s.snd (s.fst ≫ pullback.snd _ _)
          (by rw [← cocartesianArrows.source_snd (q := q_N) (H := gammaNerve),
                ← Category.assoc, ← s.condition, Category.assoc, pullback.condition,
                ← Category.assoc]))
        (fun s ↦ pullback.hom_ext
          (by dsimp only [sL']; rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, ← s.condition])
          (by dsimp only [sL']; rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]))
        (fun s ↦ by simp)
        (fun s m hm₁ hm₂ ↦ pullback.hom_ext (by simpa using hm₂)
          (by simpa only [sL', Category.assoc, pullback.lift_snd] using
            congrArg (· ≫ pullback.snd _ _) hm₁))⟩⟩
    have hsL'_tk : trivialKanFibrations sL' :=
      trivialKanFibrations.of_isPullback hsL'_pb.flip
        (cocartesianArrows.trivialKanFibrations_source hq_N.1)
    have hsL_fac : sL = eL.hom ≫ sL' ≫ eSrc.hom := by
      apply pullback.hom_ext
      · simp only [sL, sLMap, eL, sL', eSrc, Iso.trans_hom, Category.assoc,
          pullbackSndEqIso_hom_fst, pullbackLeftPullbackSndIso_hom_fst,
          pullback.lift_fst, pullback.lift_fst_assoc]
        rw [cocartesianArrows.source_fst, mCircIsoCocartesianArrows_atZero hq_N.1]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have : IsIso eL.hom := Iso.isIso_hom eL
    have : IsIso eSrc.hom := Iso.isIso_hom eSrc
    rw [hsL_fac]
    exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso eL.hom)
      (trivialKanFibrations.comp_mem _ _ hsL'_tk (trivialKanFibrations.of_isIso eSrc.hom))
  obtain ⟨σL, hσL⟩ := exists_section_of_trivialKanFibrations hsL_tk
  have hsL_eq : categoricalEquivalences sL := by
    have h := hsL_tk
    rw [trivialKanFibrations_eq_rlp_monomorphisms,
      ← categoricalFibrations_inf_categoricalEquivalences] at h
    exact h.2
  have hσL_eq : categoricalEquivalences σL :=
    SSet.categoricalEquivalences.of_postcomp σL sL hsL_eq (hσL.symm ▸ categoricalEquivalences.id_mem _)
  have hσL_sL : σL ≫ sL = 𝟙 _ := hσL
  let tL : L_n ⟶ strictFiber q_N
      (ComposableArrows.mk₀ (LMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj n)))) :=
    pullback.lift (pullback.fst _ _ ≫ (mCircIsoCocartesianArrows hq_N.1).hom ≫
        cocartesianArrows.target q_N gammaNerve ≫ pullback.fst q_N _)
      (pullback.snd _ _)
      (by
        rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition,
          ← Category.assoc (cocartesianArrows.target _ _), cocartesianArrows.target_snd,
          ← Category.assoc (mCircIsoCocartesianArrows hq_N.1).hom,
          mCircIsoCocartesianArrows_base hq_N.1, ← cCircMap_comp_proj π_N hπ_N]
        change pullback.fst _ _ ≫ (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C) ≫
          ι₁ ≫ gammaNerve = _
        rw [← Category.assoc, pullback.condition, Category.assoc]
        have hι1 : (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫
            ι₁ ≫ gammaNerve =
            SSet.const (ComposableArrows.mk₀ (LMOperators.ofAssoc.obj
              (AssocOperators.of (FinitePointed.obj n)))) := by
          have h1 : (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫ ι₁ =
              SSet.const (deltaOpVertex n) ≫ lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex1) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [ι₁]
            · simp only [ι₁, Category.assoc, lift_snd, SSet.comp_const]; rfl
          rw [← Category.assoc, h1, Category.assoc, gammaNerve_at_one, SSet.const_comp]
          exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
        rw [hι1])
  have htL_piN : tL ≫ piNFiber π_N hπ_N n = lFib ≫ cFibToCut p_C n := by
    apply pullback.hom_ext
    · have hvN : (SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) :
          (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}) ≫ inclAssocLM =
          SSet.const (ComposableArrows.mk₀ (LMOperators.ofAssoc.obj
            (AssocOperators.of (FinitePointed.obj n)))) :=
        (SSet.const_comp _ inclAssocLM).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
      have hl : (tL ≫ piNFiber π_N hπ_N n) ≫ pullback.fst p_C _ =
          (tL ≫ pullback.lift (pullback.fst q_N _)
            (pullback.snd q_N _ ≫ SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))))
            (by rw [pullback.condition, Category.assoc, hvN])) ≫ π_N := by
        dsimp only [piNFiber]; rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      have hr : (lFib ≫ cFibToCut p_C n) ≫ pullback.fst p_C _ =
          (pullback.fst _ _ ≫ mCircToCCirc q_N ≫ pullback.fst _ _) ≫ π_N := by
        simp only [lFib, lFibMap, cFibToCut, mCircToCCircVia, cCircMap, Category.assoc,
          pullback.lift_fst, pullback.lift_fst_assoc]
      rw [hl, hr]
      congr 1
      apply pullback.hom_ext
      · simp only [tL, Category.assoc, pullback.lift_fst, mCircToCCirc, mCircAmbientToBase]
        have htarget : (mCircIsoCocartesianArrows hq_N.1).hom ≫
            cocartesianArrows.target q_N gammaNerve ≫ pullback.fst q_N (ι₁ ≫ gammaNerve) =
            (mCircSubcomplex q_N).ι ≫ mCircAmbientToBase q_N ≫
              pullback.fst q_N (cutNerve ≫ inclAssocLM) := by
          rw [cocartesianArrows.target_fst, mCircAmbientToBase, pullback.lift_fst]
          refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
          cases m with | op l =>
          change (ι₁ ≫ cocartesianArrows.arrow q_N gammaNerve).app (op l)
              (SSet.yonedaEquiv (mCircLiftSimplex hq_N.1 y)) =
            SSet.yonedaEquiv (lift (𝟙 _) (SSet.const deltaOneVertex1) ≫ y.1.hom)
          rw [← SSet.yonedaEquiv_comp]
          congr 1
          rw [← Category.assoc, ← ι₁_comp, Category.assoc, mCircLiftSimplex_arrow]
          rfl
        rw [htarget]
        simp [mCircAmbientToBase]
      · simp only [tL, Category.assoc, pullback.lift_snd, mCircToCCirc]
        have hproj : pullback.fst (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C)
              (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫
            (mCircSubcomplex q_N).ι ≫
            mCircAmbientToBase q_N ≫ pullback.snd q_N (cutNerve ≫ inclAssocLM) =
            pullback.snd (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C)
              (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫
            (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) := by
          have := pullback.condition (f := mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C)
            (g := (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}))
          simpa only [mCircToCCircVia, mCircToCCirc, cCircMap, cCircProj, Category.assoc,
            pullback.lift_snd] using this
        have hv_cut : (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫
            cutNerve = SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) :=
          (SSet.const_comp (deltaOpVertex n) cutNerve).trans
            (congrArg SSet.const (ComposableArrows.ext₀ rfl))
        calc pullback.snd (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C)
              (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫
              SSet.const (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n)))
            = pullback.snd _ _ ≫
                (SSet.const (deltaOpVertex n) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) ≫ cutNerve :=
              congrArg (_ ≫ ·) hv_cut.symm
          _ = (pullback.snd _ _ ≫ SSet.const (deltaOpVertex n)) ≫ cutNerve :=
              (Category.assoc _ _ _).symm
          _ = (pullback.fst _ _ ≫ (mCircSubcomplex q_N).ι ≫ mCircAmbientToBase q_N ≫
                pullback.snd q_N (cutNerve ≫ inclAssocLM)) ≫ cutNerve :=
              congrArg (· ≫ cutNerve) hproj.symm
          _ = _ := by simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let HL : strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌)) ⊗ (Δ[1] : SSet.{u}) ⟶ N_tens :=
    ((σL ≫ pullback.fst _ _ ≫ (mCircIsoCocartesianArrows hq_N.1).hom) ▷ (Δ[1] : SSet.{u})) ≫
      cocartesianArrows.arrow q_N gammaNerve
  have hL_trans : HigherAlgebra.Quasicategory.IsEdgeTransport q_N
      (nerve.edgeMk (gammaComponent ⦋n⦌)) (σL ≫ tL) HL := by
    refine ⟨?_, ?_, ?_, fun c ↦ ?_⟩
    · change ι₀ ≫
        ((σL ≫ pullback.fst _ _ ≫ (mCircIsoCocartesianArrows hq_N.1).hom) ▷ (Δ[1] : SSet.{u})) ≫
        cocartesianArrows.arrow q_N gammaNerve = pullback.fst q_N (SSet.const (ComposableArrows.mk₀ _))
      rw [← Category.assoc ι₀, ι₀_comp, Category.assoc, Category.assoc, Category.assoc,
        mCircIsoCocartesianArrows_atZero hq_N.1,
        ← show sL ≫ pullback.fst q_N _ = _ from pullback.lift_fst _ _ _,
        ← Category.assoc, hσL_sL, Category.id_comp]
    · change ι₁ ≫
        ((σL ≫ pullback.fst _ _ ≫ (mCircIsoCocartesianArrows hq_N.1).hom) ▷ (Δ[1] : SSet.{u})) ≫
        cocartesianArrows.arrow q_N gammaNerve =
        (σL ≫ tL) ≫ pullback.fst q_N (SSet.const (ComposableArrows.mk₀ _))
      rw [← Category.assoc ι₁, ι₁_comp, Category.assoc, Category.assoc, Category.assoc,
        ← cocartesianArrows.target_fst q_N gammaNerve,
        ← show tL ≫ pullback.fst q_N _ = _ from pullback.lift_fst _ _ _,
        ← Category.assoc]
    · change (((σL ≫ pullback.fst _ _ ≫ (mCircIsoCocartesianArrows hq_N.1).hom) ▷ (Δ[1] : SSet.{u})) ≫
        cocartesianArrows.arrow q_N gammaNerve) ≫ q_N =
        snd (strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌))) _ ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk (gammaComponent ⦋n⦌)).edge
      rw [Category.assoc, cocartesianArrows.arrow_comp, ← Category.assoc,
        ← MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc,
        mCircIsoCocartesianArrows_base hq_N.1, ← cCircMap_comp_proj π_N hπ_N]
      have hbase : σL ≫ pullback.fst _ _ ≫ mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C =
          SSet.const (deltaOpVertex n) := by
        rw [pullback.condition, ← Category.assoc, SSet.comp_const]
      rw [show σL ≫ pullback.fst _ _ ≫ mCircToCCirc q_N ≫ cCircMap π_N hπ_N ≫ cCircProj p_C =
          SSet.const (deltaOpVertex n) from hbase]
      have hfac : ((SSet.const (deltaOpVertex n) :
            strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌)) ⟶ deltaOpNerve.{u}) ▷
            (Δ[1] : SSet.{u})) =
          snd _ _ ≫ lift (SSet.const (deltaOpVertex n)) (𝟙 (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.comp_const]
        · simp
      rw [hfac, Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
      match i, hi with
      | 0, _ =>
        change lcutFunctor.map (𝟙 (AsSmall.up.obj (op ⦋n⦌))) ≫ gammaComponent ⦋n⦌ =
          eqToHom rfl ≫ gammaComponent ⦋n⦌ ≫ eqToHom rfl
        exact ((congrArg (· ≫ gammaComponent ⦋n⦌) (lcutFunctor.map_id _)).trans
          (Category.id_comp _)).trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
    · let c' : (strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌))) _⦋0⦌ := c
      change IsCocartesianEdge q_N (lift (SSet.const c') (𝟙 _) ≫
        ((σL ≫ pullback.fst _ _ ≫ (mCircIsoCocartesianArrows hq_N.1).hom) ▷ (Δ[1] : SSet.{u})) ≫
        cocartesianArrows.arrow q_N gammaNerve)
      rw [← Category.assoc (lift _ _), CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact cocartesianArrows.isCocartesianEdge_arrow q_N gammaNerve _
  choose gN_j hgN_j using fun j : ULift.{u} (Fin n) ↦
    exists_isEdgeTransport hq_N.1
      (nerve.edgeMk (LMOperators.ofAssoc.map (cutFactorProj n j)))
  choose compH hcompH using fun j : ULift.{u} (Fin n) ↦
    hL_trans.exists_comp
      ((nerve.nonempty_compStruct_iff (gammaComponent ⦋n⦌)
        (LMOperators.ofAssoc.map (cutFactorProj n j)) _).2 rfl).some
      (hgN_j j).choose_spec
  let lcutColors : ULift.{u} (Fin (n + 1)) → ModuleColor.{u} :=
    fun i ↦ if i.down.1 = n then .mod else .alg
  let lcutTargets : ULift.{u} (Fin (n + 1)) → LMOperators.{u} :=
    fun i ↦ ⟨FinitePointed.obj 1, fun _ ↦ lcutColors i⟩
  have hlcutT_mod (i : ULift.{u} (Fin (n + 1))) (hn : i.down.1 = n) :
      LMOperators.modObj = lcutTargets i :=
    Sigma.ext rfl (heq_of_eq (funext fun _ ↦ by dsimp [lcutTargets, lcutColors]; rw [ite_eq_left hn]))
  have hlcutT_alg (i : ULift.{u} (Fin (n + 1))) (hn : i.down.1 ≠ n) :
      LMOperators.algObj = lcutTargets i :=
    Sigma.ext rfl (heq_of_eq (funext fun _ ↦ by dsimp [lcutTargets, lcutColors]; rw [ite_eq_right hn]))
  let lcutEdges : ∀ i : ULift.{u} (Fin (n + 1)), lcutObj ⦋n⦌ ⟶ lcutTargets i := fun i ↦
    if hn : i.down.1 = n then
      lcutModProj n ≫ eqToHom (hlcutT_mod i hn)
    else
      (gammaComponent ⦋n⦌ ≫ LMOperators.ofAssoc.map (cutFactorProj n ⟨⟨i.down.1, by omega⟩⟩)) ≫
        eqToHom (hlcutT_alg i hn)
  have hlcut_ds : IsDirectSum lmNerveProj.{u} (fun i ↦ ComposableArrows.mk₀ (lcutTargets i))
      (ComposableArrows.mk₀ (lcutObj ⦋n⦌)) (fun i ↦ nerve.edgeMk (lcutEdges i)) := by
    have hproj_eqToHom : ∀ {A B : LMOperators.{u}} (h : A = B),
        LMOperators.projection.map (eqToHom h) = eqToHom (congrArg Sigma.fst h) := by
      rintro A _ rfl; rfl
    refine isDirectSum_lmNerveProj (A := lcutObj ⦋n⦌) (c := lcutColors) lcutEdges fun i ↦ ?_
    dsimp only [lcutEdges]
    by_cases hn : i.down.1 = n
    · rw [dite_eq_left hn]
      have hi : i = ⟨Fin.last n⟩ := ULift.ext (Fin.ext hn)
      subst hi
      change LMOperators.projection.map (lcutModProj n) ≫
        LMOperators.projection.map (eqToHom (hlcutT_mod ⟨Fin.last n⟩ hn)) = _
      rw [hproj_eqToHom, eqToHom_refl]
      exact Category.comp_id _
    · rw [dite_eq_right hn]
      change LMOperators.projection.map (gammaComponent ⦋n⦌ ≫ _) ≫
        LMOperators.projection.map (eqToHom (hlcutT_alg i hn)) = _
      rw [hproj_eqToHom, eqToHom_refl]
      change (LMOperators.projection.map (gammaComponent ⦋n⦌ ≫ _) ≫ 𝟙 _) = _
      rw [Category.comp_id]
      apply Pointed.Hom.ext; funext x
      cases x with
      | none => rfl
      | some a =>
        have hi_lt : i.down.1 < n + 1 := i.down.2
        have ha_lt : a.down.1 < n + 1 := a.down.2
        have hi_lt_n : i.down.1 < n := by omega
        change (ρFin (FinitePointed.obj n) ⟨⟨i.down.1, hi_lt_n⟩⟩).toFun
            ((gammaComponentFun ⦋n⦌).toFun (some a)) =
          (ρFin (FinitePointed.obj (n + 1)) i).toFun (some a)
        dsimp only [gammaComponentFun, ρFin]
        by_cases ha : a.down.1 < n
        · rw [dite_eq_left ha]
          have hiff : (⟨⟨a.down.1, ha⟩⟩ : ULift.{u} (Fin n)) = ⟨⟨i.down.1, hi_lt_n⟩⟩ ↔ a = i := by
            constructor
            · intro h; exact ULift.ext (Fin.ext (by
                have := congrArg (fun z : ULift.{u} (Fin n) ↦ z.down.1) h; exact this))
            · intro h; subst h; rfl
          by_cases h2 : some a = some i
          · have h1 : some (⟨⟨a.down.1, ha⟩⟩ : ULift.{u} (Fin n)) =
                some ⟨⟨i.down.1, hi_lt_n⟩⟩ :=
              congrArg some (hiff.2 (Option.some.inj h2))
            exact (ite_eq_left h1).trans (ite_eq_left h2).symm
          · have h1 : ¬ (some (⟨⟨a.down.1, ha⟩⟩ : ULift.{u} (Fin n)) =
                some ⟨⟨i.down.1, hi_lt_n⟩⟩) :=
              fun h ↦ h2 (congrArg some (hiff.1 (Option.some.inj h)))
            exact (ite_eq_right h1).trans (ite_eq_right h2).symm
        · have hne : a ≠ i := fun h ↦ ha (by rw [h]; exact hi_lt_n)
          rw [dite_eq_right ha]
          exact (ite_eq_right (fun h ↦ by cases h)).trans
            (ite_eq_right (fun h ↦ absurd (Option.some.inj h) hne)).symm
  let lcutTrans : ∀ i : ULift.{u} (Fin (n + 1)),
      strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌)) ⟶
        strictFiber q_N (ComposableArrows.mk₀ (lcutTargets i)) := fun i ↦
    if hn : i.down.1 = n then
      fN ≫ eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X)) (hlcutT_mod i hn))
    else
      (σL ≫ tL ≫ gN_j ⟨⟨i.down.1, by omega⟩⟩) ≫
        eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X)) (hlcutT_alg i hn))
  have hlcutTrans : ∀ i, ∃ H, HigherAlgebra.Quasicategory.IsEdgeTransport q_N
      (nerve.edgeMk (lcutEdges i)) (lcutTrans i) H := fun i ↦ by
    dsimp only [lcutEdges, lcutTrans]
    by_cases hn : i.down.1 = n
    · rw [dite_eq_left hn, dite_eq_left hn]
      have hcast : ∀ (T : LMOperators.{u}) (hT : LMOperators.modObj = T),
          ∃ H, HigherAlgebra.Quasicategory.IsEdgeTransport q_N
            (nerve.edgeMk (lcutModProj n ≫ eqToHom hT))
            (fN ≫ eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X)) hT)) H := by
        rintro _ rfl
        simp only [eqToHom_refl, Category.comp_id]
        exact (isEdgeTransport_iff_spec _ _).1 hfN
      exact hcast (lcutTargets i) (hlcutT_mod i hn)
    · rw [dite_eq_right hn, dite_eq_right hn]
      have hj : i.down.1 < n := by omega
      let j : ULift.{u} (Fin n) := ⟨⟨i.down.1, hj⟩⟩
      have hcast : ∀ (T : LMOperators.{u}) (hT : LMOperators.algObj = T),
          ∃ H, HigherAlgebra.Quasicategory.IsEdgeTransport q_N
            (nerve.edgeMk ((gammaComponent ⦋n⦌ ≫
              LMOperators.ofAssoc.map (cutFactorProj n j)) ≫ eqToHom hT))
            ((σL ≫ tL ≫ gN_j j) ≫
              eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X)) hT)) H := by
        rintro _ rfl
        have h1 : (gammaComponent ⦋n⦌ ≫ LMOperators.ofAssoc.map (cutFactorProj n j)) ≫
            eqToHom rfl = gammaComponent ⦋n⦌ ≫ LMOperators.ofAssoc.map (cutFactorProj n j) :=
          Category.comp_id _
        have h2 : (σL ≫ tL ≫ gN_j j) ≫
            eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X)) rfl) =
            (σL ≫ tL) ≫ gN_j j :=
          (Category.comp_id _).trans (Category.assoc _ _ _).symm
        exact ⟨compH j, h1.symm ▸ h2.symm ▸ hcompH j⟩
      exact hcast (lcutTargets i) (hlcutT_alg i hn)
  have hlift_eq : categoricalEquivalences (Limits.Pi.lift lcutTrans) :=
    isInfinityOperad_lmNerveProj.categoricalEquivalences_lift hq_N.1 hq_N' hlcut_ds hlcutTrans
  have hpiN1_eq : categoricalEquivalences (piNFiber π_N hπ_N 1) := by
    have h := trivialKanFibrations_piNFiber hπ_N hπ_N_tk 1
    rw [trivialKanFibrations_eq_rlp_monomorphisms,
      ← categoricalFibrations_inf_categoricalEquivalences] at h
    exact h.2
  let targetMap : (∏ᶜ fun i : ULift.{u} (Fin (n + 1)) ↦
      strictFiber q_N (ComposableArrows.mk₀ (lcutTargets i))) ⟶ Cn ⊗ N :=
    lift (Limits.Pi.lift fun j : ULift.{u} (Fin n) ↦
        Limits.Pi.π _ ⟨j.down.castSucc⟩ ≫
          eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X))
            (hlcutT_alg ⟨j.down.castSucc⟩ (Nat.ne_of_lt j.down.2)).symm) ≫
          piNFiber π_N hπ_N 1)
      (Limits.Pi.π _ ⟨Fin.last n⟩ ≫
        eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X))
          (hlcutT_mod ⟨Fin.last n⟩ rfl).symm))
  have htargetMap_eq : categoricalEquivalences targetMap := by
    let targetFactors : ULift.{u} (Fin (n + 1)) → SSet.{u} :=
      fun i ↦ if i.down.1 = n then N else C
    let pm : (∏ᶜ fun i : ULift.{u} (Fin (n + 1)) ↦
        strictFiber q_N (ComposableArrows.mk₀ (lcutTargets i))) ⟶ ∏ᶜ targetFactors :=
      Limits.Pi.map fun i ↦
        if hn : i.down.1 = n then
          eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X)) (hlcutT_mod i hn).symm) ≫
            eqToHom (by dsimp only [targetFactors, N]; rw [ite_eq_left hn])
        else
          eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X)) (hlcutT_alg i hn).symm) ≫
            piNFiber π_N hπ_N 1 ≫ eqToHom (by dsimp only [targetFactors, C]; rw [ite_eq_right hn])
    have hpm_eq : categoricalEquivalences pm := by
      have : ∀ i, (strictFiber q_N (ComposableArrows.mk₀ (lcutTargets i))).Quasicategory :=
        fun _ ↦ quasicategory_strictFiber _
      have : ∀ i, (targetFactors i).Quasicategory := fun i ↦ by
        dsimp [targetFactors]; split_ifs <;> infer_instance
      refine categoricalEquivalences_piMap fun i ↦ ?_
      split_ifs with hn
      · exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
          (categoricalEquivalences.of_isIso _)
      · exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
          (categoricalEquivalences.comp_mem _ _ hpiN1_eq (categoricalEquivalences.of_isIso _))
    let eIso : (∏ᶜ targetFactors) ≅ Cn ⊗ N :=
      { hom := lift (Limits.Pi.lift fun j : ULift.{u} (Fin n) ↦
            Limits.Pi.π targetFactors ⟨j.down.castSucc⟩ ≫
              eqToHom (by
                have hne : (j.down.castSucc).1 ≠ n := Nat.ne_of_lt j.down.2
                dsimp only [targetFactors]; rw [ite_eq_right hne]))
          (Limits.Pi.π targetFactors ⟨Fin.last n⟩ ≫
            eqToHom (by
              have hn : (Fin.last n).1 = n := rfl
              dsimp only [targetFactors]; rw [ite_eq_left hn]))
        inv := Limits.Pi.lift fun i ↦
          if hn : i.down.1 = n then
            snd Cn N ≫ eqToHom (by dsimp only [targetFactors]; rw [ite_eq_left hn])
          else
            fst Cn N ≫ Limits.Pi.π (fun _ : ULift.{u} (Fin n) ↦ C) ⟨⟨i.down.1, by omega⟩⟩ ≫
              eqToHom (by dsimp only [targetFactors]; rw [ite_eq_right hn])
        hom_inv_id := Limits.Pi.hom_ext _ _ fun i ↦ by
          simp only [Category.assoc, Category.id_comp, Limits.Pi.lift_comp_π]
          by_cases hn : i.down.1 = n
          · rw [dite_eq_left hn]
            have hi : i = ⟨Fin.last n⟩ := ULift.ext (Fin.ext hn); subst hi
            rw [← Category.assoc (lift _ _), CartesianMonoidalCategory.lift_snd, Category.assoc,
              eqToHom_trans, eqToHom_refl, Category.comp_id]
          · rw [dite_eq_right hn]
            have hi_lt : i.down.1 < n + 1 := i.down.2
            have hi : (⟨(⟨i.down.1, by omega⟩ : Fin n).castSucc⟩ : ULift.{u} (Fin (n + 1))) = i :=
              ULift.ext (Fin.ext rfl)
            have hcancel : ∀ (a b : ULift.{u} (Fin (n + 1))) (hab : a = b)
                (h1 : targetFactors a = C) (h2 : C = targetFactors b),
                (Limits.Pi.π targetFactors a ≫ eqToHom h1) ≫ eqToHom h2 =
                  Limits.Pi.π targetFactors b := by
              rintro a _ rfl h1 h2; simp
            rw [← Category.assoc (lift _ _), CartesianMonoidalCategory.lift_fst,
              Limits.Pi.lift_comp_π_assoc]
            exact hcancel ⟨(⟨i.down.1, by omega⟩ : Fin n).castSucc⟩ i hi _ _
        inv_hom_id := by
          apply CartesianMonoidalCategory.hom_ext
          · apply Limits.Pi.hom_ext; intro j
            have hne : (j.down.castSucc).1 ≠ n := Nat.ne_of_lt j.down.2
            have hidx : (⟨⟨(j.down.castSucc).1, by omega⟩⟩ : ULift.{u} (Fin n)) = j :=
              ULift.ext (Fin.ext rfl)
            rw [Category.assoc, Category.assoc, ← Category.assoc (lift _ _),
              CartesianMonoidalCategory.lift_fst, Limits.Pi.lift_comp_π, ← Category.assoc,
              Limits.Pi.lift_comp_π, dite_eq_right hne, hidx, Category.assoc, Category.assoc,
              eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]
          · have hn : (Fin.last n).1 = n := rfl
            rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
              Limits.Pi.lift_comp_π, dite_eq_left hn, Category.assoc, eqToHom_trans, eqToHom_refl,
              Category.comp_id, Category.id_comp] }
    have hfac : targetMap = pm ≫ eIso.hom := by
      apply CartesianMonoidalCategory.hom_ext
      · apply Limits.Pi.hom_ext; intro j
        have hne : (j.down.castSucc).1 ≠ n := Nat.ne_of_lt j.down.2
        calc (targetMap ≫ fst Cn N) ≫ Limits.Pi.π _ j
            = Limits.Pi.π _ ⟨j.down.castSucc⟩ ≫
                eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X))
                  (hlcutT_alg ⟨j.down.castSucc⟩ hne).symm) ≫
                piNFiber π_N hπ_N 1 := by
              dsimp only [targetMap]
              rw [CartesianMonoidalCategory.lift_fst, Limits.Pi.lift_comp_π]
          _ = pm ≫ Limits.Pi.π targetFactors ⟨j.down.castSucc⟩ ≫
                eqToHom (by dsimp only [targetFactors]; rw [ite_eq_right hne]) := by
              rw [← Category.assoc pm, Limits.Pi.map_π, dite_eq_right hne]
              have hC : C = targetFactors ⟨j.down.castSucc⟩ := by
                dsimp only [targetFactors]; exact (ite_eq_right hne).symm
              have heq : eqToHom hC ≫ eqToHom hC.symm = 𝟙 C := by
                rw [eqToHom_trans, eqToHom_refl]
              exact congrArg (Limits.Pi.π _ _ ≫ eqToHom _ ≫ ·)
                ((Category.comp_id _).symm.trans ((congrArg (piNFiber π_N hπ_N 1 ≫ ·) heq.symm).trans
                  (Category.assoc _ _ _).symm))
          _ = ((pm ≫ eIso.hom) ≫ fst Cn N) ≫ Limits.Pi.π _ j := by
              dsimp only [eIso]
              rw [Category.assoc, Category.assoc, ← Category.assoc (lift _ _),
                CartesianMonoidalCategory.lift_fst, Limits.Pi.lift_comp_π]
      · have hn : (Fin.last n).1 = n := rfl
        dsimp only [targetMap, eIso]
        rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
          ← Category.assoc, Limits.Pi.map_π, dite_eq_left hn, Category.assoc, Category.assoc,
          eqToHom_trans, eqToHom_refl, Category.comp_id]
    have : IsIso eIso.hom := Iso.isIso_hom eIso
    rw [hfac]
    exact categoricalEquivalences.comp_mem _ _ hpm_eq (categoricalEquivalences.of_isIso _)
  have hcomp_hom : AreHomotopic (Limits.Pi.lift lcutTrans ≫ targetMap) (σL ≫ Φ_L) := by
    have : (strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌))).Quasicategory :=
      quasicategory_strictFiber _
    have hN_hom : AreHomotopic (Limits.Pi.lift lcutTrans ≫ targetMap ≫ snd Cn N)
        (σL ≫ Φ_L ≫ snd Cn N) := by
      have hl : Limits.Pi.lift lcutTrans ≫ targetMap ≫ snd Cn N = fN := by
        have hn : (Fin.last n).1 = n := rfl
        dsimp only [targetMap]
        rw [CartesianMonoidalCategory.lift_snd, ← Category.assoc, Limits.Pi.lift_comp_π]
        dsimp only [lcutTrans]
        rw [dite_eq_left hn, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      have hr : σL ≫ Φ_L ≫ snd Cn N = fN := by
        dsimp only [Φ_L]
        rw [CartesianMonoidalCategory.lift_snd, ← Category.assoc, hσL_sL, Category.id_comp]
      rw [hl, hr]
      exact AreHomotopic.refl _
    have hCn_hom : AreHomotopic (Limits.Pi.lift lcutTrans ≫ targetMap ≫ fst Cn N)
        (σL ≫ Φ_L ≫ fst Cn N) := by
      have hl : Limits.Pi.lift lcutTrans ≫ targetMap ≫ fst Cn N =
          Limits.Pi.lift fun j : ULift.{u} (Fin n) ↦
            σL ≫ tL ≫ gN_j j ≫ piNFiber π_N hπ_N 1 := by
        apply Limits.Pi.hom_ext; intro j
        have hne : (j.down.castSucc).1 ≠ n := Nat.ne_of_lt j.down.2
        have hidx : (⟨⟨(j.down.castSucc).1, by omega⟩⟩ : ULift.{u} (Fin n)) = j :=
          ULift.ext (Fin.ext rfl)
        have hcancel : eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X))
              (hlcutT_alg ⟨j.down.castSucc⟩ hne)) ≫
            eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X))
              (hlcutT_alg ⟨j.down.castSucc⟩ hne).symm) =
            𝟙 (strictFiber q_N (ComposableArrows.mk₀ LMOperators.algObj)) := by
          rw [eqToHom_trans, eqToHom_refl]
        calc (Limits.Pi.lift lcutTrans ≫ targetMap ≫ fst Cn N) ≫ Limits.Pi.π _ j
            = Limits.Pi.lift lcutTrans ≫ Limits.Pi.π _ ⟨j.down.castSucc⟩ ≫
                eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X))
                  (hlcutT_alg ⟨j.down.castSucc⟩ hne).symm) ≫
                piNFiber π_N hπ_N 1 := by
              dsimp only [targetMap]
              rw [Category.assoc, Category.assoc, ← Category.assoc (lift _ _),
                CartesianMonoidalCategory.lift_fst, Limits.Pi.lift_comp_π]
          _ = lcutTrans ⟨j.down.castSucc⟩ ≫
                eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X))
                  (hlcutT_alg ⟨j.down.castSucc⟩ hne).symm) ≫
                piNFiber π_N hπ_N 1 := by
              rw [← Category.assoc (Limits.Pi.lift lcutTrans), Limits.Pi.lift_comp_π]
              rfl
          _ = (σL ≫ tL ≫ gN_j j) ≫
                (eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X))
                  (hlcutT_alg ⟨j.down.castSucc⟩ hne)) ≫
                eqToHom (congrArg (fun X ↦ strictFiber q_N (ComposableArrows.mk₀ X))
                  (hlcutT_alg ⟨j.down.castSucc⟩ hne).symm)) ≫
                piNFiber π_N hπ_N 1 := by
              dsimp only [lcutTrans]; rw [dite_eq_right hne, hidx]
              exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
          _ = σL ≫ tL ≫ gN_j j ≫ piNFiber π_N hπ_N 1 :=
              (congrArg ((σL ≫ tL ≫ gN_j j) ≫ ·)
                ((congrArg (· ≫ piNFiber π_N hπ_N 1) hcancel).trans (Category.id_comp _))).trans
                ((Category.assoc _ _ _).trans (congrArg (σL ≫ ·) (Category.assoc _ _ _)))
          _ = _ := (Limits.Pi.lift_comp_π (fun j ↦ σL ≫ tL ≫ gN_j j ≫ piNFiber π_N hπ_N 1) j).symm
      have hr : σL ≫ Φ_L ≫ fst Cn N =
          Limits.Pi.lift fun j : ULift.{u} (Fin n) ↦
            σL ≫ tL ≫ piNFiber π_N hπ_N n ≫ fC j.down := by
        apply Limits.Pi.hom_ext; intro j
        dsimp only [Φ_L, cProj]
        rw [CartesianMonoidalCategory.lift_fst, Limits.Pi.lift_comp_π, Category.assoc,
          Category.assoc, Category.assoc, Limits.Pi.lift_comp_π, ← Category.assoc lFib,
          ← htL_piN, Category.assoc]
      rw [hl, hr]
      exact areHomotopic_piLift' fun j ↦
        (areHomotopic_piNFiber_transport hp_C.1 hq_N.1 hπ_N hπ_N_tk (cutFactorProj n j)
          (hgN_j j).choose_spec ((isEdgeTransport_iff_spec _ _).1 (hfC j.down)).choose_spec).comp_left
          (σL ≫ tL)
    have := HigherToposTheory.coherentIso_kanComplex.{u}
    have hprod {Y : SSet.{u}} [Y.Quasicategory]
        (f g : strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌)) ⟶ Y) :=
      HigherToposTheory.areHomotopic_iff_exists_contractibleKanCylinder_hom
        HigherToposTheory.coherentIso_isWeaklyContractible HigherToposTheory.coherentIso_x₀_ne_x₁ f g
    obtain ⟨H1, h10, h11⟩ := (hprod _ _).1 hCn_hom
    obtain ⟨H2, h20, h21⟩ := (hprod _ _).1 hN_hom
    refine (hprod _ _).2 ⟨lift H1 H2, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext <;> simp [h10, h20, Category.assoc]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [h11, h21, Category.assoc]
  have hσLΦ_eq : categoricalEquivalences (σL ≫ Φ_L) :=
    have : (strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌))).Quasicategory :=
      quasicategory_strictFiber _
    categoricalEquivalences_of_areHomotopic' hcomp_hom
      (categoricalEquivalences.comp_mem _ _ hlift_eq htargetMap_eq)
  exact SSet.categoricalEquivalences.of_precomp σL Φ_L hσL_eq hσLΦ_eq

/-- `barFiberComparison` is a categorical equivalence for any choice of transports along the
`(n + 2)` inert projections. -/
theorem categoricalEquivalences_barFiberComparison {C_tens M_tens N_tens : SSet.{u}}
    [C_tens.Quasicategory] [M_tens.Quasicategory] [N_tens.Quasicategory]
    {p_C : C_tens ⟶ assocNerve.{u}} (hp_C : IsOperadCocartesianFibration assocNerveProj p_C)
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsOperadCocartesianFibration rmNerveProj q_M)
    {π_M : pullback q_M inclAssocRM ⟶ C_tens} (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (hπ_M_tk : IsTrivialKanFibration π_M)
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsOperadCocartesianFibration lmNerveProj q_N)
    {π_N : pullback q_N inclAssocLM ⟶ C_tens} (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM)
    (hπ_N_tk : IsTrivialKanFibration π_N) (n : ℕ)
    {fM : strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌)) ⟶
      strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj)}
    (hfM : Ch04S08S04I002Helpers.IsEdgeTransport q_M (nerve.edgeMk (rcutModProj n)) fM)
    {fC : ∀ _ : Fin n, strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) ⟶
      strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1)))}
    (hfC : ∀ j, Ch04S08S04I002Helpers.IsEdgeTransport p_C (nerve.edgeMk (cutFactorProj n ⟨j⟩)) (fC j))
    {fN : strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌)) ⟶
      strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)}
    (hfN : Ch04S08S04I002Helpers.IsEdgeTransport q_N (nerve.edgeMk (lcutModProj n)) fN) :
    categoricalEquivalences (barFiberComparison q_M π_M hπ_M q_N π_N hπ_N n fM fC fN) := by
  have hp_C' : HigherAlgebra.Operad.IsInfinityOperad (p_C ≫ assocNerveProj) :=
    isInfinityOperad_of_spec hp_C.2
  have : InnerFibration p_C :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge p_C).1 hp_C.1).1
  have : InnerFibration q_M :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge q_M).1 hq_M.1).1
  have : InnerFibration q_N :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge q_N).1 hq_N.1).1
  let M := strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj)
  let C := strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1)))
  let N := strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)
  let Cn := ∏ᶜ fun _ : ULift.{u} (Fin n) ↦ C
  have : M.Quasicategory := quasicategory_strictFiber _
  have : C.Quasicategory := quasicategory_strictFiber _
  have : N.Quasicategory := quasicategory_strictFiber _
  have : Cn.Quasicategory := HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  have : (M ⊗ Cn).Quasicategory := quasicategory_of_innerFibration (snd M Cn)
  have : (Cn ⊗ N).Quasicategory := quasicategory_of_innerFibration (snd Cn N)
  let R_n := strictFiber (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C) (deltaOpVertex n)
  let C_n := strictFiber (cCircProj p_C) (deltaOpVertex n)
  let L_n := strictFiber (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C) (deltaOpVertex n)
  let B_n := strictFiber (barProj q_M π_M hπ_M q_N π_N hπ_N) (deltaOpVertex n)
  obtain ⟨hR_coc, hR_cat, -, -⟩ := rCircToCCircVia_properties hp_C.1 hq_M.1 hπ_M hπ_M_tk
  obtain ⟨hL_coc, -, -, -⟩ := mCircToCCircVia_properties hp_C.1 hq_N.1 hπ_N hπ_N_tk
  have hpC_coc : IsCocartesianFibration (cCircProj p_C) :=
    HigherToposTheory.isCocartesianFibration_of_isPullback (.of_hasPullback p_C cutNerve) hp_C.1
  have : InnerFibration (rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hR_coc).1
  have : InnerFibration (mCircToCCircVia q_N π_N hπ_N ≫ cCircProj p_C) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hL_coc).1
  have : InnerFibration (cCircProj p_C) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hpC_coc).1
  have : R_n.Quasicategory := quasicategory_strictFiber _
  have : C_n.Quasicategory := quasicategory_strictFiber _
  have : L_n.Quasicategory := quasicategory_strictFiber _
  let rFib := rFibMap q_M π_M hπ_M n
  let lFib := lFibMap q_N π_N hπ_N n
  let bToR : B_n ⟶ R_n :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  let bToL : B_n ⟶ L_n :=
    pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _)
      (by
        rw [Category.assoc, ← Category.assoc (pullback.snd _ _), ← pullback.condition,
          Category.assoc]
        exact pullback.condition)
  have hpb_B : IsPullback bToR bToL rFib lFib := by
    refine ⟨⟨pullback.hom_ext
      (by simp [bToR, bToL, rFib, lFib, rFibMap, lFibMap, pullback.condition])
      (by simp [bToR, bToL, rFib, lFib, rFibMap, lFibMap])⟩,
      ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ pullback.lift
          (pullback.lift (s.fst ≫ pullback.fst _ _) (s.snd ≫ pullback.fst _ _)
            (by
              have := congrArg (· ≫ pullback.fst (cCircProj p_C) _) s.condition
              simpa only [rFib, lFib, rFibMap, lFibMap, Category.assoc, pullback.lift_fst] using this))
          (s.fst ≫ pullback.snd _ _)
          (by
            change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
            rw [pullback.lift_fst_assoc, Category.assoc, pullback.condition, ← Category.assoc]))
        (fun s ↦ pullback.hom_ext
          (by simp only [bToR, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc])
          (by simp only [bToR, Category.assoc, pullback.lift_snd]))
        (fun s ↦ pullback.hom_ext
          (by simp only [bToL, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
            pullback.lift_snd])
          (by
            simp only [bToL, Category.assoc, pullback.lift_snd]
            have := congrArg (· ≫ pullback.snd (cCircProj p_C) _) s.condition
            simpa only [rFib, lFib, rFibMap, lFibMap, Category.assoc, pullback.lift_snd] using this))
        (fun s m hm₁ hm₂ ↦ pullback.hom_ext
          (pullback.hom_ext
            (by
              rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
              simpa only [bToR, Category.assoc, pullback.lift_fst] using
                congrArg (· ≫ pullback.fst _ _) hm₁)
            (by
              rw [Category.assoc, pullback.lift_fst, pullback.lift_snd]
              simpa only [bToL, Category.assoc, pullback.lift_fst] using
                congrArg (· ≫ pullback.fst _ _) hm₂))
          (by
            rw [pullback.lift_snd]
            simpa only [bToR, Category.assoc, pullback.lift_snd] using
              congrArg (· ≫ pullback.snd _ _) hm₁))⟩⟩
  have hrFib_pb : IsPullback rFib (pullback.fst _ _) (pullback.fst _ _)
      (rCircToCCircVia q_M π_M hπ_M) := by
    refine ⟨⟨by simp [rFib, rFibMap]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ pullback.lift s.snd (s.fst ≫ pullback.snd _ _)
        (by rw [← Category.assoc, ← s.condition, Category.assoc, pullback.condition,
          ← Category.assoc]))
      (fun s ↦ pullback.hom_ext
        (by dsimp only [rFib, rFibMap]; rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, ← s.condition])
        (by dsimp only [rFib, rFibMap]; rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]))
      (fun s ↦ by simp)
      (fun s m hm₁ hm₂ ↦ pullback.hom_ext (by simpa using hm₂)
        (by simpa only [rFib, rFibMap, Category.assoc, pullback.lift_snd] using
          congrArg (· ≫ pullback.snd _ _) hm₁))⟩⟩
  have hrFib_cat : categoricalFibrations rFib :=
    categoricalFibrations.of_isPullback hrFib_pb.flip hR_cat
  have : IsIso (cFibToCut p_C n) := isIso_cFibToCut p_C n
  let cProj : C_n ⟶ Cn :=
    cFibToCut p_C n ≫ Limits.Pi.lift fun j : ULift.{u} (Fin n) ↦ fC j.down
  have hcProj_eq : categoricalEquivalences cProj :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso (cFibToCut p_C n))
      (isInfinityOperad_assocNerveProj.categoricalEquivalences_lift hp_C.1 hp_C'
        (isDirectSum_assocNerveProj n) fun j ↦ (isEdgeTransport_iff_spec _ _).1 (hfC j.down))
  let Φ_R : R_n ⟶ M ⊗ Cn := lift (sRMap q_M π_M hπ_M n ≫ fM) (rFib ≫ cProj)
  let Φ_L : L_n ⟶ Cn ⊗ N := lift (lFib ≫ cProj) (sLMap q_N π_N hπ_N n ≫ fN)
  have hΦ_R_eq : categoricalEquivalences Φ_R :=
    categoricalEquivalences_rCircFiber hp_C hq_M hπ_M hπ_M_tk n hfM hfC
  have hΦ_L_eq : categoricalEquivalences Φ_L :=
    categoricalEquivalences_mCircFiber hp_C hq_N hπ_N hπ_N_tk n hfC hfN
  have hsnd_cat : categoricalFibrations (snd M Cn) :=
    categoricalFibrations.of_isPullback
      (.of_is_product' (tensorProductIsBinaryProduct M Cn) terminalIsTerminal)
      ((quasicategory_iff_categoricalFibrations_terminal_from M).1 inferInstance)
  refine categoricalEquivalences_of_pullbackMap hpb_B.flip (isPullback_barFactors M C N n).flip
    ((categoricalFibrations_iff_quasicategoryIsofibrations rFib).1 hrFib_cat)
    ((categoricalFibrations_iff_quasicategoryIsofibrations (snd M Cn)).1 hsnd_cat)
    (CartesianMonoidalCategory.lift_fst _ _).symm (CartesianMonoidalCategory.lift_snd _ _).symm
    hΦ_L_eq hcProj_eq hΦ_R_eq ?_ ?_
  · apply CartesianMonoidalCategory.hom_ext
    · apply Limits.Pi.hom_ext; intro j
      have h1 : (j.down.1 + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
      have h2 : (j.down.1 + 1 : ℕ) ≠ n + 1 := fun h ↦ Nat.ne_of_lt j.down.2 (Nat.succ.inj h)
      have hidx : (⟨j.down.1 + 1 - 1, by omega⟩ : Fin n) = j.down :=
        Fin.ext (Nat.add_sub_cancel _ 1)
      have hcut : bToL ≫ lFib ≫ cFibToCut p_C n = barFiberToCut q_M π_M hπ_M q_N π_N hπ_N n :=
        pullback.hom_ext
          (by
            calc (bToL ≫ lFib ≫ cFibToCut p_C n) ≫ pullback.fst p_C _
                = pullback.fst _ _ ≫ (pullback.snd _ _ ≫ mCircToCCircVia q_N π_N hπ_N) ≫
                    pullback.fst p_C cutNerve := by
                  simp only [bToL, lFib, lFibMap, cFibToCut, Category.assoc, pullback.lift_fst,
                    pullback.lift_fst_assoc]
              _ = pullback.fst _ _ ≫ (pullback.fst _ _ ≫ rCircToCCircVia q_M π_M hπ_M) ≫
                    pullback.fst p_C cutNerve := by
                  rw [pullback.condition]
              _ = barFiberToCut q_M π_M hπ_M q_N π_N hπ_N n ≫ pullback.fst p_C _ := by
                  simp only [barFiberToCut, Category.assoc, pullback.lift_fst])
          (by simp [bToL, lFib, lFibMap, cFibToCut, barFiberToCut])
      dsimp only [Φ_L, cProj]
      rw [Category.assoc, Category.assoc, ← Category.assoc (lift _ _),
        CartesianMonoidalCategory.lift_fst, Limits.Pi.lift_comp_π, ← Category.assoc,
        barFiberComparison, Limits.Pi.lift_comp_π, dite_eq_right h1, dite_eq_right h2,
        Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, hidx,
        Category.assoc, Category.assoc, ← Category.assoc (lift _ _),
        CartesianMonoidalCategory.lift_fst, Category.assoc, Category.assoc,
        Limits.Pi.lift_comp_π, ← Category.assoc lFib, ← Category.assoc bToL, hcut]
    · have h1 : (Fin.last (n + 1)).1 ≠ 0 := Nat.succ_ne_zero _
      have h2 : (Fin.last (n + 1)).1 = n + 1 := rfl
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        barFiberComparison, Limits.Pi.lift_comp_π, dite_eq_right h1,
        dite_eq_left h2, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id, Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc]
      congr 1
      exact pullback.hom_ext (by simp [bToL, sLMap, barFiberToLCut, Category.assoc])
        (by simp [bToL, sLMap, barFiberToLCut])
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.lift_fst, ← Category.assoc]
      have h0 : ((⟨0⟩ : ULift.{u} (Fin (n + 2))).down.1 = 0) := rfl
      rw [barFiberComparison, Limits.Pi.lift_comp_π, dite_eq_left h0, Category.assoc,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, ← Category.assoc]
      congr 1
      exact pullback.hom_ext (by simp [bToR, sRMap, barFiberToRCut, Category.assoc])
        (by simp [bToR, sRMap, barFiberToRCut])
    · apply Limits.Pi.hom_ext; intro j
      have h1 : (j.down.1 + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
      have h2 : (j.down.1 + 1 : ℕ) ≠ n + 1 := fun h ↦ Nat.ne_of_lt j.down.2 (Nat.succ.inj h)
      have hidx : (⟨j.down.1 + 1 - 1, by omega⟩ : Fin n) = j.down :=
        Fin.ext (Nat.add_sub_cancel _ 1)
      have hcut : bToR ≫ rFib ≫ cFibToCut p_C n = barFiberToCut q_M π_M hπ_M q_N π_N hπ_N n :=
        pullback.hom_ext (by simp [bToR, rFib, rFibMap, cFibToCut, barFiberToCut, Category.assoc])
          (by simp [bToR, rFib, rFibMap, cFibToCut, barFiberToCut])
      dsimp only [Φ_R, cProj]
      rw [Category.assoc, Category.assoc, ← Category.assoc (lift _ _),
        CartesianMonoidalCategory.lift_snd, Limits.Pi.lift_comp_π, ← Category.assoc,
        barFiberComparison, Limits.Pi.lift_comp_π, dite_eq_right h1, dite_eq_right h2,
        Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, hidx,
        Category.assoc, Category.assoc, ← Category.assoc (lift _ _),
        CartesianMonoidalCategory.lift_snd, Category.assoc, Category.assoc,
        Limits.Pi.lift_comp_π, ← Category.assoc rFib, ← Category.assoc bToR, hcut]

/-- Existence of a canonical fiber decomposition `e_n : ∏ (ℳ, 𝒞^n, 𝒩) ⟶ q⁻¹{[n]}`. -/
theorem exists_isBarFiberDecomposition {C_tens M_tens N_tens : SSet.{u}}
    [C_tens.Quasicategory] [M_tens.Quasicategory] [N_tens.Quasicategory]
    {p_C : C_tens ⟶ assocNerve.{u}} (hp_C : IsOperadCocartesianFibration assocNerveProj p_C)
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsOperadCocartesianFibration rmNerveProj q_M)
    {π_M : pullback q_M inclAssocRM ⟶ C_tens} (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (hπ_M_tk : IsTrivialKanFibration π_M)
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsOperadCocartesianFibration lmNerveProj q_N)
    {π_N : pullback q_N inclAssocLM ⟶ C_tens} (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM)
    (hπ_N_tk : IsTrivialKanFibration π_N) (n : ℕ) :
    ∃ e_n, IsBarFiberDecomposition q_M π_M hπ_M q_N π_N hπ_N n e_n := by
  have hbar_coc := (isCocartesianFibration_barProj hp_C.1 hq_M.1 hπ_M hπ_M_tk hq_N.1 hπ_N hπ_N_tk).1
  have : InnerFibration (barProj q_M π_M hπ_M q_N π_N hπ_N) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hbar_coc).1
  have : InnerFibration p_C :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge p_C).1 hp_C.1).1
  have : InnerFibration q_M :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge q_M).1 hq_M.1).1
  have : InnerFibration q_N :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge q_N).1 hq_N.1).1
  have : (strictFiber (barProj q_M π_M hπ_M q_N π_N hπ_N) (deltaOpVertex n)).Quasicategory :=
    quasicategory_strictFiber _
  have : (strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj)).Quasicategory :=
    quasicategory_strictFiber _
  have : (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1)))).Quasicategory :=
    quasicategory_strictFiber _
  have : (strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)).Quasicategory :=
    quasicategory_strictFiber _
  have : (∏ᶜ barFactors
      (strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj))
      (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))))
      (strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)) n).Quasicategory := by
    refine HigherToposTheory.quasicategory_pi_of_factors fun i ↦ ?_
    dsimp [barFactors]; split_ifs <;> infer_instance
  obtain ⟨fM, HM, hfM⟩ := exists_isEdgeTransport hq_M.1 (nerve.edgeMk (rcutModProj n))
  choose fC HC hfC using fun j : Fin n ↦ exists_isEdgeTransport hp_C.1 (nerve.edgeMk (cutFactorProj n ⟨j⟩))
  obtain ⟨fN, HN, hfN⟩ := exists_isEdgeTransport hq_N.1 (nerve.edgeMk (lcutModProj n))
  let Φ := barFiberComparison q_M π_M hπ_M q_N π_N hπ_N n fM fC fN
  have hΦ : categoricalEquivalences Φ :=
    categoricalEquivalences_barFiberComparison hp_C hq_M hπ_M hπ_M_tk hq_N hπ_N hπ_N_tk n
      ((isEdgeTransport_iff_spec _ _).2 ⟨HM, hfM⟩)
      (fun j ↦ (isEdgeTransport_iff_spec _ _).2 ⟨HC j, hfC j⟩)
      ((isEdgeTransport_iff_spec _ _).2 ⟨HN, hfN⟩)
  obtain ⟨e_n, hΦe, heΦ⟩ := (SSet.categoricalEquivalences_iff_exists_inverse Φ).1 hΦ
  have he_cat : categoricalEquivalences e_n :=
    (SSet.categoricalEquivalences_iff_exists_inverse e_n).2 ⟨Φ, heΦ, hΦe⟩
  have heΦ' : AreHomotopic (e_n ≫ Φ) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heΦ
  refine ⟨e_n, (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences e_n).2 he_cat,
    fun fM' hfM' ↦ ?_, fun j fC' hfC' ↦ ?_, fun fN' hfN' ↦ ?_⟩
  · have h1 := heΦ'.comp_right (Limits.Pi.π _ ⟨0⟩)
    rw [Category.assoc, Category.id_comp] at h1
    have hcomp : Φ ≫ Limits.Pi.π _ ⟨0⟩ = barFiberToRCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fM := by
      have h0 : ((⟨0⟩ : ULift.{u} (Fin (n + 2))).down.1 = 0) := rfl
      dsimp only [Φ, barFiberComparison]
      rw [Limits.Pi.lift_comp_π, dite_eq_left h0]
      exact congrArg (barFiberToRCut q_M π_M hπ_M q_N π_N hπ_N n ≫ ·) (Category.comp_id fM)
    rw [hcomp] at h1
    have htrans0 := (((isEdgeTransport_iff_spec _ _).1 hfM').choose_spec.areHomotopic hq_M.1 hfM).comp_left
      (e_n ≫ barFiberToRCut q_M π_M hπ_M q_N π_N hπ_N n)
    have hL : (e_n ≫ barFiberToRCut q_M π_M hπ_M q_N π_N hπ_N n) ≫ fM' =
        e_n ≫ barFiberToRCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fM' := Category.assoc _ _ _
    have hR : (e_n ≫ barFiberToRCut q_M π_M hπ_M q_N π_N hπ_N n) ≫ fM =
        e_n ≫ barFiberToRCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fM := Category.assoc _ _ _
    exact (hL ▸ hR ▸ htrans0).trans h1
  · have h1' : (j.1 + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
    have h2' : (j.1 + 1 : ℕ) ≠ n + 1 := fun h ↦ Nat.ne_of_lt j.2 (Nat.succ.inj h)
    have hCeq : barFactors
        (strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj))
        (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))))
        (strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)) n ⟨⟨j.1 + 1, by omega⟩⟩ =
        strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))) := by
      dsimp only [barFactors]; rw [ite_eq_right h1', ite_eq_right h2']
    have h1 := heΦ'.comp_right (Limits.Pi.π _ ⟨⟨j.1 + 1, by omega⟩⟩ ≫ eqToHom hCeq)
    rw [Category.assoc, Category.id_comp] at h1
    have hidx : (⟨j.1 + 1 - 1, by omega⟩ : Fin n) = j := Fin.ext (Nat.add_sub_cancel _ 1)
    have hcomp : Φ ≫ Limits.Pi.π _ ⟨⟨j.1 + 1, by omega⟩⟩ ≫ eqToHom hCeq =
        barFiberToCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fC j := by
      dsimp only [Φ, barFiberComparison]
      rw [← Category.assoc, Limits.Pi.lift_comp_π, dite_eq_right h1', dite_eq_right h2',
        Category.assoc]
      congr 1
      exact (Category.assoc _ _ _).trans
        ((congrArg (fC _ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
          ((Category.comp_id _).trans (congrArg fC hidx)))
    rw [hcomp] at h1
    have htrans0 := (((isEdgeTransport_iff_spec _ _).1 hfC').choose_spec.areHomotopic hp_C.1 (hfC j)).comp_left
      (e_n ≫ barFiberToCut q_M π_M hπ_M q_N π_N hπ_N n)
    have hL : (e_n ≫ barFiberToCut q_M π_M hπ_M q_N π_N hπ_N n) ≫ fC' =
        e_n ≫ barFiberToCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fC' := Category.assoc _ _ _
    have hR : (e_n ≫ barFiberToCut q_M π_M hπ_M q_N π_N hπ_N n) ≫ fC j =
        e_n ≫ barFiberToCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fC j := Category.assoc _ _ _
    exact (hL ▸ hR ▸ htrans0).trans h1
  · have h1' : (Fin.last (n + 1)).1 ≠ 0 := Nat.succ_ne_zero _
    have h2' : (Fin.last (n + 1)).1 = n + 1 := rfl
    have hNeq : barFactors
        (strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj))
        (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))))
        (strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)) n ⟨Fin.last (n + 1)⟩ =
        strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj) := by
      dsimp only [barFactors]; rw [ite_eq_right h1', ite_eq_left h2']
    have h1 := heΦ'.comp_right (Limits.Pi.π _ ⟨Fin.last (n + 1)⟩ ≫ eqToHom hNeq)
    rw [Category.assoc, Category.id_comp] at h1
    have hcomp : Φ ≫ Limits.Pi.π _ ⟨Fin.last (n + 1)⟩ ≫ eqToHom hNeq =
        barFiberToLCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fN := by
      dsimp only [Φ, barFiberComparison]
      rw [← Category.assoc, Limits.Pi.lift_comp_π, dite_eq_right h1', dite_eq_left h2',
        Category.assoc]
      congr 1
      exact (Category.assoc _ _ _).trans
        ((congrArg (fN ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
          (Category.comp_id _))
    rw [hcomp] at h1
    have htrans0 := (((isEdgeTransport_iff_spec _ _).1 hfN').choose_spec.areHomotopic hq_N.1 hfN).comp_left
      (e_n ≫ barFiberToLCut q_M π_M hπ_M q_N π_N hπ_N n)
    have hL : (e_n ≫ barFiberToLCut q_M π_M hπ_M q_N π_N hπ_N n) ≫ fN' =
        e_n ≫ barFiberToLCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fN' := Category.assoc _ _ _
    have hR : (e_n ≫ barFiberToLCut q_M π_M hπ_M q_N π_N hπ_N n) ≫ fN =
        e_n ≫ barFiberToLCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fN := Category.assoc _ _ _
    exact (hL ▸ hR ▸ htrans0).trans h1

/-- Any two canonical fiber decompositions `e_n, e_n' : ∏ (ℳ, 𝒞^n, 𝒩) ⟶ q⁻¹{[n]}` are
homotopic. -/
theorem areHomotopic_of_isBarFiberDecomposition {C_tens M_tens N_tens : SSet.{u}}
    [C_tens.Quasicategory] [M_tens.Quasicategory] [N_tens.Quasicategory]
    {p_C : C_tens ⟶ assocNerve.{u}} (hp_C : IsOperadCocartesianFibration assocNerveProj p_C)
    {q_M : M_tens ⟶ rmNerve.{u}} (hq_M : IsOperadCocartesianFibration rmNerveProj q_M)
    {π_M : pullback q_M inclAssocRM ⟶ C_tens} (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (hπ_M_tk : IsTrivialKanFibration π_M)
    {q_N : N_tens ⟶ lmNerve.{u}} (hq_N : IsOperadCocartesianFibration lmNerveProj q_N)
    {π_N : pullback q_N inclAssocLM ⟶ C_tens} (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM)
    (hπ_N_tk : IsTrivialKanFibration π_N) {n : ℕ}
    {e_n e_n' : (∏ᶜ barFactors
        (strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj))
        (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))))
        (strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)) n) ⟶
      strictFiber (barProj q_M π_M hπ_M q_N π_N hπ_N) (deltaOpVertex n)}
    (he : IsBarFiberDecomposition q_M π_M hπ_M q_N π_N hπ_N n e_n)
    (he' : IsBarFiberDecomposition q_M π_M hπ_M q_N π_N hπ_N n e_n') :
    AreHomotopic e_n e_n' := by
  have hbar_coc := (isCocartesianFibration_barProj hp_C.1 hq_M.1 hπ_M hπ_M_tk hq_N.1 hπ_N hπ_N_tk).1
  have : InnerFibration (barProj q_M π_M hπ_M q_N π_N hπ_N) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hbar_coc).1
  have : InnerFibration p_C :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge p_C).1 hp_C.1).1
  have : InnerFibration q_M :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge q_M).1 hq_M.1).1
  have : InnerFibration q_N :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge q_N).1 hq_N.1).1
  have : (strictFiber (barProj q_M π_M hπ_M q_N π_N hπ_N) (deltaOpVertex n)).Quasicategory :=
    quasicategory_strictFiber _
  have : (strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj)).Quasicategory :=
    quasicategory_strictFiber _
  have : (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1)))).Quasicategory :=
    quasicategory_strictFiber _
  have : (strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)).Quasicategory :=
    quasicategory_strictFiber _
  have hqfac : ∀ i, (barFactors
      (strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj))
      (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))))
      (strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)) n i).Quasicategory := fun i ↦ by
    dsimp [barFactors]; split_ifs <;> infer_instance
  obtain ⟨fM, HM, hfM⟩ := exists_isEdgeTransport hq_M.1 (nerve.edgeMk (rcutModProj n))
  choose fC HC hfC using fun j : Fin n ↦ exists_isEdgeTransport hp_C.1 (nerve.edgeMk (cutFactorProj n ⟨j⟩))
  obtain ⟨fN, HN, hfN⟩ := exists_isEdgeTransport hq_N.1 (nerve.edgeMk (lcutModProj n))
  let Φ := barFiberComparison q_M π_M hπ_M q_N π_N hπ_N n fM fC fN
  have hΦ : categoricalEquivalences Φ :=
    categoricalEquivalences_barFiberComparison hp_C hq_M hπ_M hπ_M_tk hq_N hπ_N hπ_N_tk n
      ((isEdgeTransport_iff_spec _ _).2 ⟨HM, hfM⟩)
      (fun j ↦ (isEdgeTransport_iff_spec _ _).2 ⟨HC j, hfC j⟩)
      ((isEdgeTransport_iff_spec _ _).2 ⟨HN, hfN⟩)
  let F := barFactors
    (strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj))
    (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))))
    (strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)) n
  have hcomp (d) (hd : IsBarFiberDecomposition q_M π_M hπ_M q_N π_N hπ_N n d) :
      AreHomotopic (d ≫ Φ) (𝟙 (∏ᶜ F)) := by
    have hl : d ≫ Φ = Limits.Pi.lift fun i ↦ d ≫ Φ ≫ Limits.Pi.π F i :=
      Limits.Pi.hom_ext _ _ fun i ↦ by rw [Limits.Pi.lift_comp_π, Category.assoc]
    have hr : 𝟙 (∏ᶜ F) = Limits.Pi.lift fun i ↦ Limits.Pi.π F i :=
      Limits.Pi.hom_ext _ _ fun i ↦ by rw [Category.id_comp, Limits.Pi.lift_comp_π]
    rw [hl, hr]
    refine areHomotopic_piLift' fun i ↦ ?_
    dsimp only [Φ, barFiberComparison]
    rw [Limits.Pi.lift_comp_π]
    by_cases h0 : i.down.1 = 0
    · rw [dite_eq_left h0]
      have hi : i = ⟨0⟩ := ULift.ext (Fin.ext h0); subst hi
      have hL : d ≫ barFiberToRCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fM ≫
          eqToHom (rfl : strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj) = F ⟨0⟩) =
          d ≫ barFiberToRCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fM :=
        congrArg (d ≫ barFiberToRCut q_M π_M hπ_M q_N π_N hπ_N n ≫ ·) (Category.comp_id fM)
      exact hL.symm ▸ (hd.2.1 fM ((isEdgeTransport_iff_spec _ _).2 ⟨HM, hfM⟩))
    · rw [dite_eq_right h0]
      by_cases hn : i.down.1 = n + 1
      · rw [dite_eq_left hn]
        have hi : i = ⟨Fin.last (n + 1)⟩ := ULift.ext (Fin.ext hn); subst hi
        have hNeq : strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj) = F ⟨Fin.last (n + 1)⟩ := by
          dsimp only [F, barFactors]; rw [ite_eq_right h0, ite_eq_left hn]
        have h' := (hd.2.2.2 fN ((isEdgeTransport_iff_spec _ _).2 ⟨HN, hfN⟩)).comp_right (eqToHom hNeq)
        have hL : (d ≫ barFiberToLCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fN) ≫ eqToHom hNeq =
            d ≫ barFiberToLCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fN ≫ eqToHom hNeq :=
          (Category.assoc _ _ _).trans (congrArg (d ≫ ·) (Category.assoc _ _ _))
        have hR : (Limits.Pi.π F ⟨Fin.last (n + 1)⟩ ≫ eqToHom hNeq.symm) ≫ eqToHom hNeq =
            Limits.Pi.π F ⟨Fin.last (n + 1)⟩ := by
          rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        exact hL ▸ hR ▸ h'
      · rw [dite_eq_right hn]
        let j : Fin n := ⟨i.down.1 - 1, by omega⟩
        have hi : (⟨⟨j.1 + 1, by omega⟩⟩ : ULift.{u} (Fin (n + 2))) = i :=
          ULift.ext (Fin.ext (by dsimp [j]; omega))
        have hCeq : strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))) = F i := by
          dsimp only [F, barFactors]; rw [ite_eq_right h0, ite_eq_right hn]
        have h' := (hd.2.2.1 j (fC j) ((isEdgeTransport_iff_spec _ _).2 ⟨HC j, hfC j⟩)).comp_right
          (eqToHom hCeq)
        have hpi_cancel : ∀ (a b : ULift.{u} (Fin (n + 2))) (hab : a = b)
            (h1 : F a = strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))))
            (h2 : strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))) = F b),
            (Limits.Pi.π F a ≫ eqToHom h1) ≫ eqToHom h2 = Limits.Pi.π F b := by
          rintro a _ rfl h1 h2; simp
        have hR := hpi_cancel ⟨⟨j.1 + 1, by omega⟩⟩ i hi
          (by dsimp only [F, barFactors]; rw [ite_eq_right (Nat.succ_ne_zero _),
            ite_eq_right (fun h ↦ Nat.ne_of_lt j.2 (Nat.succ.inj h))]) hCeq
        have hL : (d ≫ barFiberToCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fC j) ≫ eqToHom hCeq =
            d ≫ barFiberToCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fC ⟨i.down.1 - 1, by omega⟩ ≫
              eqToHom hCeq :=
          (Category.assoc _ _ _).trans (congrArg (d ≫ ·) (Category.assoc _ _ _))
        exact hL ▸ hR ▸ h'
  have : (∏ᶜ F).Quasicategory := HigherToposTheory.quasicategory_pi_of_factors hqfac
  exact areHomotopic_of_comp_right' hΦ ((hcomp e_n he).trans (hcomp e_n' he').symm)

end HigherAlgebra.RelativeTensor.BarUniversalProperty
