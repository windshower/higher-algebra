module

public import HigherAlgebra.Module.OperadicModuleTildeAlgebras.InertPullbackLimits
public import HigherAlgebra.Module.OperadicModuleTildeAlgebras.LeftKanCylinder
public import HigherAlgebra.Module.OperadicModuleTildeAlgebras.PushforwardReduction
public import HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
import HigherAlgebra.Adjunction.UniversalArrowRestriction
import HigherAlgebra.Fibrations.CartesianPostcomposition
import HigherAlgebra.Limits.ArrowKanExtension
import HigherAlgebra.MarkedSimplicialSet.LeftMarkedAnodyne
import HigherAlgebra.Operad.FinalObjects
import HigherAlgebra.Operad.InitialObjects
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Pointed.InitialFinal
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.DiscreteCommaLimits
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MappingSpaceOver
import HigherAlgebra.SimplicialSet.FibrationBaseChange
import HigherAlgebra.SimplicialSet.LeftConePoint
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.UniversalArrows
import HigherToposTheory.Chapter7.NervePointedObjects
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import LeanFormalizations.Quasicategories.SubcomplexRangePushout

/-!
# Equivalence between algebras in `Mod_O(C)^⊗` and arrows in `Alg_{/O}(C)` (HA 3.4.1.3)

This module completes the proof of Higher Algebra, Proposition 3.4.1.3:
for a coherent ∞-operad `r : O ⟶ N(Fin∗)` and an operad fibration `q : C ⟶ O`, the canonical map
`θ : Alg_{/O}(Mod_O(C)^⊗) ⟶ Fun(Δ¹, Alg_{/O}(C))` induced by `γ_O : O ⊗ Δ¹ ⟶ K_O` is a
categorical equivalence.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsCocartesianEdge IsCofinal IsEquivalenceEdge IsRightAnodyne
  evalAtVertex fullSubcategory intervalMax isCocartesianEdge_iff_hasLift_firstOuterHorn
  isCocartesianFibration_iff_exists_isCocartesianEdge
  isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations
  isCofinal_iff_isRightAnodyne_of_mono isCofinal_of_isCategoricalEquivalence
  isCofinal_of_isRightAnodyne isLeftAnodyne_iff_leftAnodyneExtensions
  isLeftAnodyne_iff_op_isRightAnodyne isLeftCofinal_iff_isCofinal_opFunctor
  isLeftCofinal_iff_isWeaklyContractible_pullback isProper_of_isRightFibration
  isRightAnodyne_iff_rightAnodyneExtensions isRightAnodyne_of_isPushout
  isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences nerveEdge
  oppositeLimitConeDiagram quasicategory_op simplicialGeometricWeakEquivalences
  simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr simplicialJoinStdIso
  simplicialLeftCone simplicialLeftConeDiagram simplicialLeftConeFunctor
  simplicialLeftConeOpIso simplicialLeftConePoint simplicialOvercategory
  simplicialOvercategoryHomEquiv simplicialOvercategoryPostcomp
  simplicialOvercategoryProjection simplicialRightConeFunctor
  trivialKanFibrations trivialKanFibrations_eq_rlp_monomorphisms
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram
  isRelativeColimitDiagram_iff_relativeColimits)
open LeanFormalizations.Quasicategories (IsPointed IsLeftCofinal
  IsWeaklyContractible innerFibrations_iff_op_innerFibrations
  isLeftCofinal_of_leftAnodyne
  leftAnodyneExtensions rightAnodyneExtensions simplicialJoinOpIso_naturality)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Module.OperadicModuleTildeAlgebras

noncomputable section

/-! ### Section 1: Relative limit invariance and extension along left cofinal maps -/

section LeftCofinalLimits

variable {A B D E : SSet.{u}}

private theorem oppositeLimitConeDiagram_map_comp' (j : A ⟶ B) (c : simplicialLeftCone B ⟶ D) :
    oppositeLimitConeDiagram (simplicialLeftConeFunctor.map j ≫ c) =
      simplicialRightConeFunctor.map (opFunctor.map j) ≫
        oppositeLimitConeDiagram c := by
  have h : opFunctor.map (simplicialLeftConeFunctor.map j) ≫ (simplicialLeftConeOpIso B).hom =
      (simplicialLeftConeOpIso A).hom ≫
        simplicialRightConeFunctor.map (opFunctor.map j) := by
    have h₁ := simplicialJoinOpIso_naturality (𝟙 (Δ[0] : SSet.{u})) j
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ?_
    refine (Functor.map_comp simplicialJoinBifunctor _ _).symm.trans
      (Eq.trans ?_ (Functor.map_comp simplicialJoinBifunctor _ _))
    congr 1
  rw [oppositeLimitConeDiagram, oppositeLimitConeDiagram, Functor.map_comp, Iso.inv_comp_eq,
    ← reassoc_of% h, Iso.hom_inv_id_assoc]

/-- Relative limits are invariant under restriction along any left cofinal map `j : A ⟶ B`. -/
theorem isRelativeLimitDiagram_iff_of_isLeftCofinal [D.Quasicategory] [E.Quasicategory]
    (p : D ⟶ E) [InnerFibration p] {j : A ⟶ B} (hj : IsLeftCofinal j)
    (c : simplicialLeftCone B ⟶ D) :
    IsRelativeLimitDiagram p c ↔
      IsRelativeLimitDiagram p (simplicialLeftConeFunctor.map j ≫ c) := by
  have : D.op.Quasicategory := quasicategory_op
  have : E.op.Quasicategory := quasicategory_op
  have : InnerFibration (opFunctor.map p) := (innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations p).1 (mem_innerFibrations p))
  have hj' : IsCofinal (opFunctor.map j) := (isLeftCofinal_iff_isCofinal_opFunctor j).1 hj
  refine (isRelativeColimitDiagram_iff_relativeColimits _ _).trans
    ((trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
      (opFunctor.map p) hj' (oppositeLimitConeDiagram c)).trans
        (Iff.trans ?_ (isRelativeColimitDiagram_iff_relativeColimits _ _).symm))
  exact iff_of_eq (congrArg (HigherToposTheory.IsRelativeColimitDiagram (opFunctor.map p))
    (oppositeLimitConeDiagram_map_comp' j c).symm)

/-- A relative limit cone on `A` extends to a relative limit cone on `B` along any left cofinal map
`j : A ⟶ B`. -/
theorem exists_leftCone_extension_of_isLeftCofinal [D.Quasicategory] [E.Quasicategory]
    (p : D ⟶ E) [InnerFibration p] {j : A ⟶ B} (hj : IsLeftCofinal j)
    (a : simplicialLeftCone A ⟶ D) (f : B ⟶ D) (b : simplicialLeftCone B ⟶ E)
    (h₁ : simplicialLeftConeDiagram.app A ≫ a = j ≫ f)
    (h₂ : a ≫ p = simplicialLeftConeFunctor.map j ≫ b)
    (h₃ : f ≫ p = simplicialLeftConeDiagram.app B ≫ b)
    (ha : IsRelativeLimitDiagram p a) :
    ∃ c : simplicialLeftCone B ⟶ D,
      simplicialLeftConeDiagram.app B ≫ c = f ∧ c ≫ p = b ∧ IsRelativeLimitDiagram p c := by
  have hj' : IsCofinal (opEquivalence.functor.map j) :=
    (isLeftCofinal_iff_isCofinal_opFunctor j).1 hj
  obtain ⟨E', i', q', hi', hq', hfac'⟩ :=
    (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations (opEquivalence.functor.map j)).1 hj'
  let E₀ : SSet.{u} := opEquivalence.inverse.obj E'
  let i : A ⟶ E₀ := (opEquivalence.unitIso.hom.app A) ≫ opEquivalence.inverse.map i'
  let qE : E₀ ⟶ B := opEquivalence.inverse.map q' ≫ (opEquivalence.unitIso.inv.app B)
  have hfac : i ≫ qE = j := by
    dsimp only [i, qE]
    rw [Category.assoc, ← opEquivalence.inverse.map_comp_assoc, hfac']
    have hnat : opEquivalence.inverse.map (opEquivalence.functor.map j) ≫
        opEquivalence.unitIso.inv.app B = opEquivalence.unitIso.inv.app A ≫ j :=
      opEquivalence.unitIso.inv.naturality j
    rw [hnat, Iso.hom_inv_id_app_assoc]
  have hi : leftAnodyneExtensions i := by
    have hop_nat : opEquivalence.functor.map (opEquivalence.inverse.map i') =
        (opEquivalence.counitIso.hom.app (opEquivalence.functor.obj A)) ≫ i' ≫
          (opEquivalence.counitIso.inv.app E') := by
      have h := opEquivalence.counitIso.hom.naturality i'
      change opEquivalence.functor.map (opEquivalence.inverse.map i') ≫
          opEquivalence.counitIso.hom.app E' =
        opEquivalence.counitIso.hom.app (opEquivalence.functor.obj A) ≫ i' at h
      calc opEquivalence.functor.map (opEquivalence.inverse.map i')
          = (opEquivalence.functor.map (opEquivalence.inverse.map i') ≫
              opEquivalence.counitIso.hom.app E') ≫ opEquivalence.counitIso.inv.app E' := by
            rw [Category.assoc, opEquivalence.counitIso.hom_inv_id_app]
            exact (Category.comp_id _).symm
        _ = (opEquivalence.counitIso.hom.app (opEquivalence.functor.obj A)) ≫ i' ≫
              (opEquivalence.counitIso.inv.app E') := by
            rw [h, Category.assoc]
    have hri' : rightAnodyneExtensions i' := (isRightAnodyne_iff_rightAnodyneExtensions i').1 hi'
    have hri : rightAnodyneExtensions (opFunctor.map (opEquivalence.inverse.map i')) := by
      change rightAnodyneExtensions (opEquivalence.functor.map (opEquivalence.inverse.map i'))
      rw [hop_nat]
      intro X Y r hr
      have := hri' r hr
      infer_instance
    have hli : leftAnodyneExtensions (opEquivalence.inverse.map i') :=
      (LeanFormalizations.Quasicategories.leftAnodyneExtensions_iff_op_rightAnodyneExtensions
        (opEquivalence.inverse.map i')).2 hri
    intro X Y r hr
    have := hli r hr
    infer_instance
  have hqE : trivialKanFibrations qE := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hq' ⊢
    have hqop : (MorphismProperty.monomorphisms SSet).rlp (opEquivalence.inverse.map q') := by
      rw [← LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff]
      have hnat : opEquivalence.functor.map (opEquivalence.inverse.map q') =
          (opEquivalence.counitIso.hom.app E') ≫ q' ≫
            (opEquivalence.counitIso.inv.app (opEquivalence.functor.obj B)) := by
        have h := opEquivalence.counitIso.hom.naturality q'
        change opEquivalence.functor.map (opEquivalence.inverse.map q') ≫
            opEquivalence.counitIso.hom.app (opEquivalence.functor.obj B) =
          opEquivalence.counitIso.hom.app E' ≫ q' at h
        calc opEquivalence.functor.map (opEquivalence.inverse.map q')
            = (opEquivalence.functor.map (opEquivalence.inverse.map q') ≫
                opEquivalence.counitIso.hom.app (opEquivalence.functor.obj B)) ≫
                opEquivalence.counitIso.inv.app (opEquivalence.functor.obj B) := by
              rw [Category.assoc, opEquivalence.counitIso.hom_inv_id_app]
              exact (Category.comp_id _).symm
          _ = (opEquivalence.counitIso.hom.app E') ≫ q' ≫
                (opEquivalence.counitIso.inv.app (opEquivalence.functor.obj B)) := by
              rw [h, Category.assoc]
      change (MorphismProperty.monomorphisms SSet).rlp
        (opEquivalence.functor.map (opEquivalence.inverse.map q'))
      rw [hnat]
      exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
        (MorphismProperty.comp_mem _ _ _ hq' (MorphismProperty.of_isIso _ _))
    exact MorphismProperty.comp_mem _ _ _ hqop (MorphismProperty.of_isIso _ _)
  obtain ⟨cE, hcE_i, hcE_diag, hcE_p⟩ := exists_leftCone_extension p hi a (qE ≫ f)
    (simplicialLeftConeFunctor.map qE ≫ b)
    (by rw [h₁, ← Category.assoc, hfac])
    (by rw [h₂, ← CategoryTheory.Functor.map_comp_assoc, hfac])
    (by rw [Category.assoc, h₃, ← simplicialLeftConeDiagram.naturality_assoc]; rfl)
  have hcE_lim : IsRelativeLimitDiagram p cE :=
    (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions p hi cE).2 (hcE_i.symm ▸ ha)
  have hqE_rlp : (MorphismProperty.monomorphisms SSet).rlp qE :=
    trivialKanFibrations_eq_rlp_monomorphisms.le _ hqE
  have sqS : CommSq (initial.to E₀) (initial.to B) qE (𝟙 B) := ⟨initialIsInitial.hom_ext _ _⟩
  have : Mono (initial.to B) := inferInstance
  have : sqS.HasLift := (hqE_rlp _ inferInstance).sq_hasLift sqS
  let s : B ⟶ E₀ := sqS.lift
  have hs : s ≫ qE = 𝟙 B := sqS.fac_right
  have hqE_cat : categoricalEquivalences qE := SSet.categoricalEquivalence_of_rlp_monomorphisms hqE_rlp
  have hs_cat : categoricalEquivalences s := by
    refine categoricalEquivalences.of_postcomp s qE hqE_cat ?_
    rw [hs]; exact MorphismProperty.of_isIso categoricalEquivalences _
  have hs_left : IsLeftCofinal s := by
    rw [isLeftCofinal_iff_isCofinal_opFunctor]
    exact isCofinal_of_isCategoricalEquivalence
      (HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        ((SSet.categoricalEquivalences_op_iff s).2 hs_cat))
  refine ⟨simplicialLeftConeFunctor.map s ≫ cE, ?_, ?_, ?_⟩
  · rw [← simplicialLeftConeDiagram.naturality_assoc, hcE_diag]
    change (s ≫ qE) ≫ f = f
    rw [hs, Category.id_comp]
  · rw [Category.assoc, hcE_p, ← CategoryTheory.Functor.map_comp_assoc, hs,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · exact (isRelativeLimitDiagram_iff_of_isLeftCofinal p hs_left cE).1 hcE_lim

end LeftCofinalLimits

/-! ### Section 2: Pointed ∞-operads and `OPointed` -/

section PointedOperad

variable {O : SSet.{u}} [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}

/-- In a pointed ∞-operad, an object is initial if and only if it lies over `⟨0⟩`. -/
theorem isInitial_iff_over_zero (hr : IsInfinityOperad r) (hPt : IsPointed O) (x : O _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial O x ↔
      r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) := by
  obtain ⟨final_iff, _, _, _⟩ := finalObjectsOfOperad O r hr
  obtain ⟨z, hz_init, hz_final⟩ := hPt
  constructor
  · intro hx
    obtain ⟨e, he1, he0⟩ := hz_init.exists_hom x
    have hx_final : LeanFormalizations.Quasicategories.IsFinal O x :=
      (HigherAlgebra.Pointed.isZero_initial_of_final_to_initial hx hz_final e he1 he0).2
    exact (final_iff x).1 hx_final
  · intro hx
    have hx_final : LeanFormalizations.Quasicategories.IsFinal O x := (final_iff x).2 hx
    obtain ⟨e, he1, he0⟩ := hz_final.exists_hom x
    exact (HigherAlgebra.Pointed.isZero_final_of_final_to_initial hz_init hx_final e he1 he0).1

/-- In a pointed ∞-operad, target evaluation `ePointed : OPointed r ⟶ O` is a trivial Kan
fibration. -/
theorem trivialKanFibrations_ePointed (hr : IsInfinityOperad r) (hPt : IsPointed O) :
    trivialKanFibrations (ePointed r) := by
  have ⟨z, hz_init, _⟩ := hPt
  refine HigherAlgebra.Limits.trivialKanFibrations_evalAtVertex_one ⟨z, hz_init⟩ fun g ↦ ?_
  rw [HigherAlgebra.Limits.isPointwiseLeftKan_targetVertex_iff]
  change r.app (op ⦋0⦌) (HigherToposTheory.edgeSource
    ((functionSpaceVertexEquiv Δ[1] O).symm (functionSpaceVertexEquiv Δ[1] O g))) =
      ComposableArrows.mk₀ (FinitePointed.obj 0) ↔
    LeanFormalizations.Quasicategories.IsInitial O (g.app (op ⦋0⦌) v0)
  rw [Equiv.symm_apply_apply]
  have hsrc : HigherToposTheory.edgeSource g = g.app (op ⦋0⦌) v0 := rfl
  rw [hsrc, isInitial_iff_over_zero hr hPt]

/-- Any section `sSec : O ⟶ OPointed r` of `ePointed r` is a categorical equivalence. -/
theorem categoricalEquivalences_sSec (hr : IsInfinityOperad r) (hPt : IsPointed O)
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O) :
    categoricalEquivalences sSec := by
  have he : categoricalEquivalences (ePointed r) :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms.le _ (trivialKanFibrations_ePointed hr hPt))
  refine categoricalEquivalences.of_postcomp sSec (ePointed r) he ?_
  rw [hsSec]
  exact MorphismProperty.of_isIso categoricalEquivalences _

end PointedOperad

/-! ### Section 3: Semi-inert pushouts in `Fin∗` -/

section SemiInertPushout

/-- The subset of ordinary elements of `N` not hit by `α_bar : M ⟶ N`. -/
def semiInertComplementSet {M N : FinitePointed.{u}} (α_bar : M ⟶ N) :
    Finset (Fin N.arity) :=
  Finset.univ.filter fun j ↦ ∀ i : ULift.{u} (Fin M.arity), α_bar.toFun (some i) ≠ some ⟨j⟩

/-- The pushout object `⟨k⟩` of `⟨0⟩ ← ⟨m⟩ --α_bar--> ⟨n⟩` in `Fin∗`. -/
def semiInertPushoutObj {M N : FinitePointed.{u}} (α_bar : M ⟶ N) : FinitePointed.{u} :=
  FinitePointed.obj (semiInertComplementSet α_bar).card

/-- The inert projection `β_bar : N ⟶ semiInertPushoutObj α_bar` killing the image of `α_bar`. -/
def semiInertPushoutMap {M N : FinitePointed.{u}} (α_bar : M ⟶ N) :
    N ⟶ semiInertPushoutObj α_bar :=
  let S := semiInertComplementSet α_bar
  let eS : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  ⟨fun x ↦ match x with
    | none => none
    | some j => if h : j.down ∈ S then some ⟨eS.symm ⟨j.down, h⟩⟩ else none,
   rfl⟩

theorem isInert_semiInertPushoutMap {M N : FinitePointed.{u}} (α_bar : M ⟶ N) :
    FinitePointed.IsInert (semiInertPushoutMap α_bar) := by
  let S := semiInertComplementSet α_bar
  let eS : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  intro l
  refine ⟨some ⟨(eS l.down).1⟩, ?_, ?_⟩
  · change (if h : (eS l.down).1 ∈ S then some ⟨eS.symm ⟨(eS l.down).1, h⟩⟩ else none) = some l
    rw [dite_eq_left (eS l.down).2]
    congr 1; apply ULift.ext; exact eS.symm_apply_apply l.down
  · intro x hx
    cases x with
    | none => exact absurd hx (Option.some_ne_none _).symm
    | some j =>
      change (if h : j.down ∈ S then some ⟨eS.symm ⟨j.down, h⟩⟩ else none) = some l at hx
      split_ifs at hx with h
      have h1 : eS.symm ⟨j.down, h⟩ = l.down := congrArg ULift.down (Option.some.inj hx)
      have h2 : (⟨j.down, h⟩ : S) = eS l.down := (eS.symm_apply_eq).1 h1
      congr 1; apply ULift.ext; exact congrArg Subtype.val h2

theorem semiInertPushoutMap_toFun_eq_none_iff {M N : FinitePointed.{u}} (α_bar : M ⟶ N)
    (j : ULift.{u} (Fin N.arity)) :
    (semiInertPushoutMap α_bar).toFun (some j) = none ↔
      ∃ i : ULift.{u} (Fin M.arity), α_bar.toFun (some i) = some j := by
  let S := semiInertComplementSet α_bar
  change (if h : j.down ∈ S then _ else none) = none ↔ _
  split_ifs with h
  · constructor
    · intro hne; exact hne.elim
    · rintro ⟨i, hi⟩
      have hS := (Finset.mem_filter.1 h).2 i
      exact absurd hi hS
  · constructor
    · intro _
      by_contra hno
      push Not at hno
      exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hno⟩)
    · intro _; rfl

/-- The zero morphism `M ⟶ A` in `Fin∗` sending everything to `none`. -/
def finitePointedZeroHom (M A : FinitePointed.{u}) : M ⟶ A :=
  ⟨fun _ ↦ none, rfl⟩

theorem comp_semiInertPushoutMap_eq_zero {M N : FinitePointed.{u}} (α_bar : M ⟶ N) :
    α_bar ≫ semiInertPushoutMap α_bar = finitePointedZeroHom M (semiInertPushoutObj α_bar) := by
  apply Pointed.Hom.ext; funext x
  cases x with
  | none =>
    change (semiInertPushoutMap α_bar).toFun (α_bar.toFun none) = none
    rw [α_bar.map_point]; rfl
  | some i =>
    change (semiInertPushoutMap α_bar).toFun (α_bar.toFun (some i)) = none
    cases h : α_bar.toFun (some i) with
    | none => rfl
    | some j => exact (semiInertPushoutMap_toFun_eq_none_iff α_bar j).2 ⟨i, h⟩

theorem comp_eq_zero_iff_existsUnique_factor {M N A : FinitePointed.{u}} (α_bar : M ⟶ N)
    (g : N ⟶ A) :
    α_bar ≫ g = finitePointedZeroHom M A ↔
      ∃! h : semiInertPushoutObj α_bar ⟶ A, semiInertPushoutMap α_bar ≫ h = g := by
  let S := semiInertComplementSet α_bar
  let eS : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  constructor
  · intro hg
    let h : semiInertPushoutObj α_bar ⟶ A :=
      ⟨fun x ↦ match x with
        | none => none
        | some l => g.toFun (some ⟨(eS l.down).1⟩),
       rfl⟩
    refine ⟨h, ?_, ?_⟩
    · apply Pointed.Hom.ext; funext x
      cases x with
      | none =>
        change h.toFun ((semiInertPushoutMap α_bar).toFun none) = g.toFun none
        rw [(semiInertPushoutMap α_bar).map_point, h.map_point, g.map_point]
      | some j =>
        change h.toFun (if hmem : j.down ∈ S then some ⟨eS.symm ⟨j.down, hmem⟩⟩ else none) =
          g.toFun (some j)
        by_cases hmem : j.down ∈ S
        · rw [dite_eq_left hmem]
          change g.toFun (some ⟨(eS (eS.symm ⟨j.down, hmem⟩)).1⟩) = g.toFun (some j)
          rw [eS.apply_symm_apply]
        · rw [dite_eq_right hmem]
          change none = g.toFun (some j)
          have ⟨i, hi⟩ := (semiInertPushoutMap_toFun_eq_none_iff α_bar j).1
            (by change (if h : j.down ∈ S then _ else none) = none; rw [dite_eq_right hmem])
          have h0 : g.toFun (α_bar.toFun (some i)) = none :=
            congrArg (fun f : M ⟶ A ↦ f.toFun (some i)) hg
          rw [hi] at h0
          exact h0.symm
    · intro h' hh'
      apply Pointed.Hom.ext; funext x
      cases x with
      | none => exact h'.map_point.trans h.map_point.symm
      | some l =>
        have h1 := congrArg (fun f : N ⟶ A ↦ f.toFun (some ⟨(eS l.down).1⟩)) hh'
        change h'.toFun (if hmem : (eS l.down).1 ∈ S then
            some ⟨eS.symm ⟨(eS l.down).1, hmem⟩⟩ else none) = g.toFun (some ⟨(eS l.down).1⟩) at h1
        rw [dite_eq_left (eS l.down).2] at h1
        have heq : (⟨eS.symm ⟨(eS l.down).1, (eS l.down).2⟩⟩ :
            ULift.{u} (Fin (semiInertPushoutObj α_bar).arity)) = l := by
          apply ULift.ext; exact eS.symm_apply_apply l.down
        rw [heq] at h1
        exact h1
  · rintro ⟨h, rfl, -⟩
    rw [← Category.assoc, comp_semiInertPushoutMap_eq_zero]
    apply Pointed.Hom.ext; funext x
    change h.toFun none = none
    exact h.map_point

theorem comp_ρ_eq_ρ_of_semiInert {M N : FinitePointed.{u}} {α_bar : M ⟶ N}
    (hsemi : FinitePointed.atMostOnePreimage α_bar)
    {i : ULift.{u} (Fin M.arity)} {j : ULift.{u} (Fin N.arity)}
    (hij : α_bar.toFun (some i) = some j) :
    α_bar ≫ FinitePointed.ρ N j = FinitePointed.ρ M i := by
  apply Pointed.Hom.ext; funext x
  change (if α_bar.toFun x = some j then
      (some ⟨(0 : Fin 1)⟩ : Option (ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity))) else none) =
    (if x = some i then
      (some ⟨(0 : Fin 1)⟩ : Option (ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity))) else none)
  by_cases hx : x = some i
  · subst hx; simp [hij]
  · rw [ite_eq_right hx]
    split_ifs with h
    · exact absurd (hsemi j x (some i) h hij) hx
    · rfl

end SemiInertPushout

/-! ### Section 4: Left cofinality of cospans over `Δ[1]` -/

section IntervalCospanCofinality

private abbrev pointJoinIso (n : ℕ) :
    LeanFormalizations.Quasicategories.simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ≅ Δ[n + 1] :=
  HigherToposTheory.simplicialJoinStdIso n 0

private theorem pointJoinIso_inl (n : ℕ) :
    LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫
      (pointJoinIso n).hom = stdSimplex.δ (Fin.last (n + 1)) := by
  change simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ (HigherToposTheory.simplicialJoinStdIso n 0).hom = _
  rw [HigherToposTheory.simplicialJoinStdIso_inl]
  congr 1
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  exact (Fin.succAbove_last_apply i).symm

private theorem pointJoinIso_inr (n : ℕ) :
    LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫
      (pointJoinIso n).hom = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) := by
  change simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫ (HigherToposTheory.simplicialJoinStdIso n 0).hom = _
  rw [HigherToposTheory.simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl

private theorem stdSimplex_map_eq_self {a b : SimplexCategory}
    (g : (stdSimplex.obj a : SSet.{u}) ⟶ stdSimplex.obj b) :
    g = stdSimplex.map (stdSimplex.objEquiv (SSet.yonedaEquiv g)) := by
  apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
  intro v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  let φ : ⦋0⦌ ⟶ a := SimplexCategory.const ⦋0⦌ a i
  have hv : stdSimplex.obj₀Equiv.symm i =
      (stdSimplex.obj a).map φ.op (stdSimplex.objEquiv.symm (𝟙 a)) := by
    apply stdSimplex.obj₀Equiv.injective; rfl
  rw [hv, NatTrans.naturality_apply]
  rfl

private theorem eqToIso_horn_ι {a b : ℕ} (h : a = b) :
    (horn a 0).ι ≫ (eqToIso (congrArg (fun k ↦ (Δ[k] : SSet.{u})) h)).hom =
      (eqToIso (congrArg (fun k ↦ (Λ[k, 0] : SSet.{u})) h)).hom ≫ (horn b 0).ι := by
  subst h; simp

private theorem eqToIso_stdSimplex_hom {a b : ℕ} (h : a = b) :
    (eqToIso (congrArg (fun k ↦ (Δ[k] : SSet.{u})) h)).hom =
      stdSimplex.map (eqToHom (congrArg SimplexCategory.mk h)) := by
  subst h; simp

private theorem stdSimplex_const_comp_map {a b : ℕ} (i : Fin (a + 1)) (f : ⦋a⦌ ⟶ ⦋b⦌) :
    (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[a]) ≫ stdSimplex.map f =
      SSet.const (stdSimplex.obj₀Equiv.symm (f.toOrderHom i)) := by
  rw [SSet.const_comp]
  congr 1

private theorem simplicialJoinColor_comp_stdIso (n : ℕ) :
    (pointJoinIso.{u} n).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinColor (Δ[n] : SSet.{u}) Δ[0] =
      stdSimplex.map (SimplexCategory.mkHom
        { toFun := fun i ↦ if i = Fin.last (n + 1) then (1 : Fin 2) else 0
          monotone' := fun i j hij ↦ by
            dsimp only
            split_ifs with hi hj hj
            · exact le_rfl
            · exact absurd (le_antisymm (Fin.le_last j) (hi ▸ hij)) hj
            · exact Fin.zero_le 1
            · exact le_rfl }) := by
  apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
  intro v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) :
        (Δ[0] : SSet.{u}) ⟶ Δ[n + 1]) =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫
          (pointJoinIso n).hom := (pointJoinIso_inr n).symm
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) :
        (Δ[0] : SSet.{u}) ⟶ Δ[n + 1]) ≫ (pointJoinIso n).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinColor (Δ[n] : SSet.{u}) Δ[0] =
        stdSimplex.δ (0 : Fin 2) := by
      rw [hpt, Category.assoc, Iso.hom_inv_id_assoc,
        LeanFormalizations.Quasicategories.simplicialJoinInr_color,
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 Δ[0]),
        Category.id_comp]
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) :
        (Δ[0] : SSet.{u}) ⟶ Δ[n + 1]) ≫ stdSimplex.map (SimplexCategory.mkHom
          { toFun := fun i ↦ if i = Fin.last (n + 1) then (1 : Fin 2) else 0
            monotone' := fun i j hij ↦ by
              dsimp only
              split_ifs with hi hj hj
              · exact le_rfl
              · exact absurd (le_antisymm (Fin.le_last j) (hi ▸ hij)) hj
              · exact Fin.zero_le 1
              · exact le_rfl }) = stdSimplex.δ (0 : Fin 2) := by
      rw [stdSimplex_const_comp_map, stdSimplex.δ_zero_eq_const]
      congr 2; exact ite_eq_left rfl
    have hfull := congrArg SSet.yonedaEquiv (h1.trans h2.symm)
    simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hfull
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm j.castSucc) :
        (Δ[0] : SSet.{u}) ⟶ Δ[n + 1]) =
        (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) ≫
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫
          (pointJoinIso n).hom := by
      rw [pointJoinIso_inl n,
        show stdSimplex.δ (Fin.last (n + 1)) = stdSimplex.map (SimplexCategory.δ (Fin.last (n + 1)))
          from rfl, stdSimplex_const_comp_map]
      congr 2; exact (Fin.succAbove_last_apply j).symm
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm j.castSucc) :
        (Δ[0] : SSet.{u}) ⟶ Δ[n + 1]) ≫ (pointJoinIso n).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinColor (Δ[n] : SSet.{u}) Δ[0] =
        stdSimplex.δ (1 : Fin 2) := by
      rw [hpt, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        LeanFormalizations.Quasicategories.simplicialJoinInl_color,
        stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const]
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm j.castSucc) :
        (Δ[0] : SSet.{u}) ⟶ Δ[n + 1]) ≫ stdSimplex.map (SimplexCategory.mkHom
          { toFun := fun i ↦ if i = Fin.last (n + 1) then (1 : Fin 2) else 0
            monotone' := fun i j hij ↦ by
              dsimp only
              split_ifs with hi hj hj
              · exact le_rfl
              · exact absurd (le_antisymm (Fin.le_last j) (hi ▸ hij)) hj
              · exact Fin.zero_le 1
              · exact le_rfl }) = stdSimplex.δ (1 : Fin 2) := by
      rw [stdSimplex_const_comp_map, stdSimplex.δ_one_eq_const]
      congr 2; exact ite_eq_right (Fin.castSucc_ne_last j)
    have hfull := congrArg SSet.yonedaEquiv (h1.trans h2.symm)
    simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hfull

/-- The join `(Λ[n + 1, 0] ⋆ Δ[0]) ∪_{Λ[n + 1, 0]} Δ[n + 1]` is the first outer horn `Λ[n + 2, 0]`. -/
private theorem horn_zero_join_point_isPushout (n : ℕ) :
    ∃ (α : LeanFormalizations.Quasicategories.simplicialJoin (Λ[n + 1, 0] : SSet.{u}) Δ[0] ⟶ Λ[n + 2, 0])
      (β : (Δ[n + 1] : SSet.{u}) ⟶ Λ[n + 2, 0]),
      IsPushout (LeanFormalizations.Quasicategories.simplicialJoinInl (Λ[n + 1, 0] : SSet.{u}) Δ[0])
        (horn (n + 1) 0).ι α β ∧
      α ≫ (horn (n + 2) 0).ι =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((horn (n + 1) 0).ι ×ₘ 𝟙 Δ[0]) ≫
          (pointJoinIso (n + 1)).hom ∧
      β ≫ (horn (n + 2) 0).ι = stdSimplex.δ (Fin.last (n + 2)) := by
  let a : LeanFormalizations.Quasicategories.simplicialJoin (Λ[n + 1, 0] : SSet.{u}) Δ[0] ⟶ Δ[n + 2] :=
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((horn (n + 1) 0).ι ×ₘ 𝟙 Δ[0]) ≫
      (pointJoinIso (n + 1)).hom
  let b : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 2] := stdSimplex.δ (Fin.last (n + 2))
  have w : LeanFormalizations.Quasicategories.simplicialJoinInl (Λ[n + 1, 0] : SSet.{u}) Δ[0] ≫ a =
      (horn (n + 1) 0).ι ≫ b := by
    dsimp only [a, b]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.assoc, pointJoinIso_inl (n + 1)]
  have ha_mono : Mono a := by
    dsimp only [a]
    have : Mono (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((horn (n + 1) 0).ι ×ₘ 𝟙 (Δ[0] : SSet.{u}))) :=
      HigherToposTheory.simplicialJoin_map_mono (horn (n + 1) 0).ι (𝟙 Δ[0])
    infer_instance
  have hba_mono : Mono (LeanFormalizations.Quasicategories.simplicialJoinInl (Λ[n + 1, 0] : SSet.{u}) Δ[0] ≫ a) := by
    rw [w]; infer_instance
  have ha_le : Subcomplex.range a ≤ horn (n + 2) 0 := by
    rintro ⟨k⟩ x ⟨y, rfl⟩
    by_contra hnot
    have hall : ∀ j : Fin (n + 3), j ≠ 0 → ∃ t : Fin (k.len + 1),
        (stdSimplex.objEquiv (a.app (op k) y)).toOrderHom t = j := by
      intro j hj
      by_contra hmiss
      push Not at hmiss
      apply hnot
      exact (SSet.mem_horn_iff_notMem_range (a.app (op k) y) 0).2
        ⟨j, hj, by rintro ⟨t, ht⟩; exact hmiss t ht⟩
    let f : k ⟶ ⦋n + 2⦌ := stdSimplex.objEquiv (a.app (op k) y)
    let S : Finset (Fin (k.len + 1)) := Finset.univ.filter fun t ↦ f.toOrderHom t ≠ Fin.last (n + 2)
    have hS_ne : S.Nonempty := by
      have h10 : (1 : Fin (n + 2)).castSucc ≠ 0 := by
        intro h0
        have : (1 : Fin (n + 2)).val = 0 := congrArg Fin.val h0
        have : 1 % (n + 2) = 0 := this
        rw [Nat.mod_eq_of_lt (by omega)] at this
        omega
      obtain ⟨t, ht⟩ := hall (1 : Fin (n + 2)).castSucc h10
      refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      rw [ht]
      exact Fin.castSucc_ne_last (1 : Fin (n + 2))
    let m := S.card - 1
    have hSm : S.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.2 hS_ne)).symm
    let eS : Fin (m + 1) ≃o S := S.orderIsoOfFin hSm
    let ιS : ⦋m⦌ ⟶ k := SimplexCategory.mkHom
      { toFun := fun t ↦ (eS t).1
        monotone' := fun t₁ t₂ ht ↦ eS.monotone ht }
    let σ : (Δ[m] : SSet.{u}) ⟶
        LeanFormalizations.Quasicategories.simplicialJoin (Λ[n + 1, 0] : SSet.{u}) Δ[0] :=
      stdSimplex.map ιS ≫ SSet.yonedaEquiv.symm y
    have hcol : σ ≫ LeanFormalizations.Quasicategories.simplicialJoinColor (Λ[n + 1, 0] : SSet.{u}) Δ[0] =
        stdSimplex.isTerminalObj₀.from Δ[m] ≫ stdSimplex.δ (1 : Fin 2) := by
      apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
      intro v
      obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      have hcol_nat : LeanFormalizations.Quasicategories.simplicialJoinColor (Λ[n + 1, 0] : SSet.{u}) Δ[0] =
          a ≫ (pointJoinIso (n + 1)).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinColor (Δ[n + 1] : SSet.{u}) Δ[0] := by
        dsimp only [a]
        rw [Category.assoc, Iso.hom_inv_id_assoc,
          LeanFormalizations.Quasicategories.simplicialJoinColor_naturality]
      have hval : (SSet.const (stdSimplex.obj₀Equiv.symm t) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫
          σ ≫ a = SSet.const (stdSimplex.obj₀Equiv.symm (f.toOrderHom (eS t).1)) := by
        have hcomp : SSet.yonedaEquiv.symm y ≫ a = stdSimplex.map f := by
          have h1 := stdSimplex_map_eq_self (SSet.yonedaEquiv.symm y ≫ a)
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
          exact h1
        have hσa : σ ≫ a = stdSimplex.map (ιS ≫ f) := by
          dsimp only [σ]; rw [Category.assoc, hcomp, stdSimplex.map_comp]
        rw [hσa, stdSimplex_const_comp_map]
        rfl
      have hne : f.toOrderHom (eS t).1 ≠ Fin.last (n + 2) := (Finset.mem_filter.1 (eS t).2).2
      have hcalc : (SSet.const (stdSimplex.obj₀Equiv.symm t) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫
          σ ≫ LeanFormalizations.Quasicategories.simplicialJoinColor (Λ[n + 1, 0] : SSet.{u}) Δ[0] =
          stdSimplex.δ (1 : Fin 2) := by
        rw [hcol_nat, ← Category.assoc, ← Category.assoc, Category.assoc (SSet.const _), hval,
          simplicialJoinColor_comp_stdIso, stdSimplex_const_comp_map,
          stdSimplex.δ_one_eq_const]
        congr 2; exact ite_eq_right hne
      have hcalc2 : (SSet.const (stdSimplex.obj₀Equiv.symm t) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫
          stdSimplex.isTerminalObj₀.from Δ[m] ≫ stdSimplex.δ (1 : Fin 2) =
          stdSimplex.δ (1 : Fin 2) := by
        rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
          (SSet.const _ ≫ stdSimplex.isTerminalObj₀.from Δ[m]) (𝟙 Δ[0]), Category.id_comp]
      have hfull := congrArg SSet.yonedaEquiv (hcalc.trans hcalc2.symm)
      simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hfull
    obtain ⟨τ, hτ, -⟩ :=
      (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInl_color
        (Λ[n + 1, 0] : SSet.{u}) Δ[0]).exists_lift σ (stdSimplex.isTerminalObj₀.from Δ[m]) hcol
    have hτ_mem : (τ ≫ (horn (n + 1) 0).ι).app (op ⦋m⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)) ∈
        (horn (n + 1) 0).obj (op ⦋m⦌) := (τ.app (op ⦋m⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))).2
    obtain ⟨i, hi, hmiss⟩ := (SSet.mem_horn_iff_notMem_range _ 0).1 hτ_mem
    obtain ⟨t, ht⟩ := hall i.castSucc (by intro h0; exact hi (Fin.castSucc_inj.1 h0))
    have htS : t ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, ht ▸ Fin.castSucc_ne_last i⟩
    let u : Fin (m + 1) := eS.symm ⟨t, htS⟩
    have hτb : τ ≫ (horn (n + 1) 0).ι ≫ b = σ ≫ a := by
      rw [← w, ← Category.assoc, hτ]
    have hval_u : ((stdSimplex.objEquiv ((τ ≫ (horn (n + 1) 0).ι).app (op ⦋m⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)))).toOrderHom u).castSucc = i.castSucc := by
      have h1 := congrArg (fun g : (Δ[m] : SSet.{u}) ⟶ Δ[n + 2] ↦
        (stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom u) hτb
      have h1L : (stdSimplex.objEquiv (SSet.yonedaEquiv (τ ≫ (horn (n + 1) 0).ι ≫ b))).toOrderHom u =
          ((stdSimplex.objEquiv ((τ ≫ (horn (n + 1) 0).ι).app (op ⦋m⦌)
            (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)))).toOrderHom u).castSucc := by
        have hcomp : τ ≫ (horn (n + 1) 0).ι ≫ b =
            stdSimplex.map (stdSimplex.objEquiv (SSet.yonedaEquiv (τ ≫ (horn (n + 1) 0).ι)) ≫
              SimplexCategory.δ (Fin.last (n + 2))) := by
          rw [← Category.assoc, stdSimplex.map_comp]
          congr 1
          exact stdSimplex_map_eq_self _
        rw [hcomp]
        change Fin.succAbove (Fin.last (n + 2)) _ = _
        rw [Fin.succAbove_last_apply]
        rfl
      have h1R : (stdSimplex.objEquiv (SSet.yonedaEquiv (σ ≫ a))).toOrderHom u =
          f.toOrderHom (eS u).1 := by
        have hcomp : σ ≫ a = stdSimplex.map (ιS ≫ f) := by
          dsimp only [σ]
          rw [Category.assoc, stdSimplex.map_comp]
          congr 1
          have h2 := stdSimplex_map_eq_self (SSet.yonedaEquiv.symm y ≫ a)
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
          exact h2
        rw [hcomp]
        rfl
      rw [← h1L, h1, h1R, show (eS u).1 = t from congrArg Subtype.val (eS.apply_symm_apply ⟨t, htS⟩), ht]
    exact hmiss ⟨u, Fin.castSucc_inj.1 hval_u⟩
  have hsup : Subcomplex.range a ⊔ Subcomplex.range b = horn (n + 2) 0 := by
    apply le_antisymm
    · refine sup_le ha_le ?_
      rintro ⟨k⟩ x ⟨y, rfl⟩
      refine (SSet.mem_horn_iff_notMem_range _ 0).2 ⟨Fin.last (n + 2), Fin.last_pos.ne', ?_⟩
      rintro ⟨t, ht⟩
      change Fin.succAbove (Fin.last (n + 2)) ((stdSimplex.objEquiv y).toOrderHom t) = Fin.last (n + 2) at ht
      exact Fin.succAbove_ne (Fin.last (n + 2)) _ ht
    · rintro ⟨k⟩ x hx
      obtain ⟨j, hj, hmiss⟩ := (SSet.mem_horn_iff_notMem_range x 0).1 hx
      by_cases hlast : j = Fin.last (n + 2)
      · subst hlast
        right
        rw [stdSimplex.range_δ, stdSimplex.mem_face_iff]
        intro t
        rw [Finset.mem_compl, Finset.mem_singleton]
        exact fun h ↦ hmiss ⟨t, h⟩
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hlast
        have hi : i ≠ 0 := fun h0 ↦ hj (by rw [h0]; rfl)
        have hmem_δ : x ∈ (Subcomplex.range (stdSimplex.δ i.castSucc)).obj (op k) := by
          rw [stdSimplex.range_δ, stdSimplex.mem_face_iff]
          intro t
          rw [Finset.mem_compl, Finset.mem_singleton]
          exact fun h ↦ hmiss ⟨t, h⟩
        have hfac : stdSimplex.δ i.castSucc =
            (pointJoinIso.{u} n).inv ≫
              LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 Δ[0]) ≫
              (pointJoinIso (n + 1)).hom := by
          refine (Iso.eq_inv_comp (pointJoinIso n)).2 ?_
          apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
          intro v
          rcases HigherToposTheory.simplicialJoin_vertex_mem_range (Δ[n] : SSet.{u}) Δ[0] v with
            ⟨w, rfl⟩ | ⟨w, rfl⟩
          · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
            have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) ≫
                LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫
                (pointJoinIso n).hom ≫ stdSimplex.δ i.castSucc =
                SSet.const (stdSimplex.obj₀Equiv.symm (i.succAbove j).castSucc) := by
              rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
                pointJoinIso_inl n, ← Category.assoc,
                show stdSimplex.δ (Fin.last (n + 1)) = stdSimplex.map (SimplexCategory.δ (Fin.last (n + 1))) from rfl,
                stdSimplex_const_comp_map,
                show stdSimplex.δ i.castSucc = stdSimplex.map (SimplexCategory.δ i.castSucc) from rfl,
                stdSimplex_const_comp_map]
              congr 2
              change i.castSucc.succAbove ((Fin.last (n + 1)).succAbove j) = (i.succAbove j).castSucc
              rw [Fin.succAbove_last_apply]
              apply Fin.ext
              by_cases hj : j.castSucc < i
              · simp [Fin.succAbove, hj]
              · simp [Fin.succAbove, hj]
            have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) ≫
                LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫
                LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 Δ[0]) ≫
                (pointJoinIso (n + 1)).hom =
                SSet.const (stdSimplex.obj₀Equiv.symm (i.succAbove j).castSucc) := by
              rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
                LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
                Category.assoc, pointJoinIso_inl (n + 1), ← Category.assoc,
                show stdSimplex.δ i = stdSimplex.map (SimplexCategory.δ i) from rfl,
                stdSimplex_const_comp_map,
                show stdSimplex.δ (Fin.last (n + 2)) = stdSimplex.map (SimplexCategory.δ (Fin.last (n + 2))) from rfl,
                stdSimplex_const_comp_map]
              congr 2
              exact Fin.succAbove_last_apply (i.succAbove j)
            have hfull := congrArg SSet.yonedaEquiv (h1.trans h2.symm)
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hfull
            exact hfull
          · have h1 : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
                LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫
                (pointJoinIso n).hom ≫ stdSimplex.δ i.castSucc =
                SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 2))) := by
              rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
                pointJoinIso_inr n,
                show stdSimplex.δ i.castSucc = stdSimplex.map (SimplexCategory.δ i.castSucc) from rfl,
                stdSimplex_const_comp_map, SSet.comp_const]
              congr 2
              exact Fin.succAbove_of_lt_succ i.castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last i)
            have h2 : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
                LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫
                LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 Δ[0]) ≫
                (pointJoinIso (n + 1)).hom =
                SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 2))) := by
              rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
                LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
                Category.id_comp, pointJoinIso_inr (n + 1), SSet.comp_const]
            have hfull := congrArg SSet.yonedaEquiv (h1.trans h2.symm)
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hfull
            exact hfull
        have hδ_le : Subcomplex.range (stdSimplex.δ i) ≤ horn (n + 1) 0 := by
          rintro ⟨l⟩ z ⟨u, rfl⟩
          exact (SSet.mem_horn_iff_notMem_range _ 0).2 ⟨i, hi, by
            rintro ⟨t, ht⟩
            exact Fin.succAbove_ne i _ ht⟩
        let ιi : (Δ[n] : SSet.{u}) ⟶ Λ[n + 1, 0] := Subcomplex.lift (stdSimplex.δ i) hδ_le
        have hfac' : stdSimplex.δ i.castSucc =
            ((pointJoinIso.{u} n).inv ≫
              LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (ιi ×ₘ 𝟙 Δ[0])) ≫ a := by
          rw [hfac, Category.assoc]
          congr 1
          dsimp only [a]
          rw [← Category.assoc, ← CategoryTheory.Functor.map_comp,
            show (ιi ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ ((horn (n + 1) 0).ι ×ₘ 𝟙 Δ[0]) =
              stdSimplex.δ i ×ₘ 𝟙 Δ[0] from
                CategoryTheory.Prod.hom_ext (Subcomplex.lift_ι (stdSimplex.δ i) hδ_le) (Category.id_comp _)]
        left
        rw [hfac'] at hmem_δ
        obtain ⟨u, rfl⟩ := hmem_δ
        exact ⟨((pointJoinIso.{u} n).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (ιi ×ₘ 𝟙 Δ[0])).app (op k) u, rfl⟩
  have hinf : Subcomplex.range a ⊓ Subcomplex.range b =
      Subcomplex.range (LeanFormalizations.Quasicategories.simplicialJoinInl (Λ[n + 1, 0] : SSet.{u}) Δ[0] ≫ a) := by
    apply le_antisymm
    · rintro ⟨k⟩ x ⟨⟨y, hy⟩, hb_mem⟩
      rw [stdSimplex.range_δ, stdSimplex.mem_face_iff] at hb_mem
      let σ : (Δ[k.len] : SSet.{u}) ⟶
          LeanFormalizations.Quasicategories.simplicialJoin (Λ[n + 1, 0] : SSet.{u}) Δ[0] :=
        SSet.yonedaEquiv.symm y
      have hcol : σ ≫ LeanFormalizations.Quasicategories.simplicialJoinColor (Λ[n + 1, 0] : SSet.{u}) Δ[0] =
          stdSimplex.isTerminalObj₀.from Δ[k.len] ≫ stdSimplex.δ (1 : Fin 2) := by
        apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
        intro v
        obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        have hcol_nat : LeanFormalizations.Quasicategories.simplicialJoinColor (Λ[n + 1, 0] : SSet.{u}) Δ[0] =
            a ≫ (pointJoinIso (n + 1)).inv ≫
              LeanFormalizations.Quasicategories.simplicialJoinColor (Δ[n + 1] : SSet.{u}) Δ[0] := by
          dsimp only [a]
          rw [Category.assoc, Iso.hom_inv_id_assoc,
            LeanFormalizations.Quasicategories.simplicialJoinColor_naturality]
        have hne : (stdSimplex.objEquiv x).toOrderHom t ≠ Fin.last (n + 2) := by
          have ht := hb_mem t
          rw [Finset.mem_compl, Finset.mem_singleton] at ht
          exact ht
        have hval : (SSet.const (stdSimplex.obj₀Equiv.symm t) : (Δ[0] : SSet.{u}) ⟶ Δ[k.len]) ≫
            σ ≫ a = SSet.const (stdSimplex.obj₀Equiv.symm ((stdSimplex.objEquiv x).toOrderHom t)) := by
          dsimp only [σ]
          have hcomp : SSet.yonedaEquiv.symm y ≫ a = stdSimplex.map (stdSimplex.objEquiv x) := by
            have h1 := stdSimplex_map_eq_self (SSet.yonedaEquiv.symm y ≫ a)
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hy] at h1
            exact h1
          rw [hcomp, stdSimplex_const_comp_map]
        have hcalc : (SSet.const (stdSimplex.obj₀Equiv.symm t) : (Δ[0] : SSet.{u}) ⟶ Δ[k.len]) ≫
            σ ≫ LeanFormalizations.Quasicategories.simplicialJoinColor (Λ[n + 1, 0] : SSet.{u}) Δ[0] =
            stdSimplex.δ (1 : Fin 2) := by
          rw [hcol_nat, ← Category.assoc, ← Category.assoc, Category.assoc (SSet.const _), hval,
            simplicialJoinColor_comp_stdIso, stdSimplex_const_comp_map,
            stdSimplex.δ_one_eq_const]
          congr 2; exact ite_eq_right hne
        have hcalc2 : (SSet.const (stdSimplex.obj₀Equiv.symm t) : (Δ[0] : SSet.{u}) ⟶ Δ[k.len]) ≫
            stdSimplex.isTerminalObj₀.from Δ[k.len] ≫ stdSimplex.δ (1 : Fin 2) =
            stdSimplex.δ (1 : Fin 2) := by
          rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
            (SSet.const _ ≫ stdSimplex.isTerminalObj₀.from Δ[k.len]) (𝟙 Δ[0]), Category.id_comp]
        have hfull := congrArg SSet.yonedaEquiv (hcalc.trans hcalc2.symm)
        simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hfull
      obtain ⟨τ, hτ, -⟩ :=
        (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInl_color
          (Λ[n + 1, 0] : SSet.{u}) Δ[0]).exists_lift σ (stdSimplex.isTerminalObj₀.from Δ[k.len]) hcol
      refine ⟨SSet.yonedaEquiv τ, ?_⟩
      change (a.app (op k)) ((LeanFormalizations.Quasicategories.simplicialJoinInl
        (Λ[n + 1, 0] : SSet.{u}) Δ[0]).app (op k) (SSet.yonedaEquiv τ)) = x
      have hτ' : (LeanFormalizations.Quasicategories.simplicialJoinInl
          (Λ[n + 1, 0] : SSet.{u}) Δ[0]).app (op k) (SSet.yonedaEquiv τ) = y := by
        rw [← SSet.yonedaEquiv_comp, hτ, Equiv.apply_symm_apply]
      rw [hτ', hy]
    · refine le_inf ?_ ?_
      · rintro ⟨k⟩ x ⟨u, rfl⟩; exact ⟨_, rfl⟩
      · rw [w]; rintro ⟨k⟩ x ⟨u, rfl⟩; exact ⟨_, rfl⟩
  exact ⟨_, _, Subcomplex.isPushout_of_range_sup_inf ⟨w⟩ hsup hinf,
    Subcomplex.lift_ι _ _, Subcomplex.lift_ι _ _⟩

private theorem isIso_homMk_of_edge_eq_id {S : SSet.{u}} [S.Quasicategory]
    {a b : S _⦋0⦌} (e : Edge a b) (v : S _⦋0⦌) (ha : a = v) (hb : b = v)
    (he : e.edge = (Edge.id v).edge) : IsIso (SSet.HomotopyCategory.homMk e) := by
  cases ha; cases hb
  have : e = Edge.id a := Edge.ext he
  rw [this, SSet.HomotopyCategory.homMk_id]
  infer_instance

/-- Every edge in a fiber of a right fibration is coCartesian. -/
private theorem isCocartesianEdge_of_rightFibration_const {A S : SSet.{u}}
    [A.Quasicategory] [S.Quasicategory] {q : A ⟶ S} (hq : HigherToposTheory.IsRightFibration q)
    {f : (Δ[1] : SSet.{u}) ⟶ A} {v : S _⦋0⦌} (hf : f ≫ q = SSet.const v) :
    IsCocartesianEdge q f := by
  have : InnerFibration q := ⟨LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations _
    ((HigherToposTheory.isRightFibration_iff_rightFibrations q).1 hq)⟩
  let e : Edge (A.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv f))
      (A.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv f)) :=
    Edge.mk (SSet.yonedaEquiv f) rfl rfl
  have heq : SSet.yonedaEquiv.symm e.edge = f := Equiv.symm_apply_apply _ _
  have hmap : (e.map q).edge = (Edge.id v).edge := by
    apply SSet.yonedaEquiv.symm.injective
    have h1 : SSet.yonedaEquiv.symm (e.map q).edge = f ≫ q := by
      change SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) e.edge) = f ≫ q
      rw [← SSet.yonedaEquiv_symm_comp, heq]
    have h2 : SSet.yonedaEquiv.symm (Edge.id v).edge = (SSet.const v : (Δ[1] : SSet.{u}) ⟶ S) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ S.map f.op v) (Subsingleton.elim _ _)
    exact h1.trans (hf.trans h2.symm)
  have hsrc : q.app (op ⦋0⦌) (A.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv f)) = v := by
    have h1 := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ S ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g)) hf
    rw [← Category.assoc, SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp,
      SSet.comp_const, SSet.yonedaEquiv_const] at h1
    exact h1
  have htgt : q.app (op ⦋0⦌) (A.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv f)) = v := by
    have h1 := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ S ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g)) hf
    rw [← Category.assoc, SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp,
      SSet.comp_const, SSet.yonedaEquiv_const] at h1
    exact h1
  have hiso_base : IsIso (SSet.HomotopyCategory.homMk (e.map q)) :=
    isIso_homMk_of_edge_eq_id (e.map q) v hsrc htgt hmap
  have : IsIso (SSet.HomotopyCategory.homMk e) :=
    HigherToposTheory.isIso_homMk_of_isRightFibration q hq e hiso_base
  rw [← heq]
  exact HigherAlgebra.Quasicategory.isCocartesianEdge_of_isIso_homMk q e

/-- If `e : Δ[1] ⟶ N` is a `p`-coCartesian section of `p : N ⟶ Δ[1]` and `n` lies over `1`,
then `pullback.fst e (simplicialOvercategoryProjection (SSet.const n))` is a left fibration. -/
theorem leftFibrations_pullback_overcategory_of_isCocartesianEdge
    {N : SSet.{u}} [N.Quasicategory] {p : N ⟶ Δ[1]} [InnerFibration p]
    {e : (Δ[1] : SSet.{u}) ⟶ N} (he_p : e ≫ p = 𝟙 Δ[1]) (he : IsCocartesianEdge p e)
    {n : N _⦋0⦌} (hn : p.app (op ⦋0⦌) n = stdSimplex.obj₀Equiv.symm 1) :
    LeanFormalizations.Quasicategories.leftFibrations
      (pullback.fst e (simplicialOvercategoryProjection (SSet.const n : (Δ[0] : SSet.{u}) ⟶ N))) := by
  let π := simplicialOvercategoryProjection (SSet.const n : (Δ[0] : SSet.{u}) ⟶ N)
  let q := pullback.fst e π
  have hπ_rf : HigherToposTheory.IsRightFibration π :=
    HigherToposTheory.isRightFibration_simplicialOvercategoryProjection _
  have hq_rf : HigherToposTheory.IsRightFibration q :=
    (HigherToposTheory.isRightFibration_iff_rightFibrations q).2
      (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
        (IsPullback.of_hasPullback e π).flip
        ((HigherToposTheory.isRightFibration_iff_rightFibrations π).1 hπ_rf))
  have : InnerFibration q := ⟨LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations _
    ((HigherToposTheory.isRightFibration_iff_rightFibrations q).1 hq_rf)⟩
  have : (pullback e π).Quasicategory := SSet.quasicategory_of_innerFibration q
  refine (HigherToposTheory.isLeftFibration_iff_leftFibrations q).1 fun m i hi ↦ ?_
  by_cases hi0 : i = 0
  · subst hi0
    refine ⟨fun {h g} sq ↦ ?_⟩
    let g_ord : ⦋m + 1⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv g)
    have hg_eq : g = stdSimplex.map g_ord := stdSimplex_map_eq_self g
    by_cases h01 : g_ord.toOrderHom 0 = g_ord.toOrderHom 1
    · -- Case 1: the 0→1 edge of g is constant.
      cases m with
      | zero =>
        have hg_const : g = stdSimplex.isTerminalObj₀.from Δ[1] ≫
            SSet.const (stdSimplex.obj₀Equiv.symm (g_ord.toOrderHom 0)) := by
          apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
          intro v
          obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
          have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ g =
              SSet.const (stdSimplex.obj₀Equiv.symm (g_ord.toOrderHom j)) := by
            rw [hg_eq, stdSimplex_const_comp_map]
          have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              stdSimplex.isTerminalObj₀.from Δ[1] ≫
              SSet.const (stdSimplex.obj₀Equiv.symm (g_ord.toOrderHom 0)) =
              SSet.const (stdSimplex.obj₀Equiv.symm (g_ord.toOrderHom 0)) := by
            rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
              (_ ≫ stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[0]), Category.id_comp]
          have hfull := congrArg SSet.yonedaEquiv (h1.trans (by
            fin_cases j
            · exact h2.symm
            · exact (congrArg (fun k ↦ SSet.const (stdSimplex.obj₀Equiv.symm k)) h01.symm).trans h2.symm))
          simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hfull
        let v₀ : (Δ[0] : SSet.{u}) ⟶ Λ[1, 0] :=
          Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
            rintro ⟨k⟩ x ⟨u, rfl⟩
            exact (SSet.mem_horn_iff_notMem_range _ 0).2 ⟨1, by decide, by
              rintro ⟨t, ht⟩
              exact Fin.succAbove_ne (1 : Fin 2) _ ht⟩)
        have hv₀_left : stdSimplex.isTerminalObj₀.from Λ[1, 0] ≫ v₀ = 𝟙 (Λ[1, 0] : SSet.{u}) := by
          apply (cancel_mono (horn 1 0).ι).1
          rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
          apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
          intro w
          have hw : w.1 ∈ (horn 1 0).obj (op ⦋0⦌) := w.2
          obtain ⟨j, hj, hmiss⟩ := (SSet.mem_horn_iff_notMem_range w.1 0).1 hw
          have hj1 : j = 1 := by fin_cases j; exacts [absurd rfl hj, rfl]
          subst hj1
          have hw0 : stdSimplex.obj₀Equiv w.1 = 0 := by
            generalize h : stdSimplex.obj₀Equiv w.1 = t
            fin_cases t
            · rfl
            · exfalso; exact hmiss ⟨0, h⟩
          have h1 : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ Λ[1, 0]) ≫
              stdSimplex.isTerminalObj₀.from Λ[1, 0] ≫ stdSimplex.δ (1 : Fin 2) =
              stdSimplex.δ (1 : Fin 2) := by
            rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
              (_ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]), Category.id_comp]
          have h2 : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ Λ[1, 0]) ≫ (horn 1 0).ι =
              stdSimplex.δ (1 : Fin 2) := by
            rw [SSet.const_comp, stdSimplex.δ_one_eq_const]
            congr 1; apply stdSimplex.obj₀Equiv.injective; exact hw0
          have hfull := congrArg SSet.yonedaEquiv (h1.trans h2.symm)
          simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hfull
        let l : (Δ[1] : SSet.{u}) ⟶ pullback e π :=
          stdSimplex.isTerminalObj₀.from Δ[1] ≫ v₀ ≫ h
        refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
        · dsimp only [l]
          rw [← Category.assoc, ← Category.assoc,
            stdSimplex.isTerminalObj₀.hom_ext
              ((horn 1 0).ι ≫ stdSimplex.isTerminalObj₀.from Δ[1])
              (stdSimplex.isTerminalObj₀.from Λ[1, 0]),
            hv₀_left, Category.id_comp]
        · dsimp only [l]
          rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc v₀,
            show v₀ ≫ (horn (0 + 1) 0).ι = stdSimplex.δ (1 : Fin 2) from Subcomplex.lift_ι _ _]
          have hvg : stdSimplex.δ (1 : Fin 2) ≫ g =
              SSet.const (stdSimplex.obj₀Equiv.symm (g_ord.toOrderHom 0)) := by
            rw [stdSimplex.δ_one_eq_const, hg_eq, stdSimplex_const_comp_map]
          rw [hvg]
          exact hg_const.symm
      | succ r =>
        have hr_eq : 0 + r + 2 = r + 1 + 1 := by omega
        let h_iso : (Λ[0 + r + 2, 0] : SSet.{u}) ≅ Λ[r + 1 + 1, 0] :=
          eqToIso (congrArg (fun k ↦ (Λ[k, 0] : SSet.{u})) hr_eq)
        let d_iso : (Δ[0 + r + 2] : SSet.{u}) ≅ Δ[r + 1 + 1] :=
          eqToIso (congrArg (fun k ↦ (Δ[k] : SSet.{u})) hr_eq)
        have hι_nat : (horn (0 + r + 2) 0).ι ≫ d_iso.hom = h_iso.hom ≫ (horn (r + 1 + 1) 0).ι :=
          eqToIso_horn_ι hr_eq
        let e₀₁ : (Δ[1] : SSet.{u}) ⟶ pullback e π :=
          LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} r ≫ h_iso.hom ≫ h
        have he₀₁_q : e₀₁ ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm (g_ord.toOrderHom 0)) := by
          apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
          intro v
          obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
          have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              e₀₁ ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm (g_ord.toOrderHom 0)) := by
            dsimp only [e₀₁]
            rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc h_iso.hom, ← hι_nat,
              ← Category.assoc (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge r)
                ((horn (0 + r + 2) 0).ι ≫ d_iso.hom),
              ← Category.assoc (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge r)
                (horn (0 + r + 2) 0).ι d_iso.hom,
              LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
            have hcomp : stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + r + 2 + 1)) 1 (Fin.zero_le 1)) ≫
                (d_iso.hom ≫ g) = stdSimplex.map (SimplexCategory.mkHom
                  { toFun := fun k : Fin 2 ↦ g_ord.toOrderHom ⟨k.val, by change k.val < r + 1 + 1 + 1; omega⟩
                    monotone' := fun _ _ h ↦ g_ord.toOrderHom.monotone h }) := by
              rw [eqToIso_stdSimplex_hom hr_eq, hg_eq, ← stdSimplex.map_comp, ← stdSimplex.map_comp]
              congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
              have heq_val : ∀ {a b : ℕ} (hab : a = b) (x : Fin (a + 1)),
                  ((eqToHom (congrArg SimplexCategory.mk hab) : ⦋a⦌ ⟶ ⦋b⦌).toOrderHom x).val = x.val := by
                intro a b hab x; subst hab; rfl
              change g_ord.toOrderHom
                ((eqToHom (congrArg SimplexCategory.mk hr_eq) : ⦋0 + r + 2⦌ ⟶ ⦋r + 1 + 1⦌).toOrderHom
                  ((SimplexCategory.mkOfLe (0 : Fin (0 + r + 2 + 1)) 1 (Fin.zero_le 1)).toOrderHom k)) = _
              apply congrArg g_ord.toOrderHom
              apply Fin.ext
              rw [heq_val hr_eq]
              fin_cases k <;> rfl
            rw [Category.assoc (stdSimplex.map _), hcomp, stdSimplex_const_comp_map]
            congr 2
            fin_cases j
            · rfl
            · exact h01.symm
          have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              SSet.const (stdSimplex.obj₀Equiv.symm (g_ord.toOrderHom 0)) =
              SSet.const (stdSimplex.obj₀Equiv.symm (g_ord.toOrderHom 0)) := SSet.comp_const _ _
          have hfull := congrArg SSet.yonedaEquiv (h1.trans h2.symm)
          simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hfull
        have he₀₁_cc : IsCocartesianEdge q e₀₁ :=
          isCocartesianEdge_of_rightFibration_const hq_rf he₀₁_q
        have sq' : CommSq (h_iso.hom ≫ h) (horn (0 + r + 2) 0).ι q (d_iso.hom ≫ g) := ⟨by
          rw [Category.assoc, sq.w, ← Category.assoc, ← hι_nat, Category.assoc]⟩
        obtain ⟨⟨l', hl'₁, hl'₂⟩⟩ :=
          (isCocartesianEdge_iff_hasLift_firstOuterHorn q e₀₁).1 he₀₁_cc r sq' rfl
        refine CommSq.HasLift.mk' ⟨d_iso.inv ≫ l', ?_, ?_⟩
        · apply (cancel_epi h_iso.hom).1
          rw [← Category.assoc, ← Category.assoc, ← hι_nat,
            Category.assoc (horn (0 + r + 2) 0).ι, Iso.hom_inv_id, Category.comp_id, hl'₁]
        · rw [Category.assoc, hl'₂, Iso.inv_hom_id_assoc]
    · -- Case 2: g_ord 0 = 0 and g_ord j = 1 for all j ≥ 1.
      have hg01_le : g_ord.toOrderHom 0 ≤ g_ord.toOrderHom 1 :=
        g_ord.toOrderHom.monotone (show (0 : Fin (m + 2)) ≤ 1 from Fin.zero_le 1)
      have hg0 : g_ord.toOrderHom 0 = 0 := by
        generalize hw0 : g_ord.toOrderHom 0 = w0 at h01 hg01_le
        generalize hw1 : g_ord.toOrderHom 1 = w1 at h01 hg01_le
        fin_cases w0 <;> fin_cases w1
        · exact absurd rfl h01
        · rfl
        · exact absurd hg01_le (by decide)
        · exact absurd rfl h01
      have hg1 : g_ord.toOrderHom 1 = 1 := by
        generalize hw0 : g_ord.toOrderHom 0 = w0 at h01 hg01_le
        generalize hw1 : g_ord.toOrderHom 1 = w1 at h01 hg01_le
        fin_cases w0 <;> fin_cases w1
        · exact absurd rfl h01
        · rfl
        · exact absurd hg01_le (by decide)
        · exact absurd rfl h01
      have hg_pos : ∀ j : Fin (m + 2), j ≠ 0 → g_ord.toOrderHom j = 1 := by
        intro j hj
        have h1 : (1 : Fin (m + 2)) ≤ j := by
          change 1 % (m + 2) ≤ j.val
          rw [Nat.mod_eq_of_lt (by omega)]
          exact Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h))
        have hle : (1 : Fin 2) ≤ g_ord.toOrderHom j := hg1 ▸ g_ord.toOrderHom.monotone h1
        generalize hw : g_ord.toOrderHom j = w at hle
        fin_cases w
        · exact absurd hle (by decide)
        · rfl
      obtain ⟨α, β, po, hα, hβ⟩ := horn_zero_join_point_isPushout.{u} m
      let H := simplicialOvercategoryHomEquiv (SSet.const n : (Δ[0] : SSet.{u}) ⟶ N)
        (Λ[m + 1, 0] : SSet.{u}) (h ≫ pullback.snd e π)
      have hcompat : LeanFormalizations.Quasicategories.simplicialJoinInl (Λ[m + 1, 0] : SSet.{u}) Δ[0] ≫
          H.val = (horn (m + 1) 0).ι ≫ g ≫ e := by
        have hp : LeanFormalizations.Quasicategories.simplicialJoinInl (Λ[m + 1, 0] : SSet.{u}) Δ[0] ≫
            H.val = (h ≫ pullback.snd e π) ≫ π :=
          (HigherToposTheory.simplicialOvercategoryProjection_homEquiv _ _).symm
        rw [hp, Category.assoc, ← pullback.condition, ← Category.assoc, sq.w, Category.assoc]
      let d : (Λ[m + 2, 0] : SSet.{u}) ⟶ N := po.desc H.val (g ≫ e) hcompat
      let g' : (Δ[m + 2] : SSet.{u}) ⟶ Δ[1] :=
        stdSimplex.map (SimplexCategory.mkHom
          { toFun := fun j ↦ if j = 0 then (0 : Fin 2) else 1
            monotone' := fun j₁ j₂ hj ↦ by
              dsimp only
              split_ifs with h1 h2 h2
              · exact le_rfl
              · exact Fin.zero_le 1
              · exact absurd (Fin.le_zero_iff.1 (h2 ▸ hj)) h1
              · exact le_rfl })
      have hδlast_g' : stdSimplex.δ (Fin.last (m + 2)) ≫ g' = g := by
        apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
        intro z
        obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
        have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[m + 1]) ≫
            stdSimplex.δ (Fin.last (m + 2)) ≫ g' =
            SSet.const (stdSimplex.obj₀Equiv.symm (if j.castSucc = 0 then (0 : Fin 2) else 1)) := by
          rw [← Category.assoc,
            show stdSimplex.δ (Fin.last (m + 2)) = stdSimplex.map (SimplexCategory.δ (Fin.last (m + 2))) from rfl,
            stdSimplex_const_comp_map]
          change (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.succAbove (Fin.last (m + 2)) j)) :
              (Δ[0] : SSet.{u}) ⟶ Δ[m + 2]) ≫ g' = _
          rw [Fin.succAbove_last_apply, stdSimplex_const_comp_map]
          rfl
        have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[m + 1]) ≫ g =
            SSet.const (stdSimplex.obj₀Equiv.symm (g_ord.toOrderHom j)) := by
          rw [hg_eq, stdSimplex_const_comp_map]
        have h3 : (if j.castSucc = 0 then (0 : Fin 2) else 1) = g_ord.toOrderHom j := by
          by_cases hj : j = 0
          · subst hj; simp [hg0]
          · have hj' : j.castSucc ≠ 0 := fun h ↦ hj (Fin.ext (by
              have := congrArg Fin.val h; simpa using this))
            simp [hj', hg_pos j hj]
        have hfull := congrArg SSet.yonedaEquiv
          (h1.trans ((congrArg (fun k ↦ SSet.const (stdSimplex.obj₀Equiv.symm k)) h3).trans h2.symm))
        simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hfull
      let Hval : LeanFormalizations.Quasicategories.simplicialJoin (Λ[m + 1, 0] : SSet.{u}) Δ[0] ⟶ N :=
        H.val
      have hHval_inr : LeanFormalizations.Quasicategories.simplicialJoinInr (Λ[m + 1, 0] : SSet.{u}) Δ[0] ≫
          Hval = SSet.const n := H.property
      have hsq' : CommSq d (horn (m + 2) 0).ι p g' := ⟨by
        apply po.hom_ext
        · dsimp only [d]
          rw [← Category.assoc α, po.inl_desc H.val (g ≫ e) hcompat, ← Category.assoc, hα]
          apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
          intro v
          rcases HigherToposTheory.simplicialJoin_vertex_mem_range (Λ[m + 1, 0] : SSet.{u}) Δ[0] v with
            ⟨w, rfl⟩ | ⟨w, rfl⟩
          · have h1 : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ Λ[m + 1, 0]) ≫
                LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ Hval ≫ p =
                SSet.const w ≫ (horn (m + 1) 0).ι ≫ g := by
              rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _) Hval p]
              have hc : LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ Hval =
                  (horn (m + 1) 0).ι ≫ g ≫ e := hcompat
              rw [hc, Category.assoc, Category.assoc, he_p, Category.comp_id]
            have h2 : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ Λ[m + 1, 0]) ≫
                LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
                LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((horn (m + 1) 0).ι ×ₘ 𝟙 Δ[0]) ≫
                  (pointJoinIso (m + 1)).hom ≫ g' =
                SSet.const w ≫ (horn (m + 1) 0).ι ≫ g := by
              rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _)
                (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
                LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
                Category.assoc ((horn (m + 1) 0).ι),
                ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _)
                  (pointJoinIso (m + 1)).hom g',
                pointJoinIso_inl (m + 1), hδlast_g']
            have hfull := congrArg SSet.yonedaEquiv (h1.trans h2.symm)
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hfull
            exact hfull
          · have h1 : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
                LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ Hval ≫ p =
                SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
              rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _) Hval p,
                hHval_inr, SSet.const_comp n p, hn, SSet.comp_const]
            have h2 : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
                LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
                LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((horn (m + 1) 0).ι ×ₘ 𝟙 Δ[0]) ≫
                  (pointJoinIso (m + 1)).hom ≫ g' =
                SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
              rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
                (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
                LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
                ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
                  (pointJoinIso (m + 1)).hom g',
                pointJoinIso_inr (m + 1), stdSimplex_const_comp_map, SSet.comp_const]
              congr 2
            have hfull := congrArg SSet.yonedaEquiv (h1.trans h2.symm)
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hfull
            exact hfull
        · dsimp only [d]
          rw [← Category.assoc β, po.inr_desc H.val (g ≫ e) hcompat, ← Category.assoc, hβ,
            Category.assoc, he_p, Category.comp_id, hδlast_g']⟩
      have hm_eq : 0 + m + 2 = m + 2 := by omega
      let h_iso : (Λ[0 + m + 2, 0] : SSet.{u}) ≅ Λ[m + 2, 0] :=
        eqToIso (congrArg (fun k ↦ (Λ[k, 0] : SSet.{u})) hm_eq)
      let d_iso : (Δ[0 + m + 2] : SSet.{u}) ≅ Δ[m + 2] :=
        eqToIso (congrArg (fun k ↦ (Δ[k] : SSet.{u})) hm_eq)
      have hι_nat : (horn (0 + m + 2) 0).ι ≫ d_iso.hom = h_iso.hom ≫ (horn (m + 2) 0).ι :=
        eqToIso_horn_ι hm_eq
      have hd_init : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} m ≫
          h_iso.hom ≫ d = e := by
        let ε : (Δ[1] : SSet.{u}) ⟶ Δ[m + 1] := stdSimplex.map (SimplexCategory.mkHom
          { toFun := fun j ↦ ⟨j.val, by omega⟩
            monotone' := fun _ _ h ↦ h })
        have hε : ε ≫ β = LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} m ≫
            h_iso.hom := by
          apply (cancel_mono (horn (m + 2) 0).ι).1
          rw [Category.assoc, hβ, Category.assoc, ← hι_nat, ← Category.assoc,
            LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι,
            eqToIso_stdSimplex_hom hm_eq,
            show stdSimplex.δ (Fin.last (m + 2)) = stdSimplex.map (SimplexCategory.δ (Fin.last (m + 2))) from rfl,
            ← stdSimplex.map_comp, ← stdSimplex.map_comp]
          congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
          have heq_val : ∀ {a b : ℕ} (hab : a = b) (x : Fin (a + 1)),
              ((eqToHom (congrArg SimplexCategory.mk hab) : ⦋a⦌ ⟶ ⦋b⦌).toOrderHom x).val = x.val := by
            intro a b hab x; subst hab; rfl
          apply Fin.ext
          change (Fin.succAbove (Fin.last (m + 2)) ⟨j.val, by have hj : j.val < 2 := j.isLt; omega⟩).val =
            ((eqToHom (congrArg SimplexCategory.mk hm_eq) : ⦋0 + m + 2⦌ ⟶ ⦋m + 2⦌).toOrderHom
              ((SimplexCategory.mkOfLe (0 : Fin (0 + m + 2 + 1)) 1 (Fin.zero_le 1)).toOrderHom j)).val
          rw [Fin.succAbove_last_apply, heq_val hm_eq]
          fin_cases j <;> rfl
        rw [← Category.assoc, ← hε, Category.assoc]
        dsimp only [d]
        rw [po.inr_desc H.val (g ≫ e) hcompat, ← Category.assoc]
        have hεg : ε ≫ g = 𝟙 Δ[1] := by
          apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
          intro v
          obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
          have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              ε ≫ g = SSet.const (stdSimplex.obj₀Equiv.symm j) := by
            rw [← Category.assoc, stdSimplex_const_comp_map, hg_eq, stdSimplex_const_comp_map]
            congr 2
            fin_cases j
            · exact hg0
            · exact hg1
          have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ 𝟙 Δ[1] =
              SSet.const (stdSimplex.obj₀Equiv.symm j) := Category.comp_id _
          have hfull := congrArg SSet.yonedaEquiv (h1.trans h2.symm)
          simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hfull
        rw [hεg, Category.id_comp]
      have hsq'' : CommSq (h_iso.hom ≫ d) (horn (0 + m + 2) 0).ι p (d_iso.hom ≫ g') := ⟨by
        rw [Category.assoc, hsq'.w, ← Category.assoc, ← hι_nat, Category.assoc]⟩
      obtain ⟨⟨σ₀, hσ₀₁, _⟩⟩ :=
        (isCocartesianEdge_iff_hasLift_firstOuterHorn p e).1 he m hsq'' hd_init
      let σ : (Δ[m + 2] : SSet.{u}) ⟶ N := d_iso.inv ≫ σ₀
      have hσ₁ : (horn (m + 2) 0).ι ≫ σ = d := by
        dsimp only [σ]
        apply (cancel_epi h_iso.hom).1
        rw [← Category.assoc, ← Category.assoc, ← hι_nat,
          Category.assoc (horn (0 + m + 2) 0).ι, Iso.hom_inv_id, Category.comp_id, hσ₀₁]
      let c_snd : (Δ[m + 1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const n) :=
        (simplicialOvercategoryHomEquiv (SSet.const n) Δ[m + 1]).symm
          ⟨(pointJoinIso (m + 1)).hom ≫ σ, by
            have hinr : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[m + 1] : SSet.{u}) Δ[0] ≫
                (pointJoinIso (m + 1)).hom ≫ σ =
                LeanFormalizations.Quasicategories.simplicialJoinInr (Λ[m + 1, 0] : SSet.{u}) Δ[0] ≫ Hval := by
              calc LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[m + 1] : SSet.{u}) Δ[0] ≫
                    (pointJoinIso (m + 1)).hom ≫ σ
                  = LeanFormalizations.Quasicategories.simplicialJoinInr (Λ[m + 1, 0] : SSet.{u}) Δ[0] ≫
                    (α ≫ (horn (m + 2) 0).ι) ≫ σ := by
                      rw [hα, Category.assoc,
                        ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
                          (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
                        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
                        Category.id_comp]
                _ = LeanFormalizations.Quasicategories.simplicialJoinInr (Λ[m + 1, 0] : SSet.{u}) Δ[0] ≫
                    Hval := by
                      rw [Category.assoc, hσ₁]
                      dsimp only [d]
                      exact congrArg (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ ·)
                        (po.inl_desc H.val (g ≫ e) hcompat)
            exact hinr.trans hHval_inr⟩
      have hc_snd_π : c_snd ≫ π = g ≫ e := by
        rw [HigherToposTheory.simplicialOvercategoryProjection_homEquiv]
        dsimp only [c_snd]
        rw [Equiv.apply_symm_apply]
        change LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[m + 1] : SSet.{u}) Δ[0] ≫
          (pointJoinIso (m + 1)).hom ≫ σ = g ≫ e
        rw [← Category.assoc, pointJoinIso_inl (m + 1), ← hβ,
          Category.assoc, hσ₁, po.inr_desc H.val (g ≫ e) hcompat]
      let l : (Δ[m + 1] : SSet.{u}) ⟶ pullback e π := pullback.lift g c_snd hc_snd_π.symm
      refine CommSq.HasLift.mk' ⟨l, ?_, pullback.lift_fst _ _ _⟩
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, sq.w]
      · rw [Category.assoc, pullback.lift_snd]
        apply (simplicialOvercategoryHomEquiv (SSet.const n) Λ[m + 1, 0]).injective
        apply Subtype.ext
        rw [HigherToposTheory.simplicialOvercategoryHomEquiv_naturality]
        dsimp only [c_snd]
        rw [Equiv.apply_symm_apply]
        change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            ((horn (m + 1) 0).ι ×ₘ 𝟙 Δ[0]) ≫ (pointJoinIso (m + 1)).hom ≫ σ = Hval
        rw [← Category.assoc, ← hα, Category.assoc, hσ₁]
        dsimp only [d]
        exact po.inl_desc H.val (g ≫ e) hcompat
  · exact hq_rf m i (Fin.pos_of_ne_zero hi0)

/-- Pulling back `Λ[2, 2]` along a map `π : E ⟶ N` decomposes `pullback c π` as a pushout along
monomorphisms. -/
private theorem horn22_pullback_isPushout {E N : SSet.{u}} (c : (Λ[2, 2] : SSet.{u}) ⟶ N)
    (π : E ⟶ N) :
    let e₀₂ := SSet.horn₂₂.ι₀₂ ≫ c
    let e₁₂ := SSet.horn₂₂.ι₁₂ ≫ c
    let v₂ := stdSimplex.δ (0 : Fin 2) ≫ e₀₂
    let j₀₂ : pullback v₂ π ⟶ pullback e₀₂ π :=
      pullback.lift (pullback.fst v₂ π ≫ stdSimplex.δ (0 : Fin 2)) (pullback.snd v₂ π)
        (by rw [Category.assoc, pullback.condition])
    let j₁₂ : pullback v₂ π ⟶ pullback e₁₂ π :=
      pullback.lift (pullback.fst v₂ π ≫ stdSimplex.δ (0 : Fin 2)) (pullback.snd v₂ π)
        (by
          rw [Category.assoc, ← Category.assoc (stdSimplex.δ 0),
            ← SSet.horn₂₂.isPushout.w, Category.assoc]
          exact pullback.condition)
    let k₀₂ : pullback e₀₂ π ⟶ pullback c π :=
      pullback.lift (pullback.fst e₀₂ π ≫ SSet.horn₂₂.ι₀₂) (pullback.snd e₀₂ π)
        (by rw [Category.assoc, pullback.condition])
    let k₁₂ : pullback e₁₂ π ⟶ pullback c π :=
      pullback.lift (pullback.fst e₁₂ π ≫ SSet.horn₂₂.ι₁₂) (pullback.snd e₁₂ π)
        (by rw [Category.assoc, pullback.condition])
    IsPushout j₀₂ j₁₂ k₀₂ k₁₂ := by
  intro e₀₂ e₁₂ v₂ j₀₂ j₁₂ k₀₂ k₁₂
  have hw : j₀₂ ≫ k₀₂ = j₁₂ ≫ k₁₂ := by
    apply pullback.hom_ext
    · calc (j₀₂ ≫ k₀₂) ≫ pullback.fst c π
          = j₀₂ ≫ (pullback.fst e₀₂ π ≫ SSet.horn₂₂.ι₀₂) := by
            rw [Category.assoc, pullback.lift_fst]
        _ = (pullback.fst v₂ π ≫ stdSimplex.δ (0 : Fin 2)) ≫ SSet.horn₂₂.ι₀₂ := by
            rw [← Category.assoc, pullback.lift_fst]
        _ = (pullback.fst v₂ π ≫ stdSimplex.δ (0 : Fin 2)) ≫ SSet.horn₂₂.ι₁₂ := by
            rw [Category.assoc, Category.assoc, SSet.horn₂₂.isPushout.w]
        _ = j₁₂ ≫ (pullback.fst e₁₂ π ≫ SSet.horn₂₂.ι₁₂) := by
            rw [← Category.assoc, pullback.lift_fst]
        _ = (j₁₂ ≫ k₁₂) ≫ pullback.fst c π := by
            rw [Category.assoc, pullback.lift_fst]
    · simp only [Category.assoc, pullback.lift_snd, j₀₂, j₁₂, k₀₂, k₁₂]
  have hsq₀₂ : IsPullback k₀₂ (pullback.fst e₀₂ π) (pullback.fst c π) SSet.horn₂₂.ι₀₂ :=
    (IsPullback.of_right (by simpa [k₀₂, e₀₂] using (IsPullback.of_hasPullback e₀₂ π).flip)
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback c π).flip)
  have hsq₁₂ : IsPullback k₁₂ (pullback.fst e₁₂ π) (pullback.fst c π) SSet.horn₂₂.ι₁₂ :=
    (IsPullback.of_right (by simpa [k₁₂, e₁₂] using (IsPullback.of_hasPullback e₁₂ π).flip)
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback c π).flip)
  have hι₀₂ : SSet.horn₂₂.ι₀₂ ≫ (horn 2 2).ι = stdSimplex.δ (1 : Fin 3) :=
    horn.ι_ι (2 : Fin 3) (1 : Fin 3) (by decide)
  have hι₁₂ : SSet.horn₂₂.ι₁₂ ≫ (horn 2 2).ι = stdSimplex.δ (0 : Fin 3) :=
    horn.ι_ι (2 : Fin 3) (0 : Fin 3) (by decide)
  have : Mono SSet.horn₂₂.ι₀₂ := mono_of_mono_fac hι₀₂
  have : Mono SSet.horn₂₂.ι₁₂ := mono_of_mono_fac hι₁₂
  have : Mono k₀₂ := hsq₀₂.mono_fst_of_mono
  have : Mono k₁₂ := hsq₁₂.mono_fst_of_mono
  have hsq₂ : IsPullback (j₀₂ ≫ k₀₂) (pullback.fst v₂ π) (pullback.fst c π)
      (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) :=
    IsPullback.of_right (by
      have h : (j₀₂ ≫ k₀₂) ≫ pullback.snd c π = pullback.snd v₂ π := by
        simp [j₀₂, k₀₂]
      simpa [h, v₂, e₀₂] using (IsPullback.of_hasPullback v₂ π).flip)
      (by simp [j₀₂, k₀₂]) (IsPullback.of_hasPullback c π).flip
  have : Mono (j₀₂ ≫ k₀₂) := hsq₂.mono_fst_of_mono
  have hsup : Subcomplex.range k₀₂ ⊔ Subcomplex.range k₁₂ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨n⟩ x -
    let a : (Λ[2, 2] : SSet.{u}).obj (op n) := (pullback.fst c π).app (op n) x
    obtain ⟨j, hj, hmiss⟩ := (SSet.mem_horn_iff_notMem_range a.1 (2 : Fin 3)).1 a.2
    fin_cases j
    · -- misses vertex 0, so factors through ι₁₂ (face 1→2 = δ 0)
      have hmem : a ∈ (Subcomplex.range SSet.horn₂₂.ι₁₂).obj (op n) := by
        have hδ : a.1 ∈ (Subcomplex.range (stdSimplex.δ (0 : Fin 3))).obj (op n) := by
          rw [stdSimplex.range_δ, stdSimplex.mem_face_iff]
          intro t
          rw [Finset.mem_compl, Finset.mem_singleton]
          exact fun h ↦ hmiss ⟨t, h⟩
        obtain ⟨u, hu⟩ := hδ
        refine ⟨u, Subtype.ext ?_⟩
        change (SSet.horn₂₂.ι₁₂ ≫ (horn 2 2).ι).app (op n) u = a.1
        rw [hι₁₂]
        exact hu
      obtain ⟨u, hu⟩ := hmem
      right
      obtain ⟨y, hy₁, _⟩ := (hsq₁₂.exists_lift (SSet.yonedaEquiv.symm x)
        (SSet.yonedaEquiv.symm u) (by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply, hu]))
      refine ⟨SSet.yonedaEquiv y, ?_⟩
      rw [← SSet.yonedaEquiv_comp, hy₁, Equiv.apply_symm_apply]
    · -- misses vertex 1, so factors through ι₀₂ (face 0→2 = δ 1)
      have hmem : a ∈ (Subcomplex.range SSet.horn₂₂.ι₀₂).obj (op n) := by
        have hδ : a.1 ∈ (Subcomplex.range (stdSimplex.δ (1 : Fin 3))).obj (op n) := by
          rw [stdSimplex.range_δ, stdSimplex.mem_face_iff]
          intro t
          rw [Finset.mem_compl, Finset.mem_singleton]
          exact fun h ↦ hmiss ⟨t, h⟩
        obtain ⟨u, hu⟩ := hδ
        refine ⟨u, Subtype.ext ?_⟩
        change (SSet.horn₂₂.ι₀₂ ≫ (horn 2 2).ι).app (op n) u = a.1
        rw [hι₀₂]
        exact hu
      obtain ⟨u, hu⟩ := hmem
      left
      obtain ⟨y, hy₁, _⟩ := (hsq₀₂.exists_lift (SSet.yonedaEquiv.symm x)
        (SSet.yonedaEquiv.symm u) (by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply, hu]))
      refine ⟨SSet.yonedaEquiv y, ?_⟩
      rw [← SSet.yonedaEquiv_comp, hy₁, Equiv.apply_symm_apply]
    · exact absurd rfl hj
  have hinf : Subcomplex.range k₀₂ ⊓ Subcomplex.range k₁₂ = Subcomplex.range (j₀₂ ≫ k₀₂) := by
    apply le_antisymm
    · rintro ⟨n⟩ x ⟨⟨y₀, hy₀⟩, ⟨y₁, hy₁⟩⟩
      let a : (Λ[2, 2] : SSet.{u}).obj (op n) := (pullback.fst c π).app (op n) x
      have ha₀ : a.1 ∈ (stdSimplex.face {(1 : Fin 3)}ᶜ).obj (op n) := by
        rw [← stdSimplex.range_δ, ← hι₀₂]
        refine ⟨(pullback.fst e₀₂ π).app (op n) y₀, ?_⟩
        change ((pullback.fst e₀₂ π ≫ SSet.horn₂₂.ι₀₂) ≫ (horn 2 2).ι).app (op n) y₀ = a.1
        have h1 : (pullback.fst e₀₂ π ≫ SSet.horn₂₂.ι₀₂).app (op n) y₀ = a := by
          rw [← pullback.lift_fst (pullback.fst e₀₂ π ≫ SSet.horn₂₂.ι₀₂) (pullback.snd e₀₂ π)
            (by rw [Category.assoc, pullback.condition])]
          exact congrArg ((pullback.fst c π).app (op n)) hy₀
        exact congrArg Subtype.val h1
      have ha₁ : a.1 ∈ (stdSimplex.face {(0 : Fin 3)}ᶜ).obj (op n) := by
        rw [← stdSimplex.range_δ, ← hι₁₂]
        refine ⟨(pullback.fst e₁₂ π).app (op n) y₁, ?_⟩
        change ((pullback.fst e₁₂ π ≫ SSet.horn₂₂.ι₁₂) ≫ (horn 2 2).ι).app (op n) y₁ = a.1
        have h1 : (pullback.fst e₁₂ π ≫ SSet.horn₂₂.ι₁₂).app (op n) y₁ = a := by
          rw [← pullback.lift_fst (pullback.fst e₁₂ π ≫ SSet.horn₂₂.ι₁₂) (pullback.snd e₁₂ π)
            (by rw [Category.assoc, pullback.condition])]
          exact congrArg ((pullback.fst c π).app (op n)) hy₁
        exact congrArg Subtype.val h1
      rw [stdSimplex.mem_face_iff] at ha₀ ha₁
      have ha2 : a = (stdSimplex.isTerminalObj₀.from Δ[n.len] ≫ stdSimplex.δ (0 : Fin 2) ≫
          SSet.horn₂₂.ι₀₂).app (op n) (stdSimplex.objEquiv.symm (𝟙 n)) := by
        apply Subtype.ext
        apply stdSimplex.objEquiv.injective
        ext t : 3
        have hne1 : (stdSimplex.objEquiv a.1).toOrderHom t ≠ 1 := by
          have := ha₀ t; rw [Finset.mem_compl, Finset.mem_singleton] at this; exact this
        have hne0 : (stdSimplex.objEquiv a.1).toOrderHom t ≠ 0 := by
          have := ha₁ t; rw [Finset.mem_compl, Finset.mem_singleton] at this; exact this
        have hval : (stdSimplex.objEquiv a.1).toOrderHom t = (2 : Fin 3) := by
          generalize (stdSimplex.objEquiv a.1).toOrderHom t = w at hne0 hne1
          fin_cases w
          · exact absurd rfl hne0
          · exact absurd rfl hne1
          · rfl
        rw [hval]
        change (2 : Fin 3) = (stdSimplex.objEquiv ((stdSimplex.isTerminalObj₀.from Δ[n.len] ≫
          stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂ ≫ (horn 2 2).ι).app (op n)
          (stdSimplex.objEquiv.symm (𝟙 n)))).toOrderHom t
        rw [hι₀₂]
        rfl
      obtain ⟨z, hz₁, -⟩ := hsq₂.exists_lift (SSet.yonedaEquiv.symm x)
        (stdSimplex.isTerminalObj₀.from Δ[n.len]) (by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact ha2)
      refine ⟨SSet.yonedaEquiv z, ?_⟩
      rw [← SSet.yonedaEquiv_comp, hz₁, Equiv.apply_symm_apply]
    · refine le_inf ?_ ?_
      · rintro ⟨k⟩ x ⟨u, rfl⟩; exact ⟨_, rfl⟩
      · rw [hw]; rintro ⟨k⟩ x ⟨u, rfl⟩; exact ⟨_, rfl⟩
  have hpo := Subcomplex.isPushout_of_range_sup_inf ⟨hw⟩ hsup hinf
  have : IsIso (⊤ : Subcomplex (pullback c π)).ι := inferInstance
  refine hpo.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (⊤ : Subcomplex (pullback c π)).ι)
    (by simp) (by simp) (by simp [Subcomplex.lift_ι]) (by simp [Subcomplex.lift_ι])

/-- **Cospan cofinality over `Δ[1]`**: a cospan `c : Λ[2, 2] ⟶ N` over `p : N ⟶ Δ[1]` whose
first leg is a `p`-coCartesian section starting at an initial object of `N₀` and whose second leg
lies in `N₁` starting at an initial object of `N₁` is left cofinal. -/
theorem isLeftCofinal_cospan_over_interval {N : SSet.{u}} [N.Quasicategory]
    (p : N ⟶ Δ[1]) [InnerFibration p] (c : (Λ[2, 2] : SSet.{u}) ⟶ N)
    (he₀₂_p : (SSet.horn₂₂.ι₀₂ ≫ c) ≫ p = 𝟙 Δ[1])
    (he₀₂_cc : IsCocartesianEdge p (SSet.horn₂₂.ι₀₂ ≫ c))
    (he₁₂_p : (SSet.horn₂₂.ι₁₂ ≫ c) ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (y₀ : (pullback p (stdSimplex.δ (1 : Fin 2))) _⦋0⦌)
    (hy₀_init : LeanFormalizations.Quasicategories.IsInitial
      (pullback p (stdSimplex.δ (1 : Fin 2))) y₀)
    (hy₀_eq : (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.fst _ _ =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂ ≫ c)
    (z₁ : (pullback p (stdSimplex.δ (0 : Fin 2))) _⦋0⦌)
    (hz₁_init : LeanFormalizations.Quasicategories.IsInitial
      (pullback p (stdSimplex.δ (0 : Fin 2))) z₁)
    (hz₁_eq : (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.fst _ _ =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂ ≫ c) :
    IsLeftCofinal c := by
  let N₀ := pullback p (stdSimplex.δ (1 : Fin 2))
  let N₁ := pullback p (stdSimplex.δ (0 : Fin 2))
  let i₀ : N₀ ⟶ N := pullback.fst p (stdSimplex.δ (1 : Fin 2))
  let i₁ : N₁ ⟶ N := pullback.fst p (stdSimplex.δ (0 : Fin 2))
  have : InnerFibration (pullback.snd p (stdSimplex.δ (1 : Fin 2))) :=
    ⟨innerFibrations.pullback_snd _ _ InnerFibration.mem⟩
  have : N₀.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd p (stdSimplex.δ 1))
  have : InnerFibration (pullback.snd p (stdSimplex.δ (0 : Fin 2))) :=
    ⟨innerFibrations.pullback_snd _ _ InnerFibration.mem⟩
  have : N₁.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd p (stdSimplex.δ 0))
  refine (isLeftCofinal_iff_isWeaklyContractible_pullback c).2 fun n ↦ ?_
  let σ : (Δ[0] : SSet.{u}) ⟶ N := SSet.const n
  let π := simplicialOvercategoryProjection σ
  generalize hpn : p.app (op ⦋0⦌) n = k
  obtain ⟨k', rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  fin_cases k'
  · -- Case 0: n lies over 0 ∈ Δ[1].
    change p.app (op ⦋0⦌) n = stdSimplex.obj₀Equiv.symm 0 at hpn
    have hσp : σ ≫ p = stdSimplex.δ (1 : Fin 2) := by
      rw [SSet.const_comp, hpn, stdSimplex.δ_one_eq_const]
    let n₀ : N₀ _⦋0⦌ := SSet.yonedaEquiv (pullback.lift σ (𝟙 Δ[0]) (by rw [hσp, Category.id_comp]))
    have hn₀ : (SSet.const n₀ : (Δ[0] : SSet.{u}) ⟶ N₀) ≫ i₀ = σ := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, pullback.lift_fst]
    -- Every cone into n has all vertices over 0.
    have hcone₀ : ∀ {Y : SSet.{u}} (f : Y ⟶ simplicialOvercategory σ),
        (simplicialOvercategoryHomEquiv σ Y f).val ≫ p =
          stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
      intro Y f
      let α := simplicialOvercategoryHomEquiv σ Y f
      apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
      intro v
      rcases HigherToposTheory.simplicialJoin_vertex_mem_range Y (Δ[0] : SSet.{u}) v with
        ⟨y, rfl⟩ | ⟨u, rfl⟩
      · -- Edge from y to the cone point maps to an edge in Δ[1] with target 0, hence source 0.
        let edge_y : (Δ[1] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.simplicialJoin Y Δ[0] :=
          (pointJoinIso 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              ((SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y) ×ₘ 𝟙 Δ[0])
        have htgt : stdSimplex.δ (0 : Fin 2) ≫ edge_y ≫ α.val ≫ p =
            stdSimplex.δ (1 : Fin 2) := by
          dsimp only [edge_y]
          have h0 : stdSimplex.δ (0 : Fin 2) ≫ (pointJoinIso.{u} 0).inv =
              LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Δ[0] := by
            rw [Iso.comp_inv_eq, pointJoinIso_inr 0, stdSimplex.δ_zero_eq_const]; rfl
          rw [← Category.assoc, ← Category.assoc, h0,
            Category.assoc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
            LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) α.property).trans hσp)
        have hsrc_eq : stdSimplex.δ (1 : Fin 2) ≫ edge_y =
            (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y) ≫
              LeanFormalizations.Quasicategories.simplicialJoinInl Y Δ[0] := by
          dsimp only [edge_y]
          have h1 : stdSimplex.δ (1 : Fin 2) ≫ (pointJoinIso.{u} 0).inv =
              LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[0] := by
            rw [Iso.comp_inv_eq, pointJoinIso_inl 0]; rfl
          rw [← Category.assoc, h1, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality]
        let g_ord := stdSimplex.objEquiv (SSet.yonedaEquiv (edge_y ≫ α.val ≫ p))
        have hg_eq : edge_y ≫ α.val ≫ p = stdSimplex.map g_ord := stdSimplex_map_eq_self _
        have h1 : g_ord.toOrderHom 1 = 0 := by
          rw [hg_eq, stdSimplex.δ_zero_eq_const, stdSimplex_const_comp_map, stdSimplex.δ_one_eq_const] at htgt
          have h1' := congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q)) htgt
          rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply] at h1'
          exact h1'
        have h0 : g_ord.toOrderHom 0 = 0 := by
          have hle : g_ord.toOrderHom 0 ≤ g_ord.toOrderHom 1 :=
            g_ord.toOrderHom.monotone (Fin.zero_le 1)
          exact Fin.le_zero_iff.1 (h1 ▸ hle)
        have hres : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y) ≫
            LeanFormalizations.Quasicategories.simplicialJoinInl Y Δ[0] ≫ α.val ≫ p =
            stdSimplex.δ (1 : Fin 2) := by
          rw [← Category.assoc, ← hsrc_eq, Category.assoc, hg_eq, stdSimplex.δ_one_eq_const,
            stdSimplex_const_comp_map, h0]
        have hres2 : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y) ≫
            LeanFormalizations.Quasicategories.simplicialJoinInl Y Δ[0] ≫
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) =
            stdSimplex.δ (1 : Fin 2) := by
          rw [← Category.assoc, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
            (_ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]), Category.id_comp]
        have hfull := congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv q)
          (hres.trans hres2.symm)
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hfull
        exact hfull
      · have hres : (SSet.const u : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫ simplicialJoinInr Y Δ[0] ≫ α.val ≫ p =
            stdSimplex.δ (1 : Fin 2) := by
          rw [← Category.assoc, ← Category.assoc,
            stdSimplex.isTerminalObj₀.hom_ext (SSet.const u) (𝟙 Δ[0]), Category.id_comp,
            α.property, hσp]
        have hres2 : (SSet.const u : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫ simplicialJoinInr Y Δ[0] ≫
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) =
            stdSimplex.δ (1 : Fin 2) := by
          rw [← Category.assoc, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
            (_ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]), Category.id_comp]
        have hfull := congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv q)
          (hres.trans hres2.symm)
        simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hfull
    -- Every map Y ⟶ pullback c π has first component constant at vertex 0 of Λ[2, 2].
    let v₀_horn : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2] := stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂
    have hι₀₂ : SSet.horn₂₂.ι₀₂ ≫ (horn 2 2).ι = stdSimplex.δ (1 : Fin 3) :=
      horn.ι_ι (2 : Fin 3) (1 : Fin 3) (by decide)
    have hι₁₂ : SSet.horn₂₂.ι₁₂ ≫ (horn 2 2).ι = stdSimplex.δ (0 : Fin 3) :=
      horn.ι_ι (2 : Fin 3) (0 : Fin 3) (by decide)
    have hfst₀ : pullback.fst c π = stdSimplex.isTerminalObj₀.from _ ≫ v₀_horn := by
      apply (cancel_mono (horn 2 2).ι).1
      apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
      intro v
      have hvp : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ pullback c π) ≫
          pullback.fst c π ≫ c ≫ p = stdSimplex.δ (1 : Fin 2) := by
        rw [pullback.condition_assoc]
        have hπ := HigherToposTheory.simplicialOvercategoryProjection_homEquiv σ
          ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ pullback c π) ≫ pullback.snd c π)
        rw [← Category.assoc (SSet.const v), ← Category.assoc _ π p, hπ, Category.assoc, hcone₀,
          ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (_ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]),
          Category.id_comp]
      let a : (Λ[2, 2] : SSet.{u}) _⦋0⦌ := (pullback.fst c π).app (op ⦋0⦌) v
      obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective a.1
      fin_cases j
      · change stdSimplex.obj₀Equiv.symm (0 : Fin 3) = a.1 at hj
        have hval : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ pullback c π) ≫
            pullback.fst c π ≫ (horn 2 2).ι = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
          rw [SSet.const_comp]; congr 1; exact hj.symm
        have hval2 : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ pullback c π) ≫
            (stdSimplex.isTerminalObj₀.from _ ≫ v₀_horn) ≫ (horn 2 2).ι =
            SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
          rw [← Category.assoc, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
            (_ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]), Category.id_comp]
          dsimp only [v₀_horn]
          rw [Category.assoc, hι₀₂, stdSimplex.δ_one_eq_const,
            show stdSimplex.δ (1 : Fin 3) = stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) from rfl,
            stdSimplex_const_comp_map]
          rfl
        have hfull := congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ SSet.yonedaEquiv q)
          (hval.trans hval2.symm)
        simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hfull
      · exfalso
        change stdSimplex.obj₀Equiv.symm (1 : Fin 3) = a.1 at hj
        have ha : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ pullback c π) ≫ pullback.fst c π =
            stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂ := by
          apply (cancel_mono (horn 2 2).ι).1
          rw [Category.assoc, Category.assoc, hι₁₂, SSet.const_comp, stdSimplex.δ_one_eq_const,
            show stdSimplex.δ (0 : Fin 3) = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) from rfl,
            stdSimplex_const_comp_map]
          congr 1; exact hj.symm
        rw [← Category.assoc, ha, Category.assoc, ← Category.assoc SSet.horn₂₂.ι₁₂,
          he₁₂_p, SSet.comp_const] at hvp
        have h01 := congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q)) hvp
        rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h01
        exact absurd h01 (by decide)
      · exfalso
        change stdSimplex.obj₀Equiv.symm (2 : Fin 3) = a.1 at hj
        have ha : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ pullback c π) ≫ pullback.fst c π =
            stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₁₂ := by
          apply (cancel_mono (horn 2 2).ι).1
          rw [Category.assoc, Category.assoc, hι₁₂, SSet.const_comp, stdSimplex.δ_zero_eq_const,
            show stdSimplex.δ (0 : Fin 3) = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) from rfl,
            stdSimplex_const_comp_map]
          congr 1; exact hj.symm
        rw [← Category.assoc, ha, Category.assoc, ← Category.assoc SSet.horn₂₂.ι₁₂,
          he₁₂_p, SSet.comp_const] at hvp
        have h01 := congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q)) hvp
        rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h01
        exact absurd h01 (by decide)
    -- Build the isomorphism pullback c π ≅ pullback (SSet.const y₀) (simplicialOvercategoryProjection (SSet.const n₀)).
    let π₀ := simplicialOvercategoryProjection (SSet.const n₀ : (Δ[0] : SSet.{u}) ⟶ N₀)
    let toF : pullback c π ⟶ pullback (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ N₀) π₀ :=
      pullback.lift (stdSimplex.isTerminalObj₀.from _)
        ((simplicialOvercategoryHomEquiv (SSet.const n₀) (pullback c π)).symm
          ⟨pullback.lift (simplicialOvercategoryHomEquiv σ (pullback c π) (pullback.snd c π)).val
            (stdSimplex.isTerminalObj₀.from _) (hcone₀ _), by
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, (simplicialOvercategoryHomEquiv σ _ _).property, hn₀]
            · rw [Category.assoc, pullback.lift_snd]; exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
        (by
          rw [HigherToposTheory.simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
          dsimp only
          apply pullback.hom_ext
          · rw [Category.assoc, Category.assoc, pullback.lift_fst,
              ← HigherToposTheory.simplicialOvercategoryProjection_homEquiv,
              ← pullback.condition, hfst₀, Category.assoc, Category.assoc, ← hy₀_eq]
          · rw [Category.assoc, Category.assoc, pullback.lift_snd]
            exact stdSimplex.isTerminalObj₀.hom_ext _ _)
    let fromF : pullback (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ N₀) π₀ ⟶ pullback c π :=
      pullback.lift (stdSimplex.isTerminalObj₀.from _ ≫ v₀_horn)
        ((simplicialOvercategoryHomEquiv σ _).symm
          ⟨(simplicialOvercategoryHomEquiv (SSet.const n₀) _ (pullback.snd _ _)).val ≫ i₀, by
            rw [← Category.assoc, (simplicialOvercategoryHomEquiv (SSet.const n₀) _ _).property, hn₀]⟩)
        (by
          rw [HigherToposTheory.simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
          dsimp only
          have hπ₀ := HigherToposTheory.simplicialOvercategoryProjection_homEquiv (SSet.const n₀)
            (pullback.snd (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ N₀) π₀)
          rw [← Category.assoc (simplicialJoinInl _ _), ← hπ₀,
            show pullback.snd (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ N₀) π₀ ≫
              simplicialOvercategoryProjection (SSet.const n₀) =
              pullback.fst (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ N₀) π₀ ≫ SSet.const y₀ from
              pullback.condition.symm,
            Category.assoc, Category.assoc, Category.assoc, ← hy₀_eq,
            stdSimplex.isTerminalObj₀.hom_ext (pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _)])
    let eIso : pullback c π ≅ pullback (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ N₀) π₀ :=
      { hom := toF
        inv := fromF
        hom_inv_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.assoc,
              stdSimplex.isTerminalObj₀.hom_ext (toF ≫ stdSimplex.isTerminalObj₀.from _)
                (stdSimplex.isTerminalObj₀.from _), hfst₀]
          · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
            apply (simplicialOvercategoryHomEquiv σ _).injective
            apply Subtype.ext
            rw [HigherToposTheory.simplicialOvercategoryHomEquiv_naturality]
            change simplicialJoinBifunctor.map (toF ×ₘ 𝟙 Δ[0]) ≫
              (simplicialOvercategoryHomEquiv σ _ ((simplicialOvercategoryHomEquiv σ _).symm _)).val = _
            rw [Equiv.apply_symm_apply]
            dsimp only
            rw [← Category.assoc, ← HigherToposTheory.simplicialOvercategoryHomEquiv_naturality,
              pullback.lift_snd]
            change (simplicialOvercategoryHomEquiv (SSet.const n₀) _
              ((simplicialOvercategoryHomEquiv (SSet.const n₀) _).symm _)).val ≫ i₀ = _
            rw [Equiv.apply_symm_apply]
            dsimp only
            rw [pullback.lift_fst]
        inv_hom_id := by
          apply pullback.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
            apply (simplicialOvercategoryHomEquiv (SSet.const n₀) _).injective
            apply Subtype.ext
            rw [HigherToposTheory.simplicialOvercategoryHomEquiv_naturality]
            change simplicialJoinBifunctor.map (fromF ×ₘ 𝟙 Δ[0]) ≫
              (simplicialOvercategoryHomEquiv (SSet.const n₀) _
                ((simplicialOvercategoryHomEquiv (SSet.const n₀) _).symm _)).val = _
            rw [Equiv.apply_symm_apply]
            dsimp only
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst,
                ← HigherToposTheory.simplicialOvercategoryHomEquiv_naturality, pullback.lift_snd]
              change (simplicialOvercategoryHomEquiv σ _
                ((simplicialOvercategoryHomEquiv σ _).symm _)).val = _
              rw [Equiv.apply_symm_apply]
            · rw [Category.assoc, pullback.lift_snd]; exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
    have hy₀_lc : IsLeftCofinal (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ N₀) :=
      isLeftCofinal_of_leftAnodyne hy₀_init.leftAnodyneExtensions_point
    exact (HigherToposTheory.isWeaklyContractible_iff_of_iso eIso).2
      ((isLeftCofinal_iff_isWeaklyContractible_pullback _).1 hy₀_lc n₀)
  · -- Case 1: n lies over 1 ∈ Δ[1].
    change p.app (op ⦋0⦌) n = stdSimplex.obj₀Equiv.symm 1 at hpn
    let e₀₂ := SSet.horn₂₂.ι₀₂ ≫ c
    let e₁₂ := SSet.horn₂₂.ι₁₂ ≫ c
    let v₂ := stdSimplex.δ (0 : Fin 2) ≫ e₀₂
    let v₁ := stdSimplex.δ (1 : Fin 2) ≫ e₁₂
    let j₀₂ : pullback v₂ π ⟶ pullback e₀₂ π :=
      pullback.lift (pullback.fst v₂ π ≫ stdSimplex.δ (0 : Fin 2)) (pullback.snd v₂ π)
        (by rw [Category.assoc, pullback.condition])
    let j₁₂ : pullback v₂ π ⟶ pullback e₁₂ π :=
      pullback.lift (pullback.fst v₂ π ≫ stdSimplex.δ (0 : Fin 2)) (pullback.snd v₂ π)
        (by
          rw [Category.assoc, ← Category.assoc (stdSimplex.δ 0),
            ← SSet.horn₂₂.isPushout.w, Category.assoc]
          exact pullback.condition)
    let k₀₂ : pullback e₀₂ π ⟶ pullback c π :=
      pullback.lift (pullback.fst e₀₂ π ≫ SSet.horn₂₂.ι₀₂) (pullback.snd e₀₂ π)
        (by rw [Category.assoc, pullback.condition])
    let k₁₂ : pullback e₁₂ π ⟶ pullback c π :=
      pullback.lift (pullback.fst e₁₂ π ≫ SSet.horn₂₂.ι₁₂) (pullback.snd e₁₂ π)
        (by rw [Category.assoc, pullback.condition])
    have hpo : IsPushout j₀₂ j₁₂ k₀₂ k₁₂ := horn22_pullback_isPushout c π
    have hsq₀₂ : IsPullback j₀₂ (pullback.fst v₂ π) (pullback.fst e₀₂ π) (stdSimplex.δ (0 : Fin 2)) :=
      IsPullback.of_right (by simpa [j₀₂, v₂] using (IsPullback.of_hasPullback v₂ π).flip)
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback e₀₂ π).flip
    have : Mono j₀₂ := hsq₀₂.mono_fst_of_mono
    have hlf₀₂ : LeanFormalizations.Quasicategories.leftFibrations (pullback.fst e₀₂ π) :=
      leftFibrations_pullback_overcategory_of_isCocartesianEdge he₀₂_p he₀₂_cc hpn
    have hj₀₂_we : simplicialGeometricWeakEquivalences j₀₂ :=
      HigherAlgebra.SimplicialSet.simplicialGeometricWeakEquivalences_of_isPullback_rightAnodyne
        hsq₀₂ hlf₀₂ LeanFormalizations.Quasicategories.rightAnodyneExtensions_terminalEndpoint
    have hj₀₂_an : SSet.anodyneExtensions j₀₂ :=
      (HigherToposTheory.anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
        ⟨inferInstance, hj₀₂_we⟩
    have hk₁₂_we : simplicialGeometricWeakEquivalences k₁₂ :=
      HigherToposTheory.simplicialGeometricWeakEquivalences_of_anodyneExtensions
        (SSet.anodyneExtensions.of_isPushout hpo.flip hj₀₂_an)
    -- Next, A₁ ⟶ A₁₂ is a pullback of left-anodyne δ 1 along right fibration pullback.fst e₁₂ π.
    let j₁ : pullback v₁ π ⟶ pullback e₁₂ π :=
      pullback.lift (pullback.fst v₁ π ≫ stdSimplex.δ (1 : Fin 2)) (pullback.snd v₁ π)
        (by rw [Category.assoc, pullback.condition])
    have hsq₁ : IsPullback j₁ (pullback.fst v₁ π) (pullback.fst e₁₂ π) (stdSimplex.δ (1 : Fin 2)) :=
      IsPullback.of_right (by simpa [j₁, v₁] using (IsPullback.of_hasPullback v₁ π).flip)
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback e₁₂ π).flip
    have hrf₁₂ : LeanFormalizations.Quasicategories.rightFibrations (pullback.fst e₁₂ π) :=
      LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
        (IsPullback.of_hasPullback e₁₂ π).flip
        ((HigherToposTheory.isRightFibration_iff_rightFibrations π).1
          (HigherToposTheory.isRightFibration_simplicialOvercategoryProjection _))
    have hj₁_we : simplicialGeometricWeakEquivalences j₁ :=
      HigherAlgebra.SimplicialSet.simplicialGeometricWeakEquivalences_of_isPullback_leftAnodyne
        hsq₁ hrf₁₂
        ((isLeftAnodyne_iff_leftAnodyneExtensions _).1
          HigherToposTheory.isLeftAnodyne_stdSimplex_δ_one)
    -- Finally, pullback v₁ π ≅ pullback (SSet.const z₁) (simplicialOvercategoryProjection (SSet.const n₁)).
    have hσp : σ ≫ p = stdSimplex.δ (0 : Fin 2) := by
      rw [SSet.const_comp, hpn, stdSimplex.δ_zero_eq_const]
    let n₁ : N₁ _⦋0⦌ := SSet.yonedaEquiv (pullback.lift σ (𝟙 Δ[0]) (by rw [hσp, Category.id_comp]))
    have hn₁ : (SSet.const n₁ : (Δ[0] : SSet.{u}) ⟶ N₁) ≫ i₁ = σ := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, pullback.lift_fst]
    let π₁ := simplicialOvercategoryProjection (SSet.const n₁ : (Δ[0] : SSet.{u}) ⟶ N₁)
    have hcone₁ : (simplicialOvercategoryHomEquiv σ (pullback v₁ π) (pullback.snd v₁ π)).val ≫ p =
        stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
      apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
      intro v
      rcases HigherToposTheory.simplicialJoin_vertex_mem_range (pullback v₁ π) (Δ[0] : SSet.{u}) v with
        ⟨y, rfl⟩ | ⟨u, rfl⟩
      · have h1 : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ pullback v₁ π) ≫
            simplicialJoinInl _ _ ≫ (simplicialOvercategoryHomEquiv σ _ (pullback.snd v₁ π)).val ≫ p =
            stdSimplex.δ (0 : Fin 2) := by
          have hπv := HigherToposTheory.simplicialOvercategoryProjection_homEquiv σ (pullback.snd v₁ π)
          rw [← Category.assoc (simplicialJoinInl _ _), ← hπv,
            show pullback.snd v₁ π ≫ simplicialOvercategoryProjection σ = pullback.fst v₁ π ≫ v₁ from
              pullback.condition.symm]
          dsimp only [v₁, e₁₂]
          rw [Category.assoc, Category.assoc, he₁₂_p,
            SSet.comp_const, SSet.comp_const, SSet.comp_const, stdSimplex.δ_zero_eq_const]
        have h2 : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ pullback v₁ π) ≫
            simplicialJoinInl (pullback v₁ π) Δ[0] ≫
              stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) =
            stdSimplex.δ (0 : Fin 2) := by
          rw [← Category.assoc, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
            (_ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]), Category.id_comp]
        have hfull := congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv q)
          (h1.trans h2.symm)
        simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hfull
      · have h1 : (SSet.const u : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
            simplicialJoinInr (pullback v₁ π) Δ[0] ≫
              (simplicialOvercategoryHomEquiv σ _ (pullback.snd v₁ π)).val ≫ p =
            stdSimplex.δ (0 : Fin 2) := by
          rw [← Category.assoc (simplicialJoinInr _ _),
            (simplicialOvercategoryHomEquiv σ _ _).property, ← Category.assoc,
            stdSimplex.isTerminalObj₀.hom_ext (SSet.const u) (𝟙 Δ[0]), Category.id_comp, hσp]
        have h2 : (SSet.const u : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
            simplicialJoinInr (pullback v₁ π) Δ[0] ≫
              stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) =
            stdSimplex.δ (0 : Fin 2) := by
          rw [← Category.assoc, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
            (_ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]), Category.id_comp]
        have hfull := congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv q)
          (h1.trans h2.symm)
        simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hfull
    let toF₁ : pullback v₁ π ⟶ pullback (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ N₁) π₁ :=
      pullback.lift (stdSimplex.isTerminalObj₀.from _)
        ((simplicialOvercategoryHomEquiv (SSet.const n₁) (pullback v₁ π)).symm
          ⟨pullback.lift (simplicialOvercategoryHomEquiv σ _ (pullback.snd v₁ π)).val
            (stdSimplex.isTerminalObj₀.from _) hcone₁, by
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, (simplicialOvercategoryHomEquiv σ _ _).property, hn₁]
            · rw [Category.assoc, pullback.lift_snd]; exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
        (by
          rw [HigherToposTheory.simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
          dsimp only
          apply pullback.hom_ext
          · rw [Category.assoc, Category.assoc, pullback.lift_fst,
              ← HigherToposTheory.simplicialOvercategoryProjection_homEquiv,
              ← pullback.condition, hz₁_eq,
              stdSimplex.isTerminalObj₀.hom_ext (pullback.fst v₁ π) (stdSimplex.isTerminalObj₀.from _)]
          · rw [Category.assoc, Category.assoc, pullback.lift_snd]
            exact stdSimplex.isTerminalObj₀.hom_ext _ _)
    let fromF₁ : pullback (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ N₁) π₁ ⟶ pullback v₁ π :=
      pullback.lift (stdSimplex.isTerminalObj₀.from _)
        ((simplicialOvercategoryHomEquiv σ _).symm
          ⟨(simplicialOvercategoryHomEquiv (SSet.const n₁) _ (pullback.snd _ _)).val ≫ i₁, by
            rw [← Category.assoc, (simplicialOvercategoryHomEquiv (SSet.const n₁) _ _).property, hn₁]⟩)
        (by
          rw [HigherToposTheory.simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
          dsimp only
          have hπ₁ := HigherToposTheory.simplicialOvercategoryProjection_homEquiv (SSet.const n₁)
            (pullback.snd (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ N₁) π₁)
          rw [← Category.assoc (simplicialJoinInl _ _), ← hπ₁,
            show pullback.snd (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ N₁) π₁ ≫
              simplicialOvercategoryProjection (SSet.const n₁) =
              pullback.fst (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ N₁) π₁ ≫ SSet.const z₁ from
              pullback.condition.symm,
            Category.assoc, hz₁_eq,
            stdSimplex.isTerminalObj₀.hom_ext (pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _)])
    let eIso₁ : pullback v₁ π ≅ pullback (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ N₁) π₁ :=
      { hom := toF₁
        inv := fromF₁
        hom_inv_id := by
          apply pullback.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
            apply (simplicialOvercategoryHomEquiv σ _).injective
            apply Subtype.ext
            rw [HigherToposTheory.simplicialOvercategoryHomEquiv_naturality]
            change simplicialJoinBifunctor.map (toF₁ ×ₘ 𝟙 Δ[0]) ≫
              (simplicialOvercategoryHomEquiv σ _ ((simplicialOvercategoryHomEquiv σ _).symm _)).val = _
            rw [Equiv.apply_symm_apply]
            dsimp only
            rw [← Category.assoc, ← HigherToposTheory.simplicialOvercategoryHomEquiv_naturality,
              pullback.lift_snd]
            change (simplicialOvercategoryHomEquiv (SSet.const n₁) _
              ((simplicialOvercategoryHomEquiv (SSet.const n₁) _).symm _)).val ≫ i₁ = _
            rw [Equiv.apply_symm_apply]
            dsimp only
            rw [pullback.lift_fst]
        inv_hom_id := by
          apply pullback.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
            apply (simplicialOvercategoryHomEquiv (SSet.const n₁) _).injective
            apply Subtype.ext
            rw [HigherToposTheory.simplicialOvercategoryHomEquiv_naturality]
            change simplicialJoinBifunctor.map (fromF₁ ×ₘ 𝟙 Δ[0]) ≫
              (simplicialOvercategoryHomEquiv (SSet.const n₁) _
                ((simplicialOvercategoryHomEquiv (SSet.const n₁) _).symm _)).val = _
            rw [Equiv.apply_symm_apply]
            dsimp only
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst,
                ← HigherToposTheory.simplicialOvercategoryHomEquiv_naturality, pullback.lift_snd]
              change (simplicialOvercategoryHomEquiv σ _
                ((simplicialOvercategoryHomEquiv σ _).symm _)).val = _
              rw [Equiv.apply_symm_apply]
            · rw [Category.assoc, pullback.lift_snd]; exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
    have hz₁_lc : IsLeftCofinal (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ N₁) :=
      isLeftCofinal_of_leftAnodyne hz₁_init.leftAnodyneExtensions_point
    have hA₁ : HigherToposTheory.IsWeaklyContractible (pullback v₁ π) :=
      (HigherToposTheory.isWeaklyContractible_iff_of_iso eIso₁).2
        ((isLeftCofinal_iff_isWeaklyContractible_pullback _).1 hz₁_lc n₁)
    have hA₁₂ : HigherToposTheory.IsWeaklyContractible (pullback e₁₂ π) :=
      (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hj₁_we).1 hA₁
    exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hk₁₂_we).1 hA₁₂

end IntervalCospanCofinality

/-! ### Section 5: Initial objects in the fibers `N₀`, `N₁` and left cofinality of the cospan -/

section CommaFiberInitiality

attribute [local instance] LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex

/-- A universal arrow transfers back along a fully faithful functor. -/
private theorem isUniversalArrow_of_comp_isFullyFaithful {C D E : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {U : D ⟶ C} {j : C ⟶ E} (hj : HigherToposTheory.SimplicialMap.IsFullyFaithful j)
    {x : C _⦋0⦌} {y : D _⦋0⦌} {a : Edge x (U.app (op ⦋0⦌) y)}
    (ha : HigherToposTheory.IsUniversalArrow (U ≫ j) (j.app (op ⦋0⦌) x) y (a.map j)) :
    HigherToposTheory.IsUniversalArrow U x y a := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : E.op.Quasicategory := quasicategory_op
  intro A
  have hA : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (HigherToposTheory.UniversalMappingMap (U ≫ j) (j.app (op ⦋0⦌) x) y A (a.map j))) := ha A
  have hnat := HigherToposTheory.rightMappingSpacePostcompose_naturality_in_homotopyCategory
    (opFunctor.map j) (opObjEquiv.symm (U.app (op ⦋0⦌) A)) (HigherToposTheory.opEdge a)
  have hj_iso : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map j)
        (opObjEquiv.symm (U.app (op ⦋0⦌) A)) (opObjEquiv.symm x))) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      ((HigherToposTheory.SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
        (HigherToposTheory.SimplicialMap.isFullyFaithful_op hj) _ _)
  have hmap_comp : LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (HigherToposTheory.UniversalMappingMap U x y A a) ≫
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map j)
          (opObjEquiv.symm (U.app (op ⦋0⦌) A)) (opObjEquiv.symm x)) =
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (HigherToposTheory.UniversalMappingMap (U ≫ j) (j.app (op ⦋0⦌) x) y A (a.map j)) := by
    unfold HigherToposTheory.UniversalMappingMap
    rw [Functor.map_comp, Category.assoc, hnat, ← Category.assoc, ← Functor.map_comp,
      ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, ← Functor.map_comp]
    rfl
  have hcomp_iso : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (HigherToposTheory.UniversalMappingMap U x y A a) ≫
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map j)
          (opObjEquiv.symm (U.app (op ⦋0⦌) A)) (opObjEquiv.symm x))) := hmap_comp.symm ▸ hA
  exact IsIso.of_isIso_comp_right _
    (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map j)
        (opObjEquiv.symm (U.app (op ⦋0⦌) A)) (opObjEquiv.symm x)))

/-- Transfer finality along an isomorphism of simplicial sets. -/
private theorem isFinal_of_iso_sset {P Q : SSet.{u}} (e : P ≅ Q) {x : P _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsFinal P x) :
    LeanFormalizations.Quasicategories.IsFinal Q (e.hom.app (op ⦋0⦌) x) := by
  intro n f hf
  have hf' : (f ≫ e.inv).app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n) = x := by
    change e.inv.app (op ⦋0⦌) (f.app (op ⦋0⦌) _) = x
    rw [hf]
    exact ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op ⦋0⦌)) x
  obtain ⟨g, hg⟩ := hx n (f ≫ e.inv) hf'
  refine ⟨g ≫ e.hom, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- The vertex of `pullback U (simplicialUndercategoryProjection (SSet.const x))` associated to
an object `y` and an edge `a : x ⟶ U(y)`. -/
def underPullbackVertex {C D : SSet.{u}} (U : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (a : Edge x (U.app (op ⦋0⦌) y)) :
    (pullback U (HigherToposTheory.simplicialUndercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))) _⦋0⦌ :=
  let σ : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let u : (HigherToposTheory.simplicialUndercategory σ) _⦋0⦌ :=
    (HigherToposTheory.simplicialUndercategoryVertexEquiv σ).symm
      ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm a.edge, by
        rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inl]
        have h1 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
            (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
          congr 1; decide
        rw [h1, a.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]⟩
  SSet.yonedaEquiv (pullback.lift (SSet.const y) (SSet.const u) (by
    rw [SSet.const_comp, ← SSet.yonedaEquiv_symm_zero u,
      HigherToposTheory.simplicialUndercategoryProjection_homEquiv]
    have hu : (HigherToposTheory.simplicialUndercategoryHomEquiv σ Δ[0]
          (SSet.yonedaEquiv.symm u)).val =
        (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm a.edge := by
      rw [← HigherToposTheory.simplicialUndercategoryVertexEquiv_apply_val]
      dsimp only [u]
      exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [hu, ← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inr]
    have h0 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
        (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
      congr 1; decide
    rw [h0, a.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]))

private theorem underPullbackVertex_fst {C D : SSet.{u}} (U : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (a : Edge x (U.app (op ⦋0⦌) y)) :
    (pullback.fst U (HigherToposTheory.simplicialUndercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))).app
      (op ⦋0⦌) (underPullbackVertex U a) = y := by
  dsimp only [underPullbackVertex]
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]

private theorem underPullbackVertex_arrow {C D : SSet.{u}} (U : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (a : Edge x (U.app (op ⦋0⦌) y)) :
    (HigherToposTheory.simplicialUndercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) Δ[0]
      ((SSet.const (underPullbackVertex U a) : (Δ[0] : SSet.{u}) ⟶ _) ≫
        pullback.snd U (HigherToposTheory.simplicialUndercategoryProjection
          (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)))).val =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm a.edge := by
  let σ : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let u : (HigherToposTheory.simplicialUndercategory σ) _⦋0⦌ :=
    (HigherToposTheory.simplicialUndercategoryVertexEquiv σ).symm
      ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm a.edge, by
        rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inl]
        have h1 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
            (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
          congr 1; decide
        rw [h1, a.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]⟩
  have hconst : (SSet.const (underPullbackVertex U a) : (Δ[0] : SSet.{u}) ⟶ _) =
      SSet.yonedaEquiv.symm (underPullbackVertex U a) := (SSet.yonedaEquiv_symm_zero _).symm
  rw [hconst]
  have hsnd : SSet.yonedaEquiv.symm (underPullbackVertex U a) ≫
      pullback.snd U (HigherToposTheory.simplicialUndercategoryProjection σ) = SSet.const u := by
    dsimp only [underPullbackVertex]
    rw [Equiv.symm_apply_apply, pullback.lift_snd]
  rw [hsnd, ← SSet.yonedaEquiv_symm_zero u,
    ← HigherToposTheory.simplicialUndercategoryVertexEquiv_apply_val]
  dsimp only [u]
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- A universal arrow `a : x ⟶ U(y)` defines an initial vertex of the comma pullback
`D ×_C C_{x/}`. -/
private theorem isInitial_pullback_undercategory_of_isUniversalArrow {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {U : D ⟶ C} {x : C _⦋0⦌} {y : D _⦋0⦌}
    {a : Edge x (U.app (op ⦋0⦌) y)} (ha : HigherToposTheory.IsUniversalArrow U x y a) :
    LeanFormalizations.Quasicategories.IsInitial
      (pullback U (HigherToposTheory.simplicialUndercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)))
      (underPullbackVertex U a) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let x' : C.op _⦋0⦌ := opObjEquiv.symm x
  let a' : Edge ((opFunctor.map U).app (op ⦋0⦌) (opObjEquiv.symm y)) x' :=
    HigherToposTheory.opEdge a
  have ha' : HigherToposTheory.IsUniversalArrowTo (opFunctor.map U) (w := opObjEquiv.symm y) a' :=
    (HigherAlgebra.Adjunction.isUniversalArrow_iff_op x y a).1 ha
  have hfin : LeanFormalizations.Quasicategories.IsFinal
      (HigherToposTheory.arrowsInto (opFunctor.map U) x')
      (HigherToposTheory.arrowsIntoVertex (opFunctor.map U) a') :=
    (HigherToposTheory.isUniversalArrowTo_iff_isFinal (g := opFunctor.map U) (s := a')).1 ha'
  -- Build the isomorphism `(simplicialUndercategory (const x)).op ≅ simplicialOvercategory (const x')`.
  let e0 : (Δ[0] : SSet.{u}).op ≅ Δ[0] := stdSimplex.opIso ⦋0⦌
  let e1 : (Δ[1] : SSet.{u}).op ≅ Δ[1] := stdSimplex.opIso ⦋1⦌
  have hrev_rev : ∀ {m n : SimplexCategory} (f : m ⟶ n),
      SimplexCategory.rev.map (SimplexCategory.rev.map f) = f := by
    intro m n f
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    dsimp [SimplexCategory.rev]; exact Fin.rev_rev _
  let opOp (T : SSet.{u}) : T.op.op ≅ T :=
    { hom :=
        { app := fun _ ↦ TypeCat.ofHom fun z ↦ opObjEquiv (opObjEquiv z)
          naturality := fun _ _ f ↦ by
            ext z
            change T.map (SimplexCategory.rev.map (SimplexCategory.rev.map f.unop)).op
                (opObjEquiv (opObjEquiv z)) = T.map f (opObjEquiv (opObjEquiv z))
            rw [hrev_rev, Quiver.Hom.op_unop] }
      inv :=
        { app := fun _ ↦ TypeCat.ofHom fun z ↦ opObjEquiv.symm (opObjEquiv.symm z)
          naturality := fun _ _ f ↦ by
            ext z
            apply opObjEquiv.injective; apply opObjEquiv.injective
            change T.map f z =
              T.map (SimplexCategory.rev.map (SimplexCategory.rev.map f.unop)).op z
            rw [hrev_rev, Quiver.Hom.op_unop] }
      hom_inv_id := by ext d z; simp
      inv_hom_id := by ext d z; simp }
  have hopOp_nat {A B : SSet.{u}} (f : A ⟶ B) :
      opFunctor.map (opFunctor.map f) ≫ (opOp B).hom = (opOp A).hom ≫ f := by
    ext d z; rfl
  have hopOp_inv_nat {A B : SSet.{u}} (f : A ⟶ B) :
      (opOp A).inv ≫ opFunctor.map (opFunctor.map f) = f ≫ (opOp B).inv := by
    ext d z; rfl
  have hopOp_map_hom (T : SSet.{u}) : opFunctor.map (opOp T).hom = (opOp T.op).hom := by
    ext d z; rfl
  have hopOp_map_inv (T : SSet.{u}) : opFunctor.map (opOp T).inv = (opOp T.op).inv := by
    ext d z; rfl
  have he0_const {X : SSet.{u}} (v : X _⦋0⦌) :
      e0.inv ≫ opFunctor.map (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) =
        SSet.const (opObjEquiv.symm v) := by
    ext d z; apply opObjEquiv.injective
    change X.map _ v = X.map _ v; congr 1
  let eJoin (T : SSet.{u}) :
      (HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) T).op ≅
        HigherToposTheory.simplicialJoin T.op Δ[0] :=
    HigherAlgebra.SimplicialSet.oppositeJoinPointIso T
  have hL_inv (T : SSet.{u}) :
      simplicialJoinInl T.op (Δ[0] : SSet.{u}) ≫ (eJoin T).inv =
        opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) T) :=
    HigherAlgebra.SimplicialSet.simplicialJoinInl_oppositeJoinPointIso_inv T
  have hR_inv (T : SSet.{u}) :
      simplicialJoinInr T.op (Δ[0] : SSet.{u}) ≫ (eJoin T).inv =
        e0.inv ≫ opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) T) := by
    rw [Iso.comp_inv_eq]
    exact (HigherAlgebra.SimplicialSet.oppositeVertex_simplicialJoinInl T).symm
  have heJoin_nat {A B : SSet.{u}} (f : A ⟶ B) :
      opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) ≫ (eJoin B).hom =
        (eJoin A).hom ≫ simplicialJoinBifunctor.map (opFunctor.map f ×ₘ 𝟙 Δ[0]) := by
    change opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso Δ[0] B).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 B.op ×ₘ e0.hom) =
      ((LeanFormalizations.Quasicategories.simplicialJoinOpIso Δ[0] A).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 A.op ×ₘ e0.hom)) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (opFunctor.map f ×ₘ 𝟙 Δ[0])
    have h1 := LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality (𝟙 (Δ[0] : SSet.{u})) f
    rw [← Category.assoc, h1, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    congr 2; ext <;> simp
  let hjoin_op_iso (T : SSet.{u}) :
      HigherToposTheory.simplicialJoin T Δ[0] ≅
        (HigherToposTheory.simplicialJoin Δ[0] T.op).op :=
    { hom := simplicialJoinBifunctor.map ((opOp T).inv ×ₘ 𝟙 Δ[0]) ≫ (eJoin T.op).inv
      inv := (eJoin T.op).hom ≫ simplicialJoinBifunctor.map ((opOp T).hom ×ₘ 𝟙 Δ[0])
      hom_inv_id := by
        rw [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
          show ((opOp T).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ ((opOp T).hom ×ₘ 𝟙 Δ[0]) = 𝟙 _ from by
            apply CategoryTheory.Prod.hom_ext <;> simp,
          CategoryTheory.Functor.map_id]
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
          show ((opOp T).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ ((opOp T).inv ×ₘ 𝟙 Δ[0]) = 𝟙 _ from by
            apply CategoryTheory.Prod.hom_ext <;> simp,
          CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id] }
  have hjoin_op_nat {A B : SSet.{u}} (f : A ⟶ B) :
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) ≫ (hjoin_op_iso B).hom =
        (hjoin_op_iso A).hom ≫
          opFunctor.map (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ opFunctor.map f)) := by
    dsimp only [hjoin_op_iso]
    rw [← Category.assoc, ← Functor.map_comp,
      show (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ ((opOp B).inv ×ₘ 𝟙 Δ[0]) =
        ((opOp A).inv ×ₘ 𝟙 Δ[0]) ≫ (opFunctor.map (opFunctor.map f) ×ₘ 𝟙 Δ[0]) from
          CategoryTheory.Prod.hom_ext (hopOp_inv_nat f).symm (by simp),
      Functor.map_comp, Category.assoc, Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, heJoin_nat (opFunctor.map f), Iso.inv_hom_id_assoc]
  have hjoin_op_inv_nat {A B : SSet.{u}} (f : A ⟶ B) :
      opFunctor.map (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ opFunctor.map f)) ≫
          (hjoin_op_iso B).inv =
        (hjoin_op_iso A).inv ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) := by
    rw [Iso.comp_inv_eq, Category.assoc, hjoin_op_nat f, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  let underOpToOver :
      (HigherToposTheory.simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).op ⟶
        simplicialOvercategory (SSet.const x') :=
    (simplicialOvercategoryHomEquiv (SSet.const x') _).symm
      ⟨(hjoin_op_iso _).hom ≫ opFunctor.map
        (HigherToposTheory.simplicialUndercategoryHomEquiv (SSet.const x) _
          ((opOp _).hom)).val, by
        dsimp only [hjoin_op_iso]
        rw [← Category.assoc, ← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality,
          Category.id_comp, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
          hR_inv, Category.assoc, ← Functor.map_comp,
          (HigherToposTheory.simplicialUndercategoryHomEquiv (SSet.const x) _ _).property,
          he0_const]⟩
  let overOpToUnder :
      (simplicialOvercategory (SSet.const x')).op ⟶
        HigherToposTheory.simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
    (HigherToposTheory.simplicialUndercategoryHomEquiv (SSet.const x) _).symm
      ⟨(opOp _).inv ≫ opFunctor.map ((hjoin_op_iso _).inv ≫
        (simplicialOvercategoryHomEquiv (SSet.const x') _
          (𝟙 (simplicialOvercategory (SSet.const x')))).val) ≫ (opOp C).hom, by
        have h1 : simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialOvercategory (SSet.const x')).op ≫
            (opOp _).inv ≫ opFunctor.map (hjoin_op_iso _).inv =
            e0.inv ≫ opFunctor.map (simplicialJoinInr _ Δ[0]) := by
          rw [← Category.assoc, hopOp_inv_nat, Category.assoc, ← Functor.map_comp]
          have h2 : opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u})
                (simplicialOvercategory (SSet.const x')).op) ≫
              (hjoin_op_iso _).inv =
              e0.hom ≫ simplicialJoinInr _ Δ[0] := by
            dsimp only [hjoin_op_iso]
            rw [← Category.assoc,
              show opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u})
                  (simplicialOvercategory (SSet.const x')).op) ≫ (eJoin _).hom =
                e0.hom ≫ simplicialJoinInr _ Δ[0] from by
                  rw [← Iso.inv_comp_eq, ← Category.assoc]
                  exact (HigherAlgebra.SimplicialSet.oppositeVertex_simplicialJoinInl _).symm,
              Category.assoc, HigherToposTheory.simplicialJoinInr_naturality, Category.id_comp]
          rw [h2, Functor.map_comp, ← Category.assoc]
          congr 1; ext d z; apply opObjEquiv.injective; apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact Fin.eq_zero _
        rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc, h1,
          Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
          (simplicialOvercategoryHomEquiv (SSet.const x') _ _).property,
          ← Category.assoc, he0_const]
        ext d z
        change C.map _ (opObjEquiv (opObjEquiv (opObjEquiv.symm (opObjEquiv.symm x)))) = C.map _ x
        simp; congr 1⟩
  let overToUnderOp :
      simplicialOvercategory (SSet.const x') ⟶
        (HigherToposTheory.simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).op :=
    (opOp _).inv ≫ opFunctor.map overOpToUnder
  have hunderOp_proj :
      underOpToOver ≫ simplicialOvercategoryProjection (SSet.const x') =
        opFunctor.map (HigherToposTheory.simplicialUndercategoryProjection (SSet.const x)) := by
    rw [HigherToposTheory.simplicialOvercategoryProjection_homEquiv]
    dsimp only [underOpToOver, hjoin_op_iso]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [← Category.assoc, ← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality,
      Category.assoc (opOp _).inv, hL_inv, Category.assoc, ← Functor.map_comp,
      ← HigherToposTheory.simplicialUndercategoryProjection_homEquiv,
      Functor.map_comp, ← Category.assoc, hopOp_map_hom, Iso.inv_hom_id, Category.id_comp]
  -- Check `underOpToOver` and `overToUnderOp` are inverses.
  have hinv₁ : underOpToOver ≫ overToUnderOp = 𝟙 _ := by
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    change opFunctor.map _ = opFunctor.map _
    refine (Iso.cancel_iso_hom_right _ _ (opOp _)).1 ?_
    rw [Functor.map_id, Category.id_comp]
    have h0 : opFunctor.map (underOpToOver ≫ overToUnderOp) ≫ (opOp _).hom =
        opFunctor.map underOpToOver ≫ overOpToUnder := by
      dsimp only [overToUnderOp]
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
        hopOp_nat, hopOp_map_inv, Iso.inv_hom_id_assoc]
    rw [h0]
    apply (HigherToposTheory.simplicialUndercategoryHomEquiv (SSet.const x) _).injective
    apply Subtype.ext
    rw [HigherToposTheory.simplicialUndercategoryHomEquiv_naturality]
    dsimp only [overOpToUnder]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [← Category.assoc, ← Category.assoc, hopOp_inv_nat, Category.assoc,
      ← Functor.map_comp_assoc, ← Category.assoc, hjoin_op_inv_nat underOpToOver,
      Category.assoc,
      show simplicialJoinBifunctor.map (underOpToOver ×ₘ 𝟙 Δ[0]) ≫
          (simplicialOvercategoryHomEquiv (SSet.const x') _
            (𝟙 (simplicialOvercategory (SSet.const x')))).val =
        (simplicialOvercategoryHomEquiv (SSet.const x') _ underOpToOver).val from by
        rw [HigherToposTheory.simplicialOvercategoryHomEquiv_naturality, Category.comp_id]]
    dsimp only [underOpToOver]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [← Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hopOp_inv_nat, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hinv₂ : overToUnderOp ≫ underOpToOver = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv (SSet.const x') _).injective
    apply Subtype.ext
    rw [HigherToposTheory.simplicialOvercategoryHomEquiv_naturality]
    dsimp only [underOpToOver]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [← Category.assoc, hjoin_op_nat, Category.assoc, ← Functor.map_comp,
      ← HigherToposTheory.simplicialUndercategoryHomEquiv_naturality]
    have h0 : opFunctor.map overToUnderOp ≫ (opOp _).hom = overOpToUnder := by
      dsimp only [overToUnderOp]
      rw [Functor.map_comp, Category.assoc, hopOp_nat, hopOp_map_inv, Iso.inv_hom_id_assoc]
    rw [h0]
    dsimp only [overOpToUnder]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [Functor.map_comp, Functor.map_comp, hopOp_map_inv, hopOp_map_hom,
      ← Category.assoc (opOp _).inv, hopOp_inv_nat, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  let underOpIso : (HigherToposTheory.simplicialUndercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).op ≅
      simplicialOvercategory (SSet.const x') :=
    ⟨underOpToOver, overToUnderOp, hinv₁, hinv₂⟩
  -- Build the pullback isomorphism `(pullback U π).op ≅ arrowsInto (opFunctor.map U) x'`.
  let P := pullback U (HigherToposTheory.simplicialUndercategoryProjection
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
  let Q := HigherToposTheory.arrowsInto (opFunctor.map U) x'
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have : PreservesLimits SSet.opFunctor.{u} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  have hpbOp : IsPullback
      (opFunctor.map (pullback.snd U (HigherToposTheory.simplicialUndercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))) ≫
        underOpIso.hom)
      (opFunctor.map (pullback.fst U (HigherToposTheory.simplicialUndercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))))
      (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (SSet.const x'))
      (opFunctor.map U) := by
    have h1 := ((IsPullback.of_hasPullback U
      (HigherToposTheory.simplicialUndercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))).flip).map opFunctor
    refine IsPullback.of_iso h1 (Iso.refl _) underOpIso (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) ?_ (by simp)
    simpa [underOpIso] using hunderOp_proj.symm
  let ePQ : P.op ≅ Q := hpbOp.isoPullback
  -- Show `ePQ.hom` sends `opObjEquiv.symm (underPullbackVertex U a)` to `arrowsIntoVertex`.
  have hv_eq : ePQ.hom.app (op ⦋0⦌) (opObjEquiv.symm (underPullbackVertex U a)) =
      HigherToposTheory.arrowsIntoVertex (opFunctor.map U) a' := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]
    apply pullback.hom_ext
    · apply (simplicialOvercategoryHomEquiv (SSet.const x') Δ[0]).injective
      apply Subtype.ext
      have hfst : ePQ.hom ≫ pullback.fst
            (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (SSet.const x'))
            (opFunctor.map U) =
          opFunctor.map (pullback.snd U
            (HigherToposTheory.simplicialUndercategoryProjection (SSet.const x))) ≫
            underOpIso.hom := hpbOp.isoPullback_hom_fst
      have h1 : SSet.const (ePQ.hom.app (op ⦋0⦌) (opObjEquiv.symm (underPullbackVertex U a))) ≫
          pullback.fst
            (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (SSet.const x'))
            (opFunctor.map U) =
          SSet.const (opObjEquiv.symm (underPullbackVertex U a)) ≫
            opFunctor.map (pullback.snd U
              (HigherToposTheory.simplicialUndercategoryProjection (SSet.const x))) ≫
            underOpIso.hom := by
        rw [← hfst, ← Category.assoc, SSet.const_comp]
      rw [h1, HigherToposTheory.simplicialOvercategoryHomEquiv_naturality]
      have h2 := HigherToposTheory.arrowsIntoVertex_projection (opFunctor.map U) a'
      rw [← SSet.yonedaEquiv_symm_zero, HigherToposTheory.const_arrowsIntoVertex]
      -- Both sides are maps `Δ[0] ⋆ Δ[0] ⟶ C.op`; check equality via `simplicialJoinStdIso 0 0`.
      apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
      apply SSet.yonedaEquiv.injective
      apply opObjEquiv.injective
      change _ = a.edge
      dsimp only [underOpIso, underOpToOver]
      rw [Equiv.apply_symm_apply]
      dsimp only
      have hval := underPullbackVertex_arrow U a
      have hconst' : (SSet.const (opObjEquiv.symm (underPullbackVertex U a)) : (Δ[0] : SSet.{u}) ⟶ P.op) =
          e0.inv ≫ opFunctor.map (SSet.const (underPullbackVertex U a)) := (he0_const _).symm
      rw [hconst']
      have hjoin1 : (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (e0.inv ×ₘ 𝟙 Δ[0]) ≫
          (eJoin Δ[0]).inv =
          e1.inv ≫ opFunctor.map (simplicialJoinStdIso 0 0).inv := by
        apply (cancel_mono (opFunctor.map (simplicialJoinStdIso 0 0).hom ≫ e1.hom)).1
        apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
        intro v
        obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        have hRHS : (e1.inv ≫ opFunctor.map (simplicialJoinStdIso 0 0).inv) ≫
            opFunctor.map (simplicialJoinStdIso 0 0).hom ≫ e1.hom = 𝟙 Δ[1] := by
          rw [Category.assoc, ← Category.assoc (opFunctor.map _), ← Functor.map_comp,
            Iso.inv_hom_id, Functor.map_id, Category.id_comp, Iso.inv_hom_id]
        rw [hRHS, Category.comp_id]
        fin_cases j
        · have hδ1 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              (simplicialJoinStdIso 0 0).inv = simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
            rw [Iso.comp_inv_eq, HigherToposTheory.simplicialJoinStdIso_inl,
              show stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
                (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) from by congr 1; decide,
              stdSimplex.δ_one_eq_const]
          have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              ((simplicialJoinStdIso 0 0).inv ≫
                simplicialJoinBifunctor.map (e0.inv ×ₘ 𝟙 Δ[0]) ≫
                (eJoin Δ[0]).inv) ≫
              opFunctor.map (simplicialJoinStdIso 0 0).hom ≫ e1.hom =
              SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
            rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hδ1,
              HigherToposTheory.simplicialJoinInl_naturality,
              Category.assoc e0.inv, hL_inv Δ[0],
              Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
              HigherToposTheory.simplicialJoinStdIso_inr]
            have h0 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
                (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by congr 1; decide
            rw [h0]; ext d z; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
            apply OrderHom.ext; funext i; rfl
          exact congrArg SSet.yonedaEquiv h1
        · have hδ0 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              (simplicialJoinStdIso 0 0).inv = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
            rw [Iso.comp_inv_eq, HigherToposTheory.simplicialJoinStdIso_inr,
              show stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
                (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) from by congr 1; decide,
              stdSimplex.δ_zero_eq_const]
          have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              ((simplicialJoinStdIso 0 0).inv ≫
                simplicialJoinBifunctor.map (e0.inv ×ₘ 𝟙 Δ[0]) ≫
                (eJoin Δ[0]).inv) ≫
              opFunctor.map (simplicialJoinStdIso 0 0).hom ≫ e1.hom =
              SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
            rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hδ0,
              HigherToposTheory.simplicialJoinInr_naturality,
              Category.id_comp, hR_inv Δ[0],
              Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
              HigherToposTheory.simplicialJoinStdIso_inl]
            have h1' : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
                (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by congr 1; decide
            rw [h1']; ext d z; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
            apply OrderHom.ext; funext i; rfl
          exact congrArg SSet.yonedaEquiv h1
      have hstep : (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map
            ((e0.inv ≫ opFunctor.map (SSet.const (underPullbackVertex U a)) ≫
              opFunctor.map (pullback.snd U _)) ×ₘ 𝟙 Δ[0]) ≫
          (hjoin_op_iso _).hom ≫
          opFunctor.map (HigherToposTheory.simplicialUndercategoryHomEquiv (SSet.const x) _
            ((opOp _).hom)).val =
          e1.inv ≫ opFunctor.map (SSet.yonedaEquiv.symm a.edge) := by
        rw [← Category.assoc, ← Category.assoc,
          Category.assoc (simplicialJoinStdIso 0 0).inv, hjoin_op_nat,
          Category.assoc ((hjoin_op_iso Δ[0]).hom), ← Functor.map_comp,
          ← HigherToposTheory.simplicialUndercategoryHomEquiv_naturality]
        have hcomp_s : opFunctor.map (e0.inv ≫ opFunctor.map (SSet.const (underPullbackVertex U a)) ≫
              opFunctor.map (pullback.snd U _)) ≫ (opOp _).hom =
            e0.hom ≫ (SSet.const (underPullbackVertex U a) : (Δ[0] : SSet.{u}) ⟶ _) ≫
              pullback.snd U _ := by
          rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hopOp_nat,
            hopOp_nat]
          ext d z; rfl
        rw [hcomp_s, HigherToposTheory.simplicialUndercategoryHomEquiv_naturality, hval,
          Functor.map_comp, ← Category.assoc, ← Category.assoc]
        have he0_join : (hjoin_op_iso (Δ[0] : SSet.{u})).hom ≫
            opFunctor.map (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ e0.hom)) =
            simplicialJoinBifunctor.map (e0.inv ×ₘ 𝟙 Δ[0]) ≫ (eJoin Δ[0]).inv := by
          dsimp only [hjoin_op_iso]
          rw [Category.assoc]
          have h1 : (eJoin (Δ[0] : SSet.{u}).op).inv ≫
              opFunctor.map (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ e0.hom)) =
              simplicialJoinBifunctor.map (opFunctor.map e0.hom ×ₘ 𝟙 Δ[0]) ≫
                (eJoin Δ[0]).inv := by
            rw [Iso.inv_comp_eq, ← Category.assoc, Iso.comp_inv_eq]
            exact (heJoin_nat e0.hom).symm
          rw [h1, ← Category.assoc, ← Functor.map_comp]
          congr 2; apply CategoryTheory.Prod.hom_ext
          · ext d z; apply opObjEquiv.injective; apply stdSimplex.objEquiv.injective
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact Fin.eq_zero _
          · simp
        rw [Category.assoc (simplicialJoinStdIso 0 0).inv, he0_join, ← Category.assoc,
          hjoin1, Category.assoc, Functor.map_comp, ← Category.assoc (opFunctor.map _),
          ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id, Category.id_comp]
      exact congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ C.op ↦ opObjEquiv (SSet.yonedaEquiv f)) hstep
    · rw [SSet.const_comp, HigherToposTheory.arrowsIntoVertex_snd,
        ← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
      have hsnd : ePQ.hom ≫ pullback.snd _ _ =
          opFunctor.map (pullback.fst U
            (HigherToposTheory.simplicialUndercategoryProjection (SSet.const x))) :=
        hpbOp.isoPullback_hom_snd
      rw [hsnd, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      congr 1; apply opObjEquiv.injective
      change (pullback.fst U _).app (op ⦋0⦌) (underPullbackVertex U a) = y
      exact underPullbackVertex_fst U a
  rw [HigherToposTheory.isInitial_iff_isFinal_op]
  have hfinP : LeanFormalizations.Quasicategories.IsFinal P.op
      (ePQ.inv.app (op ⦋0⦌) (HigherToposTheory.arrowsIntoVertex (opFunctor.map U) a')) :=
    isFinal_of_iso_sset ePQ.symm hfin
  have hback : ePQ.inv.app (op ⦋0⦌) (HigherToposTheory.arrowsIntoVertex (opFunctor.map U) a') =
      opObjEquiv.symm (underPullbackVertex U a) := by
    rw [← hv_eq]
    exact ConcreteCategory.congr_hom (congr_app ePQ.hom_inv_id (op ⦋0⦌)) _
  rwa [hback] at hfinP

/-- An edge in `(ihom Δ[1]).obj O` whose source and target evaluations are inert in `O` is
`((ihom Δ[1]).map r)`-coCartesian. -/
theorem isCocartesianEdge_ihom_of_isInert {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} (hr : IsInfinityOperad r)
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj O)
    (h0 : IsInertEdge r (e ≫ evalAtVertex v0 O))
    (h1 : IsInertEdge r (e ≫ evalAtVertex v1 O)) :
    IsCocartesianEdge ((ihom (Δ[1] : SSet.{u})).map r) e := by
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  let inertSet : Set ((Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) :=
    {u | ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), u = nerveEdge f ∧ FinitePointed.IsInert f}
  have hconst_inert : ∀ v : FinitePointed.nerve.{u} _⦋0⦌, SSet.const v ∈ inertSet := by
    intro v
    let M := nerveEquiv v
    have hv : v = ComposableArrows.mk₀ M := (nerveEquiv.symm_apply_apply v).symm
    refine ⟨M, M, 𝟙 M, ?_, fun i ↦ ⟨some i, rfl, fun x hx ↦ by
      cases x with
      | none => exact absurd hx (Option.some_ne_none _).symm
      | some j => exact congrArg some (Option.some.inj hx)⟩⟩
    apply SSet.yonedaEquiv.injective
    rw [hv]
    apply ComposableArrows.ext₁ <;> rfl
  have hconst_O : ∀ x : O _⦋0⦌, IsInertEdge r (SSet.const x) := by
    intro x
    refine ⟨?_, ?_⟩
    · rw [SSet.const_comp]; exact hconst_inert _
    · have hid : (SSet.const x : (Δ[1] : SSet.{u}) ⟶ O) = SSet.yonedaEquiv.symm (Edge.id x).edge := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ ↦ O.map k.op x) (Subsingleton.elim _ _)
      rw [hid]
      have : IsIso (SSet.HomotopyCategory.homMk (Edge.id x)) := by
        rw [SSet.HomotopyCategory.homMk_id]; infer_instance
      exact HigherAlgebra.Quasicategory.isCocartesianEdge_of_isIso_homMk r (Edge.id x)
  let B : HigherToposTheory.MarkedSSet.{u} := ⟨FinitePointed.nerve, inertSet, hconst_inert⟩
  let E : HigherToposTheory.MarkedSSet.{u} := ⟨O, {u | IsInertEdge r u}, hconst_O⟩
  let pZ : E ⟶ B := ⟨r, fun hu ↦ hu.1⟩
  have hpZ : HigherAlgebra.leftMarkedAnodyne.rlp pZ := by
    refine (HigherAlgebra.leftMarkedAnodyne_rlp_iff pZ).2 ⟨‹_›, fun _ ↦ Iff.rfl, ?_⟩
    rintro x u ⟨M, N, f, rfl, hf⟩ hx
    let x0 : O _⦋0⦌ := SSet.yonedaEquiv x
    have hx_const : x = SSet.const x0 := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have hx_over : r.app (op ⦋0⦌) x0 = ComposableArrows.mk₀ M := by
      have h := congrArg SSet.yonedaEquiv hx
      rw [hx_const, SSet.const_comp, SSet.yonedaEquiv_const] at h
      exact h.symm.trans (nerve.edgeMk f).src_eq
    obtain ⟨y, e', he'_over, he'_cc⟩ := hr.1 M N f hf x0 hx_over
    refine ⟨SSet.yonedaEquiv.symm e'.edge, ⟨⟨M, N, f,
      (symm_edge_comp_eq_nerveEdge_iff e' f).2 he'_over, hf⟩, he'_cc⟩, ?_,
      (symm_edge_comp_eq_nerveEdge_iff e' f).2 he'_over⟩
    rw [e'.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, hx_const]
  -- Define marked simplicial sets for `(ihom Δ[1]).obj O ⟶ (ihom Δ[1]).obj N(Fin∗)`.
  let K : SSet.{u} := Δ[1]
  let BK : HigherToposTheory.MarkedSSet.{u} :=
    ⟨(ihom K).obj FinitePointed.nerve,
      {u | ∀ k : K _⦋0⦌, u ≫ evalAtVertex k FinitePointed.nerve ∈ inertSet},
      fun v k ↦ by rw [SSet.const_comp]; exact hconst_inert _⟩
  let EK : HigherToposTheory.MarkedSSet.{u} :=
    ⟨(ihom K).obj O,
      {u | ∀ k : K _⦋0⦌, IsInertEdge r (u ≫ evalAtVertex k O)},
      fun v k ↦ by rw [SSet.const_comp]; exact hconst_O _⟩
  let pK : EK ⟶ BK := ⟨(ihom K).map r, fun {u} hu k ↦ by
    rw [Category.assoc, HigherToposTheory.ihom_map_comp_evalAtVertex]
    exact (hu k).1⟩
  have hpK : HigherAlgebra.leftMarkedAnodyne.rlp pK := by
    intro U V i hi
    refine ⟨fun {a b} sq ↦ ?_⟩
    have ha_mem : ∀ {γ : (Δ[1] : SSet.{u}) ⟶ K ⊗ U.obj},
        γ ∈ (HigherToposTheory.MarkedSSet.flat.obj K ⊗ U).marked →
          γ ≫ uncurry a.hom ∈ E.marked := by
      intro γ hγ
      obtain ⟨⟨k, hk⟩, hγ₂⟩ := (HigherToposTheory.MarkedSSet.mem_tensorObj_marked_iff
        (HigherToposTheory.MarkedSSet.flat.obj K) U γ).1 hγ
      have hγ_eq : γ = lift (SSet.const k) (γ ≫ snd K U.obj) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [CartesianMonoidalCategory.lift_fst]; exact hk.symm
        · rw [CartesianMonoidalCategory.lift_snd]
      have hcomp : γ ≫ uncurry a.hom = (γ ≫ snd K U.obj ≫ a.hom) ≫ evalAtVertex k O := by
        rw [HigherToposTheory.comp_evalAtVertex, uncurry_natural_left, uncurry_natural_left,
          ← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
          Category.id_comp, CartesianMonoidalCategory.lift_whiskerLeft, ← hγ_eq]
      rw [hcomp]
      exact a.map_mem hγ₂ k
    have hb_mem : ∀ {γ : (Δ[1] : SSet.{u}) ⟶ K ⊗ V.obj},
        γ ∈ (HigherToposTheory.MarkedSSet.flat.obj K ⊗ V).marked →
          γ ≫ uncurry b.hom ∈ B.marked := by
      intro γ hγ
      obtain ⟨⟨k, hk⟩, hγ₂⟩ := (HigherToposTheory.MarkedSSet.mem_tensorObj_marked_iff
        (HigherToposTheory.MarkedSSet.flat.obj K) V γ).1 hγ
      have hγ_eq : γ = lift (SSet.const k) (γ ≫ snd K V.obj) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [CartesianMonoidalCategory.lift_fst]; exact hk.symm
        · rw [CartesianMonoidalCategory.lift_snd]
      have hcomp : γ ≫ uncurry b.hom =
          (γ ≫ snd K V.obj ≫ b.hom) ≫ evalAtVertex k FinitePointed.nerve := by
        rw [HigherToposTheory.comp_evalAtVertex, uncurry_natural_left, uncurry_natural_left,
          ← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
          Category.id_comp, CartesianMonoidalCategory.lift_whiskerLeft, ← hγ_eq]
      rw [hcomp]
      exact b.map_mem hγ₂ k
    let a' : HigherToposTheory.MarkedSSet.flat.obj K ⊗ U ⟶ E := ⟨uncurry a.hom, ha_mem⟩
    let b' : HigherToposTheory.MarkedSSet.flat.obj K ⊗ V ⟶ B := ⟨uncurry b.hom, hb_mem⟩
    have hsq : CommSq a' (HigherToposTheory.MarkedSSet.flat.obj K ◁ i) pZ b' := ⟨by
      apply HigherToposTheory.MarkedSSet.hom_ext
      change uncurry a.hom ≫ r = (K ◁ i.hom) ≫ uncurry b.hom
      rw [← uncurry_natural_right, ← uncurry_natural_left]
      exact congrArg uncurry (congrArg HigherToposTheory.MarkedSSet.Hom.hom sq.w)⟩
    have hi' : HigherAlgebra.leftMarkedAnodyne (HigherToposTheory.MarkedSSet.flat.obj K ◁ i) := by
      let eIso : Arrow.mk (HigherToposTheory.MarkedSSet.flat.obj K ◁ i) ≅
          Arrow.mk (i ▷ HigherToposTheory.MarkedSSet.flat.obj K) :=
        Arrow.isoMk (β_ _ U) (β_ _ V) (BraidedCategory.braiding_naturality_right _ i).symm
      exact (HigherAlgebra.leftMarkedAnodyne.arrow_mk_iso_iff eIso).2
        (HigherAlgebra.leftMarkedAnodyne_whiskerRight hi _)
    have : HasLiftingProperty (HigherToposTheory.MarkedSSet.flat.obj K ◁ i) pZ := hpZ _ hi'
    let h := hsq.lift
    let h₀ : K ⊗ V.obj ⟶ O := h.hom
    let l₀ : V.obj ⟶ (ihom K).obj O := curry h₀
    have hl_mem : ∀ {u : (Δ[1] : SSet.{u}) ⟶ V.obj}, u ∈ V.marked → u ≫ l₀ ∈ EK.marked := by
      intro u hu k
      have hcomp : (u ≫ l₀) ≫ evalAtVertex k O = lift (SSet.const k) u ≫ h₀ := by
        rw [Category.assoc]
        dsimp only [l₀]
        rw [HigherToposTheory.comp_evalAtVertex, uncurry_curry, ← Category.assoc,
          CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
      rw [hcomp]
      have hmem : (lift (SSet.const k) u : (Δ[1] : SSet.{u}) ⟶
            (HigherToposTheory.MarkedSSet.flat.obj K ⊗ V).obj) ∈
          (HigherToposTheory.MarkedSSet.flat.obj K ⊗ V).marked :=
        (HigherToposTheory.MarkedSSet.mem_tensorObj_marked_iff
          (HigherToposTheory.MarkedSSet.flat.obj K) V _).2
          ⟨⟨k, (CartesianMonoidalCategory.lift_fst (SSet.const k) u).symm⟩,
           (CartesianMonoidalCategory.lift_snd (SSet.const k) u).symm ▸ hu⟩
      exact h.map_mem hmem
    let l : V ⟶ EK := ⟨l₀, hl_mem⟩
    refine CommSq.HasLift.mk' ⟨l, HigherToposTheory.MarkedSSet.hom_ext ?_,
      HigherToposTheory.MarkedSSet.hom_ext ?_⟩
    · change i.hom ≫ curry h₀ = a.hom
      rw [← curry_natural_left]
      exact (congrArg curry (congrArg HigherToposTheory.MarkedSSet.Hom.hom hsq.fac_left)).trans
        (curry_uncurry _)
    · change curry h₀ ≫ (ihom K).map r = b.hom
      rw [← curry_natural_right]
      exact (congrArg curry (congrArg HigherToposTheory.MarkedSSet.Hom.hom hsq.fac_right)).trans
        (curry_uncurry _)
  have hchar := ((HigherAlgebra.leftMarkedAnodyne_rlp_iff pK).1 hpK).2.1 e
  refine (hchar.1 ?_).2
  intro k
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  fin_cases j
  · exact h0
  · exact h1

/-- In the nerve of an ordinary category, postcomposition by `f : b ⟶ c` induces an isomorphism
on right mapping spaces whenever `g ↦ g ≫ f` is bijective on `Hom(a, b) → Hom(a, c)`. -/
private theorem isIso_rightMappingSpacePostcompose_nerve_of_bijective {𝒟 : Type u}
    [SmallCategory 𝒟] {a b c : 𝒟} (f : b ⟶ c)
    (hf : Function.Bijective fun g : a ⟶ b ↦ g ≫ f) :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
      (X := nerve 𝒟) (nerveEquiv.symm a) (nerve.edgeMk f)) := by
  let φ := LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
    (X := nerve 𝒟) (nerveEquiv.symm a) (nerve.edgeMk f)
  let A := LeanFormalizations.Quasicategories.rightMappingSpace
    (X := nerve 𝒟) (nerveEquiv.symm a) (nerveEquiv.symm b)
  let B := LeanFormalizations.Quasicategories.rightMappingSpace
    (X := nerve 𝒟) (nerveEquiv.symm a) (nerveEquiv.symm c)
  have hkey {X : SSet.{u}} (hX : ∀ (m n : SimplexCategoryᵒᵖ) (u v : m ⟶ n) (s : X.obj m),
      X.map u s = X.map v s) {n : SimplexCategoryᵒᵖ} (s : X.obj n) :
      X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op s) = s := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact (hX _ _ _ (𝟙 n) s).trans (by simp)
  have hdiscA : ∀ (m n : SimplexCategoryᵒᵖ) (u v : m ⟶ n) (s : A.obj m), A.map u s = A.map v s :=
    fun _ _ u v s ↦ HigherAlgebra.Quasicategory.rightMappingSpace_nerve_map_eq u v s
  have hdiscB : ∀ (m n : SimplexCategoryᵒᵖ) (u v : m ⟶ n) (s : B.obj m), B.map u s = B.map v s :=
    fun _ _ u v s ↦ HigherAlgebra.Quasicategory.rightMappingSpace_nerve_map_eq u v s
  have h0_bij : Function.Bijective (φ.app (op ⦋0⦌)) := by
    let eA := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv
      (X := nerve 𝒟) (nerveEquiv.symm a) (nerveEquiv.symm b)
    let eB := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv
      (X := nerve 𝒟) (nerveEquiv.symm a) (nerveEquiv.symm c)
    have hval (g : a ⟶ b) :
        eB (φ.app (op ⦋0⦌) (eA.symm (nerve.edgeMk g))) = nerve.edgeMk (g ≫ f) := by
      have τ := LeanFormalizations.Quasicategories.rightMappingSpacePostcompose_triangle
        (nerveEquiv.symm a) (nerve.edgeMk f) (eA.symm (nerve.edgeMk g))
      have hsrc : eA (eA.symm (nerve.edgeMk g)) = nerve.edgeMk g := Equiv.apply_symm_apply _ _
      have hg : EdgeOver (𝟙 (nerve 𝒟)) (eA (eA.symm (nerve.edgeMk g))) g := by
        rw [hsrc]; rfl
      have hcomp := hg.comp τ (rfl : EdgeOver (𝟙 (nerve 𝒟)) (nerve.edgeMk f) f)
      apply Edge.ext
      exact hcomp
    constructor
    · intro x y hxy
      obtain ⟨g1, hg1⟩ := nerve.edgeMk_surjective (eA x)
      obtain ⟨g2, hg2⟩ := nerve.edgeMk_surjective (eA y)
      have hx : x = eA.symm (nerve.edgeMk g1) := (eA.symm_apply_eq.2 hg1).symm
      have hy : y = eA.symm (nerve.edgeMk g2) := (eA.symm_apply_eq.2 hg2).symm
      rw [hx, hy] at hxy ⊢
      have hcomp := congrArg eB hxy
      rw [hval g1, hval g2] at hcomp
      have hg : g1 ≫ f = g2 ≫ f := by
        have h1 : (ComposableArrows.mk₁ (g1 ≫ f) : ComposableArrows 𝒟 1) =
            ComposableArrows.mk₁ (g2 ≫ f) := congrArg Edge.edge hcomp
        exact eq_of_heq (Sigma.mk.inj
          (congrArg (fun F : ComposableArrows 𝒟 1 ↦
            (⟨(F.left, F.right), F.hom⟩ : Σ p : 𝒟 × 𝒟, p.1 ⟶ p.2)) h1)).2
      rw [hf.1 hg]
    · intro z
      obtain ⟨h, hh⟩ := nerve.edgeMk_surjective (eB z)
      obtain ⟨g, rfl⟩ := hf.2 h
      refine ⟨eA.symm (nerve.edgeMk g), eB.injective ?_⟩
      rw [hval g, hh]
  have (n : SimplexCategoryᵒᵖ) : IsIso (φ.app n) := by
    refine (isIso_iff_bijective _).2 ⟨fun s t hst ↦ ?_, fun y ↦ ?_⟩
    · have nat (u : n ⟶ op ⦋0⦌) (x : A.obj n) :
          φ.app (op ⦋0⦌) (A.map u x) = B.map u (φ.app n x) :=
        ConcreteCategory.congr_hom (φ.naturality u) x
      rw [← hkey hdiscA s, ← hkey hdiscA t,
        h0_bij.1 ((nat _ s).trans ((congrArg _ hst).trans (nat _ t).symm))]
    · obtain ⟨x, hx⟩ := h0_bij.2 (B.map (SimplexCategory.const ⦋0⦌ n.unop 0).op y)
      refine ⟨A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x, ?_⟩
      have nat : φ.app n (A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x) =
          B.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (φ.app (op ⦋0⦌) x) :=
        ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) x
      exact nat.trans ((congrArg _ hx).trans (hkey hdiscB y))
  exact NatIso.isIso_of_isIso_app φ

/-- Helper: `γ₁ = lift (𝟙 O) (const v1) ≫ γO` lands in `KO r` with `γ₁ ≫ KO.ι = curry (snd Δ[1] O)`,
and for every `X : KO r`, `Z̃ = (X₁, γt)` is initial in `pullback γ₁ (simplicialUndercategoryProjection (const X))`. -/
theorem exists_initial_fiber_one {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}}
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (X : (KO r : SSet.{u}) _⦋0⦌) :
    let γ₁ : O ⟶ (KO r : SSet.{u}) := lift (𝟙 O) (SSet.const v1) ≫ γO
    let X₁ : O _⦋0⦌ := (e₁ r).app (op ⦋0⦌) X
    ∃ (γt : Edge X (γ₁.app (op ⦋0⦌) X₁)),
      LeanFormalizations.Quasicategories.IsInitial
        (pullback γ₁ (HigherToposTheory.simplicialUndercategoryProjection
          (SSet.const X : (Δ[0] : SSet.{u}) ⟶ (KO r : SSet.{u}))))
        (underPullbackVertex γ₁ γt) ∧
      SSet.yonedaEquiv.symm γt.edge ≫ e₁ r = SSet.const X₁ := by
  intro γ₁ X₁
  have : ((KO r : SSet.{u})).Quasicategory := inferInstance
  have : ((ihom (Δ[1] : SSet.{u})).obj O).Quasicategory :=
    HigherToposTheory.functorSimplicialSet_quasicategory Δ[1] O
  let ArrO : SSet.{u} := (ihom (Δ[1] : SSet.{u})).obj O
  let ev₁ : ArrO ⟶ O := evalAtVertex v1 O
  let δ : O ⟶ ArrO := curry (snd (Δ[1] : SSet.{u}) O)
  have hmax1 : ∀ {Z : SSet.{u}} (f : Z ⟶ Δ[1]),
      lift f (SSet.const v1 : Z ⟶ Δ[1]) ≫ intervalMax = SSet.const v1 := by
    intro Z f; ext d z; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
    apply OrderHom.ext; funext i; exact max_eq_right (Fin.le_last _)
  have hγ₁_ι : γ₁ ≫ (KO r).ι = δ := by
    dsimp only [γ₁, δ]
    rw [Category.assoc, hγO, ← curry_natural_left]
    apply congrArg curry
    have hstep : ((Δ[1] : SSet.{u}) ◁ lift (𝟙 O) (SSet.const v1)) ≫
        lift (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) =
        lift (SSet.const v1) (snd (Δ[1] : SSet.{u}) O) := by
      apply CartesianMonoidalCategory.hom_ext
      · ext d z; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext i; exact max_eq_right (Fin.le_last _)
      · simp
    rw [← Category.assoc, hstep]
    have hsec : lift (SSet.const v1) (snd (Δ[1] : SSet.{u}) O) ≫
        uncurry (sSec ≫ (OPointed r).ι) = snd (Δ[1] : SSet.{u}) O ≫ sSec ≫ ePointed r := by
      rw [show snd (Δ[1] : SSet.{u}) O ≫ sSec ≫ ePointed r =
            (snd (Δ[1] : SSet.{u}) O ≫ (sSec ≫ (OPointed r).ι)) ≫ evalAtVertex v1 O by
          simp [ePointed, Category.assoc],
        HigherToposTheory.comp_evalAtVertex,
        uncurry_natural_left (snd (Δ[1] : SSet.{u}) O) (sSec ≫ (OPointed r).ι),
        ← Category.assoc]
      congr 1
    rw [hsec, hsSec, Category.comp_id]
  have hδ_ev₁ : δ ≫ ev₁ = 𝟙 O := by
    dsimp only [δ, ev₁]
    rw [HigherToposTheory.comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]
  -- Build the strict adjunction unit `η : 𝟙 ArrO ⟹ ev₁ ≫ δ`.
  let H : ArrO ⊗ (Δ[1] : SSet.{u}) ⟶ ArrO :=
    curry (lift
      (lift (fst (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]))
        (snd (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]) ≫ snd ArrO Δ[1]) ≫ intervalMax)
      (snd (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]) ≫ fst ArrO Δ[1]) ≫
      uncurry (𝟙 ArrO))
  have hH₀ : SSet.ι₀ ≫ H = 𝟙 ArrO := by
    dsimp only [H]
    rw [← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry]
    have hstep : ((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫
        lift (lift (fst (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]) ≫ snd ArrO Δ[1]) ≫ intervalMax)
          (snd (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]) ≫ fst ArrO Δ[1]) =
        𝟙 (Δ[1] ⊗ ArrO) := by
      apply CartesianMonoidalCategory.hom_ext
      · ext d z; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext i; exact max_eq_left (Fin.zero_le _)
      · simp [SSet.ι₀]
    rw [← Category.assoc, hstep, Category.id_comp]
  have hH₁ : SSet.ι₁ ≫ H = ev₁ ≫ δ := by
    dsimp only [H, ev₁, δ]
    rw [← curry_natural_left, ← curry_natural_left]
    apply congrArg curry
    have hstep : ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫
        lift (lift (fst (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]) ≫ snd ArrO Δ[1]) ≫ intervalMax)
          (snd (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]) ≫ fst ArrO Δ[1]) =
        lift (SSet.const v1) (snd (Δ[1] : SSet.{u}) ArrO) := by
      apply CartesianMonoidalCategory.hom_ext
      · ext d z; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext i; exact max_eq_right (Fin.le_last _)
      · simp [SSet.ι₁]
    rw [← Category.assoc, hstep]
    have hev : snd (Δ[1] : SSet.{u}) ArrO ≫ evalAtVertex v1 O =
        lift (SSet.const v1) (snd (Δ[1] : SSet.{u}) ArrO) ≫ uncurry (𝟙 ArrO) := by
      rw [show snd (Δ[1] : SSet.{u}) ArrO ≫ evalAtVertex v1 O =
            (snd (Δ[1] : SSet.{u}) ArrO ≫ 𝟙 ArrO) ≫ evalAtVertex v1 O by simp,
        HigherToposTheory.comp_evalAtVertex, uncurry_natural_left, ← Category.assoc]
      congr 1
    rw [← hev, CartesianMonoidalCategory.whiskerLeft_snd]
  let η : HigherToposTheory.AdjunctionUnitTransformation ev₁ δ :=
    ⟨H, hH₀, hH₁, by ext d z; exact Subsingleton.elim _ _⟩
  have htri₁ : η.h ≫ ev₁ = fst ArrO (Δ[1] : SSet.{u}) ≫ ev₁ := by
    dsimp only [η, H, ev₁]
    rw [HigherToposTheory.comp_evalAtVertex, uncurry_curry]
    have hstep : lift (SSet.const v1) (𝟙 (ArrO ⊗ (Δ[1] : SSet.{u}))) ≫
        lift (lift (fst (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]) ≫ snd ArrO Δ[1]) ≫ intervalMax)
          (snd (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]) ≫ fst ArrO Δ[1]) =
        lift (SSet.const v1) (fst ArrO (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · ext d z; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext i; exact max_eq_left (Fin.le_last _)
      · simp
    rw [← Category.assoc, hstep]
    rw [show fst ArrO (Δ[1] : SSet.{u}) ≫ evalAtVertex v1 O =
          (fst ArrO (Δ[1] : SSet.{u}) ≫ 𝟙 ArrO) ≫ evalAtVertex v1 O by simp,
      HigherToposTheory.comp_evalAtVertex, uncurry_natural_left, ← Category.assoc]
    congr 1
  have htri₂ : (δ ▷ (Δ[1] : SSet.{u})) ≫ η.h = fst O (Δ[1] : SSet.{u}) ≫ δ := by
    dsimp only [η, H, δ]
    rw [← curry_natural_left, ← curry_natural_left]
    apply congrArg curry
    have hstep : ((Δ[1] : SSet.{u}) ◁ (curry (snd (Δ[1] : SSet.{u}) O) ▷ (Δ[1] : SSet.{u}))) ≫
        lift (lift (fst (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]) ≫ snd ArrO Δ[1]) ≫ intervalMax)
          (snd (Δ[1] : SSet.{u}) (ArrO ⊗ Δ[1]) ≫ fst ArrO Δ[1]) =
        lift (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        ((Δ[1] : SSet.{u}) ◁ curry (snd (Δ[1] : SSet.{u}) O)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hstep, Category.assoc, ← uncurry_natural_left, Category.comp_id,
      uncurry_curry, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd]
  have hη_unit : η.IsUnit := η.isUnit_of_strict hδ_ev₁ htri₁ htri₂
  have hU_arr : HigherToposTheory.IsUniversalArrow δ X.1 X₁ (η.component X.1) := hη_unit X.1
  -- Lift `η.component X.1` into the full subcomplex `KO r`.
  have htgt_eq : (γ₁.app (op ⦋0⦌) X₁).1 = δ.app (op ⦋0⦌) X₁ := by
    change (γ₁ ≫ (KO r).ι).app (op ⦋0⦌) X₁ = _
    exact ConcreteCategory.congr_hom (congr_app hγ₁_ι (op ⦋0⦌)) X₁
  have hrange : Subcomplex.range (SSet.yonedaEquiv.symm (η.component X.1).edge) ≤ KO r := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun w ↦ ?_
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    fin_cases j
    · have h0 : (SSet.yonedaEquiv.symm (η.component X.1).edge).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = X.1 := by
        have h := congrArg SSet.yonedaEquiv (show stdSimplex.δ (1 : Fin 2) ≫
            SSet.yonedaEquiv.symm (η.component X.1).edge = SSet.const X.1 by
          rw [(η.component X.1).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
          SSet.yonedaEquiv_const] at h
        exact h
      rw [h0]
      exact (HigherToposTheory.mem_fullSubcategory_obj_zero _ X.1).1 X.2
    · have h1 : (SSet.yonedaEquiv.symm (η.component X.1).edge).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1) = (γ₁.app (op ⦋0⦌) X₁).1 := by
        have h := congrArg SSet.yonedaEquiv (show stdSimplex.δ (0 : Fin 2) ≫
            SSet.yonedaEquiv.symm (η.component X.1).edge = SSet.const (δ.app (op ⦋0⦌) X₁) by
          rw [(η.component X.1).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]; rfl)
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
          SSet.yonedaEquiv_const] at h
        exact h.trans htgt_eq.symm
      rw [h1]
      exact (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 (γ₁.app (op ⦋0⦌) X₁).2
  let γt_map : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}) :=
    Subcomplex.lift (SSet.yonedaEquiv.symm (η.component X.1).edge) hrange
  have hγt_ι : γt_map ≫ (KO r).ι = SSet.yonedaEquiv.symm (η.component X.1).edge :=
    Subcomplex.lift_ι _ _
  let γt : Edge X (γ₁.app (op ⦋0⦌) X₁) := Edge.mk (SSet.yonedaEquiv γt_map)
    (by
      apply Subtype.ext
      have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ ArrO ↦ ArrO.δ 1 (SSet.yonedaEquiv f)) hγt_ι
      rw [Equiv.apply_symm_apply, (η.component X.1).src_eq, SSet.yonedaEquiv_comp] at h
      exact (ConcreteCategory.congr_hom ((KO r).ι.naturality (SimplexCategory.δ 1).op) _).symm.trans h)
    (by
      apply Subtype.ext
      have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ ArrO ↦ ArrO.δ 0 (SSet.yonedaEquiv f)) hγt_ι
      rw [Equiv.apply_symm_apply, (η.component X.1).tgt_eq, SSet.yonedaEquiv_comp] at h
      exact ((ConcreteCategory.congr_hom ((KO r).ι.naturality (SimplexCategory.δ 0).op) _).symm.trans h).trans
        htgt_eq.symm)
  have hγt_eq : SSet.yonedaEquiv.symm γt.edge = γt_map := Equiv.symm_apply_apply _ _
  -- Deduce `IsUniversalArrow γ₁ X X₁ γt` from `hU_arr` since `(KO r).ι` is fully faithful.
  have hU_KO : HigherToposTheory.IsUniversalArrow γ₁ X X₁ γt := by
    refine isUniversalArrow_of_comp_isFullyFaithful
      (HigherToposTheory.SimplicialMap.isFullyFaithful_fullSubcategory_ι _) ?_
    have hγt_map_eq : γt.map (KO r).ι =
        (η.component X.1).ofEq rfl htgt_eq.symm := by
      apply Edge.ext
      change ((KO r).ι.app (op ⦋1⦌) γt.edge) = (η.component X.1).edge
      have h := congrArg SSet.yonedaEquiv (hγt_eq.symm ▸ hγt_ι)
      simpa [SSet.yonedaEquiv_comp] using h
    have hU_comp : ∀ (δ' : O ⟶ ArrO) (hδ' : δ' = δ)
        (a' : Edge X.1 (δ'.app (op ⦋0⦌) X₁)) (ha' : a'.edge = (η.component X.1).edge),
        HigherToposTheory.IsUniversalArrow δ' X.1 X₁ a' := by
      rintro δ' rfl a' ha'
      have : a' = η.component X.1 := Edge.ext ha'
      rwa [this]
    exact hU_comp (γ₁ ≫ (KO r).ι) hγ₁_ι (γt.map (KO r).ι) (congrArg Edge.edge hγt_map_eq)
  refine ⟨γt, isInitial_pullback_undercategory_of_isUniversalArrow hU_KO, ?_⟩
  rw [hγt_eq]
  change (γt_map ≫ (KO r).ι) ≫ ev₁ = SSet.const X₁
  rw [hγt_ι, HigherToposTheory.AdjunctionUnitTransformation.component_yoneda, Category.assoc, htri₁,
    CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
  rfl

/-- Helper: `γ₀ = lift (𝟙 O) (const v0) ≫ γO` lands in `KO r` with `γ₀ ≫ KO.ι = sSec ≫ OPointed.ι`,
and for every `X : KO r` (semi-inert `α : X₀ → X₁` over `α_bar : M → N`), choosing an inert lift
`β : X₁ → Y` of `β_bar = semiInertPushoutMap α_bar : N → K` gives an initial object `Ỹ = (Y, βt)`
in `pullback γ₀ (simplicialUndercategoryProjection (const X))`. -/
theorem exists_initial_fiber_zero {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} (hr : IsInfinityOperad r) (hPt : IsPointed O)
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (X : (KO r : SSet.{u}) _⦋0⦌) :
    let γ₀ : O ⟶ (KO r : SSet.{u}) := lift (𝟙 O) (SSet.const v0) ≫ γO
    let α : (Δ[1] : SSet.{u}) ⟶ O := (functionSpaceVertexEquiv Δ[1] O).symm X.1
    let α_arr := ComposableArrows.arrowEquiv (r.app (op ⦋1⦌) (SSet.yonedaEquiv α))
    let β_bar := semiInertPushoutMap α_arr.hom
    ∃ (Y : O _⦋0⦌) (βt : Edge X (γ₀.app (op ⦋0⦌) Y)),
      LeanFormalizations.Quasicategories.IsInitial
        (pullback γ₀ (HigherToposTheory.simplicialUndercategoryProjection
          (SSet.const X : (Δ[0] : SSet.{u}) ⟶ (KO r : SSet.{u}))))
        (underPullbackVertex γ₀ βt) ∧
      IsInertEdge r (SSet.yonedaEquiv.symm βt.edge ≫ e₁ r) ∧
      (SSet.yonedaEquiv.symm βt.edge ≫ e₁ r) ≫ r = nerveEdge β_bar ∧
      IsInertEdgeKO r (SSet.yonedaEquiv.symm βt.edge) := by
  intro γ₀ α α_arr β_bar
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  let ArrO : SSet.{u} := (ihom (Δ[1] : SSet.{u})).obj O
  have : ArrO.Quasicategory := HigherToposTheory.functorSimplicialSet_quasicategory Δ[1] O
  have hγ₀_ι : γ₀ ≫ (KO r).ι = sSec ≫ (OPointed r).ι := by
    dsimp only [γ₀]
    rw [Category.assoc, hγO, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry]
    have hstep : ((Δ[1] : SSet.{u}) ◁ lift (𝟙 O) (SSet.const v0)) ≫
        lift (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) = 𝟙 (Δ[1] ⊗ O) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [CartesianMonoidalCategory.comp_lift,
          CartesianMonoidalCategory.whiskerLeft_snd_assoc]
        ext d z; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext i; exact max_eq_left (Fin.zero_le _)
      · simp
    rw [← Category.assoc, hstep, Category.id_comp]
  -- Extract source `X₀` and target `X₁` of `α`, and build inert lift `β : X₁ ⟶ Y` of `β_bar`.
  let X₀ : O _⦋0⦌ := O.δ 1 (SSet.yonedaEquiv α)
  let X₁ : O _⦋0⦌ := O.δ 0 (SSet.yonedaEquiv α)
  let α_edge : Edge X₀ X₁ := Edge.mk (SSet.yonedaEquiv α) rfl rfl
  have hα_edge_eq : SSet.yonedaEquiv.symm α_edge.edge = α := Equiv.symm_apply_apply _ _
  have hα_over : EdgeOver r α_edge α_arr.hom := by
    change r.app (op ⦋1⦌) (SSet.yonedaEquiv α) = ComposableArrows.mk₁ α_arr.hom
    exact (ComposableArrows.arrowEquiv.symm_apply_apply _).symm
  have hX₁_over : r.app (op ⦋0⦌) X₁ = ComposableArrows.mk₀ α_arr.right := hα_over.target
  have hX₀_over : r.app (op ⦋0⦌) X₀ = ComposableArrows.mk₀ α_arr.left := hα_over.source
  obtain ⟨Y, β, hβ_over, hβ_cc⟩ := hr.1 α_arr.right (semiInertPushoutObj α_arr.hom) β_bar
    (isInert_semiInertPushoutMap α_arr.hom) X₁ hX₁_over
  -- Analyze `u_Y : 0_Y ⟶ Y` corresponding to `γ₀(Y) = sSec(Y)`.
  let uY_map : (Δ[1] : SSet.{u}) ⟶ O :=
    (functionSpaceVertexEquiv Δ[1] O).symm (γ₀.app (op ⦋0⦌) Y).1
  let zY : O _⦋0⦌ := O.δ 1 (SSet.yonedaEquiv uY_map)
  have huY_tgt : O.δ 0 (SSet.yonedaEquiv uY_map) = Y := by
    have h1 : (evalAtVertex v1 O).app (op ⦋0⦌) (γ₀.app (op ⦋0⦌) Y).1 = Y := by
      change ((γ₀ ≫ (KO r).ι) ≫ evalAtVertex v1 O).app (op ⦋0⦌) Y = Y
      rw [hγ₀_ι]
      exact ConcreteCategory.congr_hom (congr_app hsSec (op ⦋0⦌)) Y
    rw [← h1]
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ uY_map =
        SSet.const ((evalAtVertex v1 O).app (op ⦋0⦌) (γ₀.app (op ⦋0⦌) Y).1) := by
      have huY' : uY_map = (functionSpaceVertexEquiv Δ[1] O).symm
          ((γ₀ ≫ (KO r).ι).app (op ⦋0⦌) Y) := rfl
      rw [huY', HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app,
        ← Category.assoc,
        show (SSet.const ((evalAtVertex v1 O).app (op ⦋0⦌) (γ₀.app (op ⦋0⦌) Y).1) :
            (Δ[0] : SSet.{u}) ⟶ O) =
          (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ O) ≫ (γ₀ ≫ (KO r).ι) ≫ evalAtVertex v1 O by
            rw [← Category.assoc, SSet.const_comp, SSet.const_comp]; rfl,
        ← Category.assoc (SSet.const Y), HigherToposTheory.comp_evalAtVertex,
        uncurry_natural_left (SSet.const Y) (γ₀ ≫ (KO r).ι), ← Category.assoc]
      congr 1; apply CartesianMonoidalCategory.hom_ext
      · simp [stdSimplex.δ_zero_eq_const, v1]
      · simp [SSet.comp_const]
    have h3 := congrArg SSet.yonedaEquiv h2
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h3
    exact h3
  have hzY_over : r.app (op ⦋0⦌) zY = ComposableArrows.mk₀ (FinitePointed.obj 0) := by
    have hmem := (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 (sSec.app (op ⦋0⦌) Y).2
    have h2 : (γ₀.app (op ⦋0⦌) Y).1 = (sSec.app (op ⦋0⦌) Y).1 := by
      change (γ₀ ≫ (KO r).ι).app (op ⦋0⦌) Y = (sSec ≫ (OPointed r).ι).app (op ⦋0⦌) Y
      exact ConcreteCategory.congr_hom (congr_app hγ₀_ι (op ⦋0⦌)) Y
    have hsrc_eq : zY = HigherToposTheory.edgeSource uY_map := by
      have h := congrArg SSet.yonedaEquiv (show stdSimplex.δ (1 : Fin 2) ≫ uY_map =
          SSet.const (HigherToposTheory.edgeSource uY_map) by
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp])
      rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h
      exact h
    rw [hsrc_eq]
    dsimp only [uY_map]
    rw [h2]
    exact hmem
  have hzY_final : LeanFormalizations.Quasicategories.IsFinal O zY :=
    ((finalObjectsOfOperad O r hr).1 zY).2 hzY_over
  have hzY_init : LeanFormalizations.Quasicategories.IsInitial O zY :=
    (isInitial_iff_over_zero hr hPt zY).2 hzY_over
  let uY_edge : Edge zY Y := Edge.mk (SSet.yonedaEquiv uY_map) rfl huY_tgt
  have huY_edge_eq : SSet.yonedaEquiv.symm uY_edge.edge = uY_map := Equiv.symm_apply_apply _ _
  -- Choose an inert lift `t : X₀ ⟶ zY` of the inert morphism `M ⟶ ⟨0⟩` (via finality of `zY`).
  let toZero : α_arr.left ⟶ FinitePointed.obj 0 := ⟨fun _ ↦ none, rfl⟩
  have htoZero_inert : FinitePointed.IsInert toZero := fun i ↦ Fin.elim0 i.down
  obtain ⟨z0, t0, ht0_over, ht0_cc⟩ := hr.1 α_arr.left (FinitePointed.obj 0) toZero htoZero_inert
    X₀ hX₀_over
  have hz0_final : LeanFormalizations.Quasicategories.IsFinal O z0 :=
    ((finalObjectsOfOperad O r hr).1 z0).2 ht0_over.target
  obtain ⟨iso0⟩ :=
    ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal z0).2 hz0_final).isTerminal_homotopyCategory
  obtain ⟨isoY⟩ :=
    ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal zY).2 hzY_final).isTerminal_homotopyCategory
  let eiso : SSet.HomotopyCategory.mk z0 ≅ SSet.HomotopyCategory.mk zY := iso0.uniqueUpToIso isoY
  obtain ⟨t_raw, ht1, ht0⟩ := hzY_final.exists_hom X₀
  let t : Edge X₀ zY := Edge.mk t_raw ht1 ht0
  have ht_over : EdgeOver r t toZero := by
    obtain ⟨f, hf⟩ := exists_edgeOver t hX₀_over hzY_over
    have : f = toZero := by
      apply Pointed.Hom.ext; funext a
      cases h : f.toFun a with
      | none => rfl
      | some j => exact Fin.elim0 j.down
    rwa [this] at hf
  have ht_hom : SSet.HomotopyCategory.homMk t =
      SSet.HomotopyCategory.homMk t0 ≫ eiso.hom := isoY.hom_ext _ _
  have ht_cc : IsCocartesianEdge r (SSet.yonedaEquiv.symm t.edge) := by
    obtain ⟨iso_edge_raw, hiso_hom⟩ :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom eiso.hom
    let iso_edge : Edge z0 zY := Edge.mk iso_edge_raw.edge iso_edge_raw.src_eq iso_edge_raw.tgt_eq
    have hiso_hom' : SSet.HomotopyCategory.homMk iso_edge = eiso.hom := hiso_hom
    have hiso_cc : IsCocartesianEdge r (SSet.yonedaEquiv.symm iso_edge.edge) := by
      have : IsIso (SSet.HomotopyCategory.homMk iso_edge) := hiso_hom'.symm ▸ Iso.isIso_hom eiso
      exact HigherAlgebra.Quasicategory.isCocartesianEdge_of_isIso_homMk r iso_edge
    obtain ⟨τ⟩ := HigherAlgebra.Quasicategory.nonempty_compStruct_iff.2
      (show SSet.HomotopyCategory.homMk t0 ≫ SSet.HomotopyCategory.homMk iso_edge =
          SSet.HomotopyCategory.homMk t by rw [hiso_hom', ← ht_hom])
    exact (HigherAlgebra.Quasicategory.isCocartesianEdge_iff_of_compStruct τ ht0_cc).1 hiso_cc
  -- Show `homMk α_edge ≫ homMk β = homMk t ≫ homMk uY_edge` in `HomotopyCategory O`.
  obtain ⟨c, ⟨τc⟩⟩ := HigherAlgebra.Quasicategory.exists_compStruct α_edge β
  have hc_over : EdgeOver r c (toZero ≫ ⟨fun _ ↦ none, rfl⟩) := by
    have h1 := hα_over.comp τc hβ_over
    have h2 : α_arr.hom ≫ β_bar = toZero ≫ (⟨fun _ ↦ none, rfl⟩ : FinitePointed.obj 0 ⟶ _) := by
      rw [comp_semiInertPushoutMap_eq_zero]
      apply Pointed.Hom.ext; funext a; rfl
    rwa [h2] at h1
  obtain ⟨v, _, ⟨τv⟩⟩ := HigherAlgebra.Quasicategory.exists_edge_of_compStruct ht_cc c
    (nerve.compStructMk toZero (⟨fun _ ↦ none, rfl⟩ : FinitePointed.obj 0 ⟶ semiInertPushoutObj α_arr.hom))
    ht_over hc_over
  obtain ⟨initY⟩ :=
    ((HigherToposTheory.SimplicialMap.isHInitial_iff_isInitial zY).2 hzY_init).isInitial_homotopyCategory
  have hv_eq : SSet.HomotopyCategory.homMk v = SSet.HomotopyCategory.homMk uY_edge :=
    initY.hom_ext _ _
  have hsq_hom : SSet.HomotopyCategory.homMk α_edge ≫ SSet.HomotopyCategory.homMk β =
      SSet.HomotopyCategory.homMk t ≫ SSet.HomotopyCategory.homMk uY_edge := by
    rw [SSet.HomotopyCategory.homMk_comp_homMk τc, ← hv_eq,
      SSet.HomotopyCategory.homMk_comp_homMk τv]
  -- Build the square `σ : Δ[1] ⊗ Δ[1] ⟶ O` and curry to `βt : Edge X (γ₀ Y)` in `KO r`.
  obtain ⟨σ, hσ⟩ := HigherToposTheory.SliceClassification.exists_square_of_comp_eq α_edge t β uY_edge hsq_hom
  let βt_arr : (Δ[1] : SSet.{u}) ⟶ ArrO := curry σ
  have hβt_ev0 : βt_arr ≫ evalAtVertex v0 O = SSet.yonedaEquiv.symm t.edge := by
    dsimp only [βt_arr]
    rw [HigherToposTheory.comp_evalAtVertex, uncurry_curry]
    exact hσ.top.symm
  have hβt_ev1 : βt_arr ≫ evalAtVertex v1 O = SSet.yonedaEquiv.symm β.edge := by
    dsimp only [βt_arr]
    rw [HigherToposTheory.comp_evalAtVertex, uncurry_curry]
    exact hσ.bottom.symm
  have hβt_d1 : stdSimplex.δ (1 : Fin 2) ≫ βt_arr = SSet.const X.1 := by
    apply uncurry_injective
    rw [uncurry_natural_left]
    dsimp only [βt_arr]
    rw [uncurry_curry]
    have hL : (Δ[1] ◁ stdSimplex.δ (1 : Fin 2)) ≫ σ =
        fst (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.yonedaEquiv.symm α_edge.edge := by
      rw [← hσ.left]
      dsimp only [HigherToposTheory.StronglySaturatedClasses.squareLeftEdge]
      rw [← Category.assoc]; congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hL, hα_edge_eq]
    rw [show SSet.const X.1 = SSet.yonedaEquiv.symm X.1 from (SSet.yonedaEquiv_symm_zero _).symm]
    exact (HigherToposTheory.LocalEquivalences.uncurry_yonedaEquiv_symm_eq_fst_comp _).symm
  have hβt_d0 : stdSimplex.δ (0 : Fin 2) ≫ βt_arr = SSet.const (γ₀.app (op ⦋0⦌) Y).1 := by
    apply uncurry_injective
    rw [uncurry_natural_left]
    dsimp only [βt_arr]
    rw [uncurry_curry]
    have hR : (Δ[1] ◁ stdSimplex.δ (0 : Fin 2)) ≫ σ =
        fst (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.yonedaEquiv.symm uY_edge.edge := by
      rw [← hσ.right]
      dsimp only [HigherToposTheory.StronglySaturatedClasses.squareRightEdge]
      rw [← Category.assoc]; congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hR, huY_edge_eq]
    rw [show SSet.const (γ₀.app (op ⦋0⦌) Y).1 = SSet.yonedaEquiv.symm (γ₀.app (op ⦋0⦌) Y).1 from
      (SSet.yonedaEquiv_symm_zero _).symm]
    exact (HigherToposTheory.LocalEquivalences.uncurry_yonedaEquiv_symm_eq_fst_comp _).symm
  have hβt_range : Subcomplex.range βt_arr ≤ KO r := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun w ↦ ?_
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    fin_cases j
    · have h0 := congrArg SSet.yonedaEquiv hβt_d1
      rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h0
      have heq : βt_arr.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = X.1 := by
        simpa [stdSimplex.δ_one_eq_const] using h0
      rw [heq]
      exact (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 X.2
    · have h1 := congrArg SSet.yonedaEquiv hβt_d0
      rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h1
      have heq : βt_arr.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = (γ₀.app (op ⦋0⦌) Y).1 := by
        simpa [stdSimplex.δ_zero_eq_const] using h1
      rw [heq]
      exact (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 (γ₀.app (op ⦋0⦌) Y).2
  let βt_map : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}) := Subcomplex.lift βt_arr hβt_range
  have hβt_ι : βt_map ≫ (KO r).ι = βt_arr := Subcomplex.lift_ι _ _
  let βt : Edge X (γ₀.app (op ⦋0⦌) Y) := Edge.mk (SSet.yonedaEquiv βt_map)
    (by
      apply Subtype.ext
      have h := congrArg SSet.yonedaEquiv (by rw [← Category.assoc, hβt_ι, hβt_d1] :
        (stdSimplex.δ (1 : Fin 2) ≫ βt_map) ≫ (KO r).ι = SSet.const X.1)
      simpa [SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] using h)
    (by
      apply Subtype.ext
      have h := congrArg SSet.yonedaEquiv (by rw [← Category.assoc, hβt_ι, hβt_d0] :
        (stdSimplex.δ (0 : Fin 2) ≫ βt_map) ≫ (KO r).ι = SSet.const (γ₀.app (op ⦋0⦌) Y).1)
      simpa [SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] using h)
  have hβt_eq : SSet.yonedaEquiv.symm βt.edge = βt_map := Equiv.symm_apply_apply _ _
  -- Check both evaluations of `βt_arr` are inert in `O`, hence `βt_arr` is `((ihom Δ[1]).map r)`-coCartesian!
  have ht_inert : IsInertEdge r (βt_arr ≫ evalAtVertex v0 O) := by
    rw [hβt_ev0]
    exact ⟨⟨α_arr.left, FinitePointed.obj 0, toZero,
      (symm_edge_comp_eq_nerveEdge_iff t toZero).2 ht_over, htoZero_inert⟩, ht_cc⟩
  have hβ_inert : IsInertEdge r (βt_arr ≫ evalAtVertex v1 O) := by
    rw [hβt_ev1]
    exact ⟨⟨α_arr.right, semiInertPushoutObj α_arr.hom, β_bar,
      (symm_edge_comp_eq_nerveEdge_iff β β_bar).2 hβ_over,
      isInert_semiInertPushoutMap α_arr.hom⟩, hβ_cc⟩
  have hβt_cc : IsCocartesianEdge ((ihom (Δ[1] : SSet.{u})).map r) βt_arr :=
    isCocartesianEdge_ihom_of_isInert hr βt_arr ht_inert hβ_inert
  -- Prove `IsUniversalArrow γ₀ X Y βt`.
  have hU_γ₀ : HigherToposTheory.IsUniversalArrow γ₀ X Y βt := by
    let : (KO r : SSet.{u}).op.Quasicategory := quasicategory_op
    let : ArrO.op.Quasicategory := quasicategory_op
    let : O.op.Quasicategory := quasicategory_op
    let pArr : ArrO ⟶ (ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve := (ihom Δ[1]).map r
    let : ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve).Quasicategory :=
      HigherToposTheory.functorSimplicialSet_quasicategory Δ[1] FinitePointed.nerve
    let : ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve).op.Quasicategory := quasicategory_op
    have : InnerFibration pArr :=
      (HigherToposTheory.innerFibration_iff _).2
        (HigherToposTheory.innerFibrations_ihom_map _ (mem_innerFibrations r))
    have : InnerFibration (opFunctor.map pArr) :=
      (HigherToposTheory.innerFibration_iff _).2
        ((innerFibrations_iff_op_innerFibrations pArr).1 (mem_innerFibrations pArr))
    intro A
    unfold HigherToposTheory.UniversalMappingMap
    rw [Functor.map_comp]
    have hγ₀_ff : HigherToposTheory.SimplicialMap.IsFullyFaithful γ₀ := by
      have h1 : HigherToposTheory.SimplicialMap.IsFullyFaithful (γ₀ ≫ (KO r).ι) := by
        rw [hγ₀_ι]
        exact (HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (categoricalEquivalences_sSec hr hPt sSec hsSec)).isFullyFaithful.comp
            (HigherToposTheory.SimplicialMap.isFullyFaithful_fullSubcategory_ι _)
      exact HigherToposTheory.SimplicialMap.IsFullyFaithful.of_comp_right
        (HigherToposTheory.SimplicialMap.isFullyFaithful_fullSubcategory_ι _) h1
    have h1_iso : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map γ₀)
          (opObjEquiv.symm A) (opObjEquiv.symm Y))) :=
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        ((HigherToposTheory.SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
          (HigherToposTheory.SimplicialMap.isFullyFaithful_op hγ₀_ff) _ _)
    have h2_iso : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
          (opObjEquiv.symm (γ₀.app (op ⦋0⦌) A)) (HigherToposTheory.opEdge βt))) := by
      have hnat := HigherToposTheory.rightMappingSpacePostcompose_naturality_in_homotopyCategory
        (opFunctor.map (KO r).ι) (opObjEquiv.symm (γ₀.app (op ⦋0⦌) A)) (HigherToposTheory.opEdge βt)
      have hι_ff : HigherToposTheory.SimplicialMap.IsFullyFaithful (opFunctor.map (KO r).ι) :=
        HigherToposTheory.SimplicialMap.isFullyFaithful_op
          (HigherToposTheory.SimplicialMap.isFullyFaithful_fullSubcategory_ι _)
      have hι1 : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map (KO r).ι)
            (opObjEquiv.symm (γ₀.app (op ⦋0⦌) A)) (opObjEquiv.symm (γ₀.app (op ⦋0⦌) Y)))) :=
        (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
          ((HigherToposTheory.SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
            hι_ff _ _)
      have hι2 : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map (KO r).ι)
            (opObjEquiv.symm (γ₀.app (op ⦋0⦌) A)) (opObjEquiv.symm X))) :=
        (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
          ((HigherToposTheory.SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
            hι_ff _ _)
      let βt_op_arr := (HigherToposTheory.opEdge βt).map (opFunctor.map (KO r).ι)
      have hβt_op_cart : HigherToposTheory.IsCartesianEdge (opFunctor.map pArr)
          (SSet.yonedaEquiv.symm βt_op_arr.edge) := by
        have hEq : SSet.yonedaEquiv.symm βt_op_arr.edge =
            LeanFormalizations.Quasicategories.opEdgeMap βt_arr := by
          apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
          change ((KO r).ι.app (op ⦋1⦌) βt.edge) = SSet.yonedaEquiv βt_arr
          have := congrArg SSet.yonedaEquiv (hβt_eq.symm ▸ hβt_ι)
          simpa [SSet.yonedaEquiv_comp] using this
        rw [hEq]
        exact hβt_cc
      have harr_iso : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
            ((opFunctor.map (KO r).ι).app (op ⦋0⦌) (opObjEquiv.symm (γ₀.app (op ⦋0⦌) A)))
            βt_op_arr)) := by
        refine HigherAlgebra.Fibrations.isIso_postcompose_of_isCartesianEdge
          (opFunctor.map pArr) _ βt_op_arr hβt_op_cart ?_
        -- Transfer to `nerve (Arrow FinitePointed)ᵒᵖ` via `nerveArrowCategoryIso` and `nerveOpIso`.
        let eIsoArr := HigherToposTheory.nerveArrowCategoryIso FinitePointed.{u}
        let eBase : ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve).op ≅
            nerve (Arrow FinitePointed.{u})ᵒᵖ :=
          (SSet.opFunctor.mapIso eIsoArr).symm ≪≫
            (HigherToposTheory.nerveOpIso (Arrow FinitePointed.{u})).symm
        let vA := (opFunctor.map pArr).app (op ⦋0⦌)
          ((opFunctor.map (KO r).ι).app (op ⦋0⦌) (opObjEquiv.symm (γ₀.app (op ⦋0⦌) A)))
        let eB := βt_op_arr.map (opFunctor.map pArr)
        have hnatB := HigherToposTheory.rightMappingSpacePostcompose_naturality_in_homotopyCategory
          eBase.hom vA eB
        have hiso1 : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
            (LeanFormalizations.Quasicategories.rightMappingSpaceMap eBase.hom vA _)) := by
          have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap eBase.hom vA _) :=
            ⟨LeanFormalizations.Quasicategories.rightMappingSpaceMap eBase.inv _ _, by
              rw [← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, eBase.hom_inv_id]; simp, by
              rw [← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, eBase.inv_hom_id]; simp⟩
          infer_instance
        let a_obj : (Arrow FinitePointed.{u})ᵒᵖ := nerveEquiv (eBase.hom.app (op ⦋0⦌) vA)
        let b_obj : (Arrow FinitePointed.{u})ᵒᵖ :=
          nerveEquiv (eBase.hom.app (op ⦋0⦌) ((opFunctor.map pArr).app (op ⦋0⦌)
            ((opFunctor.map (KO r).ι).app (op ⦋0⦌) (opObjEquiv.symm (γ₀.app (op ⦋0⦌) Y)))))
        let c_obj : (Arrow FinitePointed.{u})ᵒᵖ :=
          nerveEquiv (eBase.hom.app (op ⦋0⦌) ((opFunctor.map pArr).app (op ⦋0⦌)
            ((opFunctor.map (KO r).ι).app (op ⦋0⦌) (opObjEquiv.symm X))))
        have ha_eq : eBase.hom.app (op ⦋0⦌) vA = nerveEquiv.symm a_obj :=
          (nerveEquiv.symm_apply_apply _).symm
        have hb_eq : eBase.hom.app (op ⦋0⦌) _ = nerveEquiv.symm b_obj :=
          (nerveEquiv.symm_apply_apply _).symm
        have hc_eq : eBase.hom.app (op ⦋0⦌) _ = nerveEquiv.symm c_obj :=
          (nerveEquiv.symm_apply_apply _).symm
        obtain ⟨f_op, hf_op⟩ := exists_edgeOver (p := 𝟙 (nerve (Arrow FinitePointed.{u})ᵒᵖ))
          (eB.map eBase.hom) hb_eq hc_eq
        -- Identify `a_obj`, `b_obj`, `c_obj`, and `f_op.unop.right`.
        have hsrc_arr (w : (KO r : SSet.{u}) _⦋0⦌) :
            (nerveEquiv (eBase.hom.app (op ⦋0⦌)
              ((opFunctor.map pArr).app (op ⦋0⦌)
                ((opFunctor.map (KO r).ι).app (op ⦋0⦌) (opObjEquiv.symm w))))).unop =
            ComposableArrows.arrowEquiv (r.app (op ⦋1⦌)
              (SSet.yonedaEquiv ((functionSpaceVertexEquiv Δ[1] O).symm w.1))) := by
          let u : Arrow FinitePointed.{u} := ComposableArrows.arrowEquiv
            (r.app (op ⦋1⦌) (SSet.yonedaEquiv ((functionSpaceVertexEquiv Δ[1] O).symm w.1)))
          suffices h : eBase.inv.app (op ⦋0⦌) (nerveEquiv.symm (op u)) =
              (opFunctor.map pArr).app (op ⦋0⦌)
                ((opFunctor.map (KO r).ι).app (op ⦋0⦌) (opObjEquiv.symm w)) by
            have h2 := congrArg (eBase.hom.app (op ⦋0⦌)) h
            rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, eBase.inv_hom_id] at h2
            have h3 := congrArg nerveEquiv h2
            rw [Equiv.apply_symm_apply] at h3
            exact congrArg Opposite.unop h3.symm
          apply opObjEquiv.injective
          change eIsoArr.hom.app (op ⦋0⦌)
            (opObjEquiv ((HigherToposTheory.nerveOpIso _).hom.app (op ⦋0⦌) (nerveEquiv.symm (op u)))) =
            pArr.app (op ⦋0⦌) w.1
          have h0 : opObjEquiv ((HigherToposTheory.nerveOpIso (Arrow FinitePointed.{u})).hom.app
              (op ⦋0⦌) (nerveEquiv.symm (op u))) = ComposableArrows.mk₀ u :=
            ComposableArrows.ext₀ (HigherToposTheory.nerveOpIso_hom_app_obj _ _ 0)
          rw [h0]
          change (HigherToposTheory.ordinaryArrowNerveComparison FinitePointed.{u}).app (op ⦋0⦌)
            (HigherToposTheory.nerveVertex u) = _
          rw [show u = Arrow.mk u.hom from rfl,
            HigherToposTheory.ordinaryArrowNerveComparison_vertex,
            ← HigherToposTheory.functionSpaceVertexEquiv_eq_arrowVertex]
          apply (functionSpaceVertexEquiv Δ[1] FinitePointed.nerve).symm.injective
          rw [Equiv.symm_apply_apply]
          have hnat := HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_map
            Δ[1] r w.1
          rw [hnat]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp]
          exact (ComposableArrows.arrowEquiv.symm_apply_apply _).symm
        have ha_left : a_obj.unop.left = FinitePointed.obj 0 := by
          have := hsrc_arr (γ₀.app (op ⦋0⦌) A)
          rw [this]
          have hmem := (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 (sSec.app (op ⦋0⦌) A).2
          have h2 : (γ₀.app (op ⦋0⦌) A).1 = (sSec.app (op ⦋0⦌) A).1 :=
            ConcreteCategory.congr_hom (congr_app hγ₀_ι (op ⦋0⦌)) A
          rw [h2]
          exact nerveEquiv.symm.injective hmem
        have hb_left : b_obj.unop.left = FinitePointed.obj 0 := by
          have := hsrc_arr (γ₀.app (op ⦋0⦌) Y)
          rw [this]
          exact nerveEquiv.symm.injective hzY_over
        have hc_eq_arr : c_obj.unop = α_arr := hsrc_arr X
        have hb_right : b_obj.unop.right = semiInertPushoutObj α_arr.hom := by
          have := hsrc_arr (γ₀.app (op ⦋0⦌) Y)
          rw [this]
          exact nerveEquiv.symm.injective (by
            change r.app (op ⦋0⦌) (O.δ 0 (SSet.yonedaEquiv uY_map)) = ComposableArrows.mk₀ _
            rw [huY_tgt]; exact hβ_over.target)
        -- Identify `f_op.unop.right` with `β_bar` via `nerveArrowCategoryIso_hom_target`.
        have hf_right_eq : Arrow.mk f_op.unop.right = Arrow.mk β_bar := by
          have h1 : (nerveMap Arrow.rightFunc).app (op ⦋1⦌)
              (ComposableArrows.mk₁ f_op.unop) = ComposableArrows.mk₁ f_op.unop.right := rfl
          have h2 : (eIsoArr.hom ≫ evalAtVertex v1 FinitePointed.nerve).app (op ⦋1⦌)
              (ComposableArrows.mk₁ f_op.unop) = ComposableArrows.mk₁ β_bar := by
            have h3 : opObjEquiv ((HigherToposTheory.nerveOpIso (Arrow FinitePointed.{u})).hom.app
                (op ⦋1⦌) (eB.map eBase.hom).edge) = ComposableArrows.mk₁ f_op.unop := by
              have h4 : (eB.map eBase.hom).edge = ComposableArrows.mk₁ f_op := hf_op
              rw [h4]
              apply ComposableArrows.ext₁
              · exact HigherToposTheory.nerveOpIso_hom_app_obj _ _ 0
              · exact HigherToposTheory.nerveOpIso_hom_app_obj _ _ 1
              · exact HigherToposTheory.nerveOpIso_hom_app_map _ (by decide)
            rw [← h3]
            have h4 : eIsoArr.hom.app (op ⦋1⦌)
                (opObjEquiv ((HigherToposTheory.nerveOpIso (Arrow FinitePointed.{u})).hom.app
                  (op ⦋1⦌) (eB.map eBase.hom).edge)) =
                SSet.yonedaEquiv (βt_arr ≫ pArr) := by
              have hinv := ConcreteCategory.congr_hom (congr_app eBase.hom_inv_id (op ⦋1⦌)) eB.edge
              have h5 : opObjEquiv (eBase.inv.app (op ⦋1⦌) (eB.map eBase.hom).edge) =
                  opObjEquiv eB.edge := congrArg opObjEquiv hinv
              have h6 : opObjEquiv eB.edge = SSet.yonedaEquiv (βt_arr ≫ pArr) := by
                change pArr.app (op ⦋1⦌) ((KO r).ι.app (op ⦋1⦌) βt.edge) = _
                rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hβt_eq, hβt_ι]
              exact h5.trans h6
            change (evalAtVertex v1 FinitePointed.nerve).app (op ⦋1⦌) _ = _
            rw [h4, ← SSet.yonedaEquiv_comp, Category.assoc,
              HigherToposTheory.ihom_map_comp_evalAtVertex, ← Category.assoc, hβt_ev1]
            exact hβ_over
          rw [HigherToposTheory.nerveArrowCategoryIso_hom_target] at h2
          exact ComposableArrows.arrowEquiv.symm.injective (h1.symm.trans h2)
        have hbij : Function.Bijective fun g : a_obj ⟶ b_obj ↦ g ≫ f_op := by
          -- Transport `c_obj.unop`, `b_obj.unop`, `a_obj.unop` to clean equalities and apply `comp_eq_zero_iff_existsUnique_factor`.
          have hright_comp (g : b_obj.unop ⟶ a_obj.unop) :
              (f_op.unop ≫ g).right = f_op.unop.right ≫ g.right := rfl
          have hf_right_hom : ∀ (x : Option (ULift.{u} (Fin c_obj.unop.right.arity))),
              ∃ (e1 : c_obj.unop.right = α_arr.right) (e2 : b_obj.unop.right = semiInertPushoutObj α_arr.hom),
                (e1 ▸ f_op.unop.right : α_arr.right ⟶ b_obj.unop.right) =
                  β_bar ≫ eqToHom e2.symm := fun _ ↦
            ⟨congrArg Arrow.right hc_eq_arr, hb_right, by
              cases congrArg Arrow.right hc_eq_arr
              cases hb_right
              have hEq : f_op.unop.right = β_bar := by
                have := congrArg Arrow.hom hf_right_eq
                simpa using this
              simpa using hEq⟩
          obtain ⟨e1, e2, hf_eq⟩ := hf_right_hom none
          have hα_hom : c_obj.unop.hom = eqToHom (congrArg Arrow.left hc_eq_arr) ≫
              α_arr.hom ≫ eqToHom (congrArg Arrow.right hc_eq_arr).symm := by
            cases hc_eq_arr; simp
          refine ⟨fun g1 g2 h12 ↦ ?_, fun k ↦ ?_⟩
          · apply Quiver.Hom.unop_inj
            apply Arrow.hom_ext
            · apply Pointed.Hom.ext; funext u
              cases ha_left
              cases h : g1.unop.left.toFun u with
              | none =>
                cases h2 : g2.unop.left.toFun u with
                | none => rfl
                | some j => exact Fin.elim0 j.down
              | some j => exact Fin.elim0 j.down
            · have hR := congrArg (fun φ : a_obj ⟶ c_obj ↦ φ.unop.right) h12
              change f_op.unop.right ≫ g1.unop.right = f_op.unop.right ≫ g2.unop.right at hR
              cases e1; cases e2
              have hf' : f_op.unop.right = β_bar := by simpa using hf_eq
              rw [hf'] at hR
              have huniq := ((comp_eq_zero_iff_existsUnique_factor α_arr.hom
                (β_bar ≫ g1.unop.right)).2 ⟨g1.unop.right, rfl, fun h' hh' ↦ by
                  have := (comp_eq_zero_iff_existsUnique_factor α_arr.hom (β_bar ≫ g1.unop.right)).1
                    (by rw [← Category.assoc, comp_semiInertPushoutMap_eq_zero]
                        apply Pointed.Hom.ext; funext u; exact g1.unop.right.map_point)
                  exact this.unique hh' rfl⟩)
              -- Use uniqueness directly from `comp_eq_zero_iff_existsUnique_factor`.
              have hz : α_arr.hom ≫ (β_bar ≫ g1.unop.right) =
                  finitePointedZeroHom α_arr.left a_obj.unop.right := by
                rw [← Category.assoc, comp_semiInertPushoutMap_eq_zero]
                apply Pointed.Hom.ext; funext u; exact g1.unop.right.map_point
              exact ((comp_eq_zero_iff_existsUnique_factor α_arr.hom _).1 hz).unique rfl hR.symm
          · cases e1; cases e2
            have hf' : f_op.unop.right = β_bar := by simpa using hf_eq
            have hk_zero : α_arr.hom ≫ k.unop.right =
                finitePointedZeroHom α_arr.left a_obj.unop.right := by
              have h1 : c_obj.unop.hom ≫ k.unop.right =
                  finitePointedZeroHom c_obj.unop.left a_obj.unop.right := by
                rw [← k.unop.w]
                apply Pointed.Hom.ext; funext u
                have hnone : k.unop.left.toFun u = none := by
                  cases ha_left
                  cases h : k.unop.left.toFun u with
                  | none => rfl
                  | some j => exact Fin.elim0 j.down
                change a_obj.unop.hom.toFun (k.unop.left.toFun u) = none
                rw [hnone, a_obj.unop.hom.map_point]
              cases hc_eq_arr
              exact h1
            obtain ⟨h, hh, -⟩ := (comp_eq_zero_iff_existsUnique_factor α_arr.hom k.unop.right).1 hk_zero
            refine ⟨(Arrow.homMk (by cases hb_left; cases ha_left; exact 𝟙 _) h (by
              apply Pointed.Hom.ext; funext u; cases hb_left; cases u with
              | none => simp
              | some i => exact Fin.elim0 i.down)).op, ?_⟩
            apply Quiver.Hom.unop_inj; apply Arrow.hom_ext
            · apply Pointed.Hom.ext; funext u; cases ha_left
              cases h1 : ((f_op.unop ≫ Arrow.homMk (by cases hb_left; exact 𝟙 _) h (by
                apply Pointed.Hom.ext; funext v; cases hb_left; cases v with
                | none => simp
                | some i => exact Fin.elim0 i.down)).left.toFun u) with
              | none =>
                cases h2 : k.unop.left.toFun u with
                | none => rfl
                | some j => exact Fin.elim0 j.down
              | some j => exact Fin.elim0 j.down
            · change f_op.unop.right ≫ h = k.unop.right
              rw [hf', hh]
        have hnerve_iso := isIso_rightMappingSpacePostcompose_nerve_of_bijective f_op hbij
        have hpost_eq : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
            (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
              (eBase.hom.app (op ⦋0⦌) vA) (eB.map eBase.hom))) := by
          have : eB.map eBase.hom = (nerve.edgeMk f_op).ofEq hb_eq.symm hc_eq.symm := by
            apply Edge.ext; exact hf_op
          rw [ha_eq, this]
          cases hb_eq; cases hc_eq
          infer_instance
        have hcomp_iso : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
            (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose vA eB) ≫
            LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
              (LeanFormalizations.Quasicategories.rightMappingSpaceMap eBase.hom vA _)) := by
          rw [← hnatB]; infer_instance
        exact IsIso.of_isIso_comp_right _
          (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
            (LeanFormalizations.Quasicategories.rightMappingSpaceMap eBase.hom vA _))
      have hcomp_iso : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
            (opObjEquiv.symm (γ₀.app (op ⦋0⦌) A)) (HigherToposTheory.opEdge βt)) ≫
          LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
            (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map (KO r).ι)
              (opObjEquiv.symm (γ₀.app (op ⦋0⦌) A)) (opObjEquiv.symm X))) := by
        rw [← hnat]; infer_instance
      exact IsIso.of_isIso_comp_right _
        (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map (KO r).ι)
            (opObjEquiv.symm (γ₀.app (op ⦋0⦌) A)) (opObjEquiv.symm X)))
    infer_instance
  refine ⟨Y, βt, isInitial_pullback_undercategory_of_isUniversalArrow hU_γ₀, ?_, ?_, ?_⟩
  · rw [hβt_eq]
    change IsInertEdge r ((βt_map ≫ (KO r).ι) ≫ evalAtVertex v1 O)
    rw [hβt_ι]; exact hβ_inert
  · rw [hβt_eq]
    change ((βt_map ≫ (KO r).ι) ≫ evalAtVertex v1 O) ≫ r = _
    rw [hβt_ι, hβt_ev1]
    exact (symm_edge_comp_eq_nerveEdge_iff β β_bar).2 hβ_over
  · rw [hβt_eq]
    refine ⟨?_, ?_⟩
    · change IsInertEdge r ((βt_map ≫ (KO r).ι) ≫ evalAtVertex v0 O)
      rw [hβt_ι]; exact ht_inert
    · change IsInertEdge r ((βt_map ≫ (KO r).ι) ≫ evalAtVertex v1 O)
      rw [hβt_ι]; exact hβ_inert

end CommaFiberInitiality

end

end HigherAlgebra.Module.OperadicModuleTildeAlgebras
