module

public import HigherAlgebra.Operad.MonoidalSubcategory
public import HigherAlgebra.Quasicategory.NerveFiberMap
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# The essential image of a monoidal functor

Let `r : O ⟶ N(Fin∗)` be an ∞-operad, let `p : X ⟶ O` and `q : Y ⟶ O` be coCartesian fibrations of
∞-operads, and let `F : Y ⟶ X` be a map over `O` that preserves coCartesian edges. We show that the
essential image of `F` on the fibers over `⟨1⟩` is stable under the operations of `p`
(`isStableUnderOperations_essImage`). It is not necessary that `F` is fully faithful.

Let `x` be a direct sum of objects of the essential image. We choose objects of `Y` with these
images, up to equivalence, and take their direct sum `w`. The map `F` preserves direct sums, so
`F w` is equivalent to `x`. A coCartesian edge from `w` then has as image a coCartesian edge from
`F w`, which is equivalent to the given coCartesian edge from `x`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Opposite SSet
open HigherAlgebra.FinitePointed (allToOne isInert_ρ ρ)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X Y O : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] [O.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O} {q : Y ⟶ O}

omit [Y.Quasicategory] in
/-- The class of objects over `⟨1⟩` given by the essential image of `F` consists of the targets of
invertible edges over the identity from images of objects of `Y`. -/
theorem fiberClass_essImage_iff {a : X ⟶ FinitePointed.nerve.{u}} {b : Y ⟶ FinitePointed.nerve.{u}}
    (F : Y ⟶ X) (h : F ≫ a = b) {x : X _⦋0⦌} :
    fiberClass (mapHomotopyCategory (nerveFiberMap F h (FinitePointed.obj 1))).essImage x ↔
      ∃ (y : Y _⦋0⦌) (k : Edge (F.app (op ⦋0⦌) y) x),
        b.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) ∧
          EdgeOver a k (𝟙 (FinitePointed.obj 1)) ∧ Nonempty k.InvStruct := by
  constructor
  · rintro ⟨c, rfl, hc⟩
    exact (essImage_nerveFiberMap_iff F h c).1 hc
  · rintro ⟨y, k, hy, hk, hk'⟩
    obtain ⟨c, rfl⟩ := exists_nerveFiber_vertex hk.target
    exact ⟨c, rfl, (essImage_nerveFiberMap_iff F h c).2 ⟨y, k, hy, hk, hk'⟩⟩

private theorem isCocartesianEdge_of_invStruct {S : SSet.{u}} [S.Quasicategory] (p : X ⟶ S)
    [InnerFibration p] {x y : X _⦋0⦌} {k : Edge x y} (h : Nonempty k.InvStruct) :
    IsCocartesianEdge p (SSet.yonedaEquiv.symm k.edge) :=
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 h
  isCocartesianEdge_of_isIso_homMk p k

/-- The essential image of a map over `O` that preserves inert edges and coCartesian edges is stable
under the operations. -/
theorem isStableUnderOperations_essImage (hp : IsCocartesianFibration p)
    (hpr : IsInfinityOperad (p ≫ r)) (hq : IsCocartesianFibration q)
    (hqr : IsInfinityOperad (q ≫ r)) (F : Y ⟶ X) (h : F ≫ p = q)
    (hF : IsOperadMap (q ≫ r) (p ≫ r) F)
    (hF' : ∀ e : (Δ[1] : SSet.{u}) ⟶ Y, IsCocartesianEdge q e → IsCocartesianEdge p (e ≫ F)) :
    IsStableUnderOperations r p
      (fiberClass (mapHomotopyCategory (nerveFiberMap F hF.1 (FinitePointed.obj 1))).essImage) := by
  intro N x y z e d hs he hd hdc hD
  have ip := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have ir : InnerFibration (p ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  choose y' k hy' hk hk' using fun i ↦ (fiberClass_essImage_iff F hF.1).1 (hD i)
  -- The direct sum `w` in `Y`, and its image in `X`.
  obtain ⟨w, c, hw, hc⟩ := hqr.2.2 N y' hy'
  have over₀ (v : Y _⦋0⦌) : (p ≫ r).app (op ⦋0⦌) (F.app (op ⦋0⦌) v) = (q ≫ r).app (op ⦋0⦌) v :=
    ConcreteCategory.congr_hom (congr_app hF.1 (op ⦋0⦌)) v
  have hFc (i) : IsCocartesianLift (p ≫ r) ((c i).map F) (ρ N i) := by
    have h₁ : (p ≫ r).app (op ⦋1⦌) ((c i).map F).edge = (q ≫ r).app (op ⦋1⦌) (c i).edge :=
      ConcreteCategory.congr_hom (congr_app hF.1 (op ⦋1⦌)) (c i).edge
    refine ⟨h₁.trans (hc i).1, ?_⟩
    have := (hF.2 _ (isInertEdge_iff.2 ⟨_, _, _, isInert_ρ N i, hc i⟩)).2
    rwa [SSet.yonedaEquiv_symm_comp] at this
  choose m τ using fun i ↦ exists_compStruct ((c i).map F) (k i)
  have hm (i) : IsCocartesianLift (p ≫ r) (m i) (ρ N i) :=
    ⟨by simpa using (hFc i).1.comp (τ i).some (hk i),
      (isCocartesianEdge_iff_of_compStruct (τ i).some (hFc i).2).1
        (isCocartesianEdge_of_invStruct _ (hk' i))⟩
  have hx : IsDirectSum (p ≫ r) z x e := ⟨hs.1, fun i ↦ ⟨(hs.2 i).1,
    Operads.isCocartesianEdge_comp p r _ (he i) (by
      rw [SSet.yonedaEquiv_symm_comp]
      exact (hs.2 i).2)⟩⟩
  obtain ⟨a, ha', ha, -⟩ :=
    IsDirectSum.exists_invStruct hpr.2.1 (e := m) ⟨(over₀ w).trans hw, hm⟩ hx
  -- The coCartesian edge from `F w`.
  obtain ⟨b, ⟨σ⟩⟩ := exists_compStruct a d
  have hb : IsCocartesianEdge p (SSet.yonedaEquiv.symm b.edge) :=
    (isCocartesianEdge_iff_of_compStruct σ (isCocartesianEdge_of_invStruct _ ha')).1 hdc
  have hb' : EdgeOver (p ≫ r) b (allToOne N) := by simpa using ha.comp σ hd
  obtain ⟨w', b', hb₁, hb₂⟩ := exists_cocartesian_edge hq (b.map p)
    (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) w).symm
  have hFb : p.app (op ⦋1⦌) (b'.map F).edge = p.app (op ⦋1⦌) b.edge :=
    (ConcreteCategory.congr_hom (congr_app h (op ⦋1⦌)) b'.edge).trans hb₁
  obtain ⟨l, hl, -, hl'⟩ := exists_invStruct_of_isCocartesianEdge (b'.map F) b (by
    have := hF' _ hb₂
    rwa [SSet.yonedaEquiv_symm_comp] at this) hb hFb
  have ho : EdgeOver (p ≫ r) (b'.map F) (allToOne N) := (congrArg (r.app (op ⦋1⦌)) hFb).trans hb'
  refine (fiberClass_essImage_iff F hF.1).2 ⟨w', l, (over₀ w').symm.trans ho.target, ?_, hl⟩
  refine (congrArg (r.app (op ⦋1⦌)) hl').trans (Eq.trans ?_ (EdgeOver.id ho.target))
  exact congrArg (r.app (op ⦋1⦌)) (SSet.σ_naturality_apply p 0 _).symm

end HigherAlgebra.Operad
