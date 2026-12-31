module

public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Operad.DirectSum
import HigherAlgebra.Operad.FinalObjects
import HigherAlgebra.Operad.SymmetricMonoidal
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MapsOver
-- `strictSectionVertexEquiv_eq_overMappingSpaceVertexEquiv` unfolds `overMappingSpaceHomEquiv`,
-- which is not exposed in `HigherToposTheory.Chapter1.MappingSpaces`.
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.FullSubcategoryBoundarySections
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundaryLocal
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalentVertices
import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
import HigherToposTheory.Chapter4.RelativeColimitCocartesianConeEdges
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-!
# Initial commutative algebra of a symmetric monoidal ∞-category

Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category with underlying ∞-category `C = X_{⟨1⟩}`
and ∞-category of commutative algebras `CAlg = algebraSubcomplex (𝟙 N(Fin∗)) p`.

We prove Higher Algebra, Corollary 3.2.1.9:
* `CAlg` admits an initial object.
* For every `A ∈ CAlg`, a unit map `u : Δ[1] ⟶ C` exists (witnessed by a `2`-simplex `σ` over
  `s₁(β₀)` whose `01`-edge is `p`-coCartesian, whose `02`-edge is `A(β₀)`, and whose `12`-edge is
  `u ≫ j`), and for every such unit map `u`, `A` is initial in `CAlg` if and only if `u` is an
  equivalence in `C`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.FinitePointed (ρ zero_isZero_obj)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  mem_fullSubcategory_obj mem_fullSubcategory_obj_zero nerveEdge overMappingSpace
  overMappingSpaceVertexEquiv simplicialJoin simplicialJoinBifunctor simplicialJoinInl
  simplicialJoinInr simplicialJoinInl_naturality simplicialJoinInr_naturality simplicialJoinStdIso
  simplicialJoinStdIso_inl simplicialJoinStdIso_inr simplicialOvercategory
  simplicialOvercategoryHomEquiv simplicialOvercategoryProjection trivialKanFibrations
  trivialKanFibrations_eq_rlp_monomorphisms)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.PointwiseKanExtension (HasRelativeCommaColimits
  IsPointwiseRelativeLeftKanExtension boundaryFamilyFirstVertex boundaryFamilyFirstVertex_eq
  commaLink exists_pointwiseRelativeLeftKanExtension_iff hasLift_sectionSpaceRestriction
  inducedCommaCone isRelativeColimitDiagram_iff_relativeColimits linkEvaluation linkEvaluation_inl
  linkEvaluation_inr linkProjection sectionSpaceParameterFamily sectionSpaceParameterFamily_eq
  strictSectionVertexEquiv strictSectionVertexEquiv_parameter)
open LeanFormalizations.Quasicategories (IsInitial boundaryFirstVertex
  isInitial_iff_boundary sectionSpace sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter
  sectionSpaceRestriction)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- The unique active morphism `β₀ : ⟨0⟩ ⟶ ⟨1⟩` in `Fin∗`. -/
def zeroToOne : FinitePointed.obj.{u} 0 ⟶ FinitePointed.obj.{u} 1 :=
  ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩

/-- The unique morphism `⟨0⟩ ⟶ M` in `Fin∗`. -/
private noncomputable abbrev zeroTo (M : FinitePointed.{u}) : FinitePointed.obj.{u} 0 ⟶ M :=
  zero_isZero_obj.isInitial.to M

private theorem zeroTo_obj_one : zeroTo.{u} (FinitePointed.obj 1) = zeroToOne.{u} :=
  zero_isZero_obj.isInitial.hom_ext _ _

/-- The vertex of `N(Fin∗)` corresponding to `M`, typed as a `0`-simplex of `FinitePointed.nerve`. -/
private abbrev fpVertex (M : FinitePointed.{u}) : FinitePointed.nerve.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ M

/-- A morphism `u : Δ[1] ⟶ X_{⟨1⟩}` represents the unit map of a commutative algebra `A` if there
is a `2`-simplex `σ` in `X` over `s₁(β₀)` with `p`-coCartesian `01`-edge, `02`-edge `A(β₀)`, and
`12`-edge `u ≫ j`. -/
def IsUnitMap {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (A : FinitePointed.nerve.{u} ⟶ X) (u : (Δ[1] : SSet.{u}) ⟶ nerveFiber p (FinitePointed.obj 1)) :
    Prop :=
  ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
    IsCocartesianEdge p (stdSimplex.δ 2 ≫ σ) ∧
    stdSimplex.δ 1 ≫ σ = nerveEdge zeroToOne ≫ A ∧
    stdSimplex.δ 0 ≫ σ = u ≫ nerveFiberι p (FinitePointed.obj 1) ∧
    σ ≫ p = stdSimplex.σ 1 ≫ nerveEdge zeroToOne

/-! ### Basic nerve helpers -/

section NerveHelpers

private theorem nerveEdge_δ_one {M N : FinitePointed.{u}} (f : M ⟶ N) :
    stdSimplex.δ (1 : Fin 2) ≫ nerveEdge f = SSet.const (fpVertex M) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const,
    show SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f from Equiv.apply_symm_apply _ _]
  exact ComposableArrows.ext₀ rfl

private theorem nerveEdge_δ_zero {M N : FinitePointed.{u}} (f : M ⟶ N) :
    stdSimplex.δ (0 : Fin 2) ≫ nerveEdge f = SSet.const (fpVertex N) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const,
    show SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f from Equiv.apply_symm_apply _ _]
  exact ComposableArrows.ext₀ rfl

private def nerveCompStruct {M N K : FinitePointed.{u}} (f : M ⟶ N) (g : N ⟶ K) (h : M ⟶ K)
    (hh : f ≫ g = h) :
    Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk h) :=
  Edge.CompStruct.mk (X := FinitePointed.nerve.{u}) (ComposableArrows.mk₂ f g)
    (nerve.δ₂_mk₂_eq f g) (nerve.δ₀_mk₂_eq f g) (hh ▸ nerve.δ₁_mk₂_eq f g)

private theorem yonedaEquiv_symm_nerveEdgeMk_map {X : SSet.{u}}
    (A : FinitePointed.nerve.{u} ⟶ X) {M N : FinitePointed.{u}} (f : M ⟶ N) :
    SSet.yonedaEquiv.symm ((nerve.edgeMk f).map A).edge = nerveEdge f ≫ A := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
    show SSet.yonedaEquiv (nerveEdge f) = (nerve.edgeMk f).edge from Equiv.apply_symm_apply _ _]
  rfl

private theorem yonedaEquiv_stdSimplex_map_comp {X : SSet.{u}} {m n : SimplexCategory}
    (φ : m ⟶ n) (f : stdSimplex.obj n ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.map φ ≫ f) = X.map φ.op (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  have hφ : stdSimplex.objEquiv.symm φ =
      (stdSimplex.obj n).map φ.op (stdSimplex.objEquiv.symm (𝟙 n)) := by
    apply stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    change φ = φ ≫ 𝟙 n
    exact (Category.comp_id φ).symm
  rw [hφ]
  exact NatTrans.naturality_apply f φ.op (stdSimplex.objEquiv.symm (𝟙 n))

end NerveHelpers

/-! ### Detecting coCartesian edges over arbitrary morphisms of `Fin∗` -/

section CocartesianDetection

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}

omit [X.Quasicategory] in
/-- In a symmetric monoidal ∞-category, any morphism `f : M ⟶ N` has a coCartesian lift with given
source. -/
private theorem exists_isCocartesianLift_of_isCocartesianFibration
    (hp : IsCocartesianFibration p) {M N : FinitePointed.{u}} (f : M ⟶ N)
    {x : X _⦋0⦌} (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) :
    ∃ (y : X _⦋0⦌) (e : Edge x y), IsCocartesianLift p e f := by
  have h0 : (SSet.yonedaEquiv.symm x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p =
      stdSimplex.δ (1 : Fin 2) ≫ nerveEdge f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx, stdSimplex.yonedaEquiv_δ_comp,
      show SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f from Equiv.apply_symm_apply _ _]
    exact ComposableArrows.ext₀ rfl
  obtain ⟨e, he0, hep, hc⟩ :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).2
      (nerveEdge f) (SSet.yonedaEquiv.symm x) h0
  have hsrc : X.δ (1 : Fin 2) (SSet.yonedaEquiv e) = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, he0, Equiv.apply_symm_apply]
  refine ⟨X.δ (0 : Fin 2) (SSet.yonedaEquiv e), Edge.mk (SSet.yonedaEquiv e) hsrc rfl, ?_, ?_⟩
  · change p.app (op ⦋1⦌) (SSet.yonedaEquiv e) = ComposableArrows.mk₁ f
    rw [← SSet.yonedaEquiv_comp, hep]
    exact Equiv.apply_symm_apply _ _
  · change IsCocartesianEdge p (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e))
    rwa [Equiv.symm_apply_apply]

/-- For a coCartesian fibration over `N(Fin∗)` with Segal mapping spaces and inert lifts, an edge
over any morphism `f : M ⟶ N` is coCartesian if and only if its composites with coCartesian lifts
of the morphisms `ρ N i` are coCartesian. -/
private theorem isCocartesianEdge_iff_forall_ρ_of_cocartesian
    (hp : IsCocartesianFibration p) (h₁ : HasInertLifts p) (h₂ : HasSegalMappingSpaces p)
    {M N : FinitePointed.{u}} {f : M ⟶ N} {x y : X _⦋0⦌} {e : Edge x y}
    {z : ULift.{u} (Fin N.arity) → X _⦋0⦌} {c : ∀ i, Edge y (z i)} {d : ∀ i, Edge x (z i)}
    (he : EdgeOver p e f) (hc : ∀ i, IsCocartesianLift p (c i) (ρ N i))
    (τ : ∀ i, Edge.CompStruct e (c i) (d i)) :
    IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) ↔
      ∀ i, IsCocartesianEdge p (SSet.yonedaEquiv.symm (d i).edge) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  refine ⟨fun h i ↦ (isCocartesianEdge_iff_of_compStruct (τ i) h).1 (hc i).2, fun h ↦ ?_⟩
  obtain ⟨y', a, ha⟩ := exists_isCocartesianLift_of_isCocartesianFibration hp f he.source
  choose w b hb using fun i ↦ h₁ N _ (ρ N i) (FinitePointed.isInert_ρ N i) y' ha.1.target
  choose b' β using fun i ↦ exists_compStruct a (b i)
  have hb' (i) : IsCocartesianLift p (b' i) (f ≫ ρ N i) :=
    ⟨ha.1.comp (β i).some (hb i).1,
      (isCocartesianEdge_iff_of_compStruct (β i).some ha.2).1 (hb i).2⟩
  choose v hv υ hv' using fun i ↦ (hb' i).exists_invStruct ⟨he.comp (τ i) (hc i).1, h i⟩
  choose c' γ using fun i ↦ exists_compStruct (b i) (v i)
  have hc' (i) : IsCocartesianLift p (c' i) (ρ N i) := by
    have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (v i)).2 (hv i)
    exact ⟨by simpa using (hb i).1.comp (γ i).some (hv' i),
      (isCocartesianEdge_iff_of_compStruct (γ i).some (hb i).2).1
        (isCocartesianEdge_of_isIso_homMk p (v i))⟩
  obtain ⟨g, hg, hg₁, hgc, -⟩ := IsDirectSum.exists_invStruct h₂
    (s := y') (e := c') ⟨ha.1.target, hc'⟩ (s' := y) (e' := c) ⟨he.target, hc⟩
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct g).2 hg
  obtain ⟨a', ⟨σ⟩⟩ := exists_compStruct a g
  have key : homMk a' = homMk e := by
    refine (h₂ M N f x y he.source he.target z c hc).homMk_eq
      (by simpa using ha.1.comp σ hg₁) he fun i ↦ ?_
    rw [← homMk_comp_homMk σ, Category.assoc, homMk_comp_homMk (hgc i).some,
      ← homMk_comp_homMk (γ i).some, ← Category.assoc, homMk_comp_homMk (β i).some,
      homMk_comp_homMk (υ i).some, homMk_comp_homMk (τ i)]
  obtain ⟨σ'⟩ := nonempty_compStruct_iff.2 ((homMk_comp_homMk σ).trans key)
  exact (isCocartesianEdge_iff_of_compStruct σ' ha.2).1 (isCocartesianEdge_of_isIso_homMk p g)

end CocartesianDetection

/-! ### The zero-arity subcomplex and its comma links -/

section ZeroArity

/-- The full subcategory of `N(Fin∗)` spanned by the zero-arity object `⟨0⟩`. -/
private def zeroArityProperty : ObjectProperty FinitePointed.nerve.{u}.HomotopyCategory :=
  fun X ↦ HomotopyCategory.objEquiv X = fpVertex (FinitePointed.obj 0)

private theorem zeroArity_nerve_eq {n : ℕ} (s : ComposableArrows FinitePointed.{u} n)
    (hs : ∀ i : Fin (n + 1), s.obj i = FinitePointed.obj 0) (u : (Δ[0] : SSet.{u}) _⦋n⦌) :
    s = (SSet.const (fpVertex (FinitePointed.obj 0)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve).app (op ⦋n⦌) u := by
  let t : ComposableArrows FinitePointed.{u} n :=
    (SSet.const (fpVertex (FinitePointed.obj 0)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve).app (op ⦋n⦌) u
  have ht (i : Fin (n + 1)) : t.obj i = FinitePointed.obj 0 := rfl
  refine ComposableArrows.ext (fun i ↦ (hs i).trans (ht i).symm) fun i hi ↦ ?_
  have : Subsingleton (s.obj ⟨i, by omega⟩ ⟶ s.obj ⟨i + 1, by omega⟩) := by
    rw [hs ⟨i, by omega⟩]
    exact ⟨fun a b ↦ zero_isZero_obj.isInitial.hom_ext a b⟩
  exact Subsingleton.elim _ _

private theorem range_const_zero_le :
    SSet.Subcomplex.range (SSet.const (fpVertex (FinitePointed.obj 0)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) ≤
      HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty := by
  rintro d _ ⟨_, rfl⟩
  rw [mem_fullSubcategory_obj]
  intro v
  dsimp [zeroArityProperty]
  rfl

/-- The full subcategory of `N(Fin∗)` on `⟨0⟩` is isomorphic to `Δ[0]`. -/
private noncomputable def zeroArityIso :
    (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty : SSet.{u}) ≅
      Δ[0] where
  hom := stdSimplex.isTerminalObj₀.from _
  inv := SSet.Subcomplex.lift (SSet.const (fpVertex (FinitePointed.obj 0))) range_const_zero_le
  hom_inv_id := by
    apply (cancel_mono (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u}
      zeroArityProperty).ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.id_comp]
    apply SSet.hom_ext
    intro d
    rcases d with ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro s
    have hs : ∀ i : Fin (n + 1), s.1.obj i = FinitePointed.obj 0 := by
      intro i
      have hv := (mem_fullSubcategory_obj zeroArityProperty s.1).1 s.2
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
      exact congrArg (fun c : ComposableArrows FinitePointed.{u} 0 ↦ c.obj 0) hv
    change (SSet.const (fpVertex (FinitePointed.obj 0)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve).app (op ⦋n⦌)
        ((stdSimplex.isTerminalObj₀.from _).app (op ⦋n⦌) s) = s.1
    exact (zeroArity_nerve_eq s.1 hs _).symm
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem zeroArityIso_inv_ι :
    zeroArityIso.{u}.inv ≫
        (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι =
      SSet.const (fpVertex (FinitePointed.obj 0)) := by
  dsimp only [zeroArityIso]
  exact SSet.Subcomplex.lift_ι _ _

private theorem simplicialJoinStdIso_zero_zero_inl :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl]
  congr 1
  ext i
  fin_cases i
  rfl

private theorem simplicialJoinStdIso_zero_zero_inr :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr]
  congr 1
  ext i
  fin_cases i
  rfl

/-- Any two simplices of `N(Fin∗)` of dimension `n + 1` whose vertices `0, …, n` are `⟨0⟩` and
whose last vertex is `M` are equal. -/
private theorem composableArrows_eq_of_zero_prefix {n : ℕ} {M : FinitePointed.{u}}
    (s t : ComposableArrows FinitePointed.{u} (n + 1))
    (hs0 : ∀ i : Fin (n + 1), s.obj i.castSucc = FinitePointed.obj 0)
    (ht0 : ∀ i : Fin (n + 1), t.obj i.castSucc = FinitePointed.obj 0)
    (hsl : s.obj (Fin.last (n + 1)) = M) (htl : t.obj (Fin.last (n + 1)) = M) : s = t := by
  have hobj (i : Fin (n + 2)) : s.obj i = t.obj i := by
    refine Fin.lastCases ?_ (fun j ↦ (hs0 j).trans (ht0 j).symm) i
    exact hsl.trans htl.symm
  refine ComposableArrows.ext hobj fun i hi ↦ ?_
  have hs_i : s.obj ⟨i, by omega⟩ = FinitePointed.obj 0 := hs0 ⟨i, hi⟩
  have : Subsingleton (s.obj ⟨i, by omega⟩ ⟶ s.obj ⟨i + 1, by omega⟩) := by
    rw [hs_i]
    exact ⟨fun a b ↦ zero_isZero_obj.isInitial.hom_ext a b⟩
  exact Subsingleton.elim _ _

/-- For every vertex `x` of `N(Fin∗)`, the comma link `commaLink zeroArityProperty x` is isomorphic
to `Δ[0]`. -/
private noncomputable def commaLinkZeroArityIso (x : FinitePointed.nerve.{u} _⦋0⦌) :
    commaLink zeroArityProperty x ≅ Δ[0] := by
  let M : FinitePointed.{u} := nerveEquiv x
  have hx : fpVertex M = x := ComposableArrows.ext₀ rfl
  let e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := nerveEdge (zeroTo M)
  have he1 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (fpVertex (FinitePointed.obj 0)) :=
    nerveEdge_δ_one (zeroTo M)
  have he0 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm x := by
    rw [nerveEdge_δ_zero, hx, SSet.yonedaEquiv_symm_zero]
  let a : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.yonedaEquiv.symm x) :=
    (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[0]).symm
      ⟨(simplicialJoinStdIso 0 0).hom ≫ e, by
        rw [← Category.assoc, simplicialJoinStdIso_zero_zero_inr, he0]⟩
  have ha : a ≫ simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) =
      zeroArityIso.inv ≫
        (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι := by
    rw [zeroArityIso_inv_ι, HigherToposTheory.simplicialOvercategoryProjection_homEquiv,
      Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinStdIso_zero_zero_inl, he1]
  refine
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := pullback.lift a zeroArityIso.inv ha
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      hom_inv_id := ?_ }
  apply pullback.hom_ext
  · apply SSet.hom_ext
    intro d
    rcases d with ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro s
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[n]).injective
    apply Subtype.ext
    apply (cancel_epi (simplicialJoinStdIso n 0).inv).1
    apply SSet.yonedaEquiv.injective
    have hpref (u : commaLink zeroArityProperty x ⟶ simplicialOvercategory (SSet.yonedaEquiv.symm x))
        (w : commaLink zeroArityProperty x ⟶
          (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty : SSet.{u}))
        (hw : u ≫ simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) =
          w ≫ (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι)
        (i : Fin (n + 1)) :
        (SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫
          (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[n]
            (SSet.yonedaEquiv.symm (u.app (op ⦋n⦌) s))).val)).obj i.castSucc =
          FinitePointed.obj 0 := by
      let pt : (Δ[0] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
      have h1 : pt ≫ SSet.yonedaEquiv.symm (u.app (op ⦋n⦌) s) ≫
          simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) =
          SSet.yonedaEquiv.symm (fpVertex (FinitePointed.obj 0)) := by
        rw [SSet.yonedaEquiv_symm_comp]
        have happ : (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x)).app (op ⦋n⦌)
            (u.app (op ⦋n⦌) s) = (w ≫ (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u}
              zeroArityProperty).ι).app (op ⦋n⦌) s :=
          ConcreteCategory.congr_hom (congr_app hw (op ⦋n⦌)) s
        rw [happ]
        have hmem := (mem_fullSubcategory_obj_zero zeroArityProperty _).1
          ((w.app (op ⦋0⦌) (SSet.yonedaEquiv (pt ≫ SSet.yonedaEquiv.symm s))).2)
        have hnat : pt ≫ SSet.yonedaEquiv.symm ((w ≫
            (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι).app
              (op ⦋n⦌) s) =
            SSet.yonedaEquiv.symm ((w ≫
              (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι).app
                (op ⦋0⦌) (SSet.yonedaEquiv (pt ≫ SSet.yonedaEquiv.symm s))) := by
          rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc, ← SSet.yonedaEquiv_symm_comp,
            Equiv.symm_apply_apply]
        rw [hnat]
        exact congrArg SSet.yonedaEquiv.symm hmem
      have h3 : simplicialJoinInl Δ[n] Δ[0] ≫
          (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[n]
            (SSet.yonedaEquiv.symm (u.app (op ⦋n⦌) s))).val =
          SSet.yonedaEquiv.symm (u.app (op ⦋n⦌) s) ≫
            simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) :=
        (HigherToposTheory.simplicialOvercategoryProjection_homEquiv _ _).symm
      have h4 : pt ≫ simplicialJoinInl Δ[n] Δ[0] ≫ (simplicialJoinStdIso n 0).hom =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i.castSucc) := by
        rw [simplicialJoinStdIso_inl, ← Functor.map_comp]
        congr 1
      have h5 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i.castSucc) ≫
          (simplicialJoinStdIso n 0).inv ≫
          (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[n]
            (SSet.yonedaEquiv.symm (u.app (op ⦋n⦌) s))).val =
          SSet.yonedaEquiv.symm (fpVertex (FinitePointed.obj 0)) := by
        rw [← h4, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, h3, h1]
      have h6 := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} ↦
        (SSet.yonedaEquiv m : ComposableArrows FinitePointed.{u} 0).obj 0) h5
      rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply] at h6
      exact h6
    have hlast (u : commaLink zeroArityProperty x ⟶ simplicialOvercategory (SSet.yonedaEquiv.symm x)) :
        (SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫
          (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[n]
            (SSet.yonedaEquiv.symm (u.app (op ⦋n⦌) s))).val)).obj (Fin.last (n + 1)) = M := by
      have h1 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) =
          simplicialJoinInr Δ[n] Δ[0] ≫ (simplicialJoinStdIso n 0).hom := by
        rw [simplicialJoinStdIso_inr]
        congr 1
        ext k
        fin_cases k
        rw [AugmentedSimplexCategory.inr'_eval]
        rfl
      have h2 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) ≫
          (simplicialJoinStdIso n 0).inv ≫
          (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[n]
            (SSet.yonedaEquiv.symm (u.app (op ⦋n⦌) s))).val = SSet.yonedaEquiv.symm x := by
        rw [h1, Category.assoc, Iso.hom_inv_id_assoc]
        exact (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[n]
          (SSet.yonedaEquiv.symm (u.app (op ⦋n⦌) s))).2
      have h3 := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} ↦
        (SSet.yonedaEquiv m : ComposableArrows FinitePointed.{u} 0).obj 0) h2
      rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply] at h3
      exact h3
    refine composableArrows_eq_of_zero_prefix (M := M) _ _ ?_ ?_ ?_ ?_
    · exact hpref _ (stdSimplex.isTerminalObj₀.from _ ≫ zeroArityIso.inv) (by
        rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, ha, Category.assoc])
    · exact hpref (pullback.fst _ _) (pullback.snd _ _) pullback.condition
    · exact hlast _
    · exact hlast _
  · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
    apply (cancel_mono zeroArityIso.hom).1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem commaLinkZeroArityIso_inv_linkProjection (x : FinitePointed.nerve.{u} _⦋0⦌) :
    (commaLinkZeroArityIso x).inv ≫
      linkProjection
        (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι
        (SSet.yonedaEquiv.symm x) = zeroArityIso.inv := by
  apply (cancel_mono zeroArityIso.hom).1
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The canonical isomorphism `(commaLink zeroArityProperty x) ⋆ Δ[0] ≅ Δ[1]`. -/
private noncomputable abbrev commaConeZeroArityIso (x : FinitePointed.nerve.{u} _⦋0⦌) :
    simplicialJoin (commaLink zeroArityProperty x) Δ[0] ≅ Δ[1] :=
  simplicialJoinBifunctor.mapIso (Iso.prod (commaLinkZeroArityIso x) (Iso.refl Δ[0])) ≪≫
    simplicialJoinStdIso 0 0

private theorem commaConeZeroArityIso_inv_linkEvaluation (x : FinitePointed.nerve.{u} _⦋0⦌) :
    (commaConeZeroArityIso x).inv ≫
      linkEvaluation
        (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι
        (SSet.yonedaEquiv.symm x) = nerveEdge (zeroTo (nerveEquiv x)) := by
  apply SSet.yonedaEquiv.injective
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ (commaConeZeroArityIso x).inv ≫
      linkEvaluation
        (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι
        (SSet.yonedaEquiv.symm x) = SSet.const (fpVertex (FinitePointed.obj 0)) := by
    have hinl : stdSimplex.δ (1 : Fin 2) ≫ (commaConeZeroArityIso x).inv =
        (commaLinkZeroArityIso x).inv ≫ simplicialJoinInl _ _ := by
      dsimp only [commaConeZeroArityIso]
      rw [Iso.trans_inv, ← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] by
          rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]]
      exact simplicialJoinInl_naturality (commaLinkZeroArityIso x).inv (𝟙 Δ[0])
    rw [← Category.assoc, hinl, Category.assoc, linkEvaluation_inl, ← Category.assoc,
      commaLinkZeroArityIso_inv_linkProjection x, zeroArityIso_inv_ι]
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ (commaConeZeroArityIso x).inv ≫
      linkEvaluation
        (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι
        (SSet.yonedaEquiv.symm x) = SSet.yonedaEquiv.symm x := by
    have hinr : stdSimplex.δ (0 : Fin 2) ≫ (commaConeZeroArityIso x).inv =
        simplicialJoinInr _ _ := by
      dsimp only [commaConeZeroArityIso]
      rw [Iso.trans_inv, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] by
          rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]]
      simpa using simplicialJoinInr_naturality (commaLinkZeroArityIso x).inv (𝟙 Δ[0])
    rw [← Category.assoc, hinr, linkEvaluation_inr]
  have hsrc : (SSet.yonedaEquiv ((commaConeZeroArityIso x).inv ≫
      linkEvaluation
        (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι
        (SSet.yonedaEquiv.symm x)) : ComposableArrows FinitePointed.{u} 1).obj 0 =
      FinitePointed.obj 0 := by
    have h' := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} ↦
      (SSet.yonedaEquiv m : ComposableArrows FinitePointed.{u} 0).obj 0) h1
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h'
    exact h'
  have htgt : (SSet.yonedaEquiv ((commaConeZeroArityIso x).inv ≫
      linkEvaluation
        (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι
        (SSet.yonedaEquiv.symm x)) : ComposableArrows FinitePointed.{u} 1).obj 1 =
      nerveEquiv x := by
    have h' := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} ↦
      (SSet.yonedaEquiv m : ComposableArrows FinitePointed.{u} 0).obj 0) h0
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h'
    exact h'
  rw [show SSet.yonedaEquiv (nerveEdge (zeroTo (nerveEquiv x))) =
    ComposableArrows.mk₁ (zeroTo (nerveEquiv x)) from Equiv.apply_symm_apply _ _]
  exact composableArrows_eq_of_zero_prefix (n := 0) _ _
    (fun i ↦ by fin_cases i; exact hsrc)
    (fun i ↦ by fin_cases i; rfl) htgt rfl

private theorem isCocartesianEdge_const_of_cocartesian {X S : SSet.{u}} [X.Quasicategory]
    [S.Quasicategory] {p : X ⟶ S} [InnerFibration p] (v : X _⦋0⦌) :
    IsCocartesianEdge p (SSet.const v) := by
  have : IsIso (homMk (Edge.id v)) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  have h := isCocartesianEdge_of_isIso_homMk p (Edge.id v)
  have heq : SSet.yonedaEquiv.symm (Edge.id v).edge = (SSet.const v : (Δ[1] : SSet.{u}) ⟶ X) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have hc : (SSet.const v : (Δ[1] : SSet.{u}) ⟶ X) =
        stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.yonedaEquiv.symm v := by
      rw [SSet.yonedaEquiv_symm_zero,
        show stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) =
          stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) from
          stdSimplex.isTerminalObj₀.hom_ext _ _,
        SSet.comp_const]
    rw [hc, yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply]
    rfl
  rwa [heq] at h

private theorem from_stdSimplexOne_comp_eq_const {X : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ X) :
    stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ f = SSet.const (SSet.yonedaEquiv f) := by
  have hf : f = SSet.const (SSet.yonedaEquiv f) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  exact (congrArg (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ ·) hf).trans
    (SSet.comp_const _ _)

/-- For a coCartesian fibration `p : X ⟶ S` over a quasicategory, a cone `c` on a simplicial set
`K ≅ Δ[0]` is a `p`-colimit diagram if and only if its single nondegenerate cone edge is
`p`-coCartesian. -/
private theorem isRelativeColimitDiagram_iff_isCocartesianEdge_of_iso_zero
    {K X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory] {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (eK : K ≅ Δ[0]) (c : simplicialJoin K Δ[0] ⟶ X) :
    HigherToposTheory.PointwiseKanExtension.IsRelativeColimitDiagram p c ↔
      IsCocartesianEdge p
        (((simplicialJoinBifunctor.mapIso (Iso.prod eK (Iso.refl Δ[0])) ≪≫
          simplicialJoinStdIso 0 0).inv) ≫ c) := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let eCone : simplicialJoin K Δ[0] ≅ Δ[1] :=
    simplicialJoinBifunctor.mapIso (Iso.prod eK (Iso.refl Δ[0])) ≪≫ simplicialJoinStdIso 0 0
  have hK : HigherToposTheory.IsWeaklyContractible K := by
    rw [HigherToposTheory.isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map]
    have : IsIso (stdSimplex.isTerminalObj₀.from K) := by
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from K) eK.hom]
      exact Iso.isIso_hom eK
    infer_instance
  have hcBase : ∀ d : (Δ[1] : SSet.{u}) ⟶ K,
      IsCocartesianEdge p (d ≫ simplicialJoinInl K Δ[0] ≫ c) := by
    intro d
    have hd : d = stdSimplex.isTerminalObj₀.from Δ[1] ≫ eK.inv := by
      apply (cancel_mono eK.hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hd, Category.assoc, from_stdSimplexOne_comp_eq_const]
    exact isCocartesianEdge_const_of_cocartesian _
  rw [isRelativeColimitDiagram_iff_relativeColimits,
    HigherToposTheory.isRelativeColimitDiagram_iff_forall_isCocartesianEdge_of_isWeaklyContractible
      hp hK c hcBase]
  refine ⟨fun h ↦ h eCone.inv, fun h d ↦ ?_⟩
  let f : (Δ[1] : SSet.{u}) ⟶ Δ[1] := d ≫ eCone.hom
  have hd : d = f ≫ eCone.inv := by
    simp [f]
  rw [hd, Category.assoc]
  let m : ⦋1⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv f)
  have hf : f = stdSimplex.map m := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_map]
    exact (Equiv.symm_apply_apply stdSimplex.objEquiv (SSet.yonedaEquiv f)).symm
  have h01 : m = 𝟙 ⦋1⦌ ∨ m = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 ∨
      m = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by
    have hle : m.toOrderHom 0 ≤ m.toOrderHom 1 := m.toOrderHom.monotone (by decide)
    generalize h0 : m.toOrderHom 0 = a at hle
    generalize h1 : m.toOrderHom 1 = b at hle
    fin_cases a <;> fin_cases b
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · exact absurd hle (by decide)
    · right; right; ext i; fin_cases i <;> simp [h0, h1]
  rcases h01 with hm | hm | hm
  · rw [hf, hm, CategoryTheory.Functor.map_id, Category.id_comp]
    exact h
  · have : f = stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2) := by
      rw [hf, hm]
      have : SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext i; fin_cases i <;> rfl
      rw [this, CategoryTheory.Functor.map_comp]
      congr 1
    rw [this, Category.assoc, from_stdSimplexOne_comp_eq_const]
    exact isCocartesianEdge_const_of_cocartesian _
  · have : f = stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2) := by
      rw [hf, hm]
      have : SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext i; fin_cases i <;> rfl
      rw [this, CategoryTheory.Functor.map_comp]
      congr 1
    rw [this, Category.assoc, from_stdSimplexOne_comp_eq_const]
    exact isCocartesianEdge_const_of_cocartesian _

/-- A section `F` of a coCartesian fibration `p : X ⟶ N(Fin∗)` is a pointwise `p`-left Kan
extension of its restriction to `⟨0⟩` if and only if it sends every unique morphism `⟨0⟩ ⟶ M` to
a `p`-coCartesian edge. -/
private theorem isPointwiseRelativeLeftKanExtension_zeroArity_iff
    {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}
    (hp : IsCocartesianFibration p) {F : FinitePointed.nerve.{u} ⟶ X}
    (hF : F ≫ p = 𝟙 FinitePointed.nerve.{u}) :
    IsPointwiseRelativeLeftKanExtension zeroArityProperty
        ((HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι ≫ F) p
        (𝟙 FinitePointed.nerve.{u}) F ↔
      ∀ M : FinitePointed.{u}, IsCocartesianEdge p (nerveEdge (zeroTo M) ≫ F) := by
  constructor
  · intro h M
    have hcolim := h.pointwise (fpVertex M)
    rw [isRelativeColimitDiagram_iff_isCocartesianEdge_of_iso_zero hp
      (commaLinkZeroArityIso (fpVertex M))] at hcolim
    rw [inducedCommaCone, ← Category.assoc,
      commaConeZeroArityIso_inv_linkEvaluation (fpVertex M)] at hcolim
    exact hcolim
  · intro h
    refine ⟨rfl, hF, fun x ↦ ?_⟩
    rw [isRelativeColimitDiagram_iff_isCocartesianEdge_of_iso_zero hp (commaLinkZeroArityIso x),
      inducedCommaCone, ← Category.assoc, commaConeZeroArityIso_inv_linkEvaluation x]
    exact h (nerveEquiv x)

end ZeroArity

/-! ### Contractibility of the zero-arity fiber and existence of a trivial commutative algebra -/

section InitialAndExistence

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}

private theorem strictSectionVertexEquiv_eq_overMappingSpaceVertexEquiv
    {B D E : SSet.{u}} (p : D ⟶ E) (G : B ⟶ E) (x : (sectionSpace p G) _⦋0⦌) :
    (strictSectionVertexEquiv p G x).val =
      (overMappingSpaceVertexEquiv (Over.mk G) (Over.mk p) x).left := by
  let g : Over.mk G ⟶ Over.mk p := overMappingSpaceVertexEquiv (Over.mk G) (Over.mk p) x
  have hx : (overMappingSpaceVertexEquiv (Over.mk G) (Over.mk p)).symm g = x :=
    Equiv.symm_apply_apply _ _
  have h1 : (SSet.yonedaEquiv.symm x : (Δ[0] : SSet.{u}) ⟶ sectionSpace p G).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = x := by
    have hsub : (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) =
        stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
      apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i
      rfl
    rw [hsub]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv x
  have h2 := strictSectionVertexEquiv_parameter p G (SSet.yonedaEquiv.symm x)
    (stdSimplex.obj₀Equiv.symm 0)
  rw [h1, sectionSpaceParameterFamily_eq] at h2
  rw [h2]
  have h3 : (sectionSpaceHomEquiv p G Δ[0] (SSet.yonedaEquiv.symm x)).val = fst B Δ[0] ≫ g.left := by
    have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply (Over.mk G) (Over.mk p) g
    rw [hx] at h
    exact h
  rw [h3]
  have h4 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ (β_ Δ[0] B).hom ≫ fst B Δ[0] =
      𝟙 B := by
    rw [CartesianMonoidalCategory.braiding_hom_fst, CartesianMonoidalCategory.lift_snd]
  rw [← Category.assoc (β_ Δ[0] B).hom, ← Category.assoc, h4, Category.id_comp]

/-- The section space of `p` over the zero-arity full subcategory is isomorphic to the fiber of `p`
over `⟨0⟩`. -/
private noncomputable def sectionSpaceZeroArityIso :
    sectionSpace p ((HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι ≫
      𝟙 FinitePointed.nerve.{u}) ≅ nerveFiber p (FinitePointed.obj 0) := by
  let A₀ := (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty : SSet.{u})
  let i₀ : A₀ ⟶ FinitePointed.nerve.{u} :=
    (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι ≫
      𝟙 FinitePointed.nerve.{u}
  have hi₀ : zeroArityIso.inv ≫ i₀ = SSet.const (fpVertex (FinitePointed.obj 0)) := by
    simp [i₀, zeroArityIso_inv_ι]
  let S₀ := sectionSpace p i₀
  let F₀ := nerveFiber p (FinitePointed.obj 0)
  let ev : S₀ ⟶ X :=
    lift (stdSimplex.isTerminalObj₀.from S₀ ≫ zeroArityIso.inv) (𝟙 S₀) ≫
      (sectionSpaceHomEquiv p i₀ S₀ (𝟙 S₀)).val
  have hev : ev ≫ p = stdSimplex.isTerminalObj₀.from S₀ ≫
      SSet.const (fpVertex (FinitePointed.obj 0)) := by
    dsimp only [ev]
    rw [Category.assoc, (sectionSpaceHomEquiv p i₀ S₀ (𝟙 S₀)).2,
      CartesianMonoidalCategory.lift_fst_assoc, Category.assoc, hi₀]
  let toFib : S₀ ⟶ F₀ := pullback.lift ev (stdSimplex.isTerminalObj₀.from S₀) hev
  let fromFib : F₀ ⟶ S₀ := (sectionSpaceHomEquiv p i₀ F₀).symm
    ⟨snd A₀ F₀ ≫ nerveFiberι p (FinitePointed.obj 0), by
      rw [Category.assoc, pullback.condition]
      have hconst : fst A₀ F₀ ≫ i₀ =
          stdSimplex.isTerminalObj₀.from (A₀ ⊗ F₀) ≫
            SSet.const (fpVertex (FinitePointed.obj 0)) := by
        have hA : i₀ = zeroArityIso.hom ≫ SSet.const (fpVertex (FinitePointed.obj 0)) := by
          rw [← hi₀, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        rw [hA, ← Category.assoc]
        congr 1
      rw [hconst, ← Category.assoc]
      exact congrArg (· ≫ SSet.const (fpVertex (FinitePointed.obj 0)))
        (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  refine
    { hom := toFib
      inv := fromFib
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (sectionSpaceHomEquiv p i₀ S₀).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    change A₀ ◁ toFib ≫ snd A₀ F₀ ≫ nerveFiberι p (FinitePointed.obj 0) = _
    rw [CartesianMonoidalCategory.whiskerLeft_snd_assoc, pullback.lift_fst]
    dsimp only [ev]
    rw [← Category.assoc]
    have hcomp : snd A₀ S₀ ≫ lift (stdSimplex.isTerminalObj₀.from S₀ ≫ zeroArityIso.inv) (𝟙 S₀) =
        𝟙 (A₀ ⊗ S₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
        apply (cancel_mono zeroArityIso.hom).1
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [A₀]
    rw [hcomp, Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      dsimp only [ev]
      have hcomp : (sectionSpaceHomEquiv p i₀ F₀ fromFib).val =
          A₀ ◁ fromFib ≫ (sectionSpaceHomEquiv p i₀ S₀ (𝟙 S₀)).val := by
        rw [← sectionSpaceHomEquiv_comp_parameter]
        exact congrArg (fun k ↦ (sectionSpaceHomEquiv p i₀ F₀ k).val)
          (Category.comp_id fromFib).symm
      have hnat : fromFib ≫ lift (stdSimplex.isTerminalObj₀.from S₀ ≫ zeroArityIso.inv) (𝟙 S₀) ≫
          (sectionSpaceHomEquiv p i₀ S₀ (𝟙 S₀)).val =
          lift (stdSimplex.isTerminalObj₀.from F₀ ≫ zeroArityIso.inv) (𝟙 F₀) ≫
            (sectionSpaceHomEquiv p i₀ F₀ fromFib).val := by
        have hleft : fromFib ≫ lift (stdSimplex.isTerminalObj₀.from S₀ ≫ zeroArityIso.inv) (𝟙 S₀) =
            lift (stdSimplex.isTerminalObj₀.from F₀ ≫ zeroArityIso.inv) (𝟙 F₀) ≫ A₀ ◁ fromFib := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
              CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst,
              ← Category.assoc]
            exact congrArg (· ≫ zeroArityIso.inv) (stdSimplex.isTerminalObj₀.hom_ext _ _)
          · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id,
              Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
              CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
        calc
          fromFib ≫ lift (stdSimplex.isTerminalObj₀.from S₀ ≫ zeroArityIso.inv) (𝟙 S₀) ≫
              (sectionSpaceHomEquiv p i₀ S₀ (𝟙 S₀)).val
              = (fromFib ≫ lift (stdSimplex.isTerminalObj₀.from S₀ ≫ zeroArityIso.inv) (𝟙 S₀)) ≫
                  (sectionSpaceHomEquiv p i₀ S₀ (𝟙 S₀)).val := by rw [Category.assoc]
          _ = (lift (stdSimplex.isTerminalObj₀.from F₀ ≫ zeroArityIso.inv) (𝟙 F₀) ≫ A₀ ◁ fromFib) ≫
                (sectionSpaceHomEquiv p i₀ S₀ (𝟙 S₀)).val := by rw [hleft]
          _ = lift (stdSimplex.isTerminalObj₀.from F₀ ≫ zeroArityIso.inv) (𝟙 F₀) ≫
                (A₀ ◁ fromFib ≫ (sectionSpaceHomEquiv p i₀ S₀ (𝟙 S₀)).val) := by rw [Category.assoc]
          _ = lift (stdSimplex.isTerminalObj₀.from F₀ ≫ zeroArityIso.inv) (𝟙 F₀) ≫
                (sectionSpaceHomEquiv p i₀ F₀ fromFib).val := by rw [← hcomp]
      rw [hnat, Equiv.apply_symm_apply]
      change lift _ (𝟙 F₀) ≫ snd A₀ F₀ ≫ nerveFiberι p (FinitePointed.obj 0) = _
      rw [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- In a symmetric monoidal ∞-category, the fiber over `⟨0⟩` is a contractible Kan complex. -/
private theorem trivialKanFibrations_nerveFiber_zero
    (hp : IsCocartesianFibration p) (hOp : IsInfinityOperad p) :
    trivialKanFibrations (pullback.snd p
      (SSet.const (fpVertex (FinitePointed.obj 0)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})) := by
  have hcat_p : SSet.categoricalFibrations p := hp.categoricalFibrations_of_arbitrary_base
  have hcat_fib : SSet.categoricalFibrations (pullback.snd p
      (SSet.const (fpVertex (FinitePointed.obj 0)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})) :=
    SSet.categoricalFibrations.of_isPullback (IsPullback.of_hasPullback p _) hcat_p
  have heq : SSet.categoricalEquivalences (pullback.snd p
      (SSet.const (fpVertex (FinitePointed.obj 0)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})) := by
    let F : ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity) →
        (nerveFiber p (FinitePointed.obj 0) ⟶ nerveFiber p (FinitePointed.obj 1)) :=
      fun i ↦ Fin.elim0 i.down
    have hF := (isInfinityOperad_iff_forall_categoricalEquivalences hp).1 hOp
      (FinitePointed.obj 0) F (fun i ↦ Fin.elim0 i.down)
    let eTerm : (∏ᶜ fun _ : ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity) ↦
        nerveFiber p (FinitePointed.obj 1)) ≅ Δ[0] :=
      { hom := stdSimplex.isTerminalObj₀.from _
        inv := Pi.lift fun i ↦ Fin.elim0 i.down
        hom_inv_id := Pi.hom_ext _ _ fun i ↦ Fin.elim0 i.down
        inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
    have : IsIso eTerm.hom := Iso.isIso_hom eTerm
    have hcomp : Pi.lift F ≫ eTerm.hom = pullback.snd p
        (SSet.const (fpVertex (FinitePointed.obj 0)) :
          (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hcomp]
    exact SSet.categoricalEquivalences.comp_mem _ _ hF
      (SSet.categoricalEquivalences.of_isIso eTerm.hom)
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨hcat_fib, heq⟩

/-- Every symmetric monoidal ∞-category admits a commutative algebra `A₀` sending every unique
morphism `⟨0⟩ ⟶ M` to a `p`-coCartesian edge. -/
private theorem exists_trivial_commutativeAlgebra
    (hp : IsCocartesianFibration p) (hOp : IsInfinityOperad p) :
    ∃ A₀ : (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u}) _⦋0⦌,
      ∀ M : FinitePointed.{u},
        IsCocartesianEdge p (nerveEdge (zeroTo M) ≫
          (overMappingSpaceVertexEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) A₀.1).left) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  obtain ⟨x₀, hx₀⟩ := hOp.2.2.exists_over_zero
  let F₀ : (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty : SSet.{u}) ⟶ X :=
    zeroArityIso.hom ≫ SSet.const x₀
  have hF₀ : F₀ ≫ p =
      (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι ≫
        𝟙 FinitePointed.nerve.{u} := by
    rw [Category.comp_id]
    apply (cancel_epi zeroArityIso.inv).1
    rw [zeroArityIso_inv_ι]
    dsimp only [F₀]
    rw [← Category.assoc, Iso.inv_hom_id_assoc, SSet.const_comp]
    exact congrArg SSet.const hx₀
  have hcolim : HasRelativeCommaColimits zeroArityProperty F₀ p (𝟙 FinitePointed.nerve.{u}) := by
    intro x
    obtain ⟨y, e, he, hc⟩ :=
      exists_isCocartesianLift_of_isCocartesianFibration hp (zeroTo (nerveEquiv x)) hx₀
    let eCone := commaConeZeroArityIso x
    let c : simplicialJoin (commaLink zeroArityProperty x) Δ[0] ⟶ X :=
      eCone.hom ≫ SSet.yonedaEquiv.symm e.edge
    refine ⟨c, ?_, ?_, ?_⟩
    · apply (cancel_epi (commaLinkZeroArityIso x).inv).1
      have hinl : (commaLinkZeroArityIso x).inv ≫ simplicialJoinInl _ _ ≫ eCone.hom =
          stdSimplex.δ (1 : Fin 2) := by
        dsimp only [eCone, commaConeZeroArityIso]
        rw [Iso.trans_hom, ← Category.assoc (simplicialJoinInl _ _),
          show simplicialJoinInl (commaLink zeroArityProperty x) Δ[0] ≫
            (simplicialJoinBifunctor.mapIso ((commaLinkZeroArityIso x).prod (Iso.refl Δ[0]))).hom =
            (commaLinkZeroArityIso x).hom ≫ simplicialJoinInl Δ[0] Δ[0] from
            simplicialJoinInl_naturality (commaLinkZeroArityIso x).hom (𝟙 Δ[0]),
          Category.assoc, ← Category.assoc (commaLinkZeroArityIso x).inv, Iso.inv_hom_id,
          Category.id_comp, simplicialJoinStdIso_zero_zero_inl]
      dsimp only [c]
      rw [← Category.assoc (simplicialJoinInl _ _), ← Category.assoc (commaLinkZeroArityIso x).inv,
        hinl, e.δ_one_yonedaEquiv_symm, ← Category.assoc,
        commaLinkZeroArityIso_inv_linkProjection x]
      dsimp only [F₀]
      rw [Iso.inv_hom_id_assoc]
      exact SSet.yonedaEquiv_symm_zero x₀
    · apply (cancel_epi eCone.inv).1
      dsimp only [c]
      rw [← Category.assoc, Iso.inv_hom_id_assoc, inducedCommaCone, Category.comp_id]
      dsimp only [eCone]
      rw [commaConeZeroArityIso_inv_linkEvaluation x]
      exact (symm_edge_comp_eq_nerveEdge_iff e _).2 he
    · rw [isRelativeColimitDiagram_iff_isCocartesianEdge_of_iso_zero hp (commaLinkZeroArityIso x)]
      dsimp only [c, eCone, commaConeZeroArityIso]
      rw [Iso.inv_hom_id_assoc]
      exact hc
  have hcat : SSet.categoricalFibrations p := hp.categoricalFibrations_of_arbitrary_base
  obtain ⟨A, hA⟩ := (exists_pointwiseRelativeLeftKanExtension_iff zeroArityProperty F₀ p
    (𝟙 FinitePointed.nerve.{u}) hcat hF₀).2 hcolim
  have hA_cocart : ∀ M : FinitePointed.{u}, IsCocartesianEdge p (nerveEdge (zeroTo M) ≫ A) := by
    refine (isPointwiseRelativeLeftKanExtension_zeroArity_iff hp hA.base_eq).1 ?_
    rw [hA.prefix_eq]
    exact hA
  have hA_op : IsOperadMap (𝟙 FinitePointed.nerve.{u}) p A := by
    refine ⟨hA.base_eq, fun e he ↦ ?_⟩
    obtain ⟨⟨M, N, f, hf, hfinert⟩, -⟩ := he
    rw [Category.comp_id] at hf
    subst hf
    refine ⟨⟨M, N, f, by rw [Category.assoc, hA.base_eq, Category.comp_id], hfinert⟩, ?_⟩
    let τ := nerveCompStruct (zeroTo M) f (zeroTo N) (zero_isZero_obj.isInitial.hom_ext _ _)
    rw [← yonedaEquiv_symm_nerveEdgeMk_map A f]
    exact (isCocartesianEdge_iff_of_compStruct (τ.map A)
      ((yonedaEquiv_symm_nerveEdgeMk_map A (zeroTo M)).symm ▸ hA_cocart M)).2
      ((yonedaEquiv_symm_nerveEdgeMk_map A (zeroTo N)).symm ▸ hA_cocart N)
  obtain ⟨v, hv, hvA⟩ := isOperadMap_iff_exists_mem.1 hA_op
  exact ⟨⟨v, hv⟩, fun M ↦ hvA.symm ▸ hA_cocart M⟩

/-- Any commutative algebra `A` sending `β₀ : ⟨0⟩ ⟶ ⟨1⟩` to a `p`-coCartesian edge is an initial
object of `CAlg`. -/
private theorem isInitial_algebraSubcomplex_of_isCocartesianEdge_zeroToOne
    (hp : IsCocartesianFibration p) (hOp : IsInfinityOperad p)
    (A : (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u}) _⦋0⦌)
    (hβ : IsCocartesianEdge p (nerveEdge zeroToOne ≫
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) A.1).left)) :
    IsInitial (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u}) A := by
  let F : FinitePointed.nerve.{u} ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) A.1).left
  have hF_op : IsOperadMap (𝟙 FinitePointed.nerve.{u}) p F := mem_algebraSubcomplex_zero.1 A.2
  have hF_all : ∀ M : FinitePointed.{u}, IsCocartesianEdge p (nerveEdge (zeroTo M) ≫ F) := by
    intro M
    let e := (nerve.edgeMk (zeroTo M)).map F
    have he : EdgeOver p e (zeroTo M) := by
      change (F ≫ p).app (op ⦋1⦌) (ComposableArrows.mk₁ (zeroTo M)) =
        (NatTrans.app (𝟙 FinitePointed.nerve.{u}) (op ⦋1⦌)) (ComposableArrows.mk₁ (zeroTo M))
      exact ConcreteCategory.congr_hom (congr_app hF_op.1 (op ⦋1⦌)) (ComposableArrows.mk₁ (zeroTo M))
    let c (i : ULift.{u} (Fin M.arity)) := (nerve.edgeMk (ρ M i)).map F
    have hc (i : ULift.{u} (Fin M.arity)) : IsCocartesianLift p (c i) (ρ M i) := by
      refine ⟨?_, ?_⟩
      · change (F ≫ p).app (op ⦋1⦌) (ComposableArrows.mk₁ (ρ M i)) =
          (NatTrans.app (𝟙 FinitePointed.nerve.{u}) (op ⦋1⦌)) (ComposableArrows.mk₁ (ρ M i))
        exact ConcreteCategory.congr_hom (congr_app hF_op.1 (op ⦋1⦌)) (ComposableArrows.mk₁ (ρ M i))
      · have hid : IsCocartesianEdge (𝟙 FinitePointed.nerve.{u}) (nerveEdge (ρ M i)) :=
          (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
            fun n d b sq _ ↦ CommSq.HasLift.mk' ⟨b, by simpa using sq.w.symm, Category.comp_id _⟩
        have hiner := hF_op.2 (nerveEdge (ρ M i))
          ⟨⟨M, FinitePointed.obj 1, ρ M i, Category.comp_id _, FinitePointed.isInert_ρ M i⟩, hid⟩
        rw [yonedaEquiv_symm_nerveEdgeMk_map F (ρ M i)]
        exact hiner.2
    let d := (nerve.edgeMk zeroToOne).map F
    let τ (i : ULift.{u} (Fin M.arity)) : Edge.CompStruct e (c i) d :=
      (nerveCompStruct (zeroTo M) (ρ M i) zeroToOne (zero_isZero_obj.isInitial.hom_ext _ _)).map F
    rw [← yonedaEquiv_symm_nerveEdgeMk_map F (zeroTo M)]
    exact (isCocartesianEdge_iff_forall_ρ_of_cocartesian hp hOp.1 hOp.2.1 he hc τ).2 fun _ ↦
      (yonedaEquiv_symm_nerveEdgeMk_map F zeroToOne).symm ▸ hβ
  have hKan : IsPointwiseRelativeLeftKanExtension zeroArityProperty
      ((HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι ≫ F) p
      (𝟙 FinitePointed.nerve.{u}) F :=
    (isPointwiseRelativeLeftKanExtension_zeroArity_iff hp hF_op.1).2 hF_all
  have htriv : trivialKanFibrations (stdSimplex.isTerminalObj₀.from
      (sectionSpace p
        ((HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι ≫
          𝟙 FinitePointed.nerve.{u}))) := by
    have hcomp : sectionSpaceZeroArityIso.hom ≫ pullback.snd p
        (SSet.const (fpVertex (FinitePointed.obj 0)) :
          (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) =
        stdSimplex.isTerminalObj₀.from _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hcomp]
    exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
      (trivialKanFibrations_nerveFiber_zero hp hOp)
  have hcat : SSet.categoricalFibrations p := hp.categoricalFibrations_of_arbitrary_base
  apply isInitial_iff_boundary.2
  intro n f hf
  let r := sectionSpaceRestriction
    (HigherToposTheory.fullSubcategory FinitePointed.nerve.{u} zeroArityProperty).ι p
    (𝟙 FinitePointed.nerve.{u})
  let sq0 : CommSq (f ≫ (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p).ι ≫ r)
      (SSet.boundary (n + 1)).ι (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.from Δ[n + 1]) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : HasLiftingProperty (SSet.boundary (n + 1)).ι (stdSimplex.isTerminalObj₀.from _) :=
    (trivialKanFibrations_eq_rlp_monomorphisms.le _ htriv) _ inferInstance
  let g := sq0.lift
  have sq : CommSq (f ≫ (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p).ι)
      (SSet.boundary (n + 1)).ι r g :=
    ⟨by rw [Category.assoc]; exact sq0.fac_left.symm⟩
  have hFirst : boundaryFamilyFirstVertex n
      (sectionSpaceParameterFamily p (𝟙 FinitePointed.nerve.{u})
        (f ≫ (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p).ι)) = F := by
    rw [boundaryFamilyFirstVertex_eq, ← strictSectionVertexEquiv_parameter]
    have hval : (f ≫ (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p).ι).app (op ⦋0⦌)
        (boundaryFirstVertex n) = A.1 := congrArg Subtype.val hf
    rw [hval]
    exact strictSectionVertexEquiv_eq_overMappingSpaceVertexEquiv p (𝟙 FinitePointed.nerve.{u}) A.1
  obtain ⟨l⟩ := (hasLift_sectionSpaceRestriction zeroArityProperty n p (𝟙 FinitePointed.nerve.{u})
    hcat sq (hFirst.symm ▸ hKan)).exists_lift
  obtain ⟨l', hl', -, -⟩ := HigherToposTheory.exists_fullSubcategoryBoundaryLift_of_ambient r
    (operadMapProperty (𝟙 FinitePointed.nerve.{u}) p) f l.l l.fac_left l.fac_right
  exact ⟨l', hl'⟩

end InitialAndExistence

/-! ### Unit maps and main theorem -/

section UnitMaps

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}

private theorem firstOuterHornInitialEdge_zero :
    LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁.{u} := by
  rw [← cancel_mono (horn 2 0).ι]
  refine (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι 0).trans ?_
  rw [horn₂₀.ι₀₁, horn.ι_ι]
  exact congrArg stdSimplex.map (by decide)

omit [X.Quasicategory] in
private theorem exists_triangle_of_isCocartesianEdge {g : (Δ[1] : SSet.{u}) ⟶ X}
    (hg : IsCocartesianEdge p g) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hfg : stdSimplex.δ 1 ≫ g = stdSimplex.δ 1 ≫ f)
    (c : (Δ[2] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
    (hc₂ : stdSimplex.δ 2 ≫ c = g ≫ p) (hc₁ : stdSimplex.δ 1 ≫ c = f ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ 2 ≫ σ = g ∧ stdSimplex.δ 1 ≫ σ = f ∧ σ ≫ p = c := by
  let H := horn₂₀.isPushout.{u}
  let d := H.desc g f hfg
  have hd₂ : horn₂₀.ι₀₁ ≫ d = g := H.inl_desc _ _ _
  have hd₁ : horn₂₀.ι₀₂ ≫ d = f := H.inr_desc _ _ _
  have sq : CommSq d (horn 2 0).ι p c := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, hd₂, ← Category.assoc, horn.ι_ι, hc₂]
    · rw [← Category.assoc, hd₁, ← Category.assoc, horn.ι_ι, hc₁]⟩
  obtain ⟨l⟩ := ((HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn p g).1 hg 0 sq
    (by rw [firstOuterHornInitialEdge_zero]; exact hd₂)).exists_lift
  have hl : (horn 2 (0 : Fin 3)).ι ≫ l.l = d := l.fac_left
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, hl]
    exact hd₂
  · rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, hl]
    exact hd₁

omit [X.Quasicategory] in
/-- Every section `A` of a coCartesian fibration `p : X ⟶ N(Fin∗)` admits a unit map in the
underlying ∞-category `X_{⟨1⟩}`. -/
public theorem exists_isUnitMap (hp : IsCocartesianFibration p)
    {A : FinitePointed.nerve.{u} ⟶ X} (hA : A ≫ p = 𝟙 FinitePointed.nerve.{u}) :
    ∃ u : (Δ[1] : SSet.{u}) ⟶ nerveFiber p (FinitePointed.obj 1), IsUnitMap p A u := by
  let x₀ : X _⦋0⦌ := A.app (op ⦋0⦌) (fpVertex (FinitePointed.obj 0))
  have hx₀ : p.app (op ⦋0⦌) x₀ = ComposableArrows.mk₀ (FinitePointed.obj 0) :=
    ConcreteCategory.congr_hom (congr_app hA (op ⦋0⦌)) (fpVertex (FinitePointed.obj 0))
  obtain ⟨y, e, he, hc⟩ := exists_isCocartesianLift_of_isCocartesianFibration hp zeroToOne hx₀
  have hfg : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      stdSimplex.δ (1 : Fin 2) ≫ nerveEdge zeroToOne ≫ A := by
    rw [e.δ_one_yonedaEquiv_symm, ← Category.assoc, nerveEdge_δ_one, SSet.const_comp,
      SSet.yonedaEquiv_symm_zero]
  have hc₂ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ nerveEdge zeroToOne =
      SSet.yonedaEquiv.symm e.edge ≫ p := by
    rw [← Category.assoc,
      show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by
        change stdSimplex.map _ ≫ stdSimplex.map _ = _
        rw [← CategoryTheory.Functor.map_comp,
          show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ by
            ext i; fin_cases i <;> rfl,
          CategoryTheory.Functor.map_id],
      Category.id_comp, (symm_edge_comp_eq_nerveEdge_iff e zeroToOne).2 he]
  have hc₁ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ nerveEdge zeroToOne =
      (nerveEdge zeroToOne ≫ A) ≫ p := by
    rw [← Category.assoc,
      show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by
        change stdSimplex.map _ ≫ stdSimplex.map _ = _
        rw [← CategoryTheory.Functor.map_comp,
          show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ by
            ext i; fin_cases i <;> rfl,
          CategoryTheory.Functor.map_id],
      Category.id_comp, Category.assoc, hA, Category.comp_id]
  obtain ⟨σ, hσ₂, hσ₁, hσp⟩ := exists_triangle_of_isCocartesianEdge hc (nerveEdge zeroToOne ≫ A)
    hfg (stdSimplex.σ 1 ≫ nerveEdge zeroToOne) hc₂ hc₁
  have hfib : (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ p =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.const (fpVertex (FinitePointed.obj 1)) := by
    rw [Category.assoc, hσp, ← Category.assoc,
      show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) by
        change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        ext i; fin_cases i <;> rfl,
      Category.assoc, nerveEdge_δ_zero]
    congr 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let u : (Δ[1] : SSet.{u}) ⟶ nerveFiber p (FinitePointed.obj 1) :=
    pullback.lift (stdSimplex.δ 0 ≫ σ) (stdSimplex.isTerminalObj₀.from Δ[1]) hfib
  refine ⟨u, σ, hσ₂.symm ▸ hc, hσ₁, (pullback.lift_fst _ _ _).symm, hσp⟩

/-- A unit map `u` for `A` is an equivalence in `X_{⟨1⟩}` if and only if `A(β₀)` is
`p`-coCartesian. -/
public theorem isEquivalenceEdge_iff_isCocartesianEdge_of_isUnitMap
    {A : FinitePointed.nerve.{u} ⟶ X}
    {u : (Δ[1] : SSet.{u}) ⟶ nerveFiber p (FinitePointed.obj 1)} (hu : IsUnitMap p A u) :
    IsEquivalenceEdge u ↔ IsCocartesianEdge p (nerveEdge zeroToOne ≫ A) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  obtain ⟨σ, hc₂, hσ₁, hσ₀, -⟩ := hu
  let t := SSet.yonedaEquiv σ
  let e₂ : Edge (X.δ 1 (X.δ 2 t)) (X.δ 0 (X.δ 2 t)) := Edge.mk' (X.δ 2 t)
  let e₀ : Edge (X.δ 0 (X.δ 2 t)) (X.δ 0 (X.δ 1 t)) :=
    Edge.mk (X.δ 0 t)
      (X.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) t).symm
      (X.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) t).symm
  let e₁ : Edge (X.δ 1 (X.δ 2 t)) (X.δ 0 (X.δ 1 t)) :=
    Edge.mk (X.δ 1 t)
      (X.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) t).symm rfl
  let τ : Edge.CompStruct e₂ e₀ e₁ := Edge.CompStruct.mk t rfl rfl rfl
  have he₂ : SSet.yonedaEquiv.symm e₂.edge = stdSimplex.δ 2 ≫ σ := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
    rfl
  have he₀ : SSet.yonedaEquiv.symm e₀.edge = u ≫ nerveFiberι p (FinitePointed.obj 1) := by
    rw [← hσ₀]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
    rfl
  have he₁ : SSet.yonedaEquiv.symm e₁.edge = nerveEdge zeroToOne ≫ A := by
    rw [← hσ₁]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
    rfl
  have hcancel : IsCocartesianEdge p (u ≫ nerveFiberι p (FinitePointed.obj 1)) ↔
      IsCocartesianEdge p (nerveEdge zeroToOne ≫ A) := by
    rw [← he₀, ← he₁]
    exact isCocartesianEdge_iff_of_compStruct τ (he₂.symm ▸ hc₂)
  rw [← hcancel]
  let k := Edge.mk' (SSet.yonedaEquiv u)
  have hk_eq : SSet.yonedaEquiv.symm k.edge = u := Equiv.symm_apply_apply _ _
  have hkj : SSet.yonedaEquiv.symm ((nerveFiberι p (FinitePointed.obj 1)).app (op ⦋1⦌) k.edge) =
      u ≫ nerveFiberι p (FinitePointed.obj 1) := by
    rw [← SSet.yonedaEquiv_symm_comp, hk_eq]
  constructor
  · intro heq
    have hiso : IsIso (homMk k) := (isEquivalenceEdge_edge_iff k).1 (hk_eq.symm ▸ heq)
    have hiso' : IsIso (homMk (k.map (nerveFiberι p (FinitePointed.obj 1)))) := by
      rw [← mapHomotopyCategory_map_homMk]
      exact Functor.map_isIso _ _
    have hc := isCocartesianEdge_of_isIso_homMk p (k.map (nerveFiberι p (FinitePointed.obj 1)))
    rwa [show SSet.yonedaEquiv.symm (k.map (nerveFiberι p (FinitePointed.obj 1))).edge =
      u ≫ nerveFiberι p (FinitePointed.obj 1) from hkj] at hc
  · intro hc
    have hinv := nonempty_invStruct_of_nerveFiber_edge (p := p) k (hkj.symm ▸ hc)
    have hiso : IsIso (homMk k) :=
      (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 hinv
    exact hk_eq ▸ (isEquivalenceEdge_edge_iff k).2 hiso

/-- Higher Algebra, Corollary 3.2.1.9. Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category.
Then `CAlg = algebraSubcomplex (𝟙 N(Fin∗)) p` admits an initial object. Moreover, for every
`A ∈ CAlg`, a unit map `u : Δ[1] ⟶ X_{⟨1⟩}` exists, and for every such `u`, `A` is initial in
`CAlg` if and only if `u` is an equivalence in `X_{⟨1⟩}`. -/
public theorem commutativeAlgebraInitial (hp : IsCocartesianFibration p)
    (hOp : IsInfinityOperad p) :
    let CAlg := algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p
    let mapOver (F : (overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)) _⦋0⦌) :
        FinitePointed.nerve.{u} ⟶ X :=
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) F).left
    (∃ A : (CAlg : SSet.{u}) _⦋0⦌, IsInitial (CAlg : SSet.{u}) A) ∧
    ∀ A : (CAlg : SSet.{u}) _⦋0⦌,
      (∃ u : (Δ[1] : SSet.{u}) ⟶ nerveFiber p (FinitePointed.obj 1), IsUnitMap p (mapOver A.1) u) ∧
      ∀ u : (Δ[1] : SSet.{u}) ⟶ nerveFiber p (FinitePointed.obj 1), IsUnitMap p (mapOver A.1) u →
        (IsInitial (CAlg : SSet.{u}) A ↔ IsEquivalenceEdge u) := by
  intro CAlg mapOver
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  obtain ⟨A₀, hA₀⟩ := exists_trivial_commutativeAlgebra hp hOp
  have hA₀_β : IsCocartesianEdge p (nerveEdge zeroToOne ≫ mapOver A₀.1) := by
    rw [← zeroTo_obj_one]
    exact hA₀ (FinitePointed.obj 1)
  have hA₀_init : IsInitial (CAlg : SSet.{u}) A₀ :=
    isInitial_algebraSubcomplex_of_isCocartesianEdge_zeroToOne hp hOp A₀ hA₀_β
  refine ⟨⟨A₀, hA₀_init⟩, fun A ↦ ⟨exists_isUnitMap hp (mem_algebraSubcomplex_zero.1 A.2).1,
    fun u hu ↦ ?_⟩⟩
  rw [isEquivalenceEdge_iff_isCocartesianEdge_of_isUnitMap hu]
  refine ⟨fun hA_init ↦ ?_, isInitial_algebraSubcomplex_of_isCocartesianEdge_zeroToOne hp hOp A⟩
  obtain ⟨iA⟩ := ((HigherToposTheory.SimplicialMap.isHInitial_iff_isInitial A).2
    hA_init).isInitial_homotopyCategory
  obtain ⟨iA₀⟩ := ((HigherToposTheory.SimplicialMap.isHInitial_iff_isInitial A₀).2
    hA₀_init).isInitial_homotopyCategory
  have e : HomotopyCategory.mk A₀.1 ≅ HomotopyCategory.mk A.1 :=
    (SSet.mapHomotopyCategory CAlg.ι).mapIso (iA₀.uniqueUpToIso iA)
  let : (Over.mk p).left.Quasicategory := ‹X.Quasicategory›
  obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso e
  exact (isCocartesianEdge_comp_iff_of_homotopy (q := p) H hH (nerveEdge zeroToOne)).1 hA₀_β

end UnitMaps

end HigherAlgebra.Operad
