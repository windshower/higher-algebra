module

public import HigherAlgebra.Topology.LittleCubesWreathOvercategory.OpenCoverBorel
import HigherToposTheory.Chapter1.FiniteSimplicialApproximation
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import HigherToposTheory.Chapter1.LabeledResolutionApproximation
import HigherToposTheory.Chapter1.PosetRealizationGeometry
import HigherToposTheory.Chapter1.RealizedCubicalGrid
import HigherToposTheory.Chapter1.RealizedIntervalGrid
import HigherToposTheory.Chapter1.RealizedPrism
import HigherToposTheory.Chapter1.RealizedStandardProducts
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.SingularEvaluationComparison
import HigherToposTheory.Chapter1.SingularEvaluationCounit
import HigherToposTheory.Chapter1.WeakHomotopyEquivalences

/-!
# Small simplices weak homotopy equivalence

For any topological space `X` and open cover `χ : P → TopologicalSpace.Opens X`, the inclusion
`smallSimplices χ ↪ TopCat.toSSet.obj (TopCat.of X)` is a weak homotopy equivalence of simplicial
sets (`simplicialGeometricWeakEquivalences_smallSimplices_ι`).

Combined with `simplicialGeometricWeakEquivalences_openCoverBorelToSmall`, any monotone open cover
with weakly contractible simplex-cover nerves induces a weak homotopy equivalence from its Borel
diagonal `openCoverBorel` to `TopCat.toSSet.obj (TopCat.of X)`.
-/

@[expose] public section

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.RealizedGrid
open HigherToposTheory.RealizedPrism
open HigherToposTheory.PosetRealizationGeometry
open HigherToposTheory.FiniteSimplicialApproximation.StarRealization
open HigherToposTheory.FiniteSimplicialApproximation.FaceComparison
open HigherToposTheory.FiniteSimplicialApproximation.Mesh
open scoped Simplicial unitInterval

universe u

namespace HigherAlgebra.Topology

noncomputable section

private lemma stdSimplex_sum_weights {ι : Type*} [Fintype ι] (w : Convexity.StdSimplex ℝ ι) :
    ∑ i : ι, w.weights i = 1 := by
  simp

/-! ### Basic evaluation and lifting lemmas for `smallSimplices` -/

private def smallEval {X : Type u} [TopologicalSpace X] {P : Type u}
    (χ : P → TopologicalSpace.Opens X) :
    C((SSet.toTop.obj (smallSimplices χ : SSet.{u}) : Type u), X) :=
  (sSetTopAdj.counit.app (TopCat.of X)).hom.comp
    (SSet.toTop.map (smallSimplices χ).ι).hom

private lemma smallEval_realizedVertex {X : Type u} [TopologicalSpace X] {P : Type u}
    (χ : P → TopologicalSpace.Opens X) (v : (smallSimplices χ : SSet.{u}) _⦋0⦌) :
    smallEval χ (realizedVertex v) =
      TopCat.toSSetObj₀Equiv ((smallSimplices χ).ι.app (op ⦋0⦌) v) := by
  change (sSetTopAdj.counit.app (TopCat.of X))
      ((SSet.toTop.map (smallSimplices χ).ι) (realizedVertex v)) = _
  rw [realizedVertex_naturality, singularEvaluationCounit_realizedVertex]

private lemma smallSimplices_vertex_inj {X : Type u} [TopologicalSpace X] {P : Type u}
    (χ : P → TopologicalSpace.Opens X) {u v : (smallSimplices χ : SSet.{u}) _⦋0⦌}
    (h : smallEval χ (realizedVertex u) = smallEval χ (realizedVertex v)) :
    u = v := by
  rw [smallEval_realizedVertex, smallEval_realizedVertex] at h
  have h1 := TopCat.toSSetObj₀Equiv.injective h
  exact Subtype.ext h1

private lemma smallEval_comp_map {X : Type u} [TopologicalSpace X] {P : Type u}
    (χ : P → TopologicalSpace.Opens X) {K : SSet.{u}} (a : K ⟶ (smallSimplices χ : SSet.{u})) :
    (smallEval χ).comp (SSet.toTop.map a).hom =
      ((sSetTopAdj.homEquiv K (TopCat.of X)).symm (a ≫ (smallSimplices χ).ι)).hom := by
  ext z
  change (sSetTopAdj.counit.app (TopCat.of X))
      ((SSet.toTop.map (smallSimplices χ).ι) ((SSet.toTop.map a) z)) =
    ((sSetTopAdj.homEquiv K (TopCat.of X)).symm (a ≫ (smallSimplices χ).ι)) z
  rw [Adjunction.homEquiv_symm_apply]
  change ((SSet.toTop.map a ≫ SSet.toTop.map (smallSimplices χ).ι) ≫
      sSetTopAdj.counit.app (TopCat.of X)) z = _
  rw [← Functor.map_comp]

private lemma liftToSmallSimplices {X : Type u} [TopologicalSpace X] {P : Type u}
    (χ : P → TopologicalSpace.Opens X) {K : SSet.{u}}
    (f : C((SSet.toTop.obj K : Type u), X))
    (hsmall : ∀ (m : ℕ) (s : K _⦋m⦌),
      ∃ p : P, ∀ w : Convexity.StdSimplex ℝ (Fin (m + 1)), f (realizationPoint s w) ∈ χ p) :
    ∃ a : K ⟶ (smallSimplices χ : SSet.{u}),
      a ≫ (smallSimplices χ).ι = sSetTopAdj.homEquiv K (TopCat.of X) (TopCat.ofHom f) ∧
      ∀ z : (SSet.toTop.obj K : Type u), smallEval χ ((SSet.toTop.map a) z) = f z := by
  let g : K ⟶ TopCat.toSSet.obj (TopCat.of X) :=
    sSetTopAdj.homEquiv K (TopCat.of X) (TopCat.ofHom f)
  have hmem : ∀ (n : SimplexCategoryᵒᵖ) (s : K.obj n),
      g.app n s ∈ (smallSimplices χ).obj n := by
    intro ⟨⟨m⟩⟩ s
    obtain ⟨p, hp⟩ := hsmall m s
    refine ⟨p, ?_⟩
    rintro _ ⟨w, rfl⟩
    have hw := realizationPoint_homEquiv_apply (TopCat.ofHom f) s w.down
    change (g.app (op ⦋m⦌) s).down.hom w ∈ (χ p : Set X)
    simpa [g] using hw ▸ hp w.down
  let a : K ⟶ (smallSimplices χ : SSet.{u}) :=
    (smallSimplices χ).lift g (by
      rintro n _ ⟨s, rfl⟩
      exact hmem n s)
  have hι : a ≫ (smallSimplices χ).ι = g := (smallSimplices χ).lift_ι _ _
  refine ⟨a, hι, ?_⟩
  intro z
  have hcomp := smallEval_comp_map χ a
  rw [hι] at hcomp
  have hz := congrArg (fun φ : C((SSet.toTop.obj K : Type u), X) ↦ φ z) hcomp
  simpa [g] using hz

private lemma smallSimplices_hom_ext {X : Type u} [TopologicalSpace X] {P : Type u}
    (χ : P → TopologicalSpace.Opens X) {K : SSet.{u}}
    {a b : K ⟶ (smallSimplices χ : SSet.{u})}
    (h : ∀ z : (SSet.toTop.obj K : Type u),
      smallEval χ ((SSet.toTop.map a) z) = smallEval χ ((SSet.toTop.map b) z)) :
    a = b := by
  have hι : a ≫ (smallSimplices χ).ι = b ≫ (smallSimplices χ).ι := by
    apply (sSetTopAdj.homEquiv K (TopCat.of X)).symm.injective
    ext z
    have h1 := congrArg (fun φ : C(_, X) ↦ φ z) (smallEval_comp_map χ a)
    have h2 := congrArg (fun φ : C(_, X) ↦ φ z) (smallEval_comp_map χ b)
    exact h1.symm.trans ((h z).trans h2)
  exact (cancel_mono (smallSimplices χ).ι).1 hι

private lemma smallSimplices_eq_const_of_eval {X : Type u} [TopologicalSpace X] {P : Type u}
    (χ : P → TopologicalSpace.Opens X) {K : SSet.{u}}
    (a : K ⟶ (smallSimplices χ : SSet.{u})) (v : (smallSimplices χ : SSet.{u}) _⦋0⦌)
    (h : ∀ z : (SSet.toTop.obj K : Type u),
      smallEval χ ((SSet.toTop.map a) z) = smallEval χ (realizedVertex v)) :
    a = SSet.const v := by
  apply smallSimplices_hom_ext χ
  intro z
  rw [h z, toTop_const_apply]

private lemma exists_path_to_realizedVertex {K : SSet.{u}} (z : (SSet.toTop.obj K : Type u)) :
    ∃ (v : K _⦋0⦌), Nonempty (Path z (realizedVertex v)) := by
  obtain ⟨v, hv⟩ := SSet.π₀.mk_surjective ((realizationComponentEquiv K).symm (ZerothHomotopy.mk z))
  have hmk : ZerothHomotopy.mk (realizedVertex v) = ZerothHomotopy.mk z := by
    rw [← realizationComponentEquiv_mk, hv, Equiv.apply_symm_apply]
  have hj : Joined (realizedVertex v) z := Quotient.exact hmk
  exact ⟨v, ⟨hj.somePath.symm⟩⟩

/-! ### Mesh bounds for `intervalGrid` and `cubicalGrid` -/

private lemma intervalCoordinate_realizationPoint_dist {n m : ℕ}
    (x : (intervalGrid.{u} n) _⦋m⦌) (w : Convexity.StdSimplex ℝ (Fin (m + 1))) :
    dist (intervalHomeomorph n (realizationPoint x w))
      (nodeCoordinate (intervalSimplexNode x 0)) ≤ 1 / (width n : ℝ) := by
  rw [intervalHomeomorph_apply, Subtype.dist_eq, Real.dist_eq,
    intervalCoordinate_realizationPoint_average]
  have hsum : (nodeCoordinate (intervalSimplexNode x 0) : ℝ) =
      ∑ j : Fin (m + 1), w.weights j * (nodeCoordinate (intervalSimplexNode x 0) : ℝ) := by
    rw [← Finset.sum_mul, stdSimplex_sum_weights w, one_mul]
  rw [hsum, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin (m + 1), (w.weights j * (nodeCoordinate (intervalSimplexNode x j) : ℝ) -
          w.weights j * (nodeCoordinate (intervalSimplexNode x 0) : ℝ))|
      ≤ ∑ j : Fin (m + 1), |w.weights j * (nodeCoordinate (intervalSimplexNode x j) : ℝ) -
          w.weights j * (nodeCoordinate (intervalSimplexNode x 0) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (m + 1), w.weights j * (1 / (width n : ℝ)) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub, abs_mul, abs_of_nonneg (w.nonneg j)]
        apply mul_le_mul_of_nonneg_left _ (w.nonneg j)
        rw [nodeCoordinate_coe, nodeCoordinate_coe, ← sub_div, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < (width n : ℝ))]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hcl := intervalSimplexNode_indices_close x j 0
        rw [abs_le]
        constructor <;> linarith [show ((intervalSimplexNode x j).index.val : ℝ) ≤
            ((intervalSimplexNode x 0).index.val : ℝ) + 1 by exact_mod_cast hcl.1,
          show ((intervalSimplexNode x 0).index.val : ℝ) ≤
            ((intervalSimplexNode x j).index.val : ℝ) + 1 by exact_mod_cast hcl.2]
    _ = 1 / (width n : ℝ) := by
        rw [← Finset.sum_mul, stdSimplex_sum_weights w, one_mul]

private lemma cubicalHomeomorph_realizationPoint_dist {n d m : ℕ}
    (x : (cubicalGrid.{u} n d) _⦋m⦌) (w : Convexity.StdSimplex ℝ (Fin (m + 1))) :
    dist (cubicalHomeomorph n d (realizationPoint x w))
      (fun i : Fin d ↦ nodeCoordinate (intervalSimplexNode ((gridProjection n d i).app (op ⦋m⦌) x) 0)) ≤
      1 / (width n : ℝ) := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [cubicalHomeomorph_apply, realizationPoint_naturality, ← intervalHomeomorph_apply]
  exact intervalCoordinate_realizationPoint_dist ((gridProjection n d i).app (op ⦋m⦌) x) w

private lemma exists_width_inv_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 1 / (width n : ℝ) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨n, ?_⟩
  have hpos : (0 : ℝ) < (width n : ℝ) := by positivity
  rw [div_lt_iff₀ hpos]
  have hw : (n : ℝ) < (width n : ℝ) := by
    have : n < width n := by unfold width; omega
    exact_mod_cast this
  have h1 : 1 < δ * (n : ℝ) := by
    have := (div_lt_iff₀ hδ).1 hn
    linarith
  nlinarith

/-! ### Part 1: `π₀` bijectivity -/

private lemma realizedNode_eq_realizedVertex {m : ℕ} (a : IntervalNode m) :
    realizedNode.{u} a = realizedVertex (nodeVertex.{u} a) := by
  have h1 := realization_const_nodeVertex (A := (Δ[0] : SSet.{u})) a
    (realizedVertex (stdSimplex.obj₀Equiv.symm 0))
  have h2 := toTop_const_apply (X := (Δ[0] : SSet.{u})) (nodeVertex.{u} a)
    (realizedVertex (stdSimplex.obj₀Equiv.symm 0))
  exact h1.symm.trans h2

private lemma zerothHomotopyMap_smallEval_bijective {X : Type u} [TopologicalSpace X] {P : Type u}
    (χ : P → TopologicalSpace.Opens X) (hcov : ∀ x : X, ∃ p : P, x ∈ χ p) :
    Function.Bijective (zerothHomotopyMap (smallEval χ)) := by
  constructor
  · intro a b hab
    refine Quotient.inductionOn₂' a b (fun z₁ z₂ hab ↦ ?_) hab
    obtain ⟨v₁, ⟨p₁⟩⟩ := exists_path_to_realizedVertex z₁
    obtain ⟨v₂, ⟨p₂⟩⟩ := exists_path_to_realizedVertex z₂
    have hq₁ : ZerothHomotopy.mk z₁ = ZerothHomotopy.mk (realizedVertex v₁) :=
      Quotient.sound ⟨p₁⟩
    have hq₂ : ZerothHomotopy.mk z₂ = ZerothHomotopy.mk (realizedVertex v₂) :=
      Quotient.sound ⟨p₂⟩
    change zerothHomotopyMap (smallEval χ) (ZerothHomotopy.mk z₁) =
      zerothHomotopyMap (smallEval χ) (ZerothHomotopy.mk z₂) at hab
    change ZerothHomotopy.mk z₁ = ZerothHomotopy.mk z₂
    rw [hq₁, hq₂] at hab ⊢
    rw [zerothHomotopyMap_mk, zerothHomotopyMap_mk] at hab
    have hj : Joined (smallEval χ (realizedVertex v₁)) (smallEval χ (realizedVertex v₂)) :=
      Quotient.exact hab
    obtain ⟨γ⟩ := hj
    have hcover : (Set.univ : Set I) ⊆ ⋃ p : P, γ ⁻¹' (χ p : Set X) := by
      intro t _
      obtain ⟨p, hp⟩ := hcov (γ t)
      exact Set.mem_iUnion.2 ⟨p, hp⟩
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
      (fun p ↦ (χ p).isOpen.preimage γ.continuous) hcover
    obtain ⟨m, hm⟩ := exists_width_inv_lt hδ
    let f : C((SSet.toTop.obj (intervalGrid.{u} m) : Type u), X) :=
      γ.toContinuousMap.comp ⟨intervalHomeomorph m, (intervalHomeomorph m).continuous⟩
    obtain ⟨g, _, hgeval⟩ := liftToSmallSimplices χ f fun k s ↦ by
      let c : I := nodeCoordinate (intervalSimplexNode s 0)
      obtain ⟨p, hp⟩ := hleb c (Set.mem_univ c)
      refine ⟨p, fun w ↦ ?_⟩
      have hdist : dist (intervalHomeomorph m (realizationPoint s w)) c < δ :=
        lt_of_le_of_lt (intervalCoordinate_realizationPoint_dist s w) hm
      exact hp (Metric.mem_ball.2 hdist)
    have hstart : (SSet.toTop.map g) (realizedNode { index := 0 }) = realizedVertex v₁ := by
      rw [realizedNode_eq_realizedVertex, realizedVertex_naturality]
      congr 1
      apply smallSimplices_vertex_inj χ
      rw [← realizedVertex_naturality, ← realizedNode_eq_realizedVertex, hgeval]
      change γ ((intervalHomeomorph m) (realizedNode { index := 0 })) = _
      rw [intervalHomeomorph_first]
      exact γ.source
    have hend : (SSet.toTop.map g) (realizedNode { index := Fin.last (width m) }) =
        realizedVertex v₂ := by
      rw [realizedNode_eq_realizedVertex, realizedVertex_naturality]
      congr 1
      apply smallSimplices_vertex_inj χ
      rw [← realizedVertex_naturality, ← realizedNode_eq_realizedVertex, hgeval]
      change γ ((intervalHomeomorph m) (realizedNode { index := Fin.last (width m) })) = _
      rw [intervalHomeomorph_last]
      exact γ.target
    refine Quotient.sound ⟨{
      toFun := fun t ↦ (SSet.toTop.map g) ((intervalHomeomorph m).symm t)
      continuous_toFun := (SSet.toTop.map g).hom.continuous.comp (intervalHomeomorph m).symm.continuous
      source' := by
        rw [← intervalHomeomorph_first m, Homeomorph.symm_apply_apply]
        exact hstart
      target' := by
        rw [← intervalHomeomorph_last m, Homeomorph.symm_apply_apply]
        exact hend }⟩
  · intro y
    refine Quotient.inductionOn' y fun x ↦ ?_
    obtain ⟨p, hp⟩ := hcov x
    let v₀ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm x
    have hv₀ : v₀ ∈ (smallSimplices χ).obj (op ⦋0⦌) := by
      refine ⟨p, ?_⟩
      rintro _ ⟨w, rfl⟩
      exact hp
    have hv₀_eq : (smallSimplices χ).ι.app (op ⦋0⦌) ⟨v₀, hv₀⟩ = v₀ := rfl
    refine ⟨ZerothHomotopy.mk (realizedVertex ⟨v₀, hv₀⟩), ?_⟩
    rw [zerothHomotopyMap_mk, smallEval_realizedVertex, hv₀_eq]
    exact congrArg ZerothHomotopy.mk
      (Equiv.apply_symm_apply (TopCat.toSSetObj₀Equiv (X := TopCat.of X)) x)

/-! ### Part 2: `π_{n+1}` surjectivity -/

private lemma homotopyGroupMap_smallEval_surjective {X : Type u} [TopologicalSpace X] {P : Type u}
    (χ : P → TopologicalSpace.Opens X) (hcov : ∀ x : X, ∃ p : P, x ∈ χ p)
    (z : (SSet.toTop.obj (smallSimplices χ : SSet.{u}) : Type u)) (n : ℕ) :
    Function.Surjective (homotopyGroupMap (smallEval χ) z n) := by
  obtain ⟨v, ⟨γ⟩⟩ := exists_path_to_realizedVertex z
  refine (homotopyGroupMap_surjective_iff_of_path (smallEval χ) γ n).2 ?_
  intro α
  obtain ⟨f, rfl⟩ := Quot.exists_rep α
  have hcover : (Set.univ : Set (Fin (n + 1) → I)) ⊆ ⋃ p : P, f.1 ⁻¹' (χ p : Set X) := by
    intro y _
    obtain ⟨p, hp⟩ := hcov (f.1 y)
    exact Set.mem_iUnion.2 ⟨p, hp⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun p ↦ (χ p).isOpen.preimage f.1.continuous) hcover
  obtain ⟨m, hm⟩ := exists_width_inv_lt hδ
  let fc : C((SSet.toTop.obj (cubicalGrid.{u} m (n + 1)) : Type u), X) :=
    f.1.comp ⟨cubicalHomeomorph m (n + 1), (cubicalHomeomorph m (n + 1)).continuous⟩
  obtain ⟨a, _, haeval⟩ := liftToSmallSimplices χ fc fun k s ↦ by
    let c : Fin (n + 1) → I :=
      fun i ↦ nodeCoordinate (intervalSimplexNode ((gridProjection m (n + 1) i).app (op ⦋k⦌) s) 0)
    obtain ⟨p, hp⟩ := hleb c (Set.mem_univ c)
    refine ⟨p, fun w ↦ ?_⟩
    have hdist : dist (cubicalHomeomorph m (n + 1) (realizationPoint s w)) c < δ :=
      lt_of_le_of_lt (cubicalHomeomorph_realizationPoint_dist s w) hm
    exact hp (Metric.mem_ball.2 hdist)
  have hbdry : (gridBoundary m (n + 1)).ι ≫ a = SSet.const v := by
    apply smallSimplices_eq_const_of_eval χ
    intro w
    rw [Functor.map_comp]
    change smallEval χ ((SSet.toTop.map a) ((SSet.toTop.map (gridBoundary m (n + 1)).ι) w)) = _
    rw [haeval]
    have hmem : (SSet.toTop.map (gridBoundary m (n + 1)).ι) w ∈
        Set.range (SSet.toTop.map (gridBoundary m (n + 1)).ι) := ⟨w, rfl⟩
    rw [range_realization_gridBoundary] at hmem
    exact f.property _ hmem
  let g : GenLoop (Fin (n + 1)) (SSet.toTop.obj (smallSimplices χ : SSet.{u}) : Type u)
      (realizedVertex v) :=
    ⟨(SSet.toTop.map a).hom.comp
        ⟨(cubicalHomeomorph m (n + 1)).symm, (cubicalHomeomorph m (n + 1)).symm.continuous⟩, by
      intro y hy
      have hpre : (cubicalHomeomorph m (n + 1)).symm y ∈
          (cubicalHomeomorph m (n + 1)) ⁻¹' Cube.boundary (Fin (n + 1)) := by
        simpa using hy
      rw [← range_realization_gridBoundary] at hpre
      obtain ⟨w, hw⟩ := hpre
      change (SSet.toTop.map a) ((cubicalHomeomorph m (n + 1)).symm y) = realizedVertex v
      rw [← hw]
      have hcomp := congrArg (fun φ ↦ (SSet.toTop.map φ) w) hbdry
      rw [Functor.map_comp, toTop_const_apply] at hcomp
      exact hcomp⟩
  refine ⟨⟦g⟧, ?_⟩
  apply congrArg Quotient.mk''
  ext y
  change smallEval χ ((SSet.toTop.map a) ((cubicalHomeomorph m (n + 1)).symm y)) = f.1 y
  rw [haeval]
  simp [fc]

/-! ### Part 3: `π_{n+1}` injectivity via iterated barycentric subdivision -/

@[instance_reducible]
private def intervalNodeFintype (n : ℕ) : Fintype (IntervalNode n) :=
  Fintype.ofEquiv (Fin (width n + 1))
    ⟨fun i ↦ ⟨i⟩, fun a ↦ a.index, fun _ ↦ rfl, fun _ ↦ rfl⟩

attribute [local instance] intervalNodeFintype

private structure PosetProd (A B : Type u) where
  fst : A
  snd : B

@[instance_reducible]
private def posetProdPartialOrder (A B : Type u) [PartialOrder A] [PartialOrder B] :
    PartialOrder (PosetProd A B) where
  le p q := p.fst ≤ q.fst ∧ p.snd ≤ q.snd
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2⟩
  le_antisymm p q h1 h2 := by
    cases p; cases q
    congr 1
    · exact le_antisymm h1.1 h2.1
    · exact le_antisymm h1.2 h2.2

attribute [local instance] posetProdPartialOrder

@[instance_reducible]
private def posetProdFintype (A B : Type u) [Fintype A] [Fintype B] :
    Fintype (PosetProd A B) :=
  Fintype.ofEquiv (A × B) ⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ (p.fst, p.snd),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

attribute [local instance] posetProdFintype

@[instance_reducible]
private def posetProdDecidableEq (A B : Type u) [DecidableEq A] [DecidableEq B] :
    DecidableEq (PosetProd A B) :=
  fun p q ↦ decidable_of_iff (p.fst = q.fst ∧ p.snd = q.snd)
    ⟨fun ⟨h1, h2⟩ ↦ by cases p; cases q; cases h1; cases h2; rfl,
     fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩

attribute [local instance] posetProdDecidableEq

private def posetProdFst {A B : Type u} [PartialOrder A] [PartialOrder B] :
    PosetProd A B →o A :=
  ⟨PosetProd.fst, fun _ _ h ↦ h.1⟩

private def posetProdSnd {A B : Type u} [PartialOrder A] [PartialOrder B] :
    PosetProd A B →o B :=
  ⟨PosetProd.snd, fun _ _ h ↦ h.2⟩

private def cubicalPoset (n : ℕ) (d : ℕ) : Type u :=
  Nat.rec PUnit.{u + 1} (fun _ ih ↦ PosetProd (ULift.{u} (IntervalNode n)) ih) d

@[instance_reducible]
private def cubicalPosetPartialOrder (n : ℕ) (d : ℕ) : PartialOrder (cubicalPoset.{u} n d) :=
  Nat.rec (motive := fun k ↦ PartialOrder (cubicalPoset.{u} n k))
    (inferInstanceAs (PartialOrder PUnit.{u + 1}))
    (fun _ ih ↦ @posetProdPartialOrder _ _ _ ih) d

attribute [local instance] cubicalPosetPartialOrder

@[instance_reducible]
private def cubicalPosetFintype (n : ℕ) (d : ℕ) : Fintype (cubicalPoset.{u} n d) :=
  Nat.rec (motive := fun k ↦ Fintype (cubicalPoset.{u} n k))
    (inferInstanceAs (Fintype PUnit.{u + 1}))
    (fun _ ih ↦ @posetProdFintype _ _ _ ih) d

attribute [local instance] cubicalPosetFintype

@[instance_reducible]
private def cubicalPosetDecidableEq (n : ℕ) (d : ℕ) : DecidableEq (cubicalPoset.{u} n d) :=
  Nat.rec (motive := fun k ↦ DecidableEq (cubicalPoset.{u} n k))
    (inferInstanceAs (DecidableEq PUnit.{u + 1}))
    (fun _ ih ↦ @posetProdDecidableEq _ _ _ ih) d

attribute [local instance] cubicalPosetDecidableEq

private def nerveProdIso (A B : Type u) [PartialOrder A] [PartialOrder B] :
    nerve (PosetProd A B) ≅ nerve A ⊗ nerve B where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun f ↦
        (f.comp posetProdFst.monotone.functor, f.comp posetProdSnd.monotone.functor)
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦
        { obj := fun i ↦ ⟨p.1.obj i, p.2.obj i⟩
          map := fun f ↦ homOfLE ⟨leOfHom (p.1.map f), leOfHom (p.2.map f)⟩ }
      naturality := fun _ _ _ ↦ by ext p; rfl }
  hom_inv_id := by ext n f; rfl
  inv_hom_id := by ext n p <;> rfl

private def nervePUnitIsoStdSimplexZero : nerve PUnit.{u + 1} ≅ (Δ[0] : SSet.{u}) where
  hom :=
    { app := fun n ↦ TypeCat.ofHom fun _ ↦
        stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)
      naturality := fun _ _ _ ↦ by
        ext x
        exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _) }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun _ ↦ (Functor.const _).obj PUnit.unit
      naturality := fun _ _ _ ↦ by ext }
  hom_inv_id := by ext
  inv_hom_id := by ext

private def cubicalGridIsoNerve (n : ℕ) (d : ℕ) :
    nerve (cubicalPoset.{u} n d) ≅ cubicalGrid.{u} n d :=
  Nat.rec (motive := fun k ↦ nerve (cubicalPoset.{u} n k) ≅ cubicalGrid.{u} n k)
    nervePUnitIsoStdSimplexZero
    (fun k ih ↦ nerveProdIso (ULift.{u} (IntervalNode n)) (cubicalPoset.{u} n k) ≪≫
      MonoidalCategory.whiskerLeftIso (intervalGrid.{u} n) ih) d

private def cubicalPosetCoord (n : ℕ) (d : ℕ) :
    Fin d → cubicalPoset.{u} n d →o ULift.{u} (IntervalNode n) :=
  Nat.rec (motive := fun k ↦ Fin k → cubicalPoset.{u} n k →o ULift.{u} (IntervalNode n))
    (fun i ↦ Fin.elim0 i)
    (fun k ih i ↦
      let _ : PartialOrder (cubicalPoset.{u} n k) := cubicalPosetPartialOrder n k
      Fin.cases (posetProdFst (A := ULift.{u} (IntervalNode n)) (B := cubicalPoset.{u} n k))
        (fun j ↦ (ih j).comp (posetProdSnd (A := ULift.{u} (IntervalNode n)) (B := cubicalPoset.{u} n k))) i) d

private lemma cubicalGridIsoNerve_comp_gridProjection (n : ℕ) :
    ∀ (d : ℕ) (i : Fin d),
      (cubicalGridIsoNerve.{u} n d).hom ≫ gridProjection n d i =
        nerveMap (cubicalPosetCoord n d i).monotone.functor := by
  intro d
  induction d with
  | zero => intro i; exact Fin.elim0 i
  | succ d ih =>
      intro i
      refine Fin.cases ?_ ?_ i
      · rw [gridProjection_zero]
        ext m f
        rfl
      · intro j
        change ((nerveProdIso (ULift.{u} (IntervalNode n)) (cubicalPoset.{u} n d)).hom ≫
            ((intervalGrid.{u} n) ◁ (cubicalGridIsoNerve.{u} n d).hom)) ≫
            gridProjection n (d + 1) j.succ = _
        have hsnd : ((intervalGrid.{u} n) ◁ (cubicalGridIsoNerve.{u} n d).hom) ≫
            SemiCartesianMonoidalCategory.snd (intervalGrid.{u} n) (cubicalGrid.{u} n d) =
            SemiCartesianMonoidalCategory.snd (intervalGrid.{u} n) (nerve (cubicalPoset.{u} n d)) ≫
              (cubicalGridIsoNerve.{u} n d).hom := by
          ext m p; rfl
        rw [gridProjection_succ, Category.assoc,
          ← Category.assoc ((intervalGrid.{u} n) ◁ _),
          hsnd, Category.assoc, ih j]
        ext m f
        rfl

private def cubeMap (n d : ℕ) : Coords (cubicalPoset.{u} n d) ≃ₜ (Fin d → I) :=
  (nerveHomeo (P := cubicalPoset.{u} n d)).symm.trans
    ((TopCat.homeoOfIso (SSet.toTop.mapIso (cubicalGridIsoNerve.{u} n d))).trans
      (cubicalHomeomorph n d))

private lemma cubeMap_apply_coe (n d : ℕ) (x : Coords (cubicalPoset.{u} n d)) (i : Fin d) :
    ((cubeMap n d x i : I) : ℝ) =
      ∑ p : cubicalPoset.{u} n d, x.1.weights p *
        (nodeCoordinate (cubicalPosetCoord n d i p).down : ℝ) := by
  let z : (SSet.toTop.obj (nerve (cubicalPoset.{u} n d)) : Type u) := nerveHomeo.symm x
  obtain ⟨m, s, w, hs⟩ := exists_realizationPoint z
  have hx : x = chart s w := by
    have h1 : nerveHomeo z = x := Homeomorph.apply_symm_apply nerveHomeo x
    rw [← hs, nerveHomeo_apply, coordinates_point] at h1
    exact h1.symm
  have hlhs : ((cubeMap n d x i : I) : ℝ) =
      ∑ j : Fin (m + 1), w.weights j *
        (nodeCoordinate (cubicalPosetCoord n d i (s.obj j)).down : ℝ) := by
    change ((cubicalHomeomorph n d ((SSet.toTop.map (cubicalGridIsoNerve n d).hom) z) i : I) : ℝ) = _
    rw [cubicalHomeomorph_apply]
    have hproj : (SSet.toTop.map (gridProjection n d i))
        ((SSet.toTop.map (cubicalGridIsoNerve n d).hom) z) =
        (SSet.toTop.map (nerveMap (cubicalPosetCoord n d i).monotone.functor)) z := by
      have hc := congrArg (fun φ ↦ (SSet.toTop.map φ) z)
        (cubicalGridIsoNerve_comp_gridProjection n d i)
      simpa [Functor.map_comp] using hc
    rw [hproj, ← hs, realizationPoint_naturality, intervalCoordinate_realizationPoint_average]
    rfl
  rw [hlhs, hx]
  symm
  change ∑ p : cubicalPoset.{u} n d,
      (Convexity.StdSimplex.map s.obj w).weights p *
        (nodeCoordinate (cubicalPosetCoord n d i p).down : ℝ) = _
  have hsum : (∑ p : cubicalPoset.{u} n d,
      (Convexity.StdSimplex.map s.obj w).weights p *
        (nodeCoordinate (cubicalPosetCoord n d i p).down : ℝ)) =
      (Convexity.StdSimplex.map s.obj w).weights.sum
        (fun p r ↦ r * (nodeCoordinate (cubicalPosetCoord n d i p).down : ℝ)) := by
    rw [Finsupp.sum_fintype]
    intro p; simp
  rw [hsum]
  change (Finsupp.mapDomain s.obj w.weights).sum
      (fun p r ↦ r * (nodeCoordinate (cubicalPosetCoord n d i p).down : ℝ)) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  rw [Finsupp.sum_fintype]
  intro j; simp

private lemma cubeMap_mem_boundary_of_support_subset {n d : ℕ}
    {x y : Coords (cubicalPoset.{u} n d)} (hsub : y.1.support ⊆ x.1.support)
    (hx : cubeMap n d x ∈ Cube.boundary (Fin d)) :
    cubeMap n d y ∈ Cube.boundary (Fin d) := by
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, ?_⟩
  rcases hi with h0 | h1
  · left
    apply Subtype.ext
    have hx0 : ∑ p : cubicalPoset.{u} n d,
        x.1.weights p * (nodeCoordinate (cubicalPosetCoord n d i p).down : ℝ) = 0 := by
      rw [← cubeMap_apply_coe, h0]; rfl
    have hall0 : ∀ p ∈ x.1.support, (nodeCoordinate (cubicalPosetCoord n d i p).down : ℝ) = 0 := by
      intro p hp
      have hterm : x.1.weights p * (nodeCoordinate (cubicalPosetCoord n d i p).down : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦
          mul_nonneg (x.1.nonneg q) (nodeCoordinate _).2.1)).1 hx0 p (Finset.mem_univ p)
      have hpos : x.1.weights p ≠ 0 := (Finsupp.mem_support_iff).1 hp
      exact (mul_eq_zero.1 hterm).resolve_left hpos
    change ((cubeMap n d y i : I) : ℝ) = 0
    rw [cubeMap_apply_coe]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p ∈ y.1.support
    · rw [hall0 p (hsub hp), mul_zero]
    · rw [Finsupp.notMem_support_iff.1 hp, zero_mul]
  · right
    apply Subtype.ext
    have hx1 : ∑ p : cubicalPoset.{u} n d,
        x.1.weights p * (1 - (nodeCoordinate (cubicalPosetCoord n d i p).down : ℝ)) = 0 := by
      have hsub' : ∑ p : cubicalPoset.{u} n d,
          x.1.weights p * (1 - (nodeCoordinate (cubicalPosetCoord n d i p).down : ℝ)) =
          (∑ p : cubicalPoset.{u} n d, x.1.weights p) -
            ∑ p : cubicalPoset.{u} n d,
              x.1.weights p * (nodeCoordinate (cubicalPosetCoord n d i p).down : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        congr 1; funext p; ring
      rw [hsub', stdSimplex_sum_weights x.1, ← cubeMap_apply_coe, h1]
      norm_num
    have hall1 : ∀ p ∈ x.1.support, (nodeCoordinate (cubicalPosetCoord n d i p).down : ℝ) = 1 := by
      intro p hp
      have hterm : x.1.weights p * (1 - (nodeCoordinate (cubicalPosetCoord n d i p).down : ℝ)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦
          mul_nonneg (x.1.nonneg q) (sub_nonneg.2 (nodeCoordinate _).2.2))).1 hx1 p (Finset.mem_univ p)
      have hpos : x.1.weights p ≠ 0 := (Finsupp.mem_support_iff).1 hp
      linarith [(mul_eq_zero.1 hterm).resolve_left hpos]
    change ((cubeMap n d y i : I) : ℝ) = 1
    rw [cubeMap_apply_coe]
    have heq : ∑ p : cubicalPoset.{u} n d,
        y.1.weights p * (nodeCoordinate (cubicalPosetCoord n d i p).down : ℝ) =
        ∑ p : cubicalPoset.{u} n d, y.1.weights p := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p ∈ y.1.support
      · rw [hall1 p (hsub hp), mul_one]
      · rw [Finsupp.notMem_support_iff.1 hp, zero_mul]
    rw [heq, stdSimplex_sum_weights y.1]

/-! ### Iterated barycentric subdivision of a finite poset -/

private abbrev chainCells (P : Type u) [PartialOrder P] : Set (Finset P) :=
  Set.ofPred fun t : Finset P ↦ IsChain (· < ·) (t : Set P)

private def coordsEquivRealize (P : Type u) [PartialOrder P] :
    Coords P ≃ₜ Realize (chainCells P) where
  toFun z := ⟨z.1, z.1.support, z.2, Finset.Subset.refl _⟩
  invFun z := ⟨z.1, by
    obtain ⟨t, ht, hsub⟩ := z.2
    exact ht.mono (Finset.coe_subset.2 hsub)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

private lemma exists_max_of_nonempty_chain {P : Type u} [PartialOrder P]
    {s : Finset P} (hne : s.Nonempty) (hc : IsChain (· < ·) (s : Set P)) :
    ∃ m ∈ s, ∀ x ∈ s, x ≤ m := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | insert a s ha ih =>
      by_cases hs : s.Nonempty
      · have hcs : IsChain (· < ·) (s : Set P) :=
          hc.mono (Finset.coe_subset.2 (Finset.subset_insert a s))
        obtain ⟨m, hm, hmax⟩ := ih hs hcs
        have ham : a ≠ m := fun h ↦ ha (h ▸ hm)
        rcases hc (Finset.mem_coe.2 (Finset.mem_insert_self a s))
            (Finset.mem_coe.2 (Finset.mem_insert_of_mem hm)) ham with hlt | hgt
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hxs
          · exact le_of_lt hlt
          · exact hmax x hxs
        · refine ⟨a, Finset.mem_insert_self a s, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hxs
          · exact le_rfl
          · exact le_trans (hmax x hxs) (le_of_lt hgt)
      · rw [Finset.not_nonempty_iff_eq_empty.1 hs]
        exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ le_of_eq (Finset.mem_singleton.1 hx)⟩

private lemma faces_isChain {P : Type u} [PartialOrder P] (s : Faces (chainCells P)) :
    IsChain (· < ·) (s.1 : Set P) := by
  obtain ⟨t, ht, hsub⟩ := s.2.2
  exact ht.mono (Finset.coe_subset.2 hsub)

private def chainMax {P : Type u} [PartialOrder P] (s : Faces (chainCells P)) : P :=
  (exists_max_of_nonempty_chain s.2.1 (faces_isChain s)).choose

private lemma chainMax_mem {P : Type u} [PartialOrder P] (s : Faces (chainCells P)) :
    chainMax s ∈ s.1 :=
  (exists_max_of_nonempty_chain s.2.1 (faces_isChain s)).choose_spec.1

private lemma le_chainMax {P : Type u} [PartialOrder P] (s : Faces (chainCells P))
    {x : P} (hx : x ∈ s.1) : x ≤ chainMax s :=
  (exists_max_of_nonempty_chain s.2.1 (faces_isChain s)).choose_spec.2 x hx

private def chainMaxOrderHom (P : Type u) [PartialOrder P] :
    Faces (chainCells P) →o P where
  toFun := chainMax
  monotone' s t hst := le_chainMax t (hst (chainMax_mem s))

private def singleRealize {P : Type u} [PartialOrder P] (u : P) : Realize (chainCells P) :=
  ⟨Convexity.StdSimplex.single u, {u},
    by rw [Set.mem_ofPred_eq, Finset.coe_singleton]; exact Set.subsingleton_singleton.isChain,
    by
      intro x hx
      rw [Finsupp.mem_support_iff] at hx
      rw [Finset.mem_singleton]
      by_contra hne
      exact hx (by change (Finsupp.single u (1 : ℝ)) x = 0; exact Finsupp.single_eq_of_ne hne)⟩

private lemma grid_pt_nonneg {P₀ P : Type u} [PartialOrder P₀] [PartialOrder P]
    [Fintype P] {N : ℕ} {D : ℝ} (G : Grid (chainCells P₀) (chainCells P) N D)
    (u : P) (j : P₀) : 0 ≤ G.pt u j := by
  let z : Realize (chainCells P) := singleRealize u
  have h := G.coord z j
  have hsum : ∑ i : P, z.1.weights i * G.pt i j = G.pt u j := by
    rw [Finset.sum_eq_single u]
    · simp [z, singleRealize, Convexity.StdSimplex.single]
    · intro b _ hbu
      simp [z, singleRealize, Convexity.StdSimplex.single, hbu]
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  rw [← hsum, ← h]
  exact (G.e z).1.nonneg j

private structure SubdivData (P₀ : Type u) [PartialOrder P₀] [Fintype P₀] [DecidableEq P₀]
    (r : ℕ) where
  P : Type u
  po : PartialOrder P
  fin : Fintype P
  dec : DecidableEq P
  grid : Grid (chainCells P₀) (chainCells P) (Fintype.card P₀ + 1) (rate P₀ ^ r)
  last : P →o P₀
  last_pt_pos : ∀ u : P, 0 < grid.pt u (last u)

private def gridCastKD {X A : Type u} [Fintype A] {K₀ : Set (Finset X)}
    {K₁ K₂ : Set (Finset A)} {N : ℕ} {D₁ D₂ : ℝ} (hK : K₁ = K₂) (hD : D₁ = D₂)
    (G : Grid K₀ K₁ N D₁) : Grid K₀ K₂ N D₂ :=
  hK ▸ hD ▸ G

private lemma gridCastKD_pt {X A : Type u} [Fintype A] {K₀ : Set (Finset X)}
    {K₁ K₂ : Set (Finset A)} {N : ℕ} {D₁ D₂ : ℝ} (hK : K₁ = K₂) (hD : D₁ = D₂)
    (G : Grid K₀ K₁ N D₁) :
    (gridCastKD hK hD G).pt = G.pt := by
  subst hK; subst hD; rfl

private def subdivDataBase (P₀ : Type u) [PartialOrder P₀] [Fintype P₀] [DecidableEq P₀] :
    SubdivData P₀ 0 where
  P := P₀
  po := inferInstance
  fin := inferInstance
  dec := inferInstance
  grid := gridCastKD rfl (by simp : (1 : ℝ) = rate P₀ ^ 0)
    (HigherToposTheory.FiniteSimplicialApproximation.Mesh.initial (chainCells P₀))
  last := OrderHom.id
  last_pt_pos := fun u ↦ by
    rw [gridCastKD_pt]
    change 0 < (HigherToposTheory.FiniteSimplicialApproximation.Mesh.initial (chainCells P₀)).pt u u
    have h1 : (HigherToposTheory.FiniteSimplicialApproximation.Mesh.initial (chainCells P₀)).pt u u = 1 := by
      let z : Realize (chainCells P₀) := singleRealize u
      have hc := (HigherToposTheory.FiniteSimplicialApproximation.Mesh.initial (chainCells P₀)).coord z u
      have hsum : ∑ i : P₀, z.1.weights i *
          (HigherToposTheory.FiniteSimplicialApproximation.Mesh.initial (chainCells P₀)).pt i u =
          (HigherToposTheory.FiniteSimplicialApproximation.Mesh.initial (chainCells P₀)).pt u u := by
        rw [Finset.sum_eq_single u]
        · simp [z, singleRealize, Convexity.StdSimplex.single]
        · intro b _ hbu; simp [z, singleRealize, Convexity.StdSimplex.single, hbu]
        · intro hu; exact (hu (Finset.mem_univ u)).elim
      rw [hsum] at hc
      simp [HigherToposTheory.FiniteSimplicialApproximation.Mesh.initial]
    rw [h1]
    exact zero_lt_one

private def subdivDataStep (P₀ : Type u) [PartialOrder P₀] [Fintype P₀] [DecidableEq P₀]
    {r : ℕ} (prev : SubdivData P₀ r) : SubdivData P₀ (r + 1) := by
  classical
  letI := prev.po
  letI := prev.fin
  letI := prev.dec
  let G' : Grid (chainCells P₀) (sdK (chainCells prev.P)) (Fintype.card P₀ + 1)
      ((1 - 1 / ((Fintype.card P₀ + 1 : ℕ) : ℝ)) * rate P₀ ^ r) :=
    advance prev.grid (pow_nonneg (rate_nonneg (X := P₀)) r)
  have hK : sdK (chainCells prev.P) = chainCells (Faces (chainCells prev.P)) := rfl
  have hrate : (1 - 1 / ((Fintype.card P₀ + 1 : ℕ) : ℝ)) * rate P₀ ^ r = rate P₀ ^ (r + 1) := by
    rw [pow_succ, mul_comm]; rfl
  refine
    { P := Faces (chainCells prev.P)
      po := inferInstance
      fin := inferInstance
      dec := inferInstance
      grid := gridCastKD hK hrate G'
      last := prev.last.comp (chainMaxOrderHom prev.P)
      last_pt_pos := fun s ↦ ?_ }
  rw [gridCastKD_pt]
  have hpt : G'.pt s (prev.last (chainMax s)) =
      ∑ v : prev.P, (center s.1 s.2.1).weights v *
        prev.grid.pt v (prev.last (chainMax s)) := by
    let z : Realize (sdK (chainCells prev.P)) := singleRealize s
    have hc := G'.coord z (prev.last (chainMax s))
    have hsum : ∑ i : Faces (chainCells prev.P), z.1.weights i * G'.pt i (prev.last (chainMax s)) =
        G'.pt s (prev.last (chainMax s)) := by
      rw [Finset.sum_eq_single s]
      · simp [z, singleRealize, Convexity.StdSimplex.single]
      · intro b _ hbs; simp [z, singleRealize, Convexity.StdSimplex.single, hbs]
      · intro hs; exact (hs (Finset.mem_univ s)).elim
    rw [hsum] at hc
    rw [← hc]
    have he : (G'.e z).1 = (prev.grid.e (sdHomeo (chainCells prev.P) z)).1 := by
      simp [G', advance]
    rw [he, prev.grid.coord]
    congr 1
    funext v
    have hsd : (sdHomeo (chainCells prev.P) z).1.weights v = (center s.1 s.2.1).weights v := by
      rw [sdHomeo, Homeomorph.trans_apply, HigherToposTheory.FiniteSimplicialApproximation.Layers.baryHomeo_apply]
      have h1 := outer_coeff (subPoly (chainCells prev.P) z).1
        (fun a : Faces (chainCells prev.P) ↦ center a.1 a.2.1) v
      have hz : (subPoly (chainCells prev.P) z).1 = z.1 := rfl
      rw [hz] at h1
      change (Convexity.iConvexComb z.1 (fun a : Faces (chainCells prev.P) ↦ center a.1 a.2.1)).weights v = _
      rw [h1]
      rw [Finset.sum_eq_single s]
      · simp [z, singleRealize, Convexity.StdSimplex.single]
      · intro b _ hbs
        simp [z, singleRealize, Convexity.StdSimplex.single, hbs]
      · intro hs; exact (hs (Finset.mem_univ s)).elim
    rw [hsd]
  change 0 < G'.pt s (prev.last (chainMax s))
  rw [hpt]
  have hterm : 0 < (center s.1 s.2.1).weights (chainMax s) *
      prev.grid.pt (chainMax s) (prev.last (chainMax s)) := by
    apply mul_pos
    · have hmem : chainMax s ∈ (center s.1 s.2.1).support := by
        rw [center_support]; exact chainMax_mem s
      exact lt_of_le_of_ne ((center s.1 s.2.1).nonneg _)
        (Ne.symm ((Finsupp.mem_support_iff).1 hmem))
    · exact prev.last_pt_pos (chainMax s)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun v ↦
    (center s.1 s.2.1).weights v * prev.grid.pt v (prev.last (chainMax s)))
    (fun v _ ↦ mul_nonneg ((center s.1 s.2.1).nonneg v)
      (grid_pt_nonneg prev.grid v _)) (Finset.mem_univ (chainMax s)))

private def subdivData (P₀ : Type u) [PartialOrder P₀] [Fintype P₀] [DecidableEq P₀] (r : ℕ) :
    SubdivData P₀ r :=
  Nat.rec (motive := fun k ↦ SubdivData P₀ k) (subdivDataBase P₀)
    (fun _ prev ↦ subdivDataStep P₀ prev) r

private lemma subdivData_rel {P₀ : Type u} [PartialOrder P₀] [Fintype P₀] [DecidableEq P₀]
    {r : ℕ} (sd : SubdivData P₀ r) (z : Realize (@chainCells sd.P sd.po)) (u : sd.P)
    (hu : u ∈ z.1.support) :
    sd.last u ∈ (@Grid.e _ _ sd.fin _ _ _ _ sd.grid z).1.support := by
  let instPO : PartialOrder sd.P := sd.po
  let instFin : Fintype sd.P := sd.fin
  rw [Finsupp.mem_support_iff] at hu ⊢
  have hpos : 0 < z.1.weights u := lt_of_le_of_ne (z.1.nonneg u) (Ne.symm hu)
  have hval : 0 < (sd.grid.e z).1.weights (sd.last u) := by
    rw [sd.grid.coord]
    exact lt_of_lt_of_le (mul_pos hpos (sd.last_pt_pos u))
      (Finset.single_le_sum (f := fun i ↦ z.1.weights i * sd.grid.pt i (sd.last u))
        (fun i _ ↦ mul_nonneg (z.1.nonneg i) (@grid_pt_nonneg P₀ sd.P _ instPO instFin _ _ sd.grid i _))
        (Finset.mem_univ u))
  exact ne_of_gt hval

private lemma exists_simplex_covering_chain {P₀ : Type u} [PartialOrder P₀] [Finite P₀]
    (cset : Finset P₀) (hne : cset.Nonempty) (hc : IsChain (· < ·) (cset : Set P₀)) :
    ∃ (k : ℕ) (s₀ : (nerve P₀) _⦋k⦌),
      (∀ j : Fin (k + 1), s₀.obj j ∈ cset) ∧
      ∀ (x : Coords P₀), x.1.support ⊆ cset →
        ∃ w : Convexity.StdSimplex ℝ (Fin (k + 1)),
          nerveHomeo.symm x = realizationPoint s₀ w := by
  classical
  let _ : LinearOrder cset :=
    { toPartialOrder := inferInstance
      le_total := fun a b ↦ by
        by_cases h : a.1 = b.1
        · left; exact le_of_eq (Subtype.ext h)
        · rcases hc a.2 b.2 h with hlt | hgt
          · left; exact le_of_lt hlt
          · right; exact le_of_lt hgt
      toDecidableLE := Classical.decRel _ }
  have hcard : 0 < Fintype.card cset := by
    rw [Fintype.card_pos_iff]
    exact ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let k : ℕ := Fintype.card cset - 1
  have hk : Fintype.card cset = k + 1 := (Nat.sub_add_cancel hcard).symm
  let e : Fin (k + 1) ≃o cset := Fintype.orderIsoFinOfCardEq cset hk
  let f : Fin (k + 1) →o P₀ := ⟨fun j ↦ (e j).1, fun _ _ h ↦ e.monotone h⟩
  let s₀ : (nerve P₀) _⦋k⦌ := f.monotone.functor
  refine ⟨k, s₀, fun j ↦ (e j).2, fun x hx ↦ ?_⟩
  let w : Convexity.StdSimplex ℝ (Fin (k + 1)) :=
    { weights := Finsupp.equivFunOnFinite.symm (fun j ↦ x.1.weights (e j).1)
      nonneg := fun j ↦ x.1.nonneg (e j).1
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        change ∑ j : Fin (k + 1), x.1.weights (e j).1 = 1
        have h1 : ∑ j : Fin (k + 1), x.1.weights (e j).1 = ∑ a : cset, x.1.weights a.1 :=
          Equiv.sum_comp e.toEquiv (fun a : cset ↦ x.1.weights a.1)
        rw [h1, Finset.univ_eq_attach, Finset.sum_attach cset (fun p ↦ x.1.weights p)]
        have h2 : ∑ p ∈ cset, x.1.weights p = ∑ p ∈ x.1.support, x.1.weights p :=
          (Finset.sum_subset hx (fun p _ hp ↦ Finsupp.notMem_support_iff.1 hp)).symm
        rw [h2]
        exact x.1.total }
  refine ⟨w, ?_⟩
  apply nerveHomeo.injective
  rw [Homeomorph.apply_symm_apply, nerveHomeo_apply, coordinates_point]
  apply Subtype.ext
  apply Convexity.StdSimplex.ext
  ext p
  change x.1.weights p = (Finsupp.mapDomain (fun j ↦ (e j).1) w.weights) p
  by_cases hp : p ∈ cset
  · let j : Fin (k + 1) := e.symm ⟨p, hp⟩
    have hpj : (e j).1 = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)
    rw [← hpj, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    rw [Finset.sum_eq_single j]
    · simp [w]
    · intro l _ hlj
      have hne : (e l).1 ≠ (e j).1 := fun h ↦ hlj (e.injective (Subtype.ext h))
      exact Finsupp.single_eq_of_ne hne.symm
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · have hzero : x.1.weights p = 0 := Finsupp.notMem_support_iff.1 (fun h ↦ hp (hx h))
    rw [hzero]
    symm
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    exact hp (hj ▸ (e j).2)

/-! ### Putting Part 3 together: `π_{n+1}` injectivity -/

private lemma genLoop_homotopic_of_prism_map {X : Type u} [TopologicalSpace X] {P : Type u}
    (χ : P → TopologicalSpace.Opens X) {K : SSet.{u}} {d : ℕ}
    (hK : (SSet.toTop.obj K : Type u) ≃ₜ (Fin d → I))
    (B : K.Subcomplex)
    (hB : Set.range (SSet.toTop.map B.ι) = hK ⁻¹' Cube.boundary (Fin d))
    (v : (smallSimplices χ : SSet.{u}) _⦋0⦌)
    (Φ : (Δ[1] : SSet.{u}) ⊗ K ⟶ (smallSimplices χ : SSet.{u}))
    (g₀ g₁ : GenLoop (Fin d) (SSet.toTop.obj (smallSimplices χ : SSet.{u}) : Type u)
      (realizedVertex v))
    (h₀ : ∀ z, (SSet.toTop.map (face K false ≫ Φ)) z = g₀.1 (hK z))
    (h₁ : ∀ z, (SSet.toTop.map (face K true ≫ Φ)) z = g₁.1 (hK z))
    (hbdry : ((Δ[1] : SSet.{u}) ◁ B.ι) ≫ Φ = SSet.const v) :
    GenLoop.Homotopic g₀ g₁ := by
  refine ⟨{
    toFun := fun p ↦ (SSet.toTop.map Φ) ((RealizedPrism.homeo K).symm (p.1, hK.symm p.2))
    continuous_toFun :=
      (SSet.toTop.map Φ).hom.continuous.comp
        ((RealizedPrism.homeo K).symm.continuous.comp
          (continuous_fst.prodMk (hK.symm.continuous.comp continuous_snd)))
    map_zero_left := fun y ↦ by
      have he := RealizedPrism.homeo_face (T := K) false (hK.symm y)
      change (RealizedPrism.homeo K) ((SSet.toTop.map (face K false)) (hK.symm y)) = (0, hK.symm y) at he
      have hsymm : (RealizedPrism.homeo K).symm (0, hK.symm y) =
          (SSet.toTop.map (face K false)) (hK.symm y) := by
        rw [← he, Homeomorph.symm_apply_apply]
      change (SSet.toTop.map Φ) ((RealizedPrism.homeo K).symm (0, hK.symm y)) = g₀.1 y
      rw [hsymm]
      have hcomp := h₀ (hK.symm y)
      rw [Functor.map_comp, Homeomorph.apply_symm_apply] at hcomp
      exact hcomp
    map_one_left := fun y ↦ by
      have he := RealizedPrism.homeo_face (T := K) true (hK.symm y)
      change (RealizedPrism.homeo K) ((SSet.toTop.map (face K true)) (hK.symm y)) = (1, hK.symm y) at he
      have hsymm : (RealizedPrism.homeo K).symm (1, hK.symm y) =
          (SSet.toTop.map (face K true)) (hK.symm y) := by
        rw [← he, Homeomorph.symm_apply_apply]
      change (SSet.toTop.map Φ) ((RealizedPrism.homeo K).symm (1, hK.symm y)) = g₁.1 y
      rw [hsymm]
      have hcomp := h₁ (hK.symm y)
      rw [Functor.map_comp, Homeomorph.apply_symm_apply] at hcomp
      exact hcomp
    prop' := fun t y hy ↦ by
      have hmem : hK.symm y ∈ Set.range (SSet.toTop.map B.ι) := by
        rw [hB]; simpa using hy
      obtain ⟨w, hw⟩ := hmem
      have hnat := RealizedPrism.homeo_naturality B.ι ((RealizedPrism.homeo (B : SSet.{u})).symm (t, w))
      rw [Homeomorph.apply_symm_apply, hw] at hnat
      have hsymm : (RealizedPrism.homeo K).symm (t, hK.symm y) =
          (SSet.toTop.map ((Δ[1] : SSet.{u}) ◁ B.ι))
            ((RealizedPrism.homeo (B : SSet.{u})).symm (t, w)) := by
        apply (RealizedPrism.homeo K).injective
        rw [Homeomorph.apply_symm_apply]
        exact hnat.symm
      change (SSet.toTop.map Φ) ((RealizedPrism.homeo K).symm (t, hK.symm y)) = g₀.1 y
      rw [hsymm]
      have hcomp := congrArg (fun φ ↦ (SSet.toTop.map φ)
        ((RealizedPrism.homeo (B : SSet.{u})).symm (t, w))) hbdry
      rw [Functor.map_comp, toTop_const_apply] at hcomp
      exact hcomp.trans (g₀.property y hy).symm }⟩

private lemma homotopyGroupMap_smallEval_injective {X : Type u} [TopologicalSpace X] {P : Type u}
    (χ : P → TopologicalSpace.Opens X) (hcov : ∀ x : X, ∃ p : P, x ∈ χ p)
    (z : (SSet.toTop.obj (smallSimplices χ : SSet.{u}) : Type u)) (n : ℕ) :
    Function.Injective (homotopyGroupMap (smallEval χ) z n) := by
  obtain ⟨v, ⟨γ⟩⟩ := exists_path_to_realizedVertex z
  refine (homotopyGroupMap_injective_iff_of_path (smallEval χ) γ n).2 ?_
  rw [injective_iff_map_eq_one]
  intro α hα
  obtain ⟨q, hq⟩ := Quotient.exists_rep
    (s := GenLoop.Homotopic.setoid (Fin (n + 1)) (realizedVertex v)) α
  subst hq
  obtain ⟨n₀, a, r, hbdry_a, ha_eq, hqr⟩ :=
    exists_simplicialRepresentative_const_boundary v (n + 1) q
  have hqr_eq : (⟦q⟧ : HomotopyGroup (Fin (n + 1)) _ (realizedVertex v)) = ⟦r⟧ :=
    Quotient.sound hqr
  rw [hqr_eq] at hα ⊢
  have hH_nonempty : GenLoop.Homotopic (postcomposeGenLoop (smallEval χ) r)
      (GenLoop.const (N := Fin (n + 1)) (X := X) (x := smallEval χ (realizedVertex v))) :=
    Quotient.exact hα
  obtain ⟨H⟩ := hH_nonempty
  -- Transfer `a : cubicalGrid n₀ (n + 1) ⟶ smallSimplices χ` to `nerve P₀`
  let P₀ : Type u := cubicalPoset.{u} n₀ (n + 1)
  let a₀ : nerve P₀ ⟶ (smallSimplices χ : SSet.{u}) :=
    (cubicalGridIsoNerve.{u} n₀ (n + 1)).hom ≫ a
  let e₀ : (SSet.toTop.obj (nerve P₀) : Type u) ≃ₜ Realize (chainCells P₀) :=
    (nerveHomeo (P := P₀)).trans (coordsEquivRealize P₀)
  let c₀ : Realize (chainCells P₀) ≃ₜ (Fin (n + 1) → I) :=
    (coordsEquivRealize P₀).symm.trans (cubeMap n₀ (n + 1))
  have ha₀_eq : ∀ u : (SSet.toTop.obj (nerve P₀) : Type u),
      (SSet.toTop.map a₀) u = r.1 (c₀ (e₀ u)) := by
    intro u
    change (SSet.toTop.map ((cubicalGridIsoNerve n₀ (n + 1)).hom ≫ a)) u = _
    rw [Functor.map_comp]
    change (SSet.toTop.map a) ((SSet.toTop.map (cubicalGridIsoNerve n₀ (n + 1)).hom) u) = _
    rw [ha_eq]
    exact congrArg r.1 (by
      change cubicalHomeomorph n₀ (n + 1) ((SSet.toTop.map (cubicalGridIsoNerve n₀ (n + 1)).hom) u) =
        cubicalHomeomorph n₀ (n + 1)
          ((SSet.toTop.map (cubicalGridIsoNerve n₀ (n + 1)).hom) (nerveHomeo.symm (nerveHomeo u)))
      rw [Homeomorph.symm_apply_apply])
  -- Put the metric `Mesh.metric` on `Realize (chainCells P₀)` and get a Lebesgue number for `H`
  let _ : MetricSpace (Realize (chainCells P₀)) := metric (chainCells P₀)
  have _ : CompactSpace (Realize (chainCells P₀)) := c₀.symm.compactSpace
  let c₀Map : C(Realize (chainCells P₀), Fin (n + 1) → I) := ⟨c₀, c₀.continuous⟩
  let H' : C(I × Realize (chainCells P₀), X) :=
    H.toContinuousMap.comp (ContinuousMap.prodMk ContinuousMap.fst (c₀Map.comp ContinuousMap.snd))
  have hcover : (Set.univ : Set (I × Realize (chainCells P₀))) ⊆
      ⋃ p : P, H' ⁻¹' (χ p : Set X) := by
    intro w _
    obtain ⟨p, hp⟩ := hcov (H' w)
    exact Set.mem_iUnion.2 ⟨p, hp⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun p ↦ (χ p).isOpen.preimage H'.continuous) hcover
  -- Choose time steps `N ≥ 1` with `1 / N < δ` and subdivision level `r_sd` with `rate P₀ ^ r_sd < δ`
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := N0 + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_lt : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : 1 < δ * (N0 : ℝ) := by linarith [(div_lt_iff₀ hδ).1 hN0]
    have h2 : (N0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N0
    nlinarith
  obtain ⟨r_sd, hr_sd⟩ := exists_pow_lt_of_lt_one hδ (rate_lt (X := P₀))
  -- Build the `r_sd`-th barycentric subdivision `sd` of `P₀`
  let sd := subdivData P₀ r_sd
  let _ := sd.po
  let _ := sd.fin
  let _ := sd.dec
  let e_sd : (SSet.toTop.obj (nerve sd.P) : Type u) ≃ₜ Realize (chainCells sd.P) :=
    (nerveHomeo (P := sd.P)).trans (coordsEquivRealize sd.P)
  let bary : (SSet.toTop.obj (nerve sd.P) : Type u) ≃ₜ (SSet.toTop.obj (nerve P₀) : Type u) :=
    e_sd.trans (sd.grid.e.trans e₀.symm)
  let hK : (SSet.toTop.obj (nerve sd.P) : Type u) ≃ₜ (Fin (n + 1) → I) :=
    e_sd.trans (sd.grid.e.trans c₀)
  have hK_eq : ∀ u, hK u = c₀ (e₀ (bary u)) := fun u ↦ by
    simp [hK, bary]
  -- Boundary subcomplex `B_sd ⊆ nerve sd.P` whose realization is `hK⁻¹(Cube.boundary)`
  let B_sd : (nerve sd.P).Subcomplex :=
    { obj := fun m ↦ Set.ofPred fun s ↦
        ∀ w : Convexity.StdSimplex ℝ (Fin (m.unop.len + 1)),
          hK (realizationPoint s w) ∈ Cube.boundary (Fin (n + 1))
      map := fun α s hs w ↦ by
        have hα : α = α.unop.op := rfl
        rw [hα, realizationPoint_map]
        exact hs _ }
  have hB_sd : Set.range (SSet.toTop.map B_sd.ι) = hK ⁻¹' Cube.boundary (Fin (n + 1)) := by
    ext u
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨m, s, t, rfl⟩ := exists_realizationPoint w
      rw [realizationPoint_naturality]
      exact s.2 t
    · intro hu
      let cset : Finset sd.P := (e_sd u).1.support
      have hne : cset.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have htot := (e_sd u).1.total
        rw [Finsupp.sum] at htot
        change ∑ a ∈ cset, (e_sd u).1.weights a = 1 at htot
        rw [h, Finset.sum_empty] at htot
        norm_num at htot
      have hc : IsChain (· < ·) (cset : Set sd.P) := (nerveHomeo u).2
      obtain ⟨k, s₀, hs₀_mem, hs₀_cov⟩ := exists_simplex_covering_chain cset hne hc
      have hs₀_bdry : s₀ ∈ B_sd.obj (op ⦋k⦌) := by
        intro w'
        have hsub_sd : (e_sd (realizationPoint s₀ w')).1.support ⊆ (e_sd u).1.support := by
          have hc' : (e_sd (realizationPoint s₀ w')).1 = (chart s₀ w').1 := by
            change (nerveHomeo (realizationPoint s₀ w')).1 = _
            rw [nerveHomeo_apply, coordinates_point]
          rw [hc']
          intro q hq
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
          exact hs₀_mem j
        have hsub_P0 : (sd.grid.e (e_sd (realizationPoint s₀ w'))).1.support ⊆
            (sd.grid.e (e_sd u)).1.support := by
          intro p hp
          rw [Finsupp.mem_support_iff, sd.grid.coord] at hp ⊢
          have hex : ∃ q ∈ (e_sd (realizationPoint s₀ w')).1.support, 0 < sd.grid.pt q p := by
            by_contra hall
            push Not at hall
            apply hp
            refine Finset.sum_eq_zero fun q _ ↦ ?_
            by_cases hq : q ∈ (e_sd (realizationPoint s₀ w')).1.support
            · rw [le_antisymm (hall q hq) (grid_pt_nonneg sd.grid q p), mul_zero]
            · rw [Finsupp.notMem_support_iff.1 hq, zero_mul]
          obtain ⟨q, hq, hpt_pos⟩ := hex
          have hqu : 0 < (e_sd u).1.weights q :=
            lt_of_le_of_ne ((e_sd u).1.nonneg q)
              (Ne.symm ((Finsupp.mem_support_iff).1 (hsub_sd hq)))
          exact ne_of_gt (lt_of_lt_of_le (mul_pos hqu hpt_pos)
            (Finset.single_le_sum (f := fun i ↦ (e_sd u).1.weights i * sd.grid.pt i p)
              (fun i _ ↦ mul_nonneg ((e_sd u).1.nonneg i) (grid_pt_nonneg sd.grid i p))
              (Finset.mem_univ q)))
        exact cubeMap_mem_boundary_of_support_subset
          (x := (coordsEquivRealize P₀).symm (sd.grid.e (e_sd u)))
          (y := (coordsEquivRealize P₀).symm (sd.grid.e (e_sd (realizationPoint s₀ w'))))
          hsub_P0 hu
      obtain ⟨w, hw⟩ := hs₀_cov (nerveHomeo u) (Finset.Subset.refl _)
      refine ⟨realizationPoint ⟨s₀, hs₀_bdry⟩ w, ?_⟩
      rw [realizationPoint_naturality]
      change realizationPoint s₀ w = u
      rw [← hw, Homeomorph.symm_apply_apply]
  -- Straight-line homotopy `L : I × |nerve sd.P| → |nerve P₀|` via `StarRealization.straight`
  let instMetSd : MetricSpace (Realize (chainCells sd.P)) := metric (chainCells sd.P)
  let fGrid : C(Realize (chainCells sd.P), Realize (chainCells P₀)) :=
    ⟨sd.grid.e, sd.grid.e.continuous⟩
  let bGrid : C(Realize (chainCells sd.P), Simplex sd.P) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hrel : rel fGrid bGrid sd.last := fun z u hu ↦ subdivData_rel sd z u hu
  let L_real := straight fGrid bGrid sd.last hrel
  let L : C(I × (SSet.toTop.obj (nerve sd.P) : Type u), (SSet.toTop.obj (nerve P₀) : Type u)) :=
    ⟨fun p ↦ e₀.symm (L_real (p.1, e_sd p.2)),
      e₀.symm.continuous.comp
        (L_real.continuous.comp (continuous_fst.prodMk (e_sd.continuous.comp continuous_snd)))⟩
  have hL_zero : ∀ u, L (0, u) = bary u := fun u ↦ by
    change e₀.symm (L_real (0, e_sd u)) = e₀.symm (sd.grid.e (e_sd u))
    congr 1
    exact L_real.map_zero_left (e_sd u)
  have hL_one : ∀ u, L (1, u) = (SSet.toTop.map (nerveMap sd.last.monotone.functor)) u := fun u ↦ by
    apply nerveHomeo.injective
    rw [nerveHomeo_natural]
    apply (coordsEquivRealize P₀).injective
    have h1 : (coordsEquivRealize P₀) (nerveHomeo (L (1, u))) =
        approx fGrid bGrid sd.last hrel (e_sd u) := by
      change e₀ (e₀.symm (L_real (1, e_sd u))) = _
      rw [Homeomorph.apply_symm_apply]
      exact L_real.map_one_left (e_sd u)
    rw [h1]
    apply Subtype.ext
    apply Convexity.StdSimplex.ext
    ext j
    rfl
  have hL_supp : ∀ t u, ((e₀ (L (t, u))).1.support) ⊆ (sd.grid.e (e_sd u)).1.support := by
    intro t u p hp
    have heq : (e₀ (L (t, u))).1 = (L_real (t, e_sd u)).1 := by
      change (e₀ (e₀.symm (L_real (t, e_sd u)))).1 = _
      rw [Homeomorph.apply_symm_apply]
    rw [heq] at hp
    rw [Finsupp.mem_support_iff] at hp ⊢
    change (mix t (sd.grid.e (e_sd u)).1 (Convexity.StdSimplex.map sd.last (e_sd u).1)).weights p ≠ 0
      at hp
    rw [mix_weights] at hp
    intro hzero
    apply hp
    have hzero2 : (Convexity.StdSimplex.map sd.last (e_sd u).1).weights p = 0 := by
      by_contra hne
      have hmem : p ∈ (Convexity.StdSimplex.map sd.last (e_sd u).1).support :=
        (Finsupp.mem_support_iff).2 hne
      have hsub := support_map_le sd.last (fun v hv ↦ hrel (e_sd u) v hv)
      exact ((Finsupp.mem_support_iff).1 (hsub hmem)) hzero
    rw [hzero, hzero2]; ring
  have hL_bdry : ∀ t u, hK u ∈ Cube.boundary (Fin (n + 1)) →
      c₀ (e₀ (L (t, u))) ∈ Cube.boundary (Fin (n + 1)) := by
    intro t u hu
    exact cubeMap_mem_boundary_of_support_subset
      (x := (coordsEquivRealize P₀).symm (sd.grid.e (e_sd u)))
      (y := (coordsEquivRealize P₀).symm (e₀ (L (t, u))))
      (hL_supp t u) hu
  -- Define `r_last : GenLoop` represented by `nerveMap sd.last ≫ a₀`
  let r_last : GenLoop (Fin (n + 1)) (SSet.toTop.obj (smallSimplices χ : SSet.{u}) : Type u)
      (realizedVertex v) :=
    ⟨(SSet.toTop.map (nerveMap sd.last.monotone.functor ≫ a₀)).hom.comp
        ⟨hK.symm, hK.symm.continuous⟩, by
      intro y hy
      change (SSet.toTop.map (nerveMap sd.last.monotone.functor ≫ a₀)) (hK.symm y) = realizedVertex v
      rw [Functor.map_comp (f := nerveMap sd.last.monotone.functor) (g := a₀)]
      change (SSet.toTop.map a₀) ((SSet.toTop.map (nerveMap sd.last.monotone.functor)) (hK.symm y)) = _
      rw [← hL_one, ha₀_eq]
      exact r.property _ (hL_bdry 1 (hK.symm y) (by simpa using hy))⟩
  -- Step 1: `r ≃ r_last` via `|a₀| ∘ L`
  have hr_last : GenLoop.Homotopic r r_last := by
    refine ⟨{
      toFun := fun p ↦ (SSet.toTop.map a₀) (L (p.1, hK.symm p.2))
      continuous_toFun :=
        (SSet.toTop.map a₀).hom.continuous.comp
          (L.continuous.comp (continuous_fst.prodMk (hK.symm.continuous.comp continuous_snd)))
      map_zero_left := fun y ↦ by
        change (SSet.toTop.map a₀) (L (0, hK.symm y)) = r.1 y
        rw [hL_zero, ha₀_eq, ← hK_eq, Homeomorph.apply_symm_apply]
      map_one_left := fun y ↦ by
        change (SSet.toTop.map a₀) (L (1, hK.symm y)) = r_last.1 y
        rw [hL_one]
        change (SSet.toTop.map a₀) ((SSet.toTop.map (nerveMap sd.last.monotone.functor)) (hK.symm y)) =
          (SSet.toTop.map (nerveMap sd.last.monotone.functor ≫ a₀)) (hK.symm y)
        rw [Functor.map_comp (f := nerveMap sd.last.monotone.functor) (g := a₀)]; rfl
      prop' := fun t y hy ↦ by
        change (SSet.toTop.map a₀) (L (t, hK.symm y)) = r.1 y
        rw [ha₀_eq, r.property _ (hL_bdry t (hK.symm y) (by simpa using hy)), r.property y hy] }⟩
  -- Step 2: Lift `smallEval χ ∘ |a₀| ∘ L ∘ RealizedPrism.homeo` to `Ψ : Δ[1] ⊗ nerve sd.P ⟶ S`
  let fΨ : C((SSet.toTop.obj ((Δ[1] : SSet.{u}) ⊗ nerve sd.P) : Type u), X) :=
    (smallEval χ).comp ((SSet.toTop.map a₀).hom.comp
      (L.comp ⟨RealizedPrism.homeo (nerve sd.P), (RealizedPrism.homeo (nerve sd.P)).continuous⟩))
  obtain ⟨Ψ, _, hΨeval⟩ := liftToSmallSimplices χ fΨ fun m s ↦ by
    let sP : (nerve sd.P) _⦋m⦌ :=
      (SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (nerve sd.P)).app (op ⦋m⦌) s
    let tset : Finset sd.P := Finset.univ.image sP.obj
    have ht_ne : tset.Nonempty := ⟨sP.obj 0, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩
    have ht_chain : tset ∈ chainCells sd.P := by
      intro a ha b hb hab
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
      rcases lt_trichotomy i j with hij | rfl | hji
      · left; exact lt_of_le_of_ne (sP.monotone (le_of_lt hij)) hab
      · exact (hab rfl).elim
      · right; exact lt_of_le_of_ne (sP.monotone (le_of_lt hji)) (Ne.symm hab)
    let zc : Realize (chainCells sd.P) :=
      ⟨center tset ht_ne, tset, ht_chain, by rw [center_support]⟩
    let cset : Finset P₀ := (sd.grid.e zc).1.support
    have hcset_ne : cset.Nonempty := by
      let u : sd.P := ht_ne.choose
      have hu : u ∈ tset := ht_ne.choose_spec
      have hu' : u ∈ zc.1.support := by
        change u ∈ (center tset ht_ne).support
        rw [center_support]; exact hu
      exact ⟨sd.last u, hrel zc u hu'⟩
    have hcset_chain : IsChain (· < ·) (cset : Set P₀) :=
      ((coordsEquivRealize P₀).symm (sd.grid.e zc)).2
    obtain ⟨k, s₀, _, hs₀⟩ := exists_simplex_covering_chain cset hcset_ne hcset_chain
    obtain ⟨p, hp⟩ := (a₀.app (op ⦋k⦌) s₀).2
    refine ⟨p, fun w ↦ ?_⟩
    let pprism := RealizedPrism.homeo (nerve sd.P) (realizationPoint s w)
    have hsecond : pprism.2 = realizationPoint sP w := by
      change (RealizedPrism.homeo (nerve sd.P) (realizationPoint s w)).2 = _
      rw [RealizedPrism.homeo_snd, realizationPoint_naturality]
    have hsupp_t : (e_sd pprism.2).1.support ⊆ tset := by
      rw [hsecond]
      have hc : (e_sd (realizationPoint sP w)).1 = (chart sP w).1 := by
        change (nerveHomeo (realizationPoint sP w)).1 = _
        rw [nerveHomeo_apply, coordinates_point]
      rw [hc]
      intro u hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hu)
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩
    have hsupp_cset : (e₀ (L pprism)).1.support ⊆ cset := by
      intro q hq
      have hq' := hL_supp pprism.1 pprism.2 hq
      rw [Finsupp.mem_support_iff, sd.grid.coord] at hq'
      have hex : ∃ u ∈ (e_sd pprism.2).1.support, 0 < sd.grid.pt u q := by
        by_contra hall
        push Not at hall
        apply hq'
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        by_cases hu : u ∈ (e_sd pprism.2).1.support
        · rw [le_antisymm (hall u hu) (grid_pt_nonneg sd.grid u q), mul_zero]
        · rw [Finsupp.notMem_support_iff.1 hu, zero_mul]
      obtain ⟨u, hu, hpt_pos⟩ := hex
      rw [Finsupp.mem_support_iff, sd.grid.coord]
      have hcu : 0 < zc.1.weights u := by
        have hmem : u ∈ zc.1.support := by
          change u ∈ (center tset ht_ne).support
          rw [center_support]; exact hsupp_t hu
        exact lt_of_le_of_ne (zc.1.nonneg u) (Ne.symm ((Finsupp.mem_support_iff).1 hmem))
      exact ne_of_gt (lt_of_lt_of_le (mul_pos hcu hpt_pos)
        (Finset.single_le_sum (f := fun i ↦ zc.1.weights i * sd.grid.pt i q)
          (fun i _ ↦ mul_nonneg (zc.1.nonneg i) (grid_pt_nonneg sd.grid i q)) (Finset.mem_univ u)))
    obtain ⟨w₀, hw₀⟩ := hs₀ (nerveHomeo (L pprism)) hsupp_cset
    have hL_eq : L pprism = realizationPoint s₀ w₀ := by
      rw [← Homeomorph.symm_apply_apply nerveHomeo (L pprism)]
      exact hw₀
    change smallEval χ ((SSet.toTop.map a₀) (L pprism)) ∈ χ p
    rw [hL_eq, realizationPoint_naturality]
    have hval := realizationPoint_homEquiv_apply (sSetTopAdj.counit.app (TopCat.of X))
      ((smallSimplices χ).ι.app (op ⦋k⦌) (a₀.app (op ⦋k⦌) s₀)) w₀
    have hid : sSetTopAdj.homEquiv (TopCat.toSSet.obj (TopCat.of X)) (TopCat.of X)
        (sSetTopAdj.counit.app (TopCat.of X)) = 𝟙 (TopCat.toSSet.obj (TopCat.of X)) := by
      have hsymm : (sSetTopAdj.homEquiv (TopCat.toSSet.obj (TopCat.of X)) (TopCat.of X)).symm
          (𝟙 (TopCat.toSSet.obj (TopCat.of X))) = sSetTopAdj.counit.app (TopCat.of X) := by
        rw [Adjunction.homEquiv_symm_apply, CategoryTheory.Functor.map_id, Category.id_comp]
      rw [← hsymm, Equiv.apply_symm_apply]
    change (sSetTopAdj.counit.app (TopCat.of X))
        (realizationPoint ((smallSimplices χ).ι.app (op ⦋k⦌) (a₀.app (op ⦋k⦌) s₀)) w₀) =
      ((TopCat.of X).toSSetObjEquiv (op ⦋k⦌))
        (((sSetTopAdj.homEquiv (TopCat.toSSet.obj (TopCat.of X)) (TopCat.of X)
            (sSetTopAdj.counit.app (TopCat.of X))).app (op ⦋k⦌))
          ((smallSimplices χ).ι.app (op ⦋k⦌) (a₀.app (op ⦋k⦌) s₀))) w₀ at hval
    rw [hid] at hval
    have hreal : smallEval χ (realizationPoint (a₀.app (op ⦋k⦌) s₀) w₀) =
        ((a₀.app (op ⦋k⦌) s₀).1.down.hom) (ULift.up w₀) := by
      change (sSetTopAdj.counit.app (TopCat.of X))
          ((SSet.toTop.map (smallSimplices χ).ι) (realizationPoint (a₀.app (op ⦋k⦌) s₀) w₀)) = _
      rw [realizationPoint_naturality]
      exact hval
    rw [hreal]
    exact hp ⟨ULift.up w₀, rfl⟩
  -- Check boundary and endpoints of `Ψ`
  have hΨ_one : face (nerve sd.P) true ≫ Ψ = nerveMap sd.last.monotone.functor ≫ a₀ := by
    apply smallSimplices_hom_ext χ
    intro u
    rw [Functor.map_comp]
    change smallEval χ ((SSet.toTop.map Ψ) ((SSet.toTop.map (face (nerve sd.P) true)) u)) = _
    rw [hΨeval]
    change smallEval χ ((SSet.toTop.map a₀)
      (L (RealizedPrism.homeo (nerve sd.P) ((SSet.toTop.map (face (nerve sd.P) true)) u)))) = _
    have he := RealizedPrism.homeo_face (T := nerve sd.P) true u
    change RealizedPrism.homeo (nerve sd.P) ((SSet.toTop.map (face (nerve sd.P) true)) u) = (1, u) at he
    rw [he, hL_one, Functor.map_comp (f := nerveMap sd.last.monotone.functor) (g := a₀)]
    rfl
  have hΨ_bdry : ((Δ[1] : SSet.{u}) ◁ B_sd.ι) ≫ Ψ = SSet.const v := by
    apply smallSimplices_eq_const_of_eval χ
    intro w
    rw [Functor.map_comp]
    change smallEval χ ((SSet.toTop.map Ψ) ((SSet.toTop.map ((Δ[1] : SSet.{u}) ◁ B_sd.ι)) w)) = _
    rw [hΨeval]
    change smallEval χ ((SSet.toTop.map a₀)
      (L (RealizedPrism.homeo (nerve sd.P) ((SSet.toTop.map ((Δ[1] : SSet.{u}) ◁ B_sd.ι)) w)))) = _
    rw [← MonoidalCategory.id_tensorHom, RealizedPrism.homeo_naturality B_sd.ι w, ha₀_eq]
    have hmem : (SSet.toTop.map B_sd.ι) (RealizedPrism.homeo (B_sd : SSet.{u}) w).2 ∈
        Set.range (SSet.toTop.map B_sd.ι) := ⟨_, rfl⟩
    rw [hB_sd] at hmem
    rw [r.property _ (hL_bdry _ _ hmem)]
  -- Step 3: Lift each time slice `H_k` (`k : Fin N`) to `Φ_k : Δ[1] ⊗ nerve sd.P ⟶ S`
  let timeMap (k : Fin N) (t : I) : I :=
    ⟨((k.val : ℝ) + (t : ℝ)) / (N : ℝ), by
      constructor
      · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) (le_of_lt hN_pos)
      · rw [div_le_one hN_pos]
        have hk : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
        linarith [t.2.2]⟩
  have htime_cont (k : Fin N) : Continuous (timeMap k) := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun t : I ↦ ((k.val : ℝ) + (t : ℝ)) / (N : ℝ) := by fun_prop
    exact this
  let sliceTime (j : Fin (N + 1)) : I :=
    ⟨(j.val : ℝ) / (N : ℝ), by
      constructor
      · positivity
      · rw [div_le_one hN_pos]
        exact_mod_cast Nat.le_of_lt_succ j.isLt⟩
  have hslice_lift : ∀ j : Fin (N + 1),
      ∃ a_j : nerve sd.P ⟶ (smallSimplices χ : SSet.{u}),
        ∀ u, smallEval χ ((SSet.toTop.map a_j) u) = H' (sliceTime j, sd.grid.e (e_sd u)) := by
    intro j
    let fj : C((SSet.toTop.obj (nerve sd.P) : Type u), X) :=
      H'.comp (ContinuousMap.prodMk (ContinuousMap.const _ (sliceTime j))
        ⟨fun u ↦ sd.grid.e (e_sd u), sd.grid.e.continuous.comp e_sd.continuous⟩)
    obtain ⟨aj, _, haj⟩ := liftToSmallSimplices χ fj fun m s ↦ by
      let tset : Finset sd.P := Finset.univ.image s.obj
      have ht_chain : tset ∈ chainCells sd.P := by
        intro a ha b hb hab
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hb
        rcases lt_trichotomy i l with hil | rfl | hli
        · left; exact lt_of_le_of_ne (s.monotone (le_of_lt hil)) hab
        · exact (hab rfl).elim
        · right; exact lt_of_le_of_ne (s.monotone (le_of_lt hli)) (Ne.symm hab)
      let c : I × Realize (chainCells P₀) :=
        (sliceTime j, sd.grid.e (e_sd (realizationPoint s (Convexity.StdSimplex.single 0))))
      obtain ⟨p, hp⟩ := hleb c (Set.mem_univ c)
      refine ⟨p, fun w ↦ ?_⟩
      apply hp
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by change dist (sliceTime j) (sliceTime j) < δ; rw [dist_self]; exact hδ, ?_⟩
      have hdiam := diameter sd.grid (pow_nonneg (rate_nonneg (X := P₀)) r_sd) tset ht_chain
      have hmem_face : ∀ w' : Convexity.StdSimplex ℝ (Fin (m + 1)),
          sd.grid.e (e_sd (realizationPoint s w')) ∈ geometricFace (chainCells sd.P) sd.grid.e tset := by
        intro w'
        refine ⟨e_sd (realizationPoint s w'), ?_, rfl⟩
        change (e_sd (realizationPoint s w')).1.support ⊆ tset
        have hc : (e_sd (realizationPoint s w')).1 = (chart s w').1 := by
          change (nerveHomeo (realizationPoint s w')).1 = _
          rw [nerveHomeo_apply, coordinates_point]
        rw [hc]
        intro u hu
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hu)
        exact Finset.mem_image.2 ⟨l, Finset.mem_univ l, rfl⟩
      have hle : dist (sd.grid.e (e_sd (realizationPoint s w))) c.2 ≤ rate P₀ ^ r_sd :=
        le_trans (Metric.dist_le_diam_of_mem
          (isCompact_univ.isBounded.subset (Set.subset_univ _))
          (hmem_face w) (hmem_face (Convexity.StdSimplex.single 0))) hdiam
      exact lt_of_le_of_lt hle hr_sd
    exact ⟨aj, haj⟩
  choose sliceA hsliceA using hslice_lift
  have hslice_bdry : ∀ j : Fin (N + 1), B_sd.ι ≫ sliceA j = SSet.const v := by
    intro j
    apply smallSimplices_eq_const_of_eval χ
    intro w
    rw [Functor.map_comp]
    change smallEval χ ((SSet.toTop.map (sliceA j)) ((SSet.toTop.map B_sd.ι) w)) = _
    rw [hsliceA j]
    have hmem : (SSet.toTop.map B_sd.ι) w ∈ Set.range (SSet.toTop.map B_sd.ι) := ⟨w, rfl⟩
    rw [hB_sd] at hmem
    change H (sliceTime j, hK ((SSet.toTop.map B_sd.ι) w)) = smallEval χ (realizedVertex v)
    have hprop := H.prop' (sliceTime j) (hK ((SSet.toTop.map B_sd.ι) w)) hmem
    change H (sliceTime j, hK ((SSet.toTop.map B_sd.ι) w)) =
      smallEval χ (r.1 (hK ((SSet.toTop.map B_sd.ι) w))) at hprop
    rw [hprop, r.property _ hmem]
  let gSlice (j : Fin (N + 1)) :
      GenLoop (Fin (n + 1)) (SSet.toTop.obj (smallSimplices χ : SSet.{u}) : Type u)
        (realizedVertex v) :=
    ⟨(SSet.toTop.map (sliceA j)).hom.comp ⟨hK.symm, hK.symm.continuous⟩, by
      intro y hy
      have hmem : hK.symm y ∈ Set.range (SSet.toTop.map B_sd.ι) := by
        rw [hB_sd]; simpa using hy
      obtain ⟨w, hw⟩ := hmem
      change (SSet.toTop.map (sliceA j)) (hK.symm y) = realizedVertex v
      rw [← hw]
      have hcomp := congrArg (fun φ ↦ (SSet.toTop.map φ) w) (hslice_bdry j)
      rw [Functor.map_comp, toTop_const_apply] at hcomp
      exact hcomp⟩
  -- Compare `Ψ` at `t = 0` with `sliceA 0`
  have hΨ_zero : face (nerve sd.P) false ≫ Ψ = sliceA 0 := by
    apply smallSimplices_hom_ext χ
    intro u
    rw [Functor.map_comp]
    change smallEval χ ((SSet.toTop.map Ψ) ((SSet.toTop.map (face (nerve sd.P) false)) u)) = _
    rw [hΨeval, hsliceA 0]
    have he := RealizedPrism.homeo_face (T := nerve sd.P) false u
    change RealizedPrism.homeo (nerve sd.P) ((SSet.toTop.map (face (nerve sd.P) false)) u) = (0, u) at he
    change smallEval χ ((SSet.toTop.map a₀)
      (L (RealizedPrism.homeo (nerve sd.P) ((SSet.toTop.map (face (nerve sd.P) false)) u)))) =
      H (sliceTime 0, hK u)
    rw [he, hL_zero, ha₀_eq, ← hK_eq]
    have h0 : sliceTime 0 = 0 := Subtype.ext (by simp [sliceTime])
    rw [h0]
    exact (H.map_zero_left (hK u)).symm
  -- Therefore `gSlice 0 ≃ r_last` via `Ψ`!
  have hslice0_last : GenLoop.Homotopic (gSlice 0) r_last :=
    genLoop_homotopic_of_prism_map χ hK B_sd hB_sd v Ψ (gSlice 0) r_last
      (fun u ↦ by rw [hΨ_zero]; simp [gSlice])
      (fun u ↦ by rw [hΨ_one]; simp [r_last])
      hΨ_bdry
  -- Compare `sliceA (Fin.last N)` with `SSet.const v`
  have hslice_last : sliceA (Fin.last N) = SSet.const v := by
    apply smallSimplices_eq_const_of_eval χ
    intro u
    rw [hsliceA (Fin.last N)]
    have h1 : sliceTime (Fin.last N) = 1 := Subtype.ext (by
      change (N : ℝ) / (N : ℝ) = 1
      exact div_self (ne_of_gt hN_pos))
    change H (sliceTime (Fin.last N), hK u) = smallEval χ (realizedVertex v)
    rw [h1]
    exact H.map_one_left (hK u)
  -- For each `k : Fin N`, lift step `k` of `H` to `Φ_k : Δ[1] ⊗ nerve sd.P ⟶ S`
  have hstep_hom : ∀ k : Fin N, GenLoop.Homotopic (gSlice k.castSucc) (gSlice k.succ) := by
    intro k
    let tMap : C(I, I) := ⟨timeMap k, htime_cont k⟩
    let pMap : C((SSet.toTop.obj ((Δ[1] : SSet.{u}) ⊗ nerve sd.P) : Type u),
        I × (SSet.toTop.obj (nerve sd.P) : Type u)) :=
      ⟨RealizedPrism.homeo (nerve sd.P), (RealizedPrism.homeo (nerve sd.P)).continuous⟩
    let gMap : C((SSet.toTop.obj (nerve sd.P) : Type u), Realize (chainCells P₀)) :=
      ⟨fun u ↦ sd.grid.e (e_sd u), sd.grid.e.continuous.comp e_sd.continuous⟩
    let fk : C((SSet.toTop.obj ((Δ[1] : SSet.{u}) ⊗ nerve sd.P) : Type u), X) :=
      H'.comp (ContinuousMap.prodMk (tMap.comp (ContinuousMap.fst.comp pMap))
        (gMap.comp (ContinuousMap.snd.comp pMap)))
    obtain ⟨Φk, _, hΦk⟩ := liftToSmallSimplices χ fk fun m s ↦ by
      let sP : (nerve sd.P) _⦋m⦌ :=
        (SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (nerve sd.P)).app (op ⦋m⦌) s
      let tset : Finset sd.P := Finset.univ.image sP.obj
      have ht_chain : tset ∈ chainCells sd.P := by
        intro a ha b hb hab
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hb
        rcases lt_trichotomy i l with hil | rfl | hli
        · left; exact lt_of_le_of_ne (sP.monotone (le_of_lt hil)) hab
        · exact (hab rfl).elim
        · right; exact lt_of_le_of_ne (sP.monotone (le_of_lt hli)) (Ne.symm hab)
      let c : I × Realize (chainCells P₀) :=
        (sliceTime k.castSucc, sd.grid.e (e_sd (realizationPoint sP (Convexity.StdSimplex.single 0))))
      obtain ⟨p, hp⟩ := hleb c (Set.mem_univ c)
      refine ⟨p, fun w ↦ ?_⟩
      apply hp
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Subtype.dist_eq, Real.dist_eq]
        let tval : I := (RealizedPrism.homeo (nerve sd.P) (realizationPoint s w)).1
        have hdiff : ((timeMap k tval : I) : ℝ) - (sliceTime k.castSucc : ℝ) =
            (tval : ℝ) / (N : ℝ) := by
          change ((k.val : ℝ) + (tval : ℝ)) / (N : ℝ) - (k.val : ℝ) / (N : ℝ) = _
          ring
        change |((timeMap k tval : I) : ℝ) - (sliceTime k.castSucc : ℝ)| < δ
        rw [hdiff, abs_of_nonneg (div_nonneg tval.2.1 (le_of_lt hN_pos))]
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right tval.2.2 (le_of_lt hN_pos)) hN_lt
      · have hdiam := diameter sd.grid (pow_nonneg (rate_nonneg (X := P₀)) r_sd) tset ht_chain
        have hsecond : (RealizedPrism.homeo (nerve sd.P) (realizationPoint s w)).2 =
            realizationPoint sP w := by
          rw [RealizedPrism.homeo_snd, realizationPoint_naturality]
        have hmem_face : ∀ w' : Convexity.StdSimplex ℝ (Fin (m + 1)),
            sd.grid.e (e_sd (realizationPoint sP w')) ∈ geometricFace (chainCells sd.P) sd.grid.e tset := by
          intro w'
          refine ⟨e_sd (realizationPoint sP w'), ?_, rfl⟩
          change (e_sd (realizationPoint sP w')).1.support ⊆ tset
          have hc : (e_sd (realizationPoint sP w')).1 = (chart sP w').1 := by
            change (nerveHomeo (realizationPoint sP w')).1 = _
            rw [nerveHomeo_apply, coordinates_point]
          rw [hc]
          intro u hu
          obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hu)
          exact Finset.mem_image.2 ⟨l, Finset.mem_univ l, rfl⟩
        change dist (sd.grid.e (e_sd (RealizedPrism.homeo (nerve sd.P) (realizationPoint s w)).2)) c.2 < δ
        rw [hsecond]
        have hle : dist (sd.grid.e (e_sd (realizationPoint sP w))) c.2 ≤ rate P₀ ^ r_sd :=
          le_trans (Metric.dist_le_diam_of_mem
            (isCompact_univ.isBounded.subset (Set.subset_univ _))
            (hmem_face w) (hmem_face (Convexity.StdSimplex.single 0))) hdiam
        exact lt_of_le_of_lt hle hr_sd
    have hΦk_zero : face (nerve sd.P) false ≫ Φk = sliceA k.castSucc := by
      apply smallSimplices_hom_ext χ
      intro u
      rw [Functor.map_comp]
      change smallEval χ ((SSet.toTop.map Φk) ((SSet.toTop.map (face (nerve sd.P) false)) u)) = _
      rw [hΦk, hsliceA k.castSucc]
      have he := RealizedPrism.homeo_face (T := nerve sd.P) false u
      change RealizedPrism.homeo (nerve sd.P) ((SSet.toTop.map (face (nerve sd.P) false)) u) = (0, u) at he
      change H' (timeMap k (RealizedPrism.homeo (nerve sd.P) ((SSet.toTop.map (face (nerve sd.P) false)) u)).1,
        sd.grid.e (e_sd (RealizedPrism.homeo (nerve sd.P) ((SSet.toTop.map (face (nerve sd.P) false)) u)).2)) = _
      rw [he]
      congr 1
      refine Prod.ext (Subtype.ext ?_) rfl
      simp [timeMap, sliceTime]
    have hΦk_one : face (nerve sd.P) true ≫ Φk = sliceA k.succ := by
      apply smallSimplices_hom_ext χ
      intro u
      rw [Functor.map_comp]
      change smallEval χ ((SSet.toTop.map Φk) ((SSet.toTop.map (face (nerve sd.P) true)) u)) = _
      rw [hΦk, hsliceA k.succ]
      have he := RealizedPrism.homeo_face (T := nerve sd.P) true u
      change RealizedPrism.homeo (nerve sd.P) ((SSet.toTop.map (face (nerve sd.P) true)) u) = (1, u) at he
      change H' (timeMap k (RealizedPrism.homeo (nerve sd.P) ((SSet.toTop.map (face (nerve sd.P) true)) u)).1,
        sd.grid.e (e_sd (RealizedPrism.homeo (nerve sd.P) ((SSet.toTop.map (face (nerve sd.P) true)) u)).2)) = _
      rw [he]
      congr 1
      refine Prod.ext (Subtype.ext ?_) rfl
      change ((k.val : ℝ) + 1) / (N : ℝ) = ((k.val + 1 : ℕ) : ℝ) / (N : ℝ)
      push_cast; rfl
    have hΦk_bdry : ((Δ[1] : SSet.{u}) ◁ B_sd.ι) ≫ Φk = SSet.const v := by
      apply smallSimplices_eq_const_of_eval χ
      intro w
      rw [Functor.map_comp]
      change smallEval χ ((SSet.toTop.map Φk) ((SSet.toTop.map ((Δ[1] : SSet.{u}) ◁ B_sd.ι)) w)) = _
      rw [hΦk]
      change H' (timeMap k (RealizedPrism.homeo (nerve sd.P) ((SSet.toTop.map ((Δ[1] : SSet.{u}) ◁ B_sd.ι)) w)).1,
        sd.grid.e (e_sd (RealizedPrism.homeo (nerve sd.P) ((SSet.toTop.map ((Δ[1] : SSet.{u}) ◁ B_sd.ι)) w)).2)) = _
      rw [← MonoidalCategory.id_tensorHom, RealizedPrism.homeo_naturality B_sd.ι w]
      have hmem : (SSet.toTop.map B_sd.ι) (RealizedPrism.homeo (B_sd : SSet.{u}) w).2 ∈
          Set.range (SSet.toTop.map B_sd.ι) := ⟨_, rfl⟩
      rw [hB_sd] at hmem
      change H (timeMap k (RealizedPrism.homeo (B_sd : SSet.{u}) w).1,
        hK ((SSet.toTop.map B_sd.ι) (RealizedPrism.homeo (B_sd : SSet.{u}) w).2)) =
        smallEval χ (realizedVertex v)
      have hprop := H.prop' (timeMap k (RealizedPrism.homeo (B_sd : SSet.{u}) w).1) _ hmem
      change H _ = smallEval χ (r.1 (hK _)) at hprop
      rw [hprop, r.property _ hmem]
    exact genLoop_homotopic_of_prism_map χ hK B_sd hB_sd v Φk (gSlice k.castSucc) (gSlice k.succ)
      (fun u ↦ by rw [hΦk_zero]; simp [gSlice])
      (fun u ↦ by rw [hΦk_one]; simp [gSlice])
      hΦk_bdry
  -- Chain `gSlice 0 ≃ gSlice (Fin.last N)` by induction on `k ≤ N`
  have hchain : ∀ (k : ℕ) (hk : k ≤ N),
      GenLoop.Homotopic (gSlice 0) (gSlice ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact GenLoop.Homotopic.refl _
    | succ k ih =>
        intro hk
        exact (ih (Nat.le_of_succ_le hk)).trans (hstep_hom ⟨k, hk⟩)
  have h0_to_last : GenLoop.Homotopic (gSlice 0) (gSlice (Fin.last N)) :=
    hchain N le_rfl
  have hlast_eq_const : gSlice (Fin.last N) =
      GenLoop.const (N := Fin (n + 1)) (X := (SSet.toTop.obj (smallSimplices χ : SSet.{u}) : Type u))
        (x := realizedVertex v) := by
    ext y
    change (SSet.toTop.map (sliceA (Fin.last N))) (hK.symm y) = realizedVertex v
    rw [hslice_last, toTop_const_apply]
  have hr_null : GenLoop.Homotopic r
      (GenLoop.const (N := Fin (n + 1)) (X := (SSet.toTop.obj (smallSimplices χ : SSet.{u}) : Type u))
        (x := realizedVertex v)) :=
    hr_last.trans ((hslice0_last.symm).trans (hlast_eq_const ▸ h0_to_last))
  exact Quotient.sound hr_null

/-! ### Main theorems -/

/-- For any topological space `X` and open cover `χ : P → TopologicalSpace.Opens X`, the inclusion
`smallSimplices χ ↪ TopCat.toSSet.obj (TopCat.of X)` is a weak homotopy equivalence of simplicial
sets. -/
public theorem simplicialGeometricWeakEquivalences_smallSimplices_ι
    {X : Type u} [TopologicalSpace X] {P : Type u}
    (χ : P → TopologicalSpace.Opens X) (hcov : ∀ x : X, ∃ p : P, x ∈ χ p) :
    simplicialGeometricWeakEquivalences (smallSimplices χ).ι := by
  have heval : IsWeakHomotopyEquivalence (smallEval χ) := by
    refine ⟨zerothHomotopyMap_smallEval_bijective χ hcov, fun z n ↦
      ⟨homotopyGroupMap_smallEval_injective χ hcov z n,
       homotopyGroupMap_smallEval_surjective χ hcov z n⟩⟩
  exact (IsWeakHomotopyEquivalence.comp_left_iff
    (singularEvaluationCounit_isWeakHomotopyEquivalence (TopCat.of X))
    (SSet.toTop.map (smallSimplices χ).ι).hom).1 heval

/-- For a monotone open cover `χ : P → TopologicalSpace.Opens X` whose simplex-cover posets have
weakly contractible nerves, the Borel diagonal `openCoverBorel χ hmono` maps by a weak homotopy
equivalence to `TopCat.toSSet.obj (TopCat.of X)`. -/
public theorem simplicialGeometricWeakEquivalences_openCoverBorelToSing
    {X : Type u} [TopologicalSpace X] {P : Type u} [PartialOrder P]
    (χ : P → TopologicalSpace.Opens X) (hmono : Monotone χ)
    (hcov : ∀ x : X, ∃ p : P, x ∈ χ p)
    (hcontr : ∀ {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌),
      (∃ p : P, Set.range s.down.hom ⊆ (χ p : Set X)) →
        IsWeaklyContractible (nerve { p : P // Set.range s.down.hom ⊆ (χ p : Set X) })) :
    simplicialGeometricWeakEquivalences
      (openCoverBorelToSmall χ hmono ≫ (smallSimplices χ).ι) := by
  have _ : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_openCoverBorelToSmall χ hmono (fun ⟨⟨_⟩⟩ s ↦ hcontr s.1 s.2))
    (simplicialGeometricWeakEquivalences_smallSimplices_ι χ hcov)

end

end HigherAlgebra.Topology
