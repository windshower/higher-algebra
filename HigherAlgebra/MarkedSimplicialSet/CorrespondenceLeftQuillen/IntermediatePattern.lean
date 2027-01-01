module

public import HigherAlgebra.MarkedSimplicialSet.PatternBaseChange
public import HigherAlgebra.MarkedSimplicialSet.PatternEquivalences
public import HigherAlgebra.Quasicategory.RelativeLimit
public import HigherAlgebra.Quasicategory.RelativeLimitExtension
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter3.LeftConeClassifierReduction
import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Intermediate categorical pattern on the correspondence `K`

Given maps `π : K ⟶ C` and `π' : K ⟶ C'` satisfying the hypotheses of Higher Algebra, Theorem B.4.2,
and a target-fibered object `Z : MarkedOver C'.marked`, this module establishes the fiberedness
properties of the pullback `X' = π'^* Z` over `K`:

* `X'` has a coCartesian marking for `(K.marked, π⁻¹(T))`.
* The structure map `X'.obj.hom.hom : X'.obj.left.obj ⟶ K.obj` is a categorical fibration.
* For every source diagram `d a : (D a)◁ ⟶ C` and every coCartesian section
  `s : (D a)◁ ⟶ pullback π.hom (d a)`, the base change of `X'` along `s ≫ pullback.fst π.hom (d a)`
  is classified by a limit diagram and its coCartesian sections are relative limits.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory SSet
open HigherAlgebra.Quasicategory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen

noncomputable section

/-- Pullback isomorphism induced by precomposing the base map with an isomorphism `e : B ≅ B'`. -/
private def pullbackPrecompIso {X S B B' : SSet.{u}} (f : X ⟶ S) {p : B ⟶ S} {p' : B' ⟶ S}
    (e : B ≅ B') (hp : p = e.hom ≫ p') : pullback f p ≅ pullback f p' :=
  let sq₁ : IsPullback (pullback.fst f p) (pullback.snd f p) f (e.hom ≫ p') :=
    hp ▸ IsPullback.of_hasPullback f p
  let sq₂ : IsPullback (pullback.fst f p') (pullback.snd f p' ≫ e.inv) f (e.hom ≫ p') :=
    IsPullback.of_iso (IsPullback.of_hasPullback f p') (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  IsPullback.isoIsPullback _ _ sq₁ sq₂

private theorem pullbackPrecompIso_hom_fst {X S B B' : SSet.{u}} (f : X ⟶ S) {p : B ⟶ S}
    {p' : B' ⟶ S} (e : B ≅ B') (hp : p = e.hom ≫ p') :
    (pullbackPrecompIso f e hp).hom ≫ pullback.fst f p' = pullback.fst f p := by
  dsimp only [pullbackPrecompIso]
  exact IsPullback.isoIsPullback_hom_fst _ _ _ _

private theorem pullbackPrecompIso_hom_snd {X S B B' : SSet.{u}} (f : X ⟶ S) {p : B ⟶ S}
    {p' : B' ⟶ S} (e : B ≅ B') (hp : p = e.hom ≫ p') :
    (pullbackPrecompIso f e hp).hom ≫ pullback.snd f p' = pullback.snd f p ≫ e.hom := by
  have h : (pullbackPrecompIso f e hp).hom ≫ pullback.snd f p' ≫ e.inv = pullback.snd f p := by
    dsimp only [pullbackPrecompIso]
    exact IsPullback.isoIsPullback_hom_snd _ _ _ _
  rw [← h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem isPullback_pullbackPrecompIso {X S B B' : SSet.{u}} (f : X ⟶ S) {p : B ⟶ S}
    {p' : B' ⟶ S} (e : B ≅ B') (hp : p = e.hom ≫ p') :
    IsPullback (pullbackPrecompIso f e hp).hom (pullback.snd f p) (pullback.snd f p') e.hom :=
  IsPullback.of_horiz_isIso ⟨pullbackPrecompIso_hom_snd f e hp⟩

/-- Transport `IsClassifiedByLimitDiagram` across an isomorphism `i : J ≅ J'` of cone shapes. -/
theorem isClassifiedByLimitDiagram_of_coneIso {X S J J' : SSet.{u}} {f : X ⟶ S}
    {p : simplicialLeftCone J ⟶ S} {p' : simplicialLeftCone J' ⟶ S} (i : J ≅ J')
    (hp : p = (simplicialLeftConeFunctor.mapIso i).hom ≫ p')
    (h : IsClassifiedByLimitDiagram (pullback.snd f p')) :
    IsClassifiedByLimitDiagram (pullback.snd f p) := by
  let e : simplicialLeftCone J ≅ simplicialLeftCone J' := simplicialLeftConeFunctor.mapIso i
  have sq := isPullback_pullbackPrecompIso f e hp
  obtain ⟨χ', hχ', hlim'⟩ := h
  let u := SSet.uliftFunctor.{u + 1, u}.mapIso i
  let eu : simplicialLeftCone (SSet.uliftFunctor.{u + 1, u}.obj J) ≅
      simplicialLeftCone (SSet.uliftFunctor.{u + 1, u}.obj J') :=
    simplicialLeftConeFunctor.mapIso u
  let χ : simplicialLeftCone (SSet.uliftFunctor.{u + 1, u}.obj J) ⟶ catInfinity.{u} :=
    eu.hom ≫ χ'
  have hnat : (uliftLeftConeIso.{u, u + 1} J).hom ≫ eu.hom =
      SSet.uliftFunctor.{u + 1, u}.map e.hom ≫ (uliftLeftConeIso.{u, u + 1} J').hom :=
    (HigherToposTheory.uliftLeftConeIso_naturality.{u, u + 1} i.hom).symm
  refine ⟨χ, ?_, ?_⟩
  · have hcls := hχ'.of_isPullback sq
    dsimp only [χ]
    rw [← Category.assoc, hnat, Category.assoc]
    exact hcls
  · rw [← HigherToposTheory.isRelativeLimitDiagram_terminal_iff] at hlim' ⊢
    exact isRelativeLimitDiagram_of_reindexIso u.hom (terminal.from catInfinity.{u}) χ' hlim'

/-- Transport `CocartesianSectionsAreLimits` across an isomorphism `i : J ≅ J'` of cone shapes. -/
theorem cocartesianSectionsAreLimits_of_coneIso {X S J J' : SSet.{u}} {f : X ⟶ S}
    {p : simplicialLeftCone J ⟶ S} {p' : simplicialLeftCone J' ⟶ S} (i : J ≅ J')
    (hp : p = (simplicialLeftConeFunctor.mapIso i).hom ≫ p')
    (h : CocartesianSectionsAreLimits f p') :
    CocartesianSectionsAreLimits f p := by
  let e : simplicialLeftCone J ≅ simplicialLeftCone J' := simplicialLeftConeFunctor.mapIso i
  have sq := isPullback_pullbackPrecompIso f e hp
  intro s hsp hc
  let s' : simplicialLeftCone J' ⟶ X := e.inv ≫ s
  have hs' : s' ≫ f = p' := by
    dsimp only [s']
    rw [Category.assoc, hsp, hp, Iso.inv_hom_id_assoc]
  have hc' : ∀ k : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone J',
      IsCocartesianEdgeOver f p' (k ≫ s') k := by
    intro k
    obtain ⟨w, hcoc⟩ := hc (k ≫ e.inv)
    refine ⟨by rw [Category.assoc, hs'], ?_⟩
    have sqInv : IsPullback (pullbackPrecompIso f e hp).inv (pullback.snd f p')
        (pullback.snd f p) e.inv := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      rw [Iso.inv_comp_eq, ← Category.assoc, pullbackPrecompIso_hom_snd, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hl : pullback.lift (k ≫ s') k (by rw [Category.assoc, hs']) ≫
        (pullbackPrecompIso f e hp).inv =
        pullback.lift ((k ≫ e.inv) ≫ s) (k ≫ e.inv) w := by
      apply pullback.hom_ext
      · rw [Category.assoc]
        have hfst : (pullbackPrecompIso f e hp).inv ≫ pullback.fst f p = pullback.fst f p' := by
          rw [Iso.inv_comp_eq, pullbackPrecompIso_hom_fst]
        rw [hfst, pullback.lift_fst, pullback.lift_fst, Category.assoc]
      · rw [Category.assoc, sqInv.w, pullback.lift_snd_assoc, pullback.lift_snd]
    exact HigherToposTheory.isCocartesianEdge_of_isPullback sqInv _ (hl.symm ▸ hcoc)
  have hlim' : IsRelativeLimitDiagram f s' := h s' hs' hc'
  have hs_eq : s = simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i.hom) ≫ s' := by
    dsimp only [s']
    exact (Iso.hom_inv_id_assoc e s).symm
  rw [hs_eq]
  exact isRelativeLimitDiagram_of_reindexIso i.hom f s' hlim'

/-- If `X'` has a coCartesian marking over `(K, K.marked, T'')`, `K` is a quasicategory,
`K.marked` contains all equivalences, and `T''` contains all triangles whose 01-edge is an
equivalence, then `X'.hom.hom` is a categorical fibration. -/
theorem categoricalFibrations_of_hasCocartesianMarking {K : MarkedSSet.{u}} [K.obj.Quasicategory]
    {T'' : Set ((Δ[2] : SSet.{u}) ⟶ K.obj)} {X' : MarkedSSetOver K.obj}
    (hmark : HasCocartesianMarking K.marked T'' X')
    (hKeq : ∀ e, IsEquivalenceEdge e → e ∈ K.marked)
    (hTeq : ∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T'') :
    categoricalFibrations X'.hom.hom := by
  have : InnerFibration X'.hom.hom := hmark.1
  have : X'.left.obj.Quasicategory := quasicategory_of_innerFibration X'.hom.hom
  apply SSet.categoricalFibrations_of_quasicategoryIsofibrations
  rw [LeanFormalizations.Quasicategories.quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges]
  refine ⟨hmark.1, fun x e hxe hinv ↦ ?_⟩
  have he : IsEquivalenceEdge e := (isEquivalenceEdge_iff_nonempty_invStruct e).2 hinv
  have heK : e ∈ K.marked := hKeq e he
  obtain ⟨e', h0, hp, hloc⟩ :=
    (isCocartesianFibration_pullback_snd_iff X'.hom.hom e).1 (hmark.2.1 e heK) x hxe
  have hmem : e' ∈ X'.left.marked := by
    rw [hmark.marked_eq]
    exact ⟨hp.symm ▸ heK, hloc⟩
  have heq : IsEquivalenceEdge e' :=
    (hmark.mem_iff_isEquivalenceEdge_of_image hKeq hTeq e' (hp.symm ▸ he)).1 hmem
  exact ⟨e', h0, hp, (isEquivalenceEdge_iff_nonempty_invStruct e').1 heq⟩

/-- Bundle of properties of the pullback `X' = π'^* Z` over `K` obtained from a target-fibered
object `Z` under the hypotheses of HA B.4.2. -/
structure IntermediateFiberedData {C K : MarkedSSet.{u}}
    {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)} {A : Type u} {D : A → SSet.{u}}
    {d : ∀ a, simplicialLeftCone (D a) ⟶ C.obj}
    (π : K ⟶ C) (X' : MarkedOver K.marked) : Prop where
  hasCocartesianMarking : HasCocartesianMarking K.marked {σ | σ ≫ π.hom ∈ T} X'.obj
  categoricalFibration : categoricalFibrations X'.obj.hom.hom
  limitClassified : ∀ (a : A) (s : simplicialLeftCone (D a) ⟶ pullback π.hom (d a)),
    s ≫ pullback.snd π.hom (d a) = 𝟙 _ →
    (∀ e, IsCocartesianEdge (pullback.snd π.hom (d a)) (e ≫ s)) →
    IsClassifiedByLimitDiagram (pullback.snd X'.obj.hom.hom (s ≫ pullback.fst π.hom (d a)))
  limitSections : ∀ (a : A) (s : simplicialLeftCone (D a) ⟶ pullback π.hom (d a)),
    s ≫ pullback.snd π.hom (d a) = 𝟙 _ →
    (∀ e, IsCocartesianEdge (pullback.snd π.hom (d a)) (e ≫ s)) →
    CocartesianSectionsAreLimits X'.obj.hom.hom (s ≫ pullback.fst π.hom (d a))

/-- Pullback along `π'` of a `(C', T', d')`-fibered object `Z` satisfies `IntermediateFiberedData`. -/
theorem intermediateFiberedData_pullback {C C' K : MarkedSSet.{u}}
    [C.obj.Quasicategory] [C'.obj.Quasicategory]
    {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)} {T' : Set ((Δ[2] : SSet.{u}) ⟶ C'.obj)}
    {A A' : Type u} {D : A → SSet.{u}} {D' : A' → SSet.{u}}
    {d : ∀ a, simplicialLeftCone (D a) ⟶ C.obj}
    {d' : ∀ b, simplicialLeftCone (D' b) ⟶ C'.obj}
    (hp' : IsCategoricalPattern C'.obj C'.marked T' D' d')
    (π : K ⟶ C) (π' : K ⟶ C')
    (hπ_fib : IsCategoricalFibration π.hom)
    (hKeq : ∀ e, IsEquivalenceEdge e → e ∈ K.marked)
    (hT_trans : ∀ σ, σ ≫ π.hom ∈ T → σ ≫ π'.hom ∈ T')
    (hTeq : ∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T)
    (h6 : ∀ a (s : simplicialLeftCone (D a) ⟶ pullback π.hom (d a)),
      s ≫ pullback.snd π.hom (d a) = 𝟙 _ →
      (∀ e, IsCocartesianEdge (pullback.snd π.hom (d a)) (e ≫ s)) →
      ∃ (b : A') (i : D a ≅ D' b),
        s ≫ pullback.fst π.hom (d a) ≫ π'.hom = (simplicialLeftConeFunctor.mapIso i).hom ≫ d' b)
    (Z : MarkedOver C'.marked) (hZ : IsPatternFibered C'.marked T' d' Z.obj) :
    IntermediateFiberedData (T := T) (d := d) π
      ((toOver C' ⋙ Over.pullback π' ⋙ fromOver K).obj Z) := by
  have : InnerFibration π.hom :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hπ_fib
  have : K.obj.Quasicategory := quasicategory_of_innerFibration π.hom
  let X' := (toOver C' ⋙ Over.pullback π' ⋙ fromOver K).obj Z
  have hbase := isPatternFibered_pullback (B := K) (B' := C') (T := {σ | σ ≫ π.hom ∈ T})
    (T' := T') (A := PEmpty.{1}) (K := fun α : PEmpty.{1} ↦ PEmpty.elim α)
    (p := fun α : PEmpty.{1} ↦ PEmpty.elim α)
    (A' := A') (K' := D') (p' := d') hp' π' (fun σ hσ ↦ hT_trans σ hσ)
    (fun α ↦ α.elim) Z hZ
  have hmark : HasCocartesianMarking K.marked {σ | σ ≫ π.hom ∈ T} X'.obj := hbase.1
  have hT''eq : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ≫ π.hom ∈ T := by
    intro σ hσ
    apply hTeq (σ ≫ π.hom)
    rw [← Category.assoc]
    exact (equivalenceMarkingMap π.hom).map_mem hσ
  have hcat : categoricalFibrations X'.obj.hom.hom :=
    categoricalFibrations_of_hasCocartesianMarking hmark hKeq hT''eq
  let q := ((toOver C').obj Z).hom
  have H : IsPullback (pullback.fst q π').hom (pullback.snd q π').hom q.hom π'.hom :=
    (IsPullback.of_hasPullback q π').map MarkedSSet.forget
  have : InnerFibration q.hom := hZ.1.1
  refine ⟨hmark, hcat, fun a s hs hcoc ↦ ?_, fun a s hs hcoc ↦ ?_⟩
  · change IsClassifiedByLimitDiagram (pullback.snd (pullback.snd q π').hom (s ≫ pullback.fst π.hom (d a)))
    obtain ⟨b, i, hi⟩ := h6 a s hs hcoc
    have hp_eq : (s ≫ pullback.fst π.hom (d a)) ≫ π'.hom =
        (simplicialLeftConeFunctor.mapIso i).hom ≫ d' b := by
      rw [Category.assoc, hi]
    have hcls' : IsClassifiedByLimitDiagram (pullback.snd q.hom ((s ≫ pullback.fst π.hom (d a)) ≫ π'.hom)) :=
      isClassifiedByLimitDiagram_of_coneIso i hp_eq (hZ.2.1 b)
    obtain ⟨χ, hχ, hlim⟩ := hcls'
    let pbIso : pullback (pullback.snd q π').hom (s ≫ pullback.fst π.hom (d a)) ≅
        pullback q.hom ((s ≫ pullback.fst π.hom (d a)) ≫ π'.hom) :=
      IsPullback.isoIsPullback _ _
        ((IsPullback.of_hasPullback (pullback.snd q π').hom (s ≫ pullback.fst π.hom (d a))).paste_horiz H)
        (IsPullback.of_hasPullback q.hom ((s ≫ pullback.fst π.hom (d a)) ≫ π'.hom))
    have hsq : IsPullback pbIso.hom (pullback.snd (pullback.snd q π').hom (s ≫ pullback.fst π.hom (d a)))
        (pullback.snd q.hom ((s ≫ pullback.fst π.hom (d a)) ≫ π'.hom)) (𝟙 _) := by
      apply IsPullback.of_horiz_isIso
      constructor
      rw [Category.comp_id]
      exact IsPullback.isoIsPullback_hom_snd _ _ _ _
    refine ⟨χ, ?_, hlim⟩
    have h := hχ.of_isPullback hsq
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h
  · change CocartesianSectionsAreLimits (pullback.snd q π').hom (s ≫ pullback.fst π.hom (d a))
    obtain ⟨b, i, hi⟩ := h6 a s hs hcoc
    have hp_eq : (s ≫ pullback.fst π.hom (d a)) ≫ π'.hom =
        (simplicialLeftConeFunctor.mapIso i).hom ≫ d' b := by
      rw [Category.assoc, hi]
    have hsec' : CocartesianSectionsAreLimits q.hom ((s ≫ pullback.fst π.hom (d a)) ≫ π'.hom) :=
      cocartesianSectionsAreLimits_of_coneIso i hp_eq (hZ.2.2 b)
    have hcoc_fib : IsCocartesianFibration (pullback.snd q.hom ((s ≫ pullback.fst π.hom (d a)) ≫ π'.hom)) := by
      apply hZ.1.isCocartesianFibration_pullback_snd
      · intro e
        rw [hp_eq, ← Category.assoc]
        exact (hp'.2.2 b).1 _
      · intro σ
        rw [hp_eq, ← Category.assoc]
        exact (hp'.2.2 b).2 _
    intro t ht htc
    apply isRelativeLimitDiagram_of_isPullback H
    apply hsec'
    · rw [Category.assoc, H.w, ← Category.assoc, ht]
    · intro e
      apply IsCocartesianEdgeOver.of_isLocallyCocartesianEdge hcoc_fib
      · rw [Category.assoc, Category.assoc, H.w, ← Category.assoc t, ht]
      · rw [← Category.assoc]
        exact (isLocallyCocartesianEdge_iff_of_isPullback H _).1 (htc e).isLocallyCocartesianEdge

end

end HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
