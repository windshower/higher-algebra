module

public import HigherAlgebra.MarkedSimplicialSet.MappingSpaceInclusion
public import HigherAlgebra.Operad.PreoperadModel
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.MarkedSimplicialSet.LocalMappingSpaces
import HigherAlgebra.Operad.TrivialOperad
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter3.CatInfinity
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Mapping spaces into ∞-operads as largest Kan complexes

Let `Z` be a marked ∞-operad, and let `B` be a marked simplicial set over `N(Fin∗)` whose marked
edges have inert image. The mapping space of `B` and `Z` is the largest Kan complex in the
∞-category of the maps from `B` to `Z` over `N(Fin∗)` that preserve marked edges
(`IsMarkedOperad.exists_homIsoEquivalenceCore`).

For a marked edge `a` of `B` and an equivalence `f` of maps from `B` to `Z`, the value at `(a, f)`
is a composite of a marked edge and an equivalence in `Z`. Hence it is inert
(`isInertEdge_lift_comp`).

It follows that a map `i : A ⟶ B` induces a weak equivalence of mapping spaces into `Z` if
restriction along `i` is a trivial Kan fibration from the maps over `N(Fin∗)` that preserve marked
edges to all maps over `N(Fin∗)`
(`IsMarkedOperad.simplicialGeometricWeakEquivalences_precomp`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge evalAtVertex simplicialGeometricWeakEquivalences
  trivialKanFibrations)
open LeanFormalizations.Quasicategories
  (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- Let `H` be a map from `B × K` to an ∞-category over `N(Fin∗)`. If `H` sends `(a, f(0))` and
`(a(1), f)` to inert edges, then it sends `(a, f)` to an inert edge. -/
theorem isInertEdge_lift_comp {B K Z : SSet.{u}} [Z.Quasicategory]
    {q : Z ⟶ FinitePointed.nerve.{u}} (H : B ⊗ K ⟶ Z) (a : (Δ[1] : SSet.{u}) ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ K)
    (h₁ : IsInertEdge q (lift a (SSet.const (K.δ 1 (SSet.yonedaEquiv f))) ≫ H))
    (h₂ : IsInertEdge q (lift (SSet.const (B.δ 0 (SSet.yonedaEquiv a))) f ≫ H)) :
    IsInertEdge q (lift a f ≫ H) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.symm.surjective a
  obtain ⟨f, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  rw [Equiv.apply_symm_apply] at h₁ h₂
  let e₁ : Edge (X := B ⊗ K) (B.δ 1 a, K.δ 1 f) (B.δ 0 a, K.δ 1 f) :=
    Edge.mk (a, K.σ 0 (K.δ 1 f)) (Prod.ext rfl (Edge.id _).src_eq) (Prod.ext rfl (Edge.id _).tgt_eq)
  let e₂ : Edge (X := B ⊗ K) (B.δ 0 a, K.δ 1 f) (B.δ 0 a, K.δ 0 f) :=
    Edge.mk (B.σ 0 (B.δ 0 a), f) (Prod.ext (Edge.id _).src_eq rfl) (Prod.ext (Edge.id _).tgt_eq rfl)
  let e₃ : Edge (X := B ⊗ K) (B.δ 1 a, K.δ 1 f) (B.δ 0 a, K.δ 0 f) := Edge.mk (a, f)
  let τ : Edge.CompStruct e₁ e₂ e₃ := .mk (B.σ 1 a, K.σ 0 f)
    (Prod.ext (Edge.CompStruct.compId (Edge.mk' a)).d₂ (Edge.CompStruct.idComp (Edge.mk' f)).d₂)
    (Prod.ext (Edge.CompStruct.compId (Edge.mk' a)).d₀ (Edge.CompStruct.idComp (Edge.mk' f)).d₀)
    (Prod.ext (Edge.CompStruct.compId (Edge.mk' a)).d₁ (Edge.CompStruct.idComp (Edge.mk' f)).d₁)
  have key {x y : (B ⊗ K) _⦋0⦌} (e : Edge x y) (g : (Δ[1] : SSet.{u}) ⟶ B ⊗ K)
      (hg : SSet.yonedaEquiv g = e.edge) : g ≫ H = SSet.yonedaEquiv.symm (e.map H).edge := by
    rw [Equiv.eq_symm_apply, SSet.yonedaEquiv_comp, hg]
    rfl
  have hc {X : SSet.{u}} (x : X _⦋0⦌) :
      SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) = X.σ 0 x :=
    congrArg (fun g : op ⦋0⦌ ⟶ op ⦋1⦌ ↦ X.map g x)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hl {t : (Δ[1] : SSet.{u}) ⟶ B} {t' : (Δ[1] : SSet.{u}) ⟶ K} :
      SSet.yonedaEquiv (lift t t') = (SSet.yonedaEquiv t, SSet.yonedaEquiv t') := rfl
  rw [key e₁ _ (hl.trans (by rw [Equiv.apply_symm_apply, hc]; rfl))] at h₁
  rw [key e₂ _ (hl.trans (by rw [Equiv.apply_symm_apply, hc]; rfl))] at h₂
  rw [key e₃ _ (hl.trans (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl))]
  obtain ⟨L, M, g, hg, h⟩ := isInertEdge_iff.1 h₁
  obtain ⟨M', N, g', hg', h'⟩ := isInertEdge_iff.1 h₂
  obtain rfl : M = M' :=
    congrArg (fun s : ComposableArrows FinitePointed.{u} 0 ↦ s.obj 0)
      (h.1.target.symm.trans h'.1.source)
  exact isInertEdge_iff.2 ⟨L, N, g ≫ g', MorphismProperty.comp_mem FinitePointed.inert g g' hg hg',
    h.1.comp (τ.map H) h'.1, (isCocartesianEdge_iff_of_compStruct (τ.map H) h.2).1 h'.2⟩

/-- An invertible edge of an ∞-category over `N(Fin∗)` is inert. -/
theorem isInertEdge_of_invStruct {Z : SSet.{u}} [Z.Quasicategory] (q : Z ⟶ FinitePointed.nerve.{u})
    {x y : Z _⦋0⦌} {e : Edge x y} (h : Nonempty e.InvStruct) :
    IsInertEdge q (SSet.yonedaEquiv.symm e.edge) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  refine ⟨?_, (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct q _
      (h.map fun I ↦ I.ofEq (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm))⟩
  rw [SSet.yonedaEquiv_symm_comp]
  exact mem_inertEdges_of_invStruct (e.map q) (h.map fun I ↦ I.map q)

namespace IsMarkedOperad

variable {Z : MarkedOver inertEdges.{u}}

/-- The mapping spaces into a marked ∞-operad are Kan complexes. -/
theorem kanComplex_hom (hZ : IsMarkedOperad Z) (B : MarkedOver inertEdges.{u}) :
    (B ⟶[SSet.{u}] Z).KanComplex := by
  obtain ⟨_, hZ, hZ'⟩ := hZ
  have := MarkedOver.isLocallyPresentable const_mem_inertEdges.{u}
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u}
    (C := MarkedOver inertEdges.{u})
  have : HasFiniteLimits (MarkedOver inertEdges.{u}) := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits (MarkedOver inertEdges.{u}) :=
    hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  exact HigherAlgebra.MarkedOver.kanComplex_mapping const_mem_inertEdges B
    (isLocal_leftMarkedAnodyneOver_iff_hasInertLifts.2
      ⟨(HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance, hZ', hZ.1⟩)

/-- **Mapping spaces into an ∞-operad.** Let `D` be an ∞-category that is a simplicial subset of the
maps from `B` to the marked ∞-operad `Z`. Suppose that a family of maps belongs to `D` if and only
if it lies over `N(Fin∗)` and its members preserve marked edges. Then the mapping space of `B` and
`Z` is the largest Kan complex in `D`. -/
theorem exists_homIsoEquivalenceCore (hZ : IsMarkedOperad Z) {B : MarkedOver inertEdges.{u}}
    {D : SSet.{u}} (m : D ⟶ (ihom B.obj.left.obj).obj Z.obj.left.obj) [Mono m]
    (hm : ∀ {K : SSet.{u}} (h : B.obj.left.obj ⊗ K ⟶ Z.obj.left.obj),
      (∃ g : K ⟶ D, g ≫ m = curry h) ↔ h ≫ Z.obj.hom.hom = fst _ _ ≫ B.obj.hom.hom ∧
        ∀ k : K _⦋0⦌, ∀ a ∈ B.obj.left.marked,
          a ≫ lift (𝟙 _) (SSet.const k) ≫ h ∈ Z.obj.left.marked) :
    ∃ i : (B ⟶[SSet.{u}] Z) ≅ (equivalenceCore D : SSet.{u}),
      i.hom ≫ (equivalenceCore D).ι ≫ m = homInclusion B Z := by
  have := hZ.kanComplex_hom B
  obtain ⟨_, hZ, hZ'⟩ := hZ
  have hv {K : SSet.{u}} (k : K _⦋0⦌) (a : (Δ[1] : SSet.{u}) ⟶ B.obj.left.obj)
      (h : B.obj.left.obj ⊗ K ⟶ Z.obj.left.obj) :
      a ≫ lift (𝟙 _) (SSet.const k) ≫ h = lift a (SSet.const k) ≫ h := by
    rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
  obtain ⟨g, hg⟩ := (hm (uncurry (homInclusion B Z))).2 ⟨by
    simpa only [Category.id_comp] using uncurry_comp_homInclusion_comp (𝟙 (B ⟶[SSet.{u}] Z)),
    fun k a ha ↦ by
      rw [hv]
      simpa only [Category.id_comp] using lift_comp_uncurry_mem_marked (𝟙 (B ⟶[SSet.{u}] Z)) ha _⟩
  rw [curry_uncurry] at hg
  let κ := (equivalenceCoreLiftEquiv _ _).symm g
  let c := (equivalenceCore D).ι ≫ m
  have hκ : κ ≫ c = homInclusion B Z :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m)
      ((equivalenceCoreLiftEquiv _ _).apply_symm_apply g)).trans hg)
  obtain ⟨h₁, h₂⟩ := (hm (uncurry c)).1 ⟨_, (curry_uncurry _).symm⟩
  -- the inclusion of the largest Kan complex is a family of maps of marked simplicial sets
  obtain ⟨l, hl⟩ := (exists_uncurry_comp_homInclusion_iff (uncurry c)).2 ⟨h₁, fun a ha f ↦ by
    refine hZ'.ge (isInertEdge_lift_comp _ a f (hZ'.le (hv _ a _ ▸ h₂ _ a ha)) ?_)
    let v := evalAtVertex (B.obj.left.obj.δ 0 (SSet.yonedaEquiv a)) Z.obj.left.obj
    have h : lift (SSet.const (B.obj.left.obj.δ 0 (SSet.yonedaEquiv a))) f ≫ uncurry c =
        SSet.yonedaEquiv.symm ((Edge.mk' (SSet.yonedaEquiv f)).map (c ≫ v)).edge := by
      refine Eq.trans ?_ ((Equiv.eq_symm_apply _).2 (SSet.yonedaEquiv_comp f (c ≫ v)))
      rw [HigherToposTheory.comp_evalAtVertex, ← Category.assoc, comp_lift, SSet.comp_const,
        Category.comp_id]
    rw [h]
    exact isInertEdge_of_invStruct _ ((edge_mem_equivalenceCore_iff.1 (SSet.yonedaEquiv f).2).map
      fun J ↦ (J.map (m ≫ v)).ofEq rfl)⟩
  have hl' : l ≫ homInclusion B Z = c := uncurry_injective hl
  exact ⟨⟨κ, l, by rw [← cancel_mono (homInclusion B Z), Category.assoc, hl', hκ, Category.id_comp],
    by rw [← cancel_mono c, Category.assoc, hκ, hl', Category.id_comp]⟩, hκ⟩

/-- Let `i : A ⟶ B` be a map. Suppose that restriction along `i` is a trivial Kan fibration from the
maps from `B` to the marked ∞-operad `Z` over `N(Fin∗)` that preserve marked edges to all maps from
`A` to `Z` over `N(Fin∗)`. Then `i` induces a weak equivalence of mapping spaces into `Z`. -/
theorem simplicialGeometricWeakEquivalences_precomp (hZ : IsMarkedOperad Z)
    {A B : MarkedOver inertEdges.{u}} (i : A ⟶ B) {Q : (B.obj.left.obj ⟶ Z.obj.left.obj) → Prop}
    (hQ : ∀ F, F ≫ Z.obj.hom.hom = B.obj.hom.hom →
      (Q F ↔ ∀ a ∈ B.obj.left.marked, a ≫ F ∈ Z.obj.left.marked)) {D : SSet.{u}} [D.Quasicategory]
    (m : D ⟶ (ihom A.obj.left.obj).obj Z.obj.left.obj) [Mono m]
    (hm : ∀ {K : SSet.{u}} (h : A.obj.left.obj ⊗ K ⟶ Z.obj.left.obj),
      (∃ g : K ⟶ D, g ≫ m = curry h) ↔ h ≫ Z.obj.hom.hom = fst _ _ ≫ A.obj.hom.hom)
    {E : (mapsOverSubcomplex B.obj.hom.hom Z.obj.hom.hom Q : SSet.{u}) ⟶ D}
    (hE : E ≫ m = mapsOverInclusion _ _ _ ≫ (pre i.hom.left.hom).app _)
    (hE' : trivialKanFibrations E) : simplicialGeometricWeakEquivalences (precomp i Z) := by
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hE'
  have : Z.obj.left.obj.Quasicategory := hZ.choose
  have : InnerFibration Z.obj.hom.hom :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  have := quasicategory_mapsOverSubcomplex B.obj.hom.hom Z.obj.hom.hom Q
  -- every map from `A` is the restriction of a map from `B`, so it preserves marked edges
  obtain ⟨j, hj⟩ := hZ.exists_homIsoEquivalenceCore m fun {K} h ↦
    ⟨fun hg ↦ ⟨(hm h).1 hg, fun k a ha ↦ by
      obtain ⟨g, hg⟩ := hg
      have := hE' (initial.to (Δ[0] : SSet.{u})) inferInstance
      have sq : CommSq (initial.to _) (initial.to (Δ[0] : SSet.{u})) E
        (SSet.yonedaEquiv.symm k ≫ g) := ⟨initial.hom_ext _ _⟩
      let e := sq.lift ≫ mapsOverInclusion B.obj.hom.hom Z.obj.hom.hom Q
      obtain ⟨hw, he⟩ := (exists_comp_mapsOverInclusion_iff (uncurry e)).1
        ⟨sq.lift, (curry_uncurry _).symm⟩
      let v : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
      have hv : lift (𝟙 _) (SSet.const k) ≫ h =
          i.hom.left.hom ≫ lift (𝟙 _) (SSet.const v) ≫ uncurry e := by
        have h₁ : SSet.yonedaEquiv.symm k ≫ curry h = e ≫ (pre i.hom.left.hom).app _ := by
          rw [← hg, ← Category.assoc, ← sq.fac_right, Category.assoc, hE, ← Category.assoc]
        have h₂ := congrArg (fun t ↦ lift (𝟙 _) (SSet.const v) ≫ uncurry t) h₁
        have h₃ : SSet.const v ≫ SSet.yonedaEquiv.symm k =
            (SSet.const k : A.obj.left.obj ⟶ K) := by
          rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
        dsimp only at h₂
        rwa [uncurry_natural_left, uncurry_curry, lift_whiskerLeft_assoc, h₃, uncurry_pre_app,
          lift_whiskerRight_assoc, Category.id_comp, ← Category.comp_id i.hom.left.hom,
          ← SSet.comp_const i.hom.left.hom v, ← comp_lift, Category.assoc] at h₂
      rw [hv, ← Category.assoc]
      refine (hQ _ ?_).1 (he v) _ (i.hom.left.map_mem ha)
      rw [Category.assoc, hw, lift_fst_assoc, Category.id_comp]⟩, fun h ↦ (hm _).2 h.1⟩
  obtain ⟨l, hl⟩ := hZ.exists_homIsoEquivalenceCore (mapsOverInclusion _ _ Q) fun {K} h ↦ by
    rw [exists_comp_mapsOverInclusion_iff]
    exact and_congr_right fun hw ↦ forall_congr' fun k ↦ hQ _ (by
      rw [Category.assoc, hw, lift_fst_assoc, Category.id_comp])
  have h : precomp i Z ≫ j.hom = l.hom ≫ equivalenceCoreMap E := by
    rw [← cancel_mono ((equivalenceCore D).ι ≫ m), Category.assoc, hj, precomp_comp_homInclusion,
      ← hl, Category.assoc, Category.assoc, Category.assoc, ← hE,
      ← Category.assoc (equivalenceCoreMap E), equivalenceCoreMap_ι, Category.assoc]
  have h' : precomp i Z = l.hom ≫ equivalenceCoreMap E ≫ j.inv := by
    rw [← Category.assoc, ← h, Category.assoc, j.hom_inv_id, Category.comp_id]
  rw [h']
  refine MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
    (MorphismProperty.comp_mem _ _ _ ?_ (MorphismProperty.of_isIso _ _))
  exact HigherToposTheory.simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
      (categoricalEquivalence_of_rlp_monomorphisms hE'))

end IsMarkedOperad

end HigherAlgebra.Operad
