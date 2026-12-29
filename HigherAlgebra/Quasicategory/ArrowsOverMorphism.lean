module

public import HigherAlgebra.Quasicategory.InitialObjectUndercategory
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.FixedSourceComma
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter6.ToposSectionLimits
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts

/-!
# Arrows over a morphism

Let `q : X ⟶ N(D)` be a categorical fibration to the nerve of a category, and let `α : M ⟶ N` be
the only morphism from `M` to `N`. Suppose that the fiber over `M` is contractible. Let
`e : v ⟶ one` be a coCartesian edge over `α`. We show that the arrows of `X` over `α` are equivalent
to the undercategory of `one` in the fiber over `N`
(`exists_categoricalEquivalence_arrowsOver_undercategory`).

The proof has three steps.
* The arrows over `α` with source `v` form a left fibration over the fiber over `N`, and `e` is an
  initial object of it. So these arrows are equivalent to the undercategory of `one`.
* The fiber over `M` is contractible, so the arrows with source `v` are equivalent to all arrows
  over `α`. The equivalence with the undercategory extends, because the projection of the
  undercategory is a categorical fibration.
* An arrow `f` over `α` receives a morphism from `e`. This is a square in `X`. Its two halves
  compare `f` with the arrow in the fiber that is attached to `f`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.ZeroToposDisjointCoproducts
open HigherToposTheory (IsCocartesianEdge fixedSourceComma fixedSourceCommaEquiv
  fixedSourceCommaLift fixedSourceCommaProjection nerveEdge nerveVertex overMappingSpace
  overMappingSpaceVertexEquiv simplicialUndercategory simplicialUndercategoryProjection)
open LeanFormalizations.Quasicategories (IsInitial arrowEndpoint boundaryFirstVertex
  edgeSectionEvaluation functionSpaceDiagramPoint leftFibrations sectionSpaceHomEquiv)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {D : Type u} [SmallCategory D] {M N : D}

/-! ### Cylinders in a nerve -/

/-- If there is at most one morphism `M ⟶ N`, two homotopies in the nerve from the constant map at
`M` to the constant map at `N` agree. -/
theorem nerve_cylinder_hom_ext [Subsingleton (M ⟶ N)] {K : SSet.{u}}
    {f g : K ⊗ (Δ[1] : SSet.{u}) ⟶ nerve D}
    (hf₀ : ι₀ ≫ f = SSet.const (nerveVertex M)) (hf₁ : ι₁ ≫ f = SSet.const (nerveVertex N))
    (hg₀ : ι₀ ≫ g = SSet.const (nerveVertex M)) (hg₁ : ι₁ ≫ g = SSet.const (nerveVertex N)) :
    f = g := by
  have edge {y z : (nerve D) _⦋1⦌} (hy₀ : (nerve D).δ 1 y = nerveVertex M)
      (hy₁ : (nerve D).δ 0 y = nerveVertex N) (hz₀ : (nerve D).δ 1 z = nerveVertex M)
      (hz₁ : (nerve D).δ 0 z = nerveVertex N) : y = z := by
    obtain ⟨A, B, a, rfl⟩ := ComposableArrows.mk₁_surjective y
    obtain ⟨A', B', b, rfl⟩ := ComposableArrows.mk₁_surjective z
    obtain rfl : A = M := congrArg (·.obj' 0) hy₀
    obtain rfl : B = N := congrArg (·.obj' 0) hy₁
    obtain rfl : A' = A := congrArg (·.obj' 0) hz₀
    obtain rfl : B' = B := congrArg (·.obj' 0) hz₁
    exact congrArg ComposableArrows.mk₁ (Subsingleton.elim a b)
  refine nerve_hom_ext_of_edges fun ⟨k, t⟩ ↦ ?_
  -- the values at an edge of the cylinder that lies in one of its ends
  have h₀ {h : K ⊗ (Δ[1] : SSet.{u}) ⟶ nerve D} {n : ℕ} (l : K _⦋n⦌) :
      h.app _ (l, (SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app _ l) =
        (ι₀ ≫ h).app _ l := rfl
  have h₁ {h : K ⊗ (Δ[1] : SSet.{u}) ⟶ nerve D} {n : ℕ} (l : K _⦋n⦌) :
      h.app _ (l, (SSet.const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]).app _ l) =
        (ι₁ ≫ h).app _ l := rfl
  have hc {n : ℕ} {l : K _⦋n⦌} {s : (Δ[1] : SSet.{u}) _⦋n⦌} (i : Fin 2) (h : ∀ j, s j = i) :
      s = (SSet.const (stdSimplex.obj₀Equiv.symm i) : K ⟶ Δ[1]).app _ l :=
    stdSimplex.ext _ _ h
  have ht : t 0 ≤ t 1 := stdSimplex.monotone_apply t (by decide)
  by_cases h1 : t 1 = 0
  · obtain rfl := hc (l := k) (s := t) 0 (by
      intro j; fin_cases j; exacts [le_antisymm (h1 ▸ ht) (Fin.zero_le _), h1])
    rw [h₀, h₀, hf₀, hg₀]
  by_cases h0 : t 0 = 1
  · obtain rfl := hc (l := k) (s := t) 1 (by
      intro j; fin_cases j; exacts [h0, le_antisymm (Fin.le_last _) (h0 ▸ ht)])
    rw [h₁, h₁, hf₁, hg₁]
  have source {h : K ⊗ (Δ[1] : SSet.{u}) ⟶ nerve D} (hh : ι₀ ≫ h = SSet.const (nerveVertex M)) :
      (nerve D).δ 1 (h.app _ (k, t)) = nerveVertex M := by
    refine (SSet.δ_naturality_apply h 1 (k, t)).symm.trans ?_
    change h.app _ (K.δ 1 k, (Δ[1] : SSet.{u}).δ 1 t) = _
    rw [hc (l := K.δ 1 k) (s := (Δ[1] : SSet.{u}).δ 1 t) 0 (by
      intro j; fin_cases j; exact (by decide : ∀ a : Fin 2, a ≠ 1 → a = 0) _ h0), h₀, hh]
    rfl
  have target {h : K ⊗ (Δ[1] : SSet.{u}) ⟶ nerve D} (hh : ι₁ ≫ h = SSet.const (nerveVertex N)) :
      (nerve D).δ 0 (h.app _ (k, t)) = nerveVertex N := by
    refine (SSet.δ_naturality_apply h 0 (k, t)).symm.trans ?_
    change h.app _ (K.δ 0 k, (Δ[1] : SSet.{u}).δ 0 t) = _
    rw [hc (l := K.δ 0 k) (s := (Δ[1] : SSet.{u}).δ 0 t) 1 (by
      intro j; fin_cases j; exact (by decide : ∀ a : Fin 2, a ≠ 0 → a = 1) _ h1), h₁, hh]
    rfl
  exact edge (source hf₀) (target hf₁) (source hg₀) (target hg₁)

/-! ### Families of arrows over a morphism -/

variable {X : SSet.{u}} {q : X ⟶ nerve D} {α : M ⟶ N} {K L : SSet.{u}}

/-- A map from `K` to the simplicial set of arrows over `α` is a homotopy over `α`. -/
private noncomputable def arrowsEquiv (q : X ⟶ nerve D) (α : M ⟶ N) (K : SSet.{u}) :
    (K ⟶ overMappingSpace (Over.mk (nerveEdge α)) (Over.mk q)) ≃
      {F : K ⊗ (Δ[1] : SSet.{u}) ⟶ X // F ≫ q = snd _ _ ≫ nerveEdge α} :=
  (sectionSpaceHomEquiv q (nerveEdge α) K).trans
    { toFun F := ⟨(β_ K Δ[1]).hom ≫ F.val, by
        rw [Category.assoc, F.property, ← Category.assoc,
          CartesianMonoidalCategory.braiding_hom_fst]⟩
      invFun F := ⟨(β_ K Δ[1]).inv ≫ F.val, by
        rw [Category.assoc, F.property, ← Category.assoc,
          CartesianMonoidalCategory.braiding_inv_snd]⟩
      left_inv F := Subtype.ext (Iso.inv_hom_id_assoc _ _)
      right_inv F := Subtype.ext (Iso.hom_inv_id_assoc _ _) }

private theorem arrowsEquiv_val (g : K ⟶ overMappingSpace (Over.mk (nerveEdge α)) (Over.mk q)) :
    (arrowsEquiv q α K g).val =
      (β_ K Δ[1]).hom ≫ (sectionSpaceHomEquiv q (nerveEdge α) K g).val := rfl

private theorem arrowsEquiv_comp (k : K ⟶ L)
    (g : L ⟶ overMappingSpace (Over.mk (nerveEdge α)) (Over.mk q)) :
    (arrowsEquiv q α K (k ≫ g)).val = k ▷ Δ[1] ≫ (arrowsEquiv q α L g).val := by
  rw [arrowsEquiv_val, arrowsEquiv_val, BraidedCategory.braiding_naturality_left_assoc]
  exact congrArg _ (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter
    q (nerveEdge α) g k)

private theorem comp_source_fst (g : K ⟶ overMappingSpace (Over.mk (nerveEdge α)) (Over.mk q)) :
    g ≫ edgeSectionEvaluation q (nerveEdge α) 1 ≫ pullback.fst _ _ =
      ι₀ ≫ (arrowsEquiv q α K g).val := by
  refine (LeanFormalizations.Quasicategories.edgeSectionEvaluation_fst_eq_family q _ 1 g).trans ?_
  rw [arrowsEquiv_val, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp [stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem comp_target (g : K ⟶ overMappingSpace (Over.mk (nerveEdge α)) (Over.mk q)) :
    g ≫ pullback.fst _ _ ≫ arrowEndpoint X 1 = ι₁ ≫ (arrowsEquiv q α K g).val := by
  rw [arrowsEquiv_val, ← Category.assoc, ← Category.assoc,
    LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint,
    ← LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  exact congrArg (· ≫ _) (curry_uncurry _).symm

/-- The homotopy over the point given by a vertex is the arrow given by this vertex. -/
private theorem arrowsEquiv_vertex
    (f : (overMappingSpace (Over.mk (nerveEdge α)) (Over.mk q)) _⦋0⦌) :
    (arrowsEquiv q α Δ[0] (SSet.yonedaEquiv.symm f)).val =
      snd _ _ ≫ (overMappingSpaceVertexEquiv _ _ f).left := by
  let F : (Δ[1] : SSet.{u}) ⟶ X := (overMappingSpaceVertexEquiv _ _ f).left
  have h₁ : SSet.yonedaEquiv.symm f ≫ pullback.fst ((ihom Δ[1]).map q)
      (functionSpaceDiagramPoint (nerveEdge α)) = functionSpaceDiagramPoint F := by
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
    let f' : (mapsOverSubcomplex (nerveEdge α) q fun _ ↦ True : SSet.{u}) _⦋0⦌ :=
      ⟨f, (HigherToposTheory.mem_fullSubcategory_obj_zero _ f).2 trivial⟩
    exact (Equiv.symm_apply_eq _).1 (functionSpaceVertexEquiv_symm_mapsOverInclusion f')
  have h₂ : (sectionSpaceHomEquiv q (nerveEdge α) Δ[0] (SSet.yonedaEquiv.symm f)).val =
      fst _ _ ≫ F := by
    refine (congrArg uncurry h₁).trans ?_
    have h := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint F Δ[0]
    rwa [stdSimplex.isTerminalObj₀.hom_ext (SSet.const _ : (Δ[0] : SSet.{u}) ⟶ Δ[0]) (𝟙 _),
      Category.id_comp] at h
  rw [arrowsEquiv_val, h₂]
  exact CartesianMonoidalCategory.braiding_hom_fst_assoc _ _ F

private theorem ι₀_snd_nerveEdge (α : M ⟶ N) (K : SSet.{u}) :
    (ι₀ : K ⟶ _) ≫ snd _ _ ≫ nerveEdge α = SSet.const (nerveVertex M) := by
  rw [← Category.assoc, ι₀_snd, SSet.const_comp]
  exact congrArg SSet.const (const_vertex_injective
    ((SSet.const_comp _ _).symm.trans (by rw [← stdSimplex.δ_one_eq_const, δ_one_nerveEdge])))

private theorem ι₁_snd_nerveEdge (α : M ⟶ N) (K : SSet.{u}) :
    (ι₁ : K ⟶ _) ≫ snd _ _ ≫ nerveEdge α = SSet.const (nerveVertex N) := by
  rw [← Category.assoc, ι₁_snd, SSet.const_comp]
  exact congrArg SSet.const (const_vertex_injective
    ((SSet.const_comp _ _).symm.trans (by rw [← stdSimplex.δ_zero_eq_const, δ_zero_nerveEdge])))

/-- A map with constant image in the nerve is a map to a fiber. -/
private theorem exists_fiberLift {g : K ⟶ X} (h : g ≫ q = SSet.const (nerveVertex N)) :
    ∃ t : K ⟶ nerveFiber q N, t ≫ nerveFiberι q N = g :=
  ⟨pullback.lift g (stdSimplex.isTerminalObj₀.from K) (h.trans (SSet.comp_const _ _).symm),
    pullback.lift_fst _ _ _⟩

private instance mono_nerveFiberι : Mono (nerveFiberι q N) :=
  have : Mono (SSet.const (ComposableArrows.mk₀ N) : (Δ[0] : SSet.{u}) ⟶ nerve D) :=
    ⟨fun f g _ ↦ stdSimplex.isTerminalObj₀.hom_ext f g⟩
  inferInstanceAs (Mono (pullback.fst q _))

/-! ### Arrows with a fixed source -/

/-- The homotopy given by a map to the comma object lies over `α`. -/
private theorem commaEquiv_over [Subsingleton (M ⟶ N)] {v : X _⦋0⦌}
    (hv : q.app (op ⦋0⦌) v = nerveVertex M) (a : K ⟶ fixedSourceComma v (nerveFiberι q N)) :
    (fixedSourceCommaEquiv v (nerveFiberι q N) K a).val.2 ≫ q = snd _ _ ≫ nerveEdge α := by
  obtain ⟨h₀, h₁⟩ := (fixedSourceCommaEquiv v (nerveFiberι q N) K a).property
  refine nerve_cylinder_hom_ext (M := M) (N := N) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, h₀, SSet.const_comp, hv]
  · rw [← Category.assoc, h₁, Category.assoc, pullback.condition, ← Category.assoc]
    exact SSet.comp_const _ _
  · exact ι₀_snd_nerveEdge α K
  · exact ι₁_snd_nerveEdge α K

/-- **The initial arrow.** A coCartesian edge `e : v ⟶ one` over `α` is an initial object of the
simplicial set of arrows with source `v` and target in the fiber over `N`. -/
private theorem isInitial_comma [X.Quasicategory] [Subsingleton (M ⟶ N)] {e : (Δ[1] : SSet.{u}) ⟶ X}
    (he : e ≫ q = nerveEdge α) (hc : IsCocartesianEdge q e) {v : X _⦋0⦌}
    (hv : stdSimplex.δ 1 ≫ e = SSet.const v)
    {ε : (Δ[0] : SSet.{u}) ⟶ fixedSourceComma v (nerveFiberι q N)}
    (hε : (fixedSourceCommaEquiv v (nerveFiberι q N) _ ε).val.2 = snd _ _ ≫ e) :
    IsInitial (fixedSourceComma v (nerveFiberι q N)) (SSet.yonedaEquiv ε) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have hqv : q.app (op ⦋0⦌) v = nerveVertex M := const_vertex_injective (by
    rw [← SSet.const_comp, ← hv, Category.assoc, he, δ_one_nerveEdge])
  refine LeanFormalizations.Quasicategories.isInitial_iff_boundary.2 fun n a ha ↦ ?_
  let A := fixedSourceCommaEquiv v (nerveFiberι q N) _ a
  let b : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) := SSet.const (boundaryFirstVertex n)
  have hb : b ▷ Δ[1] ≫ A.val.2 = snd _ _ ≫ e := by
    have h : b ≫ a = ε := by
      apply SSet.yonedaEquiv.injective
      rw [← ha, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have h' := congrArg (fun z ↦ (fixedSourceCommaEquiv _ _ _ z).val.2) h
    rwa [HigherToposTheory.fixedSourceCommaEquiv_precomp, hε] at h'
  obtain ⟨F, hF, hF₀, hFq⟩ := HigherToposTheory.exists_prismExtension (p := q) A.val.2
    (SSet.const v) (snd _ _ ≫ nerveEdge α) (A.property.1.trans (SSet.comp_const _ _).symm)
    (by rw [commaEquiv_over (α := α) hqv, CartesianMonoidalCategory.whiskerRight_snd_assoc])
    (by rw [ι₀_snd_nerveEdge, SSet.const_comp, hqv]) fun top sq htop ↦ by
      refine (HigherToposTheory.isPCocartesianEdge_iff_hasLift_initialPrism q e).1
        ((HigherToposTheory.isPCocartesianEdge_iff_shared _ _).2
          ((HigherToposTheory.isCocartesianEdge_iff_shared _ _).1 hc)) n sq ?_
      -- the vertical edge at the first vertex lies in the side of the prism
      have hV : HigherToposTheory.initialPrismVerticalEdge.{u} n =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ b ▷ Δ[1] ≫
            Subcomplex.unionProd.ι₂ _ _ := by
        apply (cancel_mono (HigherToposTheory.initialPrism (n + 1)).ι).1
        rw [HigherToposTheory.initialPrismVerticalEdge_ι]
        rfl
      refine (congrArg (· ≫ top) hV).trans ?_
      have h := congrArg (fun z ↦ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (𝟙 (Δ[1] : SSet.{u})) ≫ b ▷ Δ[1] ≫ z) htop
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
        (h.trans ?_)
      rw [hb, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
  obtain ⟨t, ht⟩ := exists_fiberLift (q := q) (N := N) (g := ι₁ ≫ F)
    (by rw [Category.assoc, hFq, ι₁_snd_nerveEdge])
  refine ⟨fixedSourceCommaLift t F hF₀ ht.symm, HigherToposTheory.fixedSourceComma_hom_ext ?_⟩
  rw [HigherToposTheory.fixedSourceCommaEquiv_precomp, HigherToposTheory.fixedSourceCommaEquiv_lift]
  refine Prod.ext ((cancel_mono (nerveFiberι q N)).1 ?_) hF
  rw [Category.assoc, ht, ← A.property.2, ← hF, SSet.ι₁_comp_assoc]

/-- **Arrows with a fixed source.** Suppose that the fiber over `M` is contractible. Then the
inclusion of the arrows over `α` with source `v` in all arrows over `α` is an equivalence. -/
private theorem exists_commaInclusion [X.Quasicategory] [Subsingleton (M ⟶ N)]
    (hq : categoricalFibrations q)
    (hM : categoricalEquivalences (stdSimplex.isTerminalObj₀.from (nerveFiber q M)))
    {v : X _⦋0⦌} (hv : q.app (op ⦋0⦌) v = nerveVertex M) :
    ∃ j : fixedSourceComma v (nerveFiberι q N) ⟶
        overMappingSpace (Over.mk (nerveEdge α)) (Over.mk q),
      Mono j ∧ categoricalEquivalences j ∧ ∀ (K : SSet.{u}) (a : K ⟶ _),
        (arrowsEquiv q α K (a ≫ j)).val =
          (fixedSourceCommaEquiv v (nerveFiberι q N) K a).val.2 := by
  let j := (arrowsEquiv q α _).symm
    ⟨(fixedSourceCommaEquiv v (nerveFiberι q N) _ (𝟙 _)).val.2, commaEquiv_over hv _⟩
  have hj (K : SSet.{u}) (a : K ⟶ _) : (arrowsEquiv q α K (a ≫ j)).val =
      (fixedSourceCommaEquiv v (nerveFiberι q N) K a).val.2 := by
    rw [arrowsEquiv_comp, Equiv.apply_symm_apply]
    have h := congrArg Prod.snd
      (HigherToposTheory.fixedSourceCommaEquiv_precomp v (nerveFiberι q N) a (𝟙 _))
    rw [Category.comp_id] at h
    exact h.symm
  have ext {K : SSet.{u}} {a a' : K ⟶ fixedSourceComma v (nerveFiberι q N)}
      (h : a ≫ j = a' ≫ j) : a = a' := by
    have h₂ : (fixedSourceCommaEquiv v (nerveFiberι q N) K a).val.2 =
        (fixedSourceCommaEquiv v (nerveFiberι q N) K a').val.2 := by rw [← hj, ← hj, h]
    refine HigherToposTheory.fixedSourceComma_hom_ext
      (Prod.ext ((cancel_mono (nerveFiberι q N)).1 ?_) h₂)
    rw [← (fixedSourceCommaEquiv v (nerveFiberι q N) K a).property.2,
      ← (fixedSourceCommaEquiv v (nerveFiberι q N) K a').property.2, h₂]
  refine ⟨j, ⟨fun _ _ ↦ ext⟩, ?_, hj⟩
  -- the inclusion is the base change of a point along the evaluation at the source
  let P := pullback q (stdSimplex.δ 1 ≫ nerveEdge α)
  let c : overMappingSpace (Over.mk (nerveEdge α)) (Over.mk q) ⟶ P :=
    edgeSectionEvaluation q (nerveEdge α) 1
  have hP : P.Quasicategory ∧ categoricalEquivalences (stdSimplex.isTerminalObj₀.from P) := by
    have h (x : (Δ[0] : SSet.{u}) ⟶ nerve D) (hx : x = SSet.const (nerveVertex M)) :
        (pullback q x).Quasicategory ∧
          categoricalEquivalences (stdSimplex.isTerminalObj₀.from (pullback q x)) := by
      subst hx
      exact ⟨quasicategory_nerveFiber q M, hM⟩
    exact h _ (δ_one_nerveEdge α)
  have := hP.1
  let w : (Δ[0] : SSet.{u}) ⟶ P := pullback.lift (SSet.const v) (𝟙 _) (by
    rw [SSet.const_comp, hv, Category.id_comp, δ_one_nerveEdge])
  have hw : categoricalEquivalences w := by
    refine categoricalEquivalences.of_postcomp _ _ hP.2 ?_
    rw [stdSimplex.isTerminalObj₀.hom_ext (w ≫ _) (𝟙 _)]
    exact MorphismProperty.of_isIso categoricalEquivalences _
  have hcP {K : SSet.{u}} (g : K ⟶ overMappingSpace (Over.mk (nerveEdge α)) (Over.mk q)) :
      g ≫ c = stdSimplex.isTerminalObj₀.from _ ≫ w ↔
        ι₀ ≫ (arrowsEquiv q α K g).val = SSet.const v := by
    have h : (g ≫ c) ≫ pullback.fst _ _ = ι₀ ≫ (arrowsEquiv q α K g).val :=
      (Category.assoc _ _ _).trans (comp_source_fst g)
    have h' : (stdSimplex.isTerminalObj₀.from K ≫ w) ≫ pullback.fst _ _ = SSet.const v := by
      rw [Category.assoc, pullback.lift_fst, SSet.comp_const]
    refine ⟨fun hg ↦ by rw [← h, hg, h'], fun hg ↦ pullback.hom_ext (h.trans (hg.trans h'.symm))
      (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have sq : IsPullback (stdSimplex.isTerminalObj₀.from _) j w c := by
    have hw : stdSimplex.isTerminalObj₀.from _ ≫ w = j ≫ c := by
      refine ((hcP j).2 ?_).symm
      rw [← Category.id_comp j, hj]
      exact (fixedSourceCommaEquiv v (nerveFiberι q N) _ (𝟙 _)).property.1
    have hl (s : PullbackCone w c) : ∃ l : s.pt ⟶ fixedSourceComma v (nerveFiberι q N),
        l ≫ j = s.snd := by
      have h₀ : ι₀ ≫ (arrowsEquiv q α _ s.snd).val = SSet.const v :=
        (hcP _).1 (s.condition.symm.trans
          (congrArg (· ≫ w) (stdSimplex.isTerminalObj₀.hom_ext _ _)))
      obtain ⟨t, ht⟩ := exists_fiberLift (q := q) (N := N)
        (g := ι₁ ≫ (arrowsEquiv q α _ s.snd).val)
        (by rw [Category.assoc, (arrowsEquiv q α _ s.snd).property, ι₁_snd_nerveEdge])
      refine ⟨fixedSourceCommaLift t _ h₀ ht.symm, (arrowsEquiv q α _).injective
        (Subtype.ext ?_)⟩
      rw [hj, HigherToposTheory.fixedSourceCommaEquiv_lift]
    choose l hl using hl
    exact ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ l (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) hl
      fun s m _ hm ↦ ext (hm.trans (hl s).symm)⟩⟩
  have hc : quasicategoryIsofibrations c := by
    refine (categoricalFibrations_iff_quasicategoryIsofibrations c).1 ?_
    exact categoricalFibrations.comp_mem _ _
      (HigherToposTheory.categoricalFibrations_sectionSpaceRestriction hq _)
      (MorphismProperty.of_isIso categoricalFibrations _)
  exact HigherToposTheory.categoricalEquivalences_of_pullbackMap (r := w) (p := 𝟙 P) (q := 𝟙 _)
    sq (IsPullback.of_vert_isIso ⟨rfl⟩ : IsPullback c (𝟙 _) (𝟙 P) c) hc hc rfl
    ((Category.comp_id _).trans (Category.id_comp _).symm) hw
    (MorphismProperty.of_isIso categoricalEquivalences _)
    (MorphismProperty.of_isIso categoricalEquivalences _) sq.w.symm rfl

/-! ### The comparison with the undercategory -/

/-- In a triangle, the last edge can be replaced by an equivalent edge. -/
private theorem exists_triangle_of_triangle [X.Quasicategory] {τ ρ : (Δ[2] : SSet.{u}) ⟶ X}
    {y : X _⦋0⦌} (h : stdSimplex.δ 0 ≫ τ = stdSimplex.δ 0 ≫ ρ)
    (hρ : stdSimplex.δ 2 ≫ ρ = SSet.const y) :
    ∃ τ' : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 2 ≫ τ' = stdSimplex.δ 2 ≫ τ ∧
      stdSimplex.δ 0 ≫ τ' = stdSimplex.δ 1 ≫ ρ ∧ stdSimplex.δ 1 ≫ τ' = stdSimplex.δ 1 ≫ τ := by
  let a := SSet.yonedaEquiv τ
  let b := SSet.yonedaEquiv ρ
  have face {i j : Fin 3} {τ₁ τ₂ : (Δ[2] : SSet.{u}) ⟶ X}
      (h : stdSimplex.δ i ≫ τ₁ = stdSimplex.δ j ≫ τ₂) :
      X.δ i (SSet.yonedaEquiv τ₁) = X.δ j (SSet.yonedaEquiv τ₂) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, h]
  have hba : X.δ 0 b = X.δ 0 a := (face h).symm
  have hs (s : X _⦋2⦌) : X.δ 1 (X.δ 1 s) = X.δ 1 (X.δ 2 s) ∧ X.δ 0 (X.δ 1 s) = X.δ 0 (X.δ 0 s) ∧
      X.δ 1 (X.δ 0 s) = X.δ 0 (X.δ 2 s) :=
    ⟨(ConcreteCategory.congr_hom (X.δ_comp_δ (i := (1 : Fin 2)) (j := 1) le_rfl) s).symm,
      ConcreteCategory.congr_hom (X.δ_comp_δ (i := (0 : Fin 2)) (j := 0) le_rfl) s,
      (ConcreteCategory.congr_hom (X.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide)) s).symm⟩
  let e₀₁ : Edge (X.δ 1 (X.δ 2 a)) (X.δ 0 (X.δ 2 a)) := .mk (X.δ 2 a) rfl rfl
  let e₁₂ : Edge (X.δ 0 (X.δ 2 a)) (X.δ 0 (X.δ 0 a)) := .mk (X.δ 0 a) (hs a).2.2 rfl
  let e₀₂ : Edge (X.δ 1 (X.δ 2 a)) (X.δ 0 (X.δ 0 a)) := .mk (X.δ 1 a) (hs a).1 (hs a).2.1
  have hb₂ : X.δ 2 b = X.σ 0 y := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hρ]
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map φ.op y) (SimplexCategory.isTerminalZero.hom_ext _ _)
  have hy : y = X.δ 0 (X.δ 2 a) := by
    rw [← (hs a).2.2, ← hba, (hs b).2.2, hb₂]
    exact (ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := 0)) y).symm
  subst hy
  let g : Edge (X.δ 0 (X.δ 2 a)) (X.δ 0 (X.δ 0 a)) := .mk (X.δ 1 b)
    ((hs b).1.trans ((congrArg (X.δ 1) hb₂).trans
      (ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := 0)) _)))
    ((hs b).2.1.trans (congrArg (X.δ 0) hba))
  have h₁ := HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := e₀₁) (e₁₂ := e₁₂)
    (e₀₂ := e₀₂) a rfl rfl rfl)
  have h₂ := HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := Edge.id _) (e₁₂ := e₁₂)
    (e₀₂ := g) b hb₂ hba rfl)
  rw [HomotopyCategory.homMk_id, Category.id_comp] at h₂
  rw [h₂] at h₁
  obtain ⟨s⟩ := nonempty_compStruct_iff.2 h₁
  refine ⟨SSet.yonedaEquiv.symm s.simplex, ?_, ?_, ?_⟩ <;>
    apply SSet.yonedaEquiv.injective <;>
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exacts [s.d₂, s.d₀, s.d₁]

/-- **Arrows over a morphism.** Let `q` be a categorical fibration to the nerve of a category in
which `α` is the only morphism `M ⟶ N`. Suppose that the fiber over `M` is contractible, and let `e`
be a coCartesian edge over `α` with target `one`. Then the arrows over `α` are equivalent to the
undercategory of `one` in the fiber over `N`. -/
theorem exists_categoricalEquivalence_arrowsOver_undercategory [X.Quasicategory]
    [Subsingleton (M ⟶ N)] (hq : categoricalFibrations q)
    (hM : categoricalEquivalences (stdSimplex.isTerminalObj₀.from (nerveFiber q M)))
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : e ≫ q = nerveEdge α) (hc : IsCocartesianEdge q e)
    {one : (nerveFiber q N) _⦋0⦌} (h₁ : stdSimplex.δ 0 ≫ e = SSet.const one ≫ nerveFiberι q N) :
    ∃ G : overMappingSpace (Over.mk (nerveEdge α)) (Over.mk q) ⟶
        simplicialUndercategory (SSet.const one : (Δ[0] : SSet.{u}) ⟶ nerveFiber q N),
      categoricalEquivalences G ∧
      G ≫ simplicialUndercategoryProjection _ ≫ nerveFiberι q N =
        pullback.fst _ _ ≫ arrowEndpoint X 1 ∧
      ∀ f : (overMappingSpace (Over.mk (nerveEdge α)) (Over.mk q)) _⦋0⦌,
        ∃ σ τ : (Δ[2] : SSet.{u}) ⟶ X,
        stdSimplex.δ 0 ≫ σ =
          (overMappingSpaceVertexEquiv (Over.mk (nerveEdge α)) (Over.mk q) f).left ∧
        stdSimplex.δ 2 ≫ τ = e ∧
        stdSimplex.δ 0 ≫ τ = undercategoryArrow (G.app (op ⦋0⦌) f) ≫ nerveFiberι q N ∧
        stdSimplex.δ 1 ≫ σ = stdSimplex.δ 1 ≫ τ ∧
        stdSimplex.δ 2 ≫ σ ≫ q = SSet.const (nerveVertex M) := by
  -- the coCartesian edge as an arrow with fixed source
  obtain ⟨v, hv⟩ : ∃ v : X _⦋0⦌, stdSimplex.δ 1 ≫ e = SSet.const v :=
    ⟨SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e),
      (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)⟩
  have hqv : q.app (op ⦋0⦌) v = nerveVertex M := const_vertex_injective (by
    rw [← SSet.const_comp, ← hv, Category.assoc, he, δ_one_nerveEdge])
  have hs (i : Fin 2) : lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      snd _ _ ≫ e = SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ e :=
    CartesianMonoidalCategory.lift_snd_assoc _ _ _
  let ε : (Δ[0] : SSet.{u}) ⟶ fixedSourceComma v (nerveFiberι q N) :=
    fixedSourceCommaLift (SSet.const one) (snd _ _ ≫ e)
      ((hs 0).trans (by rw [← hv, stdSimplex.δ_one_eq_const]))
      ((hs 1).trans (by rw [← h₁, stdSimplex.δ_zero_eq_const]))
  have hε : (fixedSourceCommaEquiv v (nerveFiberι q N) _ ε).val = (SSet.const one, snd _ _ ≫ e) :=
    HigherToposTheory.fixedSourceCommaEquiv_lift _ _ _ _
  have hinit := isInitial_comma he hc hv (congrArg Prod.snd hε)
  obtain ⟨j, hj, hje, hjv⟩ := exists_commaInclusion (α := α) hq hM hqv
  -- the target of an arrow
  obtain ⟨t, ht⟩ := exists_fiberLift (q := q) (N := N)
    (g := (pullback.fst _ _ : overMappingSpace (Over.mk (nerveEdge α)) (Over.mk q) ⟶ _) ≫
      arrowEndpoint X 1) (by
        have h := comp_target (𝟙 (overMappingSpace (Over.mk (nerveEdge α)) (Over.mk q)))
        rw [Category.id_comp] at h
        rw [h, Category.assoc, (arrowsEquiv q α _ _).property, ι₁_snd_nerveEdge])
  have hjt : j ≫ t = fixedSourceCommaProjection v (nerveFiberι q N) := by
    rw [← cancel_mono (nerveFiberι q N), Category.assoc, ht, comp_target, ← Category.id_comp j, hjv,
      (fixedSourceCommaEquiv v (nerveFiberι q N) _ (𝟙 _)).property.2]
    rw [HigherToposTheory.fixedSourceCommaEquiv_fst, Category.id_comp]
  -- the comparison on arrows with fixed source and its extension
  have hp : leftFibrations (fixedSourceCommaProjection v (nerveFiberι q N)) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (LeanFormalizations.Quasicategories.leftFibrations_fixedSourceArrowsTarget v)
  have hεt : (fixedSourceCommaProjection v (nerveFiberι q N)).app (op ⦋0⦌) (SSet.yonedaEquiv ε) =
      one := by
    rw [← SSet.yonedaEquiv_comp, ← HigherToposTheory.fixedSourceCommaEquiv_fst, hε,
      SSet.yonedaEquiv_const]
  obtain ⟨G₀, hG₀, hG₀p, hG₀ε⟩ := exists_categoricalEquivalence_undercategory hp hinit hεt
  let π := simplicialUndercategoryProjection (SSet.const one : (Δ[0] : SSet.{u}) ⟶ nerveFiber q N)
  have hπ : categoricalFibrations π :=
    HigherToposTheory.categoricalFibrations_of_isLeftFibration
      (HigherToposTheory.isLeftFibration_simplicialUndercategoryProjection _)
  have := hπ j ⟨hj, hje⟩
  have w : CommSq G₀ j π t := ⟨hG₀p.trans hjt.symm⟩
  have hG₁ : j ≫ w.lift = G₀ := w.fac_left
  have hG₂ : w.lift ≫ π = t := w.fac_right
  refine ⟨w.lift, categoricalEquivalences.of_precomp _ _ hje (by rwa [hG₁]), ?_, fun f ↦ ?_⟩
  · rw [← Category.assoc, hG₂, ht]
  -- an edge `S` from the coCartesian edge to `f`
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have : (overMappingSpace (Over.mk (nerveEdge α)) (Over.mk q)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q _
  have : (fixedSourceComma v (nerveFiberι q N)).Quasicategory := by
    have hp' := (HigherToposTheory.isLeftFibration_iff_leftFibrations _).2 hp
    have : InnerFibration (fixedSourceCommaProjection v (nerveFiberι q N)) :=
      ⟨fun _ _ _ ⟨i, _, hi⟩ ↦ hp' _ i hi⟩
    exact quasicategory_of_innerFibration (fixedSourceCommaProjection v (nerveFiberι q N))
  have hinit' := (isInitial_iff_of_categoricalEquivalences hje _).1 hinit
  obtain ⟨s, hs₁, hs₀⟩ := hinit'.exists_hom f
  let S := SSet.yonedaEquiv.symm s
  let T := (arrowsEquiv q α _ S).val
  have hTq : T ≫ q = snd _ _ ≫ nerveEdge α := (arrowsEquiv q α _ S).property
  have hS₁ : stdSimplex.δ 1 ≫ S = ε ≫ j := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, hs₁, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
  have hS₀ : stdSimplex.δ 0 ≫ S = SSet.yonedaEquiv.symm f := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, hs₀]
  have hT₀ : stdSimplex.δ 1 ▷ Δ[1] ≫ T = snd _ _ ≫ e := by
    rw [← arrowsEquiv_comp, hS₁, hjv, hε]
  have hT₁ : stdSimplex.δ 0 ▷ Δ[1] ≫ T = snd _ _ ≫
      (overMappingSpaceVertexEquiv (Over.mk (nerveEdge α)) (Over.mk q) f).left := by
    rw [← arrowsEquiv_comp, hS₀, arrowsEquiv_vertex]
  have hT : ι₁ ≫ T = (S ≫ t) ≫ nerveFiberι q N := by
    rw [Category.assoc, ht, comp_target]
  -- its image in the undercategory gives a triangle in the fiber
  have := HigherToposTheory.quasicategory_simplicialUndercategory
    (SSet.const one : (Δ[0] : SSet.{u}) ⟶ nerveFiber q N)
  let s' : Edge (G₀.app (op ⦋0⦌) (SSet.yonedaEquiv ε)) (w.lift.app (op ⦋0⦌) f) :=
    Edge.mk (SSet.yonedaEquiv (S ≫ w.lift)) (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% hS₁, hG₁, SSet.yonedaEquiv_comp]) (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% hS₀, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply])
  obtain ⟨ρ, hρ₂, hρ₁, hρ₀⟩ := exists_triangle_of_undercategoryEdge s'
  have hρ₀' : stdSimplex.δ 0 ≫ ρ = S ≫ t := by
    have h : s'.edge = SSet.yonedaEquiv (S ≫ w.lift) := Edge.mk_edge _ _ _
    rw [hρ₀, h, Equiv.symm_apply_apply, Category.assoc, hG₂]
  -- the two halves of the family of arrows given by `S`
  have face₂ : stdSimplex.δ 2 ≫ triangle01.{u} ≫ T = e := by
    have h : stdSimplex.δ 2 ≫ triangle01.{u} =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ stdSimplex.δ 1 ▷ Δ[1] := by
      apply CartesianMonoidalCategory.hom_ext <;> simp only [triangle01, Category.assoc,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_whiskerRight] <;> decide
    rw [reassoc_of% h, hT₀, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
  have face₀ : stdSimplex.δ 0 ≫ triangle01.{u} ≫ T = stdSimplex.δ 0 ≫ ρ ≫ nerveFiberι q N := by
    have h : stdSimplex.δ 0 ≫ triangle01.{u} = ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp only [triangle01, Category.assoc,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd, ι₁_fst, ι₁_snd]
        <;> decide
    rw [reassoc_of% h, hT, ← hρ₀', Category.assoc]
  have face₀' : stdSimplex.δ 0 ≫ triangle10.{u} ≫ T =
      (overMappingSpaceVertexEquiv (Over.mk (nerveEdge α)) (Over.mk q) f).left := by
    have h : stdSimplex.δ 0 ≫ triangle10.{u} =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ stdSimplex.δ 0 ▷ Δ[1] := by
      apply CartesianMonoidalCategory.hom_ext <;> simp only [triangle10, Category.assoc,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_whiskerRight] <;> decide
    rw [reassoc_of% h, hT₁]
    exact CartesianMonoidalCategory.lift_snd_assoc _ _ _ |>.trans (Category.id_comp _)
  have face₂' : stdSimplex.δ 2 ≫ triangle10.{u} = ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp only [triangle10, Category.assoc,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd, ι₀_fst, ι₀_snd]
      <;> decide
  obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ := exists_triangle_of_triangle (τ := triangle01 ≫ T)
    (ρ := ρ ≫ nerveFiberι q N) (y := (nerveFiberι q N).app (op ⦋0⦌) one) face₀
    (by rw [reassoc_of% hρ₂, hG₀ε, SSet.const_comp])
  refine ⟨triangle10 ≫ T, τ, face₀', hτ₂.trans face₂, ?_, ?_, ?_⟩
  · rw [hτ₀, reassoc_of% hρ₁]
  · rw [hτ₁, δ₁_triangle10_assoc, δ₁_triangle01_assoc]
  · rw [Category.assoc, hTq, reassoc_of% face₂', ι₀_snd_nerveEdge]

end HigherAlgebra.Quasicategory
