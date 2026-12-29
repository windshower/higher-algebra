module

public import HigherAlgebra.Stable.LeftCompletionFunctor
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.FullSubcategory
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.LeftCompletion
import HigherAlgebra.Stable.LocalizedCofibers
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.LocalizationIntersection
import HigherToposTheory.Chapter6.RepresentedConeLocality
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# The comparison with the left completion

Let `C` be a stable quasicategory with a t-structure whose classes `C≥0` and `C≤0` are `P` and `Q`,
and let `θ` be a canonical functor from `C` to its left completion. It sends `x` to the tower of the
truncations `τ≤-n x`. We prove that `θ` is exact, that it preserves the two classes of the
t-structures, and that it restricts to an equivalence from `C≤c` to the towers with values in `C≤c`
for each integer `c`.

The natural transformation from `x` to `τ≤-n x` is a map from the constant diagram on `x` to the
tower `θ x`. Its fiber is in `C≥1-n` at `n`, so that the maps to all towers invert it. The constant
diagrams on a cofiber sequence of `C` form a pushout square in `Fun(ℤ, C)`. It follows that `θ`
sends the cofiber sequence to a pushout square in the left completion.

The inverse of `θ` on `C≤-k` is the evaluation at `k`. For `x` in `C≤-k` the map `x ⟶ τ≤-k x` is an
equivalence. For a tower `x` with values in `C≤-k` the maps from `x k` to `x (max n k)` and to
`τ≤-n (x k)` are both localizations with respect to `C≤-n`, so that these two diagrams are
equivalent. The maps `x n ⟶ x (max n k)` are equivalences.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda
  areHomotopic_of_comp_fullSubcategory_ι)
open LeanFormalizations.Quasicategories (IsZero)
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

omit [C.Quasicategory] in
/-- For a canonical functor `θ` the maps `x ⟶ θ x n` form a natural transformation from the
constant diagram on `x` to `θ x`. -/
theorem IsLeftCompletionFunctor.exists_homotopy {θ : C ⟶ leftCompletion Q}
    (hθ : IsLeftCompletionFunctor Q θ) :
    ∃ κ : SSet.Homotopy (curry (snd intNerve.{u} C)) (θ ≫ (leftCompletion Q).ι),
      ∀ (n : ℤ) (x : C _⦋0⦌), IsLocalizationMorphism (shift Q (-n))
        (SSet.yonedaEquiv.symm ((homEdge κ x).map (evalAtVertex (intVertex n) C)).edge) := by
  obtain ⟨η, hη⟩ := hθ
  let κ : C ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom intNerve.{u}).obj C := curry ((α_ _ _ _).inv ≫ η.h)
  have h (i : Fin 2) : lift (𝟙 C) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ κ =
      curry (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ η.h) := by
    rw [← curry_natural_left, ← Category.assoc]
    rfl
  refine ⟨⟨κ, (h 0).trans (congrArg curry η.h₀),
    (h 1).trans ((congrArg curry η.h₁).trans (curry_uncurry _)),
      ((SSet.Subcomplex.isInitialBot (X := C)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩, fun n x ↦ ?_⟩
  · refine (congrArg (IsLocalizationMorphism _) ?_).mpr (hη n x)
    rw [yonedaEquiv_symm_edge_map]
    refine (congrArg (· ≫ evalAtVertex (intVertex n) C) (homEdge_yoneda _ _)).trans ?_
    rw [Category.assoc, comp_evalAtVertex, uncurry_curry]
    rfl

/-- A localization of a zero object is a zero object. -/
private theorem isZero_of_isLocalizationMorphism (hC : IsStable C)
    {B : ObjectProperty C.HomotopyCategory} {x y : C _⦋0⦌} {f : Edge x y}
    (hf : IsLocalizationMorphism B (SSet.yonedaEquiv.symm f.edge)) (hx : IsZero C x) :
    IsZero C y :=
  hC.isZero_of_subsingleton ⟨fun _ _ ↦
    (hf.bijective_homMk_comp hf.prop_target).1 (hom_ext_of_isZero_left hx _ _)⟩

omit [C.Quasicategory] in
private theorem curry_snd_comp_evalAtVertex {K : SSet.{u}} (k : K _⦋0⦌) :
    curry (snd K C) ≫ evalAtVertex k C = 𝟙 C := by
  rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]

/-- The functor from `C` to the constant diagrams on `C` is exact. -/
private theorem isExact_curry_snd (hC : IsStable C) (K : SSet.{u}) : IsExact (curry (snd K C)) := by
  have hz (x : C _⦋0⦌) (hx : IsZero C x) : IsZero _ ((curry (snd K C)).app (op ⦋0⦌) x) := by
    refine (isZero_functionSpace_iff hC _).2 fun k ↦ ?_
    have := ConcreteCategory.congr_hom (congr_app (curry_snd_comp_evalAtVertex (C := C) k)
      (op ⦋0⦌)) x
    exact (congrArg (IsZero C) this).mpr hx
  refine ⟨hz, fun σ hσ ↦ ⟨hz _ hσ.1, (isPullbackSquare_functionSpace_iff hC _).2 fun k ↦ ?_⟩⟩
  rw [Category.assoc, curry_snd_comp_evalAtVertex, Category.comp_id]
  exact hσ.2

/-- **Exactness of the functor to the left completion.** A canonical functor from a stable
quasicategory with a t-structure to its left completion is exact. -/
theorem IsLeftCompletionFunctor.isExact (hC : IsStable C) (h : IsTStructure P Q)
    {θ : C ⟶ leftCompletion Q} (hθ : IsLeftCompletionFunctor Q θ) : IsExact θ := by
  have hE := hC.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (leftCompletion Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hT := h.isStable_leftCompletion hC
  obtain ⟨κ, hκ⟩ := hθ.exists_homotopy
  have hz (x : C _⦋0⦌) (hx : IsZero C x) :
      IsZero (leftCompletion Q : SSet.{u}) (θ.app (op ⦋0⦌) x) := by
    refine isZero_of_isZero_fullSubcategory_ι ((isZero_functionSpace_iff hC _).2 fun k ↦ ?_)
    have := isZero_of_isLocalizationMorphism hC (hκ (level k) x)
      ((isExact_evalAtVertex hC _).isZero_app ((isExact_curry_snd hC _).isZero_app hx))
    rwa [intVertex_level] at this
  refine ⟨hz, fun σ hσ ↦ (hT.isFiberSequence_iff_isCofiberSequence _).2 ⟨hz _ hσ.1, ?_⟩⟩
  let w : (Δ[1] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ (ihom intNerve.{u}).obj C :=
    (β_ _ _).hom ≫ (σ ▷ Δ[1]) ≫ κ.h
  have hw (i : Fin 2) : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ w =
      σ ≫ lift (𝟙 C) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ κ.h := rfl
  refine isPushoutSquare_fullSubcategory_of_arrowsInvertedBy
    (hE.admitsFiniteColimits (Λ[2, 0] : SSet.{u})) (i := 1) (j := 0) (by decide) w
    ((hw 1).trans (congrArg (σ ≫ ·) κ.h₁)) ?_ fun x ↦ ?_
  · refine (congrArg IsPushoutSquare ((hw 0).trans (congrArg (σ ≫ ·) κ.h₀))).mpr ?_
    exact ((hE.isFiberSequence_iff_isCofiberSequence _).1 ((isExact_curry_snd hC _).2 σ hσ)).2
  · have hx : lift (𝟙 _) (SSet.const x) ≫ w =
        SSet.yonedaEquiv.symm (homEdge κ (σ.app (op ⦋0⦌) x)).edge := by
      have : lift (𝟙 _) (SSet.const x) ≫ w = lift (SSet.const x ≫ σ) (𝟙 _) ≫ κ.h := rfl
      rw [homEdge_yoneda, this, SSet.const_comp]
    rw [hx]
    obtain ⟨a, k, hk⟩ := hE.exists_hasFiberSequence_left (homEdge κ (σ.app (op ⦋0⦌) x))
    refine hk.mem_arrowsInvertedBy hE fun z hz ↦ ?_
    refine (h.isTruncationPair_diagonalShift hC 0).isWeaklyContractible_leftMappingSpace hE ?_
      ((mem_leftCompletion_iff hC h z).1 ((mem_fullSubcategory_obj_zero _ _).2 hz)).1
    refine diagonalShift_iff.2 fun n ↦ ?_
    rw [← evalAtVertex_app_eq_towerValue, show (0 + 1 - n : ℤ) = -n + 1 by ring]
    exact (h.isTruncationPair_add_one hC (-n)).left_of_isLocalizationMorphism hC
      (hk.map (isExact_evalAtVertex hC (intVertex n))) (hκ n _)

omit [C.Quasicategory] in
/-- For a canonical functor `θ` the value `θ x n` is the localization of `x` with respect to
`Q[-n]`. -/
theorem IsLeftCompletionFunctor.exists_edge {θ : C ⟶ leftCompletion Q}
    (hθ : IsLeftCompletionFunctor Q θ) (x : C _⦋0⦌) (n : ℤ) :
    ∃ e : Edge x (towerValue (θ.app (op ⦋0⦌) x).1 n),
      IsLocalizationMorphism (shift Q (-n)) (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨κ, hκ⟩ := hθ.exists_homotopy
  let e := (homEdge κ x).map (evalAtVertex (intVertex n) C)
  have h₀ : (evalAtVertex (intVertex n) C).app (op ⦋0⦌)
      ((curry (snd intNerve.{u} C)).app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (congr_app (curry_snd_comp_evalAtVertex (intVertex n)) (op ⦋0⦌)) x
  have h₁ : (evalAtVertex (intVertex n) C).app (op ⦋0⦌)
      ((θ ≫ (leftCompletion Q).ι).app (op ⦋0⦌) x) = towerValue (θ.app (op ⦋0⦌) x).1 n :=
    evalAtVertex_app_eq_towerValue _ n
  exact ⟨Edge.mk e.edge (e.src_eq.trans h₀) (e.tgt_eq.trans h₁), hκ n x⟩

/-- A canonical functor sends the objects of `C≤c` to towers with values in `C≤c`. -/
theorem IsLeftCompletionFunctor.leftCompletionClass_shift_right (hC : IsStable C)
    (h : IsTStructure P Q) {θ : C ⟶ leftCompletion Q} (hθ : IsLeftCompletionFunctor Q θ) {c : ℤ}
    {x : C _⦋0⦌} (hx : shift Q c (mk x)) :
    leftCompletionClass Q (shift Q c) (mk (θ.app (op ⦋0⦌) x)) := by
  refine leftCompletionClass_iff.2 fun n ↦ ?_
  obtain ⟨e, he⟩ := hθ.exists_edge x n
  obtain ⟨a, k, hk⟩ := hC.exists_hasFiberSequence_left e
  have hp := h.isTruncationPair_add_one hC (-n)
  exact (hp.right_of_hasFiberSequence_of_le hC (h.isTruncationPair_add_one hC c)
    ((le_total (-n) c).imp (fun H ↦ h.shift_right_mono hC H) fun H ↦ h.shift_right_mono hC H) hk
      (hp.left_of_isLocalizationMorphism hC hk he) he.prop_target hx).2

/-- A canonical functor sends the objects of `C≤0` to towers with values in `C≤0`. -/
theorem IsLeftCompletionFunctor.leftCompletionClass_right (hC : IsStable C) (h : IsTStructure P Q)
    {θ : C ⟶ leftCompletion Q} (hθ : IsLeftCompletionFunctor Q θ) {x : C _⦋0⦌} (hx : Q (mk x)) :
    leftCompletionClass Q Q (mk (θ.app (op ⦋0⦌) x)) := by
  have := hθ.leftCompletionClass_shift_right hC h (c := 0) (x := x)
  rw [shift_zero hC h.2.1] at this
  exact this hx

/-- A canonical functor sends the objects of `C≥0` to towers with values in `C≥0`. -/
theorem IsLeftCompletionFunctor.leftCompletionClass_left (hC : IsStable C) (h : IsTStructure P Q)
    {θ : C ⟶ leftCompletion Q} (hθ : IsLeftCompletionFunctor Q θ) {x : C _⦋0⦌} (hx : P (mk x)) :
    leftCompletionClass Q P (mk (θ.app (op ⦋0⦌) x)) := by
  refine leftCompletionClass_iff.2 fun n ↦ ?_
  obtain ⟨e, he⟩ := hθ.exists_edge x n
  rw [← shift_zero hC h.1] at hx ⊢
  by_cases hn : 1 ≤ n
  · -- Here there is no map from `x` to its localization, so that the localization is zero.
    have hb := h.shift_right_mono hC (show -n ≤ 0 - 1 by omega) _ he.prop_target
    have := (h.isTruncationPair hC 0).subsingleton_hom hx hb
    have hz := hC.isZero_of_subsingleton
      ⟨fun φ ψ ↦ (he.bijective_homMk_comp he.prop_target).1 (Subsingleton.elim _ _)⟩
    exact ((h.isTruncationPair hC _).left_iff hC).2 fun b _ ↦ ⟨hom_ext_of_isZero_left hz⟩
  · obtain ⟨a, k, hk⟩ := hC.exists_hasFiberSequence_left e
    have ha := (h.isTruncationPair_add_one hC (-n)).left_of_isLocalizationMorphism hC hk he
    have := h.shift_last hC (n := -1) hk (h.shift_le_shift hC (by omega) _ ha)
    rw [neg_add_cancel] at this
    exact this hx

section Equivalence

/-- Let `H` and `H'` be natural transformations out of the functor `a` to the quasicategory of
diagrams. If all components are localizations with respect to `C≤-n`, then the targets of `H` and
`H'` are equivalent. -/
private theorem areHomotopic_of_components (hC : IsStable C) (h : IsTStructure P Q) {K : SSet.{u}}
    [K.Quasicategory] {a b b' : K ⟶ (ihom intNerve.{u}).obj C}
    (H H' : K ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom intNerve.{u}).obj C) (h₀ : SSet.ι₀ ≫ H = a)
    (h₁ : SSet.ι₁ ≫ H = b) (h₀' : SSet.ι₀ ≫ H' = a) (h₁' : SSet.ι₁ ≫ H' = b')
    (hH : ∀ (x : K _⦋0⦌) (n : ℤ), IsLocalizationMorphism (shift Q (-n))
      (lift (SSet.const x) (𝟙 _) ≫ H ≫ evalAtVertex (intVertex n) C))
    (hH' : ∀ (x : K _⦋0⦌) (n : ℤ), IsLocalizationMorphism (shift Q (-n))
      (lift (SSet.const x) (𝟙 _) ≫ H' ≫ evalAtVertex (intVertex n) C)) : AreHomotopic b b' := by
  have key {b : K ⟶ (ihom intNerve.{u}).obj C}
      (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom intNerve.{u}).obj C) (h₀ : SSet.ι₀ ≫ H = a)
      (h₁ : SSet.ι₁ ≫ H = b) (hH : ∀ (x : K _⦋0⦌) (n : ℤ), IsLocalizationMorphism (shift Q (-n))
        (lift (SSet.const x) (𝟙 _) ≫ H ≫ evalAtVertex (intVertex n) C)) :
      ∃ η : SSet.Homotopy (uncurry a) (uncurry b), ∀ (n : ℤ) (x : K _⦋0⦌),
        IsLocalizationMorphism (shift Q (-n))
          (lift (SSet.const (intVertex n, x)) (𝟙 Δ[1]) ≫ η.h) := by
    refine ⟨⟨(α_ _ _ _).hom ≫ uncurry H, ?_, ?_, ((SSet.Subcomplex.isInitialBot
      (X := intNerve.{u} ⊗ K)).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩,
        fun n x ↦ ?_⟩
    · exact (uncurry_natural_left _ _).symm.trans (congrArg uncurry h₀)
    · exact (uncurry_natural_left _ _).symm.trans (congrArg uncurry h₁)
    · refine (congrArg (IsLocalizationMorphism _) ?_).mp (hH x n)
      rw [comp_evalAtVertex, ← Category.assoc, CartesianMonoidalCategory.comp_lift]
      rfl
  obtain ⟨η, hη⟩ := key H h₀ h₁ hH
  obtain ⟨η', hη'⟩ := key H' h₀' h₁' hH'
  have := h.areHomotopic_of_isLocalizationMorphism hC η η' hη hη'
  rwa [← areHomotopic_curry_iff, curry_uncurry, curry_uncurry] at this

omit [C.Quasicategory] in
/-- The diagram `n ↦ x k` is constant. -/
private theorem reindexDiagram_const (k : ℤ) :
    reindexDiagram C (fun _ ↦ k) monotone_const =
      evalAtVertex (intVertex k) C ≫ curry (snd intNerve.{u} C) := by
  have h : intMap.{u} (fun _ ↦ k) monotone_const = SSet.const (intVertex k) :=
    intNerve_hom_ext fun x ↦ by rw [level_intMap, const_app_zero_vertex, level_intVertex]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, reindexDiagram, h, uncurry_pre]
  rfl

/-- The maps `x k ⟶ x (max n k)` and `x n ⟶ x (max n k)` for the towers `x` with values in `C≤-k`.
The first one is a localization with respect to `C≤-n`, the second one is an equivalence. -/
private theorem towerEdge_max (hC : IsStable C) (h : IsTStructure P Q) {k : ℤ}
    {x : ((ihom intNerve.{u}).obj C) _⦋0⦌} (hx : x ∈ (leftCompletion Q).obj (op ⦋0⦌))
    (hx' : ∀ n, shift Q (-k) (mk (towerValue x n))) (n : ℤ) :
    IsLocalizationMorphism (shift Q (-n))
      (SSet.yonedaEquiv.symm (towerEdge x (le_max_right n k)).edge) ∧
        IsEquivalenceEdge (SSet.yonedaEquiv.symm (towerEdge x (le_max_left n k)).edge) := by
  obtain ⟨hQ, hF⟩ := (mem_fullSubcategory_obj_zero _ _).1 hx
  replace hQ (n : ℤ) : shift Q (-n) (mk (towerValue x n)) := hQ n
  replace hF {m n : ℤ} (hmn : m ≤ n) : IsLocalizationMorphism (shift Q (-n))
      (SSet.yonedaEquiv.symm (towerEdge x hmn).edge) := by
    rw [yonedaEquiv_symm_towerEdge]
    exact hF m n hmn
  obtain hn | hn := le_total k n
  · have e : max n k = n := max_eq_left hn
    refine ⟨?_, (isEquivalenceEdge_edge_iff _).2 ((hF _).isIso_homMk_of_mem ?_)⟩
    · have := hF (le_max_right n k)
      rwa [show -(max n k) = -n by rw [e]] at this
    · rw [show -(max n k) = -n by rw [e]]
      exact hQ n
  · have e : -(max n k) = -k := by rw [max_eq_right hn]
    refine ⟨?_, (isEquivalenceEdge_edge_iff _).2 ((hF _).isIso_homMk_of_mem ?_)⟩
    · refine IsLocalizationMorphism.of_mem_arrowsInvertedBy
        (h.shift_right_mono hC (neg_le_neg hn) _ (hx' _)) fun z _ ↦ ?_
      refine HigherToposTheory.LocalEquivalences.representedEdge_of_equivalence z
        ((isEquivalenceEdge_edge_iff _).2 ((hF _).isIso_homMk_of_mem ?_))
      rw [e]
      exact hx' k
    · rw [e]
      exact hx' n

private theorem exists_categoricalEquivalences_shift_neg (hC : IsStable C)
    (h : IsTStructure P Q) {θ : C ⟶ leftCompletion Q} (hθ : IsLeftCompletionFunctor Q θ) (k : ℤ) :
    ∃ θ₀ : (fullSubcategory C (shift Q (-k)) : SSet.{u}) ⟶
        (fullSubcategory (leftCompletion Q : SSet.{u})
          (leftCompletionClass Q (shift Q (-k))) : SSet.{u}),
      θ₀ ≫ (fullSubcategory _ (leftCompletionClass Q (shift Q (-k)))).ι =
        (fullSubcategory C (shift Q (-k))).ι ≫ θ ∧ SSet.categoricalEquivalences θ₀ := by
  have hE := hC.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hT : (leftCompletion Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let K := fullSubcategory (leftCompletion Q : SSet.{u}) (leftCompletionClass Q (shift Q (-k)))
  have : (K : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let D := fullSubcategory C (shift Q (-k))
  have : (D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let j : (D : SSet.{u}) ⟶ C := D.ι
  let θ₀ : (D : SSet.{u}) ⟶ K := SSet.Subcomplex.lift
    (j ≫ θ) (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      hθ.leftCompletionClass_shift_right hC h ((mem_fullSubcategory_obj_zero _ _).1 x.2))
  let J : (K : SSet.{u}) ⟶ (ihom intNerve.{u}).obj C := K.ι ≫ (leftCompletion Q).ι
  have hJ (x : (K : SSet.{u}) _⦋0⦌) (n : ℤ) : shift Q (-k) (mk (towerValue x.1.1 n)) :=
    leftCompletionClass_iff.1 ((mem_fullSubcategory_obj_zero _ _).1 x.2) n
  let ε : (K : SSet.{u}) ⟶ (D : SSet.{u}) := SSet.Subcomplex.lift
    (J ≫ evalAtVertex (intVertex k) C) (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      refine (congrArg (fun v ↦ shift Q (-k) (mk v)) ?_).mpr (hJ x k)
      exact evalAtVertex_app_eq_towerValue _ k)
  have h₀ : θ₀ ≫ K.ι = j ≫ θ := SSet.Subcomplex.lift_ι _ _
  have h₁ : ε ≫ j = J ≫ evalAtVertex (intVertex k) C :=
    SSet.Subcomplex.lift_ι _ _
  obtain ⟨κ, hκ⟩ := hθ.exists_homotopy
  refine ⟨θ₀, h₀, (SSet.categoricalEquivalences_iff_exists_inverse θ₀).2 ⟨ε, ?_, ?_⟩⟩
  · -- For `x` in `C≤-k` the map `x ⟶ θ x k` is an equivalence.
    rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
    refine areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ (AreHomotopic.symm ?_)
    rw [Category.id_comp, Category.assoc, h₁, ← Category.assoc, ← Category.assoc, h₀]
    refine areHomotopic_of_pointwise_isIso
      ((j ▷ Δ[1]) ≫ κ.h ≫ evalAtVertex (intVertex k) C) ?_ ?_ fun x ↦ ?_
    · have : SSet.ι₀ ≫ ((j ▷ Δ[1]) ≫ κ.h ≫ evalAtVertex (intVertex k) C) =
        j ≫ (SSet.ι₀ ≫ κ.h) ≫ evalAtVertex (intVertex k) C := rfl
      exact this.trans ((congrArg (fun a ↦ j ≫ a ≫ _) κ.h₀).trans
        (congrArg (j ≫ ·) (curry_snd_comp_evalAtVertex _)))
    · have : SSet.ι₁ ≫ ((j ▷ Δ[1]) ≫ κ.h ≫ evalAtVertex (intVertex k) C) =
        j ≫ (SSet.ι₁ ≫ κ.h) ≫ evalAtVertex (intVertex k) C := rfl
      exact this.trans (congrArg (fun a ↦ j ≫ a ≫ _) κ.h₁)
    · have hx : lift (SSet.const x) (𝟙 _) ≫ (j ▷ Δ[1]) ≫ κ.h ≫
          evalAtVertex (intVertex k) C = SSet.yonedaEquiv.symm
            ((homEdge κ x.1).map (evalAtVertex (intVertex k) C)).edge := by
        rw [yonedaEquiv_symm_edge_map, homEdge_yoneda, Category.assoc]
        rfl
      refine (congrArg IsEquivalenceEdge hx).mpr
        ((isEquivalenceEdge_edge_iff _).2 ((hκ k x.1).isIso_homMk_of_mem ?_))
      have h₂ := ConcreteCategory.congr_hom (congr_app
        (curry_snd_comp_evalAtVertex (C := C) (intVertex k)) (op ⦋0⦌)) x.1
      exact (congrArg (fun v ↦ shift Q (-k) (mk v)) h₂).mpr
        ((mem_fullSubcategory_obj_zero _ _).1 x.2)
  · -- For a tower `x` with values in `C≤-k` we compare the diagrams `θ (x k)` and `x` with the
    -- diagram `n ↦ x (max n k)`.
    have hm : Monotone fun n : ℤ ↦ max n k := fun _ _ h ↦ max_le_max_right k h
    obtain ⟨η, hη⟩ := exists_homotopy_reindexDiagram C (fun _ ↦ k) (fun n ↦ max n k)
      monotone_const hm fun n ↦ le_max_right n k
    obtain ⟨η', hη'⟩ := exists_homotopy_reindexDiagram C id (fun n ↦ max n k) monotone_id hm
      fun n ↦ le_max_left n k
    rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
    refine areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩
      (areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_)
    rw [Category.id_comp, Category.assoc, h₀, ← Category.assoc ε, h₁]
    refine AreHomotopic.trans (g := J ≫ reindexDiagram C (fun n ↦ max n k) hm) ?_
      (AreHomotopic.symm ?_)
    · refine areHomotopic_of_components hC h (a := J ≫ reindexDiagram C (fun _ ↦ k) monotone_const)
        (((J ≫ evalAtVertex (intVertex k) C) ▷ Δ[1]) ≫ κ.h) ((J ▷ Δ[1]) ≫ η.h) ?_ ?_ ?_ ?_
          (fun x n ↦ ?_) (fun x n ↦ ?_)
      · rw [reindexDiagram_const, ← Category.assoc]
        exact congrArg ((J ≫ evalAtVertex (intVertex k) C) ≫ ·) κ.h₀
      · exact congrArg ((J ≫ evalAtVertex (intVertex k) C) ≫ ·) κ.h₁
      · exact congrArg (J ≫ ·) η.h₀
      · exact congrArg (J ≫ ·) η.h₁
      · refine (congrArg (IsLocalizationMorphism _) ?_).mp
          (hκ n ((J ≫ evalAtVertex (intVertex k) C).app (op ⦋0⦌) x))
        rw [yonedaEquiv_symm_edge_map, homEdge_yoneda, Category.assoc, ← SSet.const_comp]
        rfl
      · refine (congrArg (IsLocalizationMorphism _) ?_).mp
          (towerEdge_max hC h x.1.2 (hJ x) n).1
        rw [← hη]
        rfl
    · refine areHomotopic_of_pointwise_isIso ((J ▷ Δ[1]) ≫ η'.h) ?_ ?_ fun x ↦
        (isEquivalenceEdge_iff_pointwise _).2 fun l ↦ ?_
      · refine (congrArg (J ≫ ·) η'.h₀).trans ?_
        rw [reindexDiagram_id, Category.comp_id]
        rfl
      · exact congrArg (J ≫ ·) η'.h₁
      · refine (congrArg IsEquivalenceEdge ?_).mp (towerEdge_max hC h x.1.2 (hJ x) (level l)).2
        refine (hη' x.1.1 (level l)).symm.trans ?_
        rw [intVertex_level, ← Category.assoc, comp_evalAtVertex]
        rfl

/-- **The left completion does not change `C≤c`.** A canonical functor from a stable quasicategory
with a t-structure to its left completion restricts to an equivalence from the objects of `C≤c` to
the towers with values in `C≤c`. -/
theorem IsLeftCompletionFunctor.exists_categoricalEquivalences_shift_right (hC : IsStable C)
    (h : IsTStructure P Q) {θ : C ⟶ leftCompletion Q} (hθ : IsLeftCompletionFunctor Q θ) (c : ℤ) :
    ∃ θ₀ : (fullSubcategory C (shift Q c) : SSet.{u}) ⟶ (fullSubcategory
        (leftCompletion Q : SSet.{u}) (leftCompletionClass Q (shift Q c)) : SSet.{u}),
      θ₀ ≫ (fullSubcategory _ (leftCompletionClass Q (shift Q c))).ι =
        (fullSubcategory C (shift Q c)).ι ≫ θ ∧ SSet.categoricalEquivalences θ₀ := by
  have := exists_categoricalEquivalences_shift_neg hC h hθ (-c)
  rwa [neg_neg] at this

/-- **The left completion does not change `C≤0`.** A canonical functor from a stable quasicategory
with a t-structure to its left completion restricts to an equivalence from the objects of `C≤0` to
the towers with values in `C≤0`. -/
theorem IsLeftCompletionFunctor.exists_categoricalEquivalences_right (hC : IsStable C)
    (h : IsTStructure P Q) {θ : C ⟶ leftCompletion Q} (hθ : IsLeftCompletionFunctor Q θ) :
    ∃ θ₀ : (fullSubcategory C Q : SSet.{u}) ⟶
        (fullSubcategory (leftCompletion Q : SSet.{u}) (leftCompletionClass Q Q) : SSet.{u}),
      θ₀ ≫ (fullSubcategory _ (leftCompletionClass Q Q)).ι = (fullSubcategory C Q).ι ≫ θ ∧
        SSet.categoricalEquivalences θ₀ := by
  have := hθ.exists_categoricalEquivalences_shift_right hC h 0
  rwa [shift_zero hC h.2.1] at this

end Equivalence

end HigherAlgebra.Stable
