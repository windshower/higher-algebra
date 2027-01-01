module

public import HigherAlgebra.Localization.FiberwiseEquivalences
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter2.FibrationClasses
import HigherAlgebra.SimplicialSet.FibrationBaseChange
import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Borel gluing and fiberwise weak equivalence recognition for right fibrations

This module provides reusable simplicial-homotopy lemmas for recognizing weak homotopy
equivalences on total spaces of right fibrations and their Borel diagonals from fiberwise weak
homotopy equivalences.
-/

@[expose] public section

open CategoryTheory HigherToposTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.BisimplicialDiagonal
open HigherAlgebra.Localization HigherAlgebra.SimplicialSet
open LeanFormalizations.Quasicategories (rightFibrations rightHornInclusions leftFibrations
  kanComplex_standardPoint vertexFiberMap)
open scoped Simplicial

universe u

namespace HigherAlgebra.Topology

noncomputable section

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.ContainsIdentities := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.RespectsIso := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- A coproduct of right fibrations over `K` is a right fibration over `K`. -/
theorem rightFibrations_sigmaDesc {K : SSet.{u}} {I : Type u} (X : I → SSet.{u})
    (p : ∀ i, X i ⟶ K) (hp : ∀ i, rightFibrations (p i)) :
    rightFibrations (Sigma.desc p) := by
  intro A B j hj
  induction hj with
  | @intro n k hk =>
  refine ⟨fun {f g} sq ↦ ?_⟩
  let constI : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj I
  let tag : (∐ X) ⟶ constI := Sigma.desc fun i ↦ { app := fun _ ↦ TypeCat.ofHom fun _ ↦ i }
  have htag_ι (i : I) (d : SimplexCategoryᵒᵖ) (x : (X i).obj d) :
      tag.app d ((Sigma.ι X i).app d x) = i := by
    change (Sigma.ι X i ≫ tag).app d x = i
    rw [Sigma.ι_comp_desc]; rfl
  let evalIso (d : SimplexCategoryᵒᵖ) : (∐ X).obj d ≅ Σ i : I, (X i).obj d :=
    (Limits.colimitObjIsoColimitCompEvaluation (Discrete.functor X) d) ≪≫
      (Limits.HasColimit.isoOfNatIso
        (Discrete.natIso (F := Discrete.functor X ⋙ (CategoryTheory.evaluation _ _).obj d)
          (G := Discrete.functor fun i ↦ (X i).obj d) fun _ ↦ Iso.refl _)) ≪≫
      (Types.coproductIso (fun i ↦ (X i).obj d))
  have evalIso_ι (i : I) (d : SimplexCategoryᵒᵖ) (x : (X i).obj d) :
      (evalIso d).hom ((Sigma.ι X i).app d x) = ⟨i, x⟩ := by
    have h : (Sigma.ι X i).app d ≫ (evalIso d).hom =
        TypeCat.ofHom (fun x : (X i).obj d ↦ (⟨i, x⟩ : Σ j : I, (X j).obj d)) := by
      dsimp only [evalIso, Sigma.ι]
      rw [Iso.trans_hom, ← Category.assoc, colimitObjIsoColimitCompEvaluation_ι_app_hom,
        Iso.trans_hom, ← Category.assoc, HasColimit.ι_isoOfNatIso_hom]
      simp only [Discrete.natIso_hom_app, Iso.refl_hom, Category.id_comp, Types.coproductIso]
      exact colimit.ι_desc _ _
    exact ConcreteCategory.congr_hom h x
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (z : (∐ X).obj d),
      ∃ i : I, ∃ x : (X i).obj d, (Sigma.ι X i).app d x = z := by
    intro d z
    let p' := (evalIso d).hom z
    refine ⟨p'.1, p'.2, (ConcreteCategory.bijective_of_isIso (evalIso d).hom).injective ?_⟩
    exact (evalIso_ι p'.1 d p'.2).trans rfl
  have hι_inj (i : I) (d : SimplexCategoryᵒᵖ) : Function.Injective ((Sigma.ι X i).app d) := by
    intro x₁ x₂ h
    have h' : (⟨i, x₁⟩ : Σ j : I, (X j).obj d) = ⟨i, x₂⟩ :=
      (evalIso_ι i d x₁).symm.trans ((congrArg (evalIso d).hom h).trans (evalIso_ι i d x₂))
    exact eq_of_heq (Sigma.ext_iff.mp h').2
  let mkVert (a : Fin (n + 2)) : (Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
    stdSimplex.obj₀Equiv.symm a
  have hk_mem : mkVert k ∈ (horn (n + 1) k : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
    change Set.range (SimplexCategory.Hom.toOrderHom (stdSimplex.objEquiv (mkVert k))) ∪ {k} ≠ Set.univ
    intro hEq
    have hne : ∃ c : Fin (n + 2), c ≠ k := by
      by_cases hk0 : k = 0
      · exact ⟨1, by rw [hk0]; exact Fin.zero_ne_one.symm⟩
      · exact ⟨0, Ne.symm hk0⟩
    obtain ⟨c, hc⟩ := hne
    have hmemc : c ∈ Set.range (SimplexCategory.Hom.toOrderHom (stdSimplex.objEquiv (mkVert k))) ∪ {k} :=
      hEq.symm ▸ Set.mem_univ c
    rcases hmemc with ⟨t, ht⟩ | hck
    · have : k = c := ht
      exact hc this.symm
    · exact hc hck
  let v₀ : (Λ[n + 1, k] : SSet.{u}) _⦋0⦌ := ⟨mkVert k, hk_mem⟩
  let i₀ : I := (f ≫ tag).app (op ⦋0⦌) v₀
  have htag_const : ∀ (d : SimplexCategoryᵒᵖ) (y : (Λ[n + 1, k] : SSet.{u}).obj d),
      (f ≫ tag).app d y = i₀ := by
    have hconst_map : ∀ {d₁ d₂ : SimplexCategoryᵒᵖ} (α : d₁ ⟶ d₂) (y : (Λ[n + 1, k] : SSet.{u}).obj d₁),
        (f ≫ tag).app d₂ ((Λ[n + 1, k] : SSet.{u}).map α y) = (f ≫ tag).app d₁ y := by
      intro d₁ d₂ α y
      exact ConcreteCategory.congr_hom ((f ≫ tag).naturality α) y
    intro d y
    let pt0 : ⦋0⦌ ⟶ d.unop := SimplexCategory.Hom.mk (OrderHom.const _ (0 : Fin (d.unop.len + 1)))
    have hy0 := hconst_map pt0.op y
    rw [← hy0]
    let v : (Λ[n + 1, k] : SSet.{u}) _⦋0⦌ := (Λ[n + 1, k] : SSet.{u}).map pt0.op y
    let a : Fin (n + 2) := stdSimplex.obj₀Equiv v.1
    have hv_eq : v.1 = mkVert a := (stdSimplex.obj₀Equiv.symm_apply_apply v.1).symm
    by_cases hak : a = k
    · have hveq : v = v₀ := Subtype.ext (hv_eq.trans (by rw [hak]))
      change (f ≫ tag).app (op ⦋0⦌) v = i₀
      rw [hveq]
    · have hthird : ∃ c : Fin (n + 2), c ≠ a ∧ c ≠ k := by
        have hnot : Set.range (SimplexCategory.Hom.toOrderHom (stdSimplex.objEquiv v.1)) ∪ {k} ≠ Set.univ := v.2
        have hex : ∃ c : Fin (n + 2),
            c ∉ Set.range (SimplexCategory.Hom.toOrderHom (stdSimplex.objEquiv v.1)) ∪ {k} := by
          by_contra h; push Not at h
          exact hnot (Set.eq_univ_of_forall h)
        obtain ⟨c, hc⟩ := hex
        rw [Set.mem_union, Set.mem_singleton_iff, not_or] at hc
        refine ⟨c, ?_, hc.2⟩
        intro hca
        apply hc.1
        refine ⟨0, ?_⟩
        rw [hv_eq]
        exact hca.symm
      obtain ⟨c, hca, hck⟩ := hthird
      let eHom : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
        SimplexCategory.Hom.mk
          ⟨fun t ↦ if t = 0 then min a k else max a k, fun t₁ t₂ h ↦ by
            fin_cases t₁ <;> fin_cases t₂
            · exact le_rfl
            · exact min_le_max
            · simp at h
            · exact le_rfl⟩
      have he_mem : stdSimplex.objEquiv.{u}.symm eHom ∈
          (horn (n + 1) k : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
        change Set.range (SimplexCategory.Hom.toOrderHom (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm eHom))) ∪ {k} ≠ Set.univ
        rw [Equiv.apply_symm_apply]
        intro hEq
        have hc_in : c ∈ Set.range (SimplexCategory.Hom.toOrderHom eHom) ∪ {k} :=
          hEq.symm ▸ Set.mem_univ c
        rcases hc_in with ⟨t, ht⟩ | hck'
        · fin_cases t
          · change min a k = c at ht
            rcases min_choice a k with hmin | hmin <;> rw [hmin] at ht
            · exact hca ht.symm
            · exact hck ht.symm
          · change max a k = c at ht
            rcases max_choice a k with hmax | hmax <;> rw [hmax] at ht
            · exact hca ht.symm
            · exact hck ht.symm
        · exact hck hck'
      let e : (Λ[n + 1, k] : SSet.{u}) _⦋1⦌ := ⟨stdSimplex.objEquiv.symm eHom, he_mem⟩
      have h0 := hconst_map (SimplexCategory.δ (1 : Fin 2)).op e
      have h1 := hconst_map (SimplexCategory.δ (0 : Fin 2)).op e
      have he0 : (Λ[n + 1, k] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op e =
          if a ≤ k then v else v₀ := by
        apply Subtype.ext
        apply stdSimplex.obj₀Equiv.injective
        split_ifs with hle
        · change min a k = a; exact min_eq_left hle
        · change min a k = k; exact min_eq_right (le_of_not_ge hle)
      have he1 : (Λ[n + 1, k] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op e =
          if a ≤ k then v₀ else v := by
        apply Subtype.ext
        apply stdSimplex.obj₀Equiv.injective
        split_ifs with hle
        · change max a k = k; exact max_eq_right hle
        · change max a k = a; exact max_eq_left (le_of_not_ge hle)
      change (f ≫ tag).app (op ⦋0⦌) v = i₀
      split_ifs at he0 he1
      · rw [← he0, h0, ← h1, he1]
      · rw [← he1, h1, ← h0, he0]
  have hfac : ∀ (d : SimplexCategoryᵒᵖ) (y : (Λ[n + 1, k] : SSet.{u}).obj d),
      ∃ x : (X i₀).obj d, (Sigma.ι X i₀).app d x = f.app d y := by
    intro d y
    obtain ⟨i, x, hix⟩ := hmem d (f.app d y)
    have hi : i = i₀ := by
      have h1 := htag_ι i d x
      rw [hix] at h1
      exact h1.symm.trans (htag_const d y)
    subst hi
    exact ⟨x, hix⟩
  let f₀ : (Λ[n + 1, k] : SSet.{u}) ⟶ X i₀ :=
    { app := fun d ↦ TypeCat.ofHom fun y ↦ (hfac d y).choose
      naturality := fun d₁ d₂ α ↦ by
        ext y
        apply hι_inj i₀ d₂
        have h1 : (Sigma.ι X i₀).app d₂ ((X i₀).map α (hfac d₁ y).choose) =
            (∐ X).map α ((Sigma.ι X i₀).app d₁ (hfac d₁ y).choose) :=
          ConcreteCategory.congr_hom ((Sigma.ι X i₀).naturality α) _
        change (Sigma.ι X i₀).app d₂ (hfac d₂ ((Λ[n + 1, k] : SSet.{u}).map α y)).choose =
          (Sigma.ι X i₀).app d₂ ((X i₀).map α (hfac d₁ y).choose)
        rw [h1, (hfac d₁ y).choose_spec, (hfac d₂ ((Λ[n + 1, k] : SSet.{u}).map α y)).choose_spec]
        exact ConcreteCategory.congr_hom (f.naturality α) y }
  have hf₀ : f₀ ≫ Sigma.ι X i₀ = f := by
    ext d y; exact (hfac d y).choose_spec
  have sq₀ : CommSq f₀ (horn (n + 1) k).ι (p i₀) g :=
    ⟨by rw [← Sigma.ι_comp_desc p i₀, ← Category.assoc, hf₀]; exact sq.w⟩
  have : HasLiftingProperty (horn (n + 1) k).ι (p i₀) :=
    hp i₀ _ (rightHornInclusions.intro k hk)
  exact ⟨⟨sq₀.lift ≫ Sigma.ι X i₀,
    by rw [← Category.assoc, sq₀.fac_left, hf₀],
    by rw [Category.assoc, Sigma.ι_comp_desc, sq₀.fac_right]⟩⟩

/-- For any quasicategory `K`, simplicial object `B : SimplexCategoryᵒᵖ ⥤ Over K` of right
fibrations, and right fibration `T : Over K`, if `j : diagonalOver B ⟶ T` induces weak homotopy
equivalences on all vertex fibers over `K`, then `j.left` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_diagonalOver_of_fibers {K : SSet.{u}} [K.Quasicategory]
    (B : SimplexCategoryᵒᵖ ⥤ Over K) (hB : ∀ n, rightFibrations (B.obj n).hom)
    (T : Over K) (hT : rightFibrations T.hom)
    (j : diagonalOver B ⟶ T)
    (hfib : ∀ x : K _⦋0⦌, simplicialGeometricWeakEquivalences
      (vertexFiberMap (diagonalOver B).hom T.hom j.left (Over.w j) (SSet.const x))) :
    simplicialGeometricWeakEquivalences j.left := by
  have hEq : IsEquivalenceAfterInverting (∅ : Set ((Δ[1] : SSet.{u}) ⟶ K)) j :=
    isEquivalenceAfterInverting_of_fibers j hT
      (simplicialGeometricWeakEquivalences_fiberToUndercategory_diagonalOver B hB) hfib
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let toPt : K ⟶ (Δ[0] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hleft : leftFibrations (𝟙 (Δ[0] : SSet.{u})) := MorphismProperty.of_isIso _ _
  have hpb := hEq.of_isPullback (W := ∅) (D := (Δ[0] : SSet.{u})) (L := toPt)
    (fun _ h ↦ h.elim) hleft
    (X := (diagonalOver B).left) (Y := T.left)
    (x := 𝟙 _) (x' := (diagonalOver B).hom ≫ toPt)
    (y := 𝟙 _) (y' := T.hom ≫ toPt)
    (k := j.left)
    (IsPullback.of_horiz_isIso (CommSq.mk (by simp)))
    (IsPullback.of_horiz_isIso (CommSq.mk (by simp)))
    (by simp)
    (by rw [← Category.assoc, Over.w j])
  exact hpb

/-- A map between right fibrations over a quasicategory that induces weak homotopy equivalences
on all vertex fibers is a weak homotopy equivalence on total spaces. -/
theorem simplicialGeometricWeakEquivalences_of_rightFibration_over_same {K : SSet.{u}}
    [K.Quasicategory] {E₁ E₂ : SSet.{u}} {p₁ : E₁ ⟶ K} {p₂ : E₂ ⟶ K}
    (hp₁ : rightFibrations p₁) (hp₂ : rightFibrations p₂)
    (f : E₁ ⟶ E₂) (hf : f ≫ p₂ = p₁)
    (hfib : ∀ x : K _⦋0⦌, simplicialGeometricWeakEquivalences
      (vertexFiberMap p₁ p₂ f hf (SSet.const x))) :
    simplicialGeometricWeakEquivalences f := by
  let S : Over K := Over.mk p₁
  let T : Over K := Over.mk p₂
  let j : S ⟶ T := Over.homMk f hf
  have hEq : IsEquivalenceAfterInverting (∅ : Set ((Δ[1] : SSet.{u}) ⟶ K)) j :=
    isEquivalenceAfterInverting_of_fibers j hp₂
      (simplicialGeometricWeakEquivalences_fiberToUndercategory hp₁) hfib
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let toPt : K ⟶ (Δ[0] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hleft : leftFibrations (𝟙 (Δ[0] : SSet.{u})) := MorphismProperty.of_isIso _ _
  exact hEq.of_isPullback (W := ∅) (D := (Δ[0] : SSet.{u})) (L := toPt)
    (fun _ h ↦ h.elim) hleft
    (X := E₁) (Y := E₂)
    (x := 𝟙 E₁) (x' := p₁ ≫ toPt)
    (y := 𝟙 E₂) (y' := p₂ ≫ toPt)
    (k := f)
    (IsPullback.of_horiz_isIso (CommSq.mk (by simp [S])))
    (IsPullback.of_horiz_isIso (CommSq.mk (by simp [T])))
    (by simp [j])
    (by rw [← Category.assoc, hf])

/-- The induced map on fibers over a vertex `x : B₁ _⦋0⦌` for a commutative square
`f ≫ p₂ = p₁ ≫ f₀`. -/
def fiberMapOfSquare {E₁ E₂ B₁ B₂ : SSet.{u}}
    {p₁ : E₁ ⟶ B₁} {p₂ : E₂ ⟶ B₂}
    (f : E₁ ⟶ E₂) (f₀ : B₁ ⟶ B₂) (hsq : f ≫ p₂ = p₁ ≫ f₀) (x : B₁ _⦋0⦌) :
    pullback p₁ (SSet.const (X := (Δ[0] : SSet.{u})) x) ⟶
      pullback p₂ (SSet.const (X := (Δ[0] : SSet.{u})) (f₀.app (op ⦋0⦌) x)) :=
  pullback.lift
    (pullback.fst p₁ (SSet.const (X := (Δ[0] : SSet.{u})) x) ≫ f)
    (pullback.snd p₁ (SSet.const (X := (Δ[0] : SSet.{u})) x))
    (by
      rw [Category.assoc, hsq, ← Category.assoc, pullback.condition, Category.assoc,
        SSet.const_comp x f₀])

/-- A map between right fibrations over weakly equivalent Kan complexes that induces weak homotopy
equivalences on all vertex fibers is a weak homotopy equivalence on total spaces. -/
theorem simplicialGeometricWeakEquivalences_of_rightFibration_over_kanEquiv
    {E₁ E₂ B₁ B₂ : SSet.{u}} [B₁.KanComplex] [B₂.KanComplex]
    {p₁ : E₁ ⟶ B₁} {p₂ : E₂ ⟶ B₂}
    (hp₁ : rightFibrations p₁) (hp₂ : rightFibrations p₂)
    (f : E₁ ⟶ E₂) (f₀ : B₁ ⟶ B₂) (hsq : f ≫ p₂ = p₁ ≫ f₀)
    (hf₀ : simplicialGeometricWeakEquivalences f₀)
    (hfib : ∀ x : B₁ _⦋0⦌,
      simplicialGeometricWeakEquivalences (fiberMapOfSquare f f₀ hsq x)) :
    simplicialGeometricWeakEquivalences f := by
  let P := pullback p₂ f₀
  let pb1 : P ⟶ E₂ := pullback.fst p₂ f₀
  let pb2 : P ⟶ B₁ := pullback.snd p₂ f₀
  let liftF : E₁ ⟶ P := pullback.lift f p₁ hsq
  have hpb2 : rightFibrations pb2 :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback p₂ f₀) hp₂
  have hpb1_we : simplicialGeometricWeakEquivalences pb1 := by
    have hcart : IsCartesianFibration p₂ :=
      ((isRightFibration_iff_rightFibrations p₂).2 hp₂).isCartesianFibration
    have he : SSet.categoricalEquivalences f₀ :=
      (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_kanComplex_and_isIso f₀).2
        ⟨inferInstance,
          (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f₀).1 hf₀⟩
    have hc := isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hcart
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f₀ he)
    exact simplicialGeometricWeakEquivalences_of_categoricalEquivalences hc.categoricalEquivalences
  have hlift_we : simplicialGeometricWeakEquivalences liftF := by
    refine simplicialGeometricWeakEquivalences_of_rightFibration_over_same hp₁ hpb2 liftF
      (pullback.lift_snd f p₁ hsq) fun x ↦ ?_
    let fx : B₂ _⦋0⦌ := f₀.app (op ⦋0⦌) x
    let cx : (Δ[0] : SSet.{u}) ⟶ B₁ := SSet.const x
    let cfx : (Δ[0] : SSet.{u}) ⟶ B₂ := SSet.const fx
    have hIso : IsPullback (pullback.fst pb2 cx ≫ pb1)
        (pullback.snd pb2 cx) p₂ cfx := by
      have h1 := IsPullback.of_hasPullback pb2 cx
      have h2 := IsPullback.of_hasPullback p₂ f₀
      have hcomp := h1.paste_horiz h2
      rw [SSet.const_comp] at hcomp
      exact hcomp
    let e : pullback pb2 cx ≅ pullback p₂ cfx := hIso.isoPullback
    have hcomp : vertexFiberMap p₁ pb2 liftF (pullback.lift_snd f p₁ hsq) cx ≫ e.hom =
        fiberMapOfSquare f f₀ hsq x := by
      apply pullback.hom_ext
      · dsimp [vertexFiberMap, fiberMapOfSquare]
        rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst_assoc,
          pullback.lift_fst, Category.assoc, pullback.lift_fst]
      · dsimp [vertexFiberMap, fiberMapOfSquare]
        rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd, pullback.lift_snd]
    exact simplicialGeometricWeakEquivalences.of_postcomp _ e.hom
      (simplicialGeometricWeakEquivalences.of_isIso e.hom) (hcomp.symm ▸ hfib x)
  have hfac : liftF ≫ pb1 = f := pullback.lift_fst f p₁ hsq
  rw [← hfac]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hlift_we hpb1_we

end

end HigherAlgebra.Topology
