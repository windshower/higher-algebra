module

public import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter1.KanModelStructure
public import HigherToposTheory.Chapter1.SingularWeakEquivalences
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBisimplicialDiagonal
public import Mathlib.Topology.Homotopy.Equiv
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.TopologicalNerve
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.ExInfinityFibrant
import LeanFormalizations.Quasicategories.ExInfinityWeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Open-cover Borel colimits and singular homotopy equivalences

This module provides:
1. Coproducts of weak homotopy equivalences (`simplicialGeometricWeakEquivalences_sigmaMap`).
2. Singular weak equivalences from topological homotopy equivalences.
3. The Borel bisimplicial set `openCoverBorel` for a poset-indexed open cover `χ : P → Opens X`,
   and the weak equivalence `openCoverBorelToSmall` to `smallSimplices χ` when every fiber poset
   `{ p | range σ ⊆ χ p }` has weakly contractible nerve.
-/

@[expose] public section

open CategoryTheory HigherToposTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.BisimplicialDiagonal
open LeanFormalizations.Quasicategories (exInfinity exInfinityUnit kanComplex_exInfinity
  isIso_toKanHomotopyCategory_map_exInfinityUnit toKanHomotopyCategory KanHomotopyCategory)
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

/-- A coproduct of weak homotopy equivalences of simplicial sets is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_sigmaMap {I : Type u} {A B : I → SSet.{u}}
    (f : ∀ i : I, A i ⟶ B i)
    (hf : ∀ i : I, simplicialGeometricWeakEquivalences (f i)) :
    simplicialGeometricWeakEquivalences (Limits.Sigma.map f) := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  have hbij_kan : ∀ (K : SSet.{u}) [K.KanComplex],
      Function.Bijective (fun (g : toKanHomotopyCategory.obj (∐ B) ⟶ toKanHomotopyCategory.obj K) ↦
        toKanHomotopyCategory.map (Limits.Sigma.map f) ≫ g) := by
    intro K _
    constructor
    · intro g₁ g₂ hEq
      obtain ⟨u₁, hu₁⟩ := surjective_map_into_kan_of_geometric_localization
        (X := ∐ B) (Y := K) toKanHomotopyCategory g₁
      obtain ⟨u₂, hu₂⟩ := surjective_map_into_kan_of_geometric_localization
        (X := ∐ B) (Y := K) toKanHomotopyCategory g₂
      rw [← hu₁, ← hu₂] at hEq ⊢
      dsimp only at hEq
      rw [← Functor.map_comp, ← Functor.map_comp] at hEq
      have hi_hom : ∀ i : I, Nonempty (SSet.Homotopy (Sigma.ι B i ≫ u₁) (Sigma.ι B i ≫ u₂)) := by
        intro i
        have hEq_i : toKanHomotopyCategory.map (f i) ≫ toKanHomotopyCategory.map (Sigma.ι B i ≫ u₁) =
            toKanHomotopyCategory.map (f i) ≫ toKanHomotopyCategory.map (Sigma.ι B i ≫ u₂) := by
          rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, ← Category.assoc,
            ← Limits.Sigma.ι_map, Category.assoc, Category.assoc,
            Functor.map_comp (f := Sigma.ι A i), Functor.map_comp (f := Sigma.ι A i), hEq]
        have : IsIso (toKanHomotopyCategory.map (f i)) :=
          (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map (f i)).1 (hf i)
        have hEq_i' := (cancel_epi (toKanHomotopyCategory.map (f i))).1 hEq_i
        exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 hEq_i'
      let Hi (i : I) : SSet.Homotopy (Sigma.ι B i ≫ u₁) (Sigma.ι B i ≫ u₂) := (hi_hom i).some
      let cB := isColimitOfPreserves (MonoidalCategory.tensorRight (Δ[1] : SSet.{u}))
        (coproductIsCoproduct B)
      let cocB : Cocone (Discrete.functor B ⋙ MonoidalCategory.tensorRight (Δ[1] : SSet.{u})) :=
        { pt := K
          ι := Discrete.natTrans fun i ↦ (Hi i.as).h }
      let Htot : SSet.Homotopy u₁ u₂ :=
        { h := cB.desc cocB
          h₀ := by
            apply Sigma.hom_ext
            intro i
            rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc,
              show (Sigma.ι B i ▷ (Δ[1] : SSet.{u})) ≫ cB.desc cocB = (Hi i).h from cB.fac cocB ⟨i⟩,
              (Hi i).h₀]
            rfl
          h₁ := by
            apply Sigma.hom_ext
            intro i
            rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc,
              show (Sigma.ι B i ▷ (Δ[1] : SSet.{u})) ≫ cB.desc cocB = (Hi i).h from cB.fac cocB ⟨i⟩,
              (Hi i).h₁]
            rfl
          rel := by ext n ⟨x, _⟩; exact x.2.elim }
      exact (toKanHomotopyCategory_map_eq_iff_homotopy u₁ u₂).2 ⟨Htot⟩
    · intro g
      obtain ⟨v, hv⟩ := surjective_map_into_kan_of_geometric_localization
        (X := ∐ A) (Y := K) toKanHomotopyCategory g
      have hlift : ∀ i : I, ∃ w : B i ⟶ K,
          toKanHomotopyCategory.map (f i) ≫ toKanHomotopyCategory.map w =
            toKanHomotopyCategory.map (Sigma.ι A i ≫ v) := by
        intro i
        have : IsIso (toKanHomotopyCategory.map (f i)) :=
          (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map (f i)).1 (hf i)
        obtain ⟨w, hw⟩ := surjective_map_into_kan_of_geometric_localization
          (X := B i) (Y := K) toKanHomotopyCategory
          (inv (toKanHomotopyCategory.map (f i)) ≫ toKanHomotopyCategory.map (Sigma.ι A i ≫ v))
        exact ⟨w, by rw [hw, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]⟩
      choose w hw using hlift
      let u : (∐ B) ⟶ K := Sigma.desc w
      refine ⟨toKanHomotopyCategory.map u, ?_⟩
      dsimp only
      rw [← hv, ← Functor.map_comp]
      have hi_hom : ∀ i : I, Nonempty (SSet.Homotopy (Sigma.ι A i ≫ (Limits.Sigma.map f ≫ u))
          (Sigma.ι A i ≫ v)) := by
        intro i
        refine (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 ?_
        rw [← Category.assoc, Limits.Sigma.ι_map, Category.assoc, Sigma.ι_comp_desc,
          Functor.map_comp, hw i]
      let Hi (i : I) : SSet.Homotopy (Sigma.ι A i ≫ (Limits.Sigma.map f ≫ u)) (Sigma.ι A i ≫ v) :=
        (hi_hom i).some
      let cA := isColimitOfPreserves (MonoidalCategory.tensorRight (Δ[1] : SSet.{u}))
        (coproductIsCoproduct A)
      let cocA : Cocone (Discrete.functor A ⋙ MonoidalCategory.tensorRight (Δ[1] : SSet.{u})) :=
        { pt := K
          ι := Discrete.natTrans fun i ↦ (Hi i.as).h }
      let Htot : SSet.Homotopy (Limits.Sigma.map f ≫ u) v :=
        { h := cA.desc cocA
          h₀ := by
            apply Sigma.hom_ext
            intro i
            rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc,
              show (Sigma.ι A i ▷ (Δ[1] : SSet.{u})) ≫ cA.desc cocA = (Hi i).h from cA.fac cocA ⟨i⟩,
              (Hi i).h₀]
            rfl
          h₁ := by
            apply Sigma.hom_ext
            intro i
            rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc,
              show (Sigma.ι A i ▷ (Δ[1] : SSet.{u})) ≫ cA.desc cocA = (Hi i).h from cA.fac cocA ⟨i⟩,
              (Hi i).h₁]
            rfl
          rel := by ext n ⟨x, _⟩; exact x.2.elim }
      exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨Htot⟩
  have hbij_all : ∀ (Y : KanHomotopyCategory.{u}),
      Function.Bijective (fun (g : toKanHomotopyCategory.obj (∐ B) ⟶ Y) ↦
        toKanHomotopyCategory.map (Limits.Sigma.map f) ≫ g) := by
    intro Y
    have : toKanHomotopyCategory.{u}.EssSurj :=
      Localization.essSurj toKanHomotopyCategory.{u} simplicialGeometricWeakEquivalences.{u}
    let X : SSet.{u} := toKanHomotopyCategory.{u}.objPreimage Y
    let eY : toKanHomotopyCategory.obj X ≅ Y := toKanHomotopyCategory.{u}.objObjPreimageIso Y
    have : (exInfinity.obj X).KanComplex := kanComplex_exInfinity X
    have : IsIso (toKanHomotopyCategory.map (exInfinityUnit.app X)) :=
      isIso_toKanHomotopyCategory_map_exInfinityUnit X
    let e : Y ≅ toKanHomotopyCategory.obj (exInfinity.obj X) :=
      eY.symm ≪≫ asIso (toKanHomotopyCategory.map (exInfinityUnit.app X))
    have hcomp : (fun g : toKanHomotopyCategory.obj (∐ B) ⟶ Y ↦
        toKanHomotopyCategory.map (Limits.Sigma.map f) ≫ g) =
        (fun h ↦ h ≫ e.inv) ∘
          (fun g : toKanHomotopyCategory.obj (∐ B) ⟶ toKanHomotopyCategory.obj (exInfinity.obj X) ↦
            toKanHomotopyCategory.map (Limits.Sigma.map f) ≫ g) ∘
          (fun g ↦ g ≫ e.hom) := by
      funext g; simp [Category.assoc]
    rw [hcomp]
    refine Function.Bijective.comp ?_ (Function.Bijective.comp (hbij_kan (exInfinity.obj X)) ?_)
    · exact ⟨fun a b h ↦ by simpa using congrArg (· ≫ e.hom) h,
        fun b ↦ ⟨b ≫ e.hom, by simp⟩⟩
    · exact ⟨fun a b h ↦ by simpa using congrArg (· ≫ e.inv) h,
        fun b ↦ ⟨b ≫ e.inv, by simp⟩⟩
  obtain ⟨invF, hinvF⟩ := (hbij_all (toKanHomotopyCategory.obj (∐ A))).2 (𝟙 _)
  dsimp only at hinvF
  refine ⟨invF, hinvF, ?_⟩
  apply (hbij_all (toKanHomotopyCategory.obj (∐ B))).1
  dsimp only
  rw [← Category.assoc, hinvF, Category.id_comp, Category.comp_id]

/-- A homotopy equivalence of topological spaces induces a weak homotopy equivalence on
`TopCat.toSSet`. -/
theorem simplicialGeometricWeakEquivalences_toSSet_of_homotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    simplicialGeometricWeakEquivalences
      (TopCat.toSSet.map (TopCat.ofHom e.toFun : TopCat.of X ⟶ TopCat.of Y)) := by
  rw [singular_map_weakEquivalence_iff]
  obtain ⟨hl⟩ := e.left_inv
  obtain ⟨hr⟩ := e.right_inv
  exact isWeakHomotopyEquivalence_of_homotopyInverse e.toFun e.invFun hl hr

/-- A homotopy equivalence of topological spaces induces a weak homotopy equivalence on
`cgSingular`. -/
theorem simplicialGeometricWeakEquivalences_cgSingular_of_homotopyEquiv
    {X Y : CompactlyGeneratedWeakHausdorff.{u}} (f : X ⟶ Y)
    (e : ContinuousMap.HomotopyEquiv X.obj Y.obj) (hf : (cgForgetToTop.map f).hom = e.toFun) :
    simplicialGeometricWeakEquivalences (cgSingular.map f) := by
  have hnat : cgSingular.map f ≫ cgSingularIso.hom.app Y =
      cgSingularIso.hom.app X ≫ TopCat.toSSet.map (cgForgetToTop.map f) :=
    cgSingularIso.hom.naturality f
  have htop : TopCat.toSSet.map (cgForgetToTop.map f) =
      TopCat.toSSet.map (TopCat.ofHom e.toFun : TopCat.of X.obj ⟶ TopCat.of Y.obj) := by
    congr 1
    ext x
    exact congrFun (congrArg DFunLike.coe hf) x
  have hwe : simplicialGeometricWeakEquivalences (TopCat.toSSet.map (cgForgetToTop.map f)) :=
    htop.symm ▸ simplicialGeometricWeakEquivalences_toSSet_of_homotopyEquiv e
  exact simplicialGeometricWeakEquivalences.of_postcomp _ (cgSingularIso.hom.app Y)
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (hnat.symm ▸ simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _) hwe)

/-- The subcomplex of `χ`-small singular simplices of a topological space `X` relative to a family
of open subsets `χ : P → TopologicalSpace.Opens X`. -/
def smallSimplices {X : Type u} [TopologicalSpace X] {P : Type u}
    (χ : P → TopologicalSpace.Opens X) :
    (TopCat.toSSet.obj (TopCat.of X)).Subcomplex where
  obj n := Set.ofPred fun (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) ↦
    ∃ p : P, Set.range σ.down.hom ⊆ (χ p : Set X)
  map α σ hσ := by
    rcases hσ with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    rintro x ⟨t, rfl⟩
    exact hp ⟨SimplexCategory.toTop.map α.unop t, rfl⟩

/-- The `0`-th object of a simplex `c : (nerve P).obj r` of the nerve of a poset `P`. -/
abbrev nerveObjZero {P : Type u} [PartialOrder P] {r : SimplexCategoryᵒᵖ}
    (c : (nerve P).obj r) : P :=
  Functor.obj (c : ComposableArrows P r.unop.len) 0

/-- Monotonicity of a simplex `c : (nerve P).obj r` of the nerve of a poset `P`. -/
theorem nerveObj_le {P : Type u} [PartialOrder P] {r : SimplexCategoryᵒᵖ}
    (c : (nerve P).obj r) {i j : Fin (r.unop.len + 1)} (h : i ≤ j) :
    Functor.obj (c : ComposableArrows P r.unop.len) i ≤
      Functor.obj (c : ComposableArrows P r.unop.len) j :=
  leOfHom ((c : ComposableArrows P r.unop.len).map (homOfLE h))

/-- Helper to compare two inclusions into `openCoverBorel` when their nerve simplices coincide. -/
theorem openCoverBorel_ι_eq {X : Type u} [TopologicalSpace X] {P : Type u} [PartialOrder P]
    (χ : P → TopologicalSpace.Opens X) {r : SimplexCategoryᵒᵖ} {A : TopCat.{u}}
    {c₁ c₂ : (nerve P).obj r} (hc : c₁ = c₂)
    (f₁ : A ⟶ TopCat.of ↥(χ (nerveObjZero c₁)))
    (f₂ : A ⟶ TopCat.of ↥(χ (nerveObjZero c₂)))
    (hf : ∀ x, (f₁ x).1 = (f₂ x).1) :
    TopCat.toSSet.map f₁ ≫
      Sigma.ι (fun c' : (nerve P).obj r ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c₁ =
    TopCat.toSSet.map f₂ ≫
      Sigma.ι (fun c' : (nerve P).obj r ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c₂ := by
  subst hc
  congr 2
  ext x
  exact hf x

/-- The Borel bisimplicial set associated to a monotone family of open subsets
`χ : P → TopologicalSpace.Opens X` indexed by a poset `P`: in horizontal degree `r`, it is the
coproduct over `r`-simplices `p₀ ≤ ... ≤ pᵣ` of `nerve P` of `TopCat.toSSet.obj (χ p₀)`. -/
def openCoverBorel {X : Type u} [TopologicalSpace X] {P : Type u} [PartialOrder P]
    (χ : P → TopologicalSpace.Opens X) (hχ : Monotone χ) :
    SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj r := ∐ fun (c : (nerve P).obj r) ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c)))
  map {r₁ r₂} α := Sigma.desc fun c ↦
    TopCat.toSSet.map (TopCat.ofHom
      ⟨fun x ↦ ⟨x.1, hχ (nerveObj_le c (Fin.zero_le (α.unop.toOrderHom 0))) x.2⟩,
        continuous_subtype_val.subtype_mk _⟩) ≫
      Sigma.ι (fun c' : (nerve P).obj r₂ ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c'))))
        ((nerve P).map α c)
  map_id r := by
    apply Sigma.hom_ext
    intro c
    rw [Sigma.ι_comp_desc, Category.comp_id]
    have hEq : (nerve P).map (𝟙 r) c = c := ConcreteCategory.congr_hom ((nerve P).map_id r) c
    refine (openCoverBorel_ι_eq χ hEq _ (𝟙 _) (fun _ ↦ rfl)).trans ?_
    rw [TopCat.toSSet.map_id, Category.id_comp]
  map_comp {r₁ r₂ r₃} α β := by
    apply Sigma.hom_ext
    intro c
    rw [Sigma.ι_comp_desc, ← Category.assoc, Sigma.ι_comp_desc, Category.assoc, Sigma.ι_comp_desc,
      ← Category.assoc, ← TopCat.toSSet.map_comp]
    have hEq : (nerve P).map (α ≫ β) c = (nerve P).map β ((nerve P).map α c) :=
      ConcreteCategory.congr_hom ((nerve P).map_comp α β) c
    exact openCoverBorel_ι_eq χ hEq _ _ (fun _ ↦ rfl)

theorem openCoverBorel_map_ι {X : Type u} [TopologicalSpace X] {P : Type u} [PartialOrder P]
    (χ : P → TopologicalSpace.Opens X) (hχ : Monotone χ)
    {r₁ r₂ : SimplexCategoryᵒᵖ} (α : r₁ ⟶ r₂) (c : (nerve P).obj r₁) :
    Sigma.ι (fun c' : (nerve P).obj r₁ ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c ≫
        (openCoverBorel χ hχ).map α =
      TopCat.toSSet.map (TopCat.ofHom
        ⟨fun x : ↥(χ (nerveObjZero c)) ↦
            ⟨x.1, hχ (nerveObj_le c (Fin.zero_le (α.unop.toOrderHom 0))) x.2⟩,
          continuous_subtype_val.subtype_mk _⟩) ≫
        Sigma.ι (fun c' : (nerve P).obj r₂ ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c'))))
          ((nerve P).map α c) :=
  Sigma.ι_comp_desc _ c

/-- The bisimplicial augmentation `openCoverBorel χ hχ ⟶ const (smallSimplices χ)`. -/
def openCoverBorelNat {X : Type u} [TopologicalSpace X] {P : Type u} [PartialOrder P]
    (χ : P → TopologicalSpace.Opens X) (hχ : Monotone χ) :
    openCoverBorel χ hχ ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (smallSimplices χ : SSet.{u}) where
  app r := Sigma.desc fun c ↦
    { app := fun s ↦ TypeCat.ofHom fun σ ↦
        ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app s σ,
          show ∃ p : P, Set.range ((TopCat.toSSet.map
              (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app s σ).down.hom ⊆ (χ p : Set X) from
            ⟨nerveObjZero c, by rintro _ ⟨t, rfl⟩; exact (σ.down.hom t).2⟩⟩
      naturality := fun s₁ s₂ β ↦ by
        ext σ
        apply Subtype.ext
        exact ConcreteCategory.congr_hom
          ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).naturality β) σ }
  naturality {r₁ r₂} α := by
    apply Sigma.hom_ext
    intro c
    dsimp [openCoverBorel]
    rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, Category.comp_id,
      Sigma.ι_comp_desc]
    ext s σ
    apply Subtype.ext
    rfl

private theorem openCoverBorelNat_ι_app {X : Type u} [TopologicalSpace X] {P : Type u}
    [PartialOrder P] (χ : P → TopologicalSpace.Opens X) (hχ : Monotone χ)
    (r s : SimplexCategoryᵒᵖ) (c : (nerve P).obj r)
    (τ : (TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c)))).obj s) :
    ((openCoverBorelNat χ hχ).app r).app s
        ((Sigma.ι (fun c' : (nerve P).obj r ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c).app s τ) =
      ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app s τ,
        ⟨nerveObjZero c, by rintro _ ⟨t, rfl⟩; exact (τ.down.hom t).2⟩⟩ := by
  let leg (c' : (nerve P).obj r) :
      TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c'))) ⟶ (smallSimplices χ : SSet.{u}) :=
    { app := fun s' ↦ TypeCat.ofHom fun σ ↦
        ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app s' σ,
          ⟨nerveObjZero c', by rintro _ ⟨t, rfl⟩; exact (σ.down.hom t).2⟩⟩
      naturality := fun s₁ s₂ β ↦ by
        ext σ; apply Subtype.ext
        exact ConcreteCategory.congr_hom
          ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).naturality β) σ }
  exact ConcreteCategory.congr_hom
    (congrArg (fun t : TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c))) ⟶
        (smallSimplices χ : SSet.{u}) ↦ t.app s)
      (Sigma.ι_comp_desc leg c)) τ

/-- The canonical augmentation from the diagonal of `openCoverBorel χ` to `smallSimplices χ`. -/
def openCoverBorelToSmall {X : Type u} [TopologicalSpace X] {P : Type u} [PartialOrder P]
    (χ : P → TopologicalSpace.Opens X) (hχ : Monotone χ) :
    diagonal.obj (openCoverBorel χ hχ) ⟶ (smallSimplices χ : SSet.{u}) :=
  diagonal.map (openCoverBorelNat χ hχ)

/-- Transpose of a bisimplicial set `SimplexCategoryᵒᵖ ⥤ SSet.{u}`. -/
def transposeBisimplicial (F : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj s :=
    { obj := fun r ↦ (F.obj r).obj s
      map := fun α ↦ (F.map α).app s
      map_id := fun r ↦ by rw [F.map_id]; rfl
      map_comp := fun α β ↦ by rw [F.map_comp]; rfl }
  map β :=
    { app := fun r ↦ (F.obj r).map β
      naturality := fun _ _ α ↦ ((F.map α).naturality β).symm }
  map_id s := by ext r x; exact ConcreteCategory.congr_hom ((F.obj r).map_id s) x
  map_comp β₁ β₂ := by ext r x; exact ConcreteCategory.congr_hom ((F.obj r).map_comp β₁ β₂) x

/-- Transpose of a morphism of bisimplicial sets. -/
def transposeBisimplicialMap {F G : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (η : F ⟶ G) :
    transposeBisimplicial F ⟶ transposeBisimplicial G where
  app s :=
    { app := fun r ↦ (η.app r).app s
      naturality := fun r₁ r₂ α ↦ by
        ext x
        exact ConcreteCategory.congr_hom
          (congrArg (fun t : F.obj r₁ ⟶ G.obj r₂ ↦ t.app s) (η.naturality α)) x }
  naturality _ _ β := by
    ext r x
    exact ConcreteCategory.congr_hom ((η.app r).naturality β) x

/-- The diagonal of a bisimplicial set is isomorphic to the diagonal of its transpose. -/
def diagonalTransposeIso (F : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    diagonal.obj F ≅ diagonal.obj (transposeBisimplicial F) where
  hom :=
    { app := fun _ ↦ 𝟙 _
      naturality := fun _ _ α ↦ by
        ext x
        exact (ConcreteCategory.congr_hom ((F.map α).naturality α) x).symm }
  inv :=
    { app := fun _ ↦ 𝟙 _
      naturality := fun _ _ α ↦ by
        ext x
        exact ConcreteCategory.congr_hom ((F.map α).naturality α) x }
  hom_inv_id := by ext n x; rfl
  inv_hom_id := by ext n x; rfl

private def openCoverBorelEvalIso {X : Type u} [TopologicalSpace X] {P : Type u} [PartialOrder P]
    (χ : P → TopologicalSpace.Opens X) (s r : SimplexCategoryᵒᵖ) :
    (∐ fun c : (nerve P).obj r ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c)))).obj s ≅
      Σ c : (nerve P).obj r, (TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c)))).obj s :=
  (Limits.colimitObjIsoColimitCompEvaluation
    (Discrete.functor fun c : (nerve P).obj r ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c)))) s) ≪≫
  (Limits.HasColimit.isoOfNatIso
    (Discrete.natIso
      (F := (Discrete.functor fun c : (nerve P).obj r ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c)))) ⋙
        (CategoryTheory.evaluation _ _).obj s)
      (G := Discrete.functor fun c : (nerve P).obj r ↦ (TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c)))).obj s)
      fun _ ↦ Iso.refl _)) ≪≫
  (Types.coproductIso fun c : (nerve P).obj r ↦ (TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c)))).obj s)

private theorem openCoverBorelEvalIso_ι {X : Type u} [TopologicalSpace X] {P : Type u}
    [PartialOrder P] (χ : P → TopologicalSpace.Opens X) (s r : SimplexCategoryᵒᵖ)
    (c : (nerve P).obj r) (τ : (TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c)))).obj s) :
    (openCoverBorelEvalIso χ s r).hom ((Sigma.ι (fun c' : (nerve P).obj r ↦
        TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c).app s τ) = ⟨c, τ⟩ := by
  have h : (Sigma.ι (fun c' : (nerve P).obj r ↦
        TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c).app s ≫
      (openCoverBorelEvalIso χ s r).hom =
      TypeCat.ofHom (fun t ↦ (⟨c, t⟩ : Σ c' : (nerve P).obj r,
        (TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))).obj s)) := by
    dsimp only [openCoverBorelEvalIso, Sigma.ι]
    rw [Iso.trans_hom, ← Category.assoc, colimitObjIsoColimitCompEvaluation_ι_app_hom,
      Iso.trans_hom, ← Category.assoc, HasColimit.ι_isoOfNatIso_hom]
    simp only [Discrete.natIso_hom_app, Iso.refl_hom, Category.id_comp, Types.coproductIso]
    exact colimit.ι_desc _ _
  exact ConcreteCategory.congr_hom h τ

private abbrev smallCoverFib {X : Type u} [TopologicalSpace X] {P : Type u} [PartialOrder P]
    (χ : P → TopologicalSpace.Opens X) (s : SimplexCategoryᵒᵖ)
    (σ : (smallSimplices χ : SSet.{u}).obj s) : SSet.{u} :=
  nerve { p : P // Set.range σ.1.down.hom ⊆ (χ p : Set X) }

private def smallCoverIncl {X : Type u} [TopologicalSpace X] {P : Type u} [PartialOrder P]
    (χ : P → TopologicalSpace.Opens X) (s : SimplexCategoryᵒᵖ)
    (σ : (smallSimplices χ : SSet.{u}).obj s) :
    { p : P // Set.range σ.1.down.hom ⊆ (χ p : Set X) } ⥤ P :=
  Monotone.functor (f := Subtype.val) fun _ _ h ↦ h

private def openCoverBorelTransposeHom {X : Type u} [TopologicalSpace X] {P : Type u}
    [PartialOrder P] (χ : P → TopologicalSpace.Opens X) (hχ : Monotone χ) (s : SimplexCategoryᵒᵖ) :
    (∐ smallCoverFib χ s) ⟶ (transposeBisimplicial (openCoverBorel χ hχ)).obj s :=
  Sigma.desc fun σ ↦
    { app := fun r ↦ TypeCat.ofHom fun d ↦
        let c : (nerve P).obj r := (nerveMap (smallCoverIncl χ s σ)).app r d
        let τ : (TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c)))).obj s :=
          ULift.up (TopCat.ofHom ⟨fun t ↦ ⟨σ.1.down.hom t,
              (Functor.obj (d : ComposableArrows _ r.unop.len) 0).2 ⟨t, rfl⟩⟩,
            (ContinuousMap.continuous σ.1.down.hom).subtype_mk _⟩)
        (Sigma.ι (fun c' : (nerve P).obj r ↦
          TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c).app s τ
      naturality := fun r₁ r₂ α ↦ by
        ext d
        let c₁ : (nerve P).obj r₁ := (nerveMap (smallCoverIncl χ s σ)).app r₁ d
        let τ₁ : (TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c₁)))).obj s :=
          ULift.up (TopCat.ofHom ⟨fun t ↦ ⟨σ.1.down.hom t,
              (Functor.obj (d : ComposableArrows _ r₁.unop.len) 0).2 ⟨t, rfl⟩⟩,
            (ContinuousMap.continuous σ.1.down.hom).subtype_mk _⟩)
        have hnat := ConcreteCategory.congr_hom
          (congrArg (fun t : TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c₁))) ⟶
              (openCoverBorel χ hχ).obj r₂ ↦ t.app s)
            (openCoverBorel_map_ι χ hχ α c₁)) τ₁
        let ι1 (c : (nerve P).obj r₁) :=
          Sigma.ι (fun c' : (nerve P).obj r₁ ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c
        change _ = (((openCoverBorel χ hχ).map α).app s) ((ι1 c₁).app s τ₁)
        rw [show (((openCoverBorel χ hχ).map α).app s) ((ι1 c₁).app s τ₁) =
            (ι1 c₁ ≫ (openCoverBorel χ hχ).map α).app s τ₁ from rfl, hnat]
        have hceq : (nerve P).map α c₁ = (nerveMap (smallCoverIncl χ s σ)).app r₂ ((smallCoverFib χ s σ).map α d) :=
          (ConcreteCategory.congr_hom ((nerveMap (smallCoverIncl χ s σ)).naturality α) d).symm
        apply (ConcreteCategory.bijective_of_isIso (openCoverBorelEvalIso χ s r₂).hom).1
        simp only [NatTrans.comp_app]
        let c₂ : (nerve P).obj r₂ := (nerveMap (smallCoverIncl χ s σ)).app r₂ ((smallCoverFib χ s σ).map α d)
        let τ₂ : (TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c₂)))).obj s :=
          ULift.up (TopCat.ofHom ⟨fun t ↦ ⟨σ.1.down.hom t,
              (Functor.obj (((smallCoverFib χ s σ).map α d) : ComposableArrows _ r₂.unop.len) 0).2 ⟨t, rfl⟩⟩,
            (ContinuousMap.continuous σ.1.down.hom).subtype_mk _⟩)
        change (openCoverBorelEvalIso χ s r₂).hom ((Sigma.ι (fun c' : (nerve P).obj r₂ ↦
            TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c₂).app s τ₂) =
          (openCoverBorelEvalIso χ s r₂).hom ((Sigma.ι (fun c' : (nerve P).obj r₂ ↦
            TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) ((nerve P).map α c₁)).app s
            ((TopCat.toSSet.map (TopCat.ofHom
              ⟨fun x : ↥(χ (nerveObjZero c₁)) ↦
                  ⟨x.1, hχ (nerveObj_le c₁ (Fin.zero_le (α.unop.toOrderHom 0))) x.2⟩,
                continuous_subtype_val.subtype_mk _⟩)).app s τ₁))
        rw [openCoverBorelEvalIso_ι χ s r₂ c₂ τ₂, openCoverBorelEvalIso_ι χ s r₂]
        refine Sigma.ext hceq.symm ?_
        apply heq_of_eqRec_eq (by rfl)
        apply ULift.ext
        apply ConcreteCategory.hom_ext
        intro t
        exact Subtype.ext rfl }

private def smallCoverSimplex {X : Type u} [TopologicalSpace X] {P : Type u} [PartialOrder P]
    (χ : P → TopologicalSpace.Opens X) (s : SimplexCategoryᵒᵖ)
    (σ : (smallSimplices χ : SSet.{u}).obj s) (r : SimplexCategoryᵒᵖ)
    (d : (smallCoverFib χ s σ).obj r) :
    (TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero ((nerveMap (smallCoverIncl χ s σ)).app r d))))).obj s :=
  ULift.up (TopCat.ofHom ⟨fun t ↦ ⟨σ.1.down.hom t,
      (Functor.obj (d : ComposableArrows _ r.unop.len) 0).2 ⟨t, rfl⟩⟩,
    (ContinuousMap.continuous σ.1.down.hom).subtype_mk _⟩)

private theorem openCoverBorelTransposeHom_ι_app {X : Type u} [TopologicalSpace X] {P : Type u}
    [PartialOrder P] (χ : P → TopologicalSpace.Opens X) (hχ : Monotone χ) (s : SimplexCategoryᵒᵖ)
    (σ : (smallSimplices χ : SSet.{u}).obj s) (r : SimplexCategoryᵒᵖ)
    (d : (smallCoverFib χ s σ).obj r) :
    (Sigma.ι (smallCoverFib χ s) σ ≫ openCoverBorelTransposeHom χ hχ s).app r d =
      (Sigma.ι (fun c' : (nerve P).obj r ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c'))))
        ((nerveMap (smallCoverIncl χ s σ)).app r d)).app s (smallCoverSimplex χ s σ r d) :=
  ConcreteCategory.congr_hom
    (congrArg (fun t : smallCoverFib χ s σ ⟶ (transposeBisimplicial (openCoverBorel χ hχ)).obj s ↦ t.app r)
      (Sigma.ι_comp_desc _ σ)) d

private def openCoverBorelTransposeInvFun {X : Type u} [TopologicalSpace X] {P : Type u}
    [PartialOrder P] (χ : P → TopologicalSpace.Opens X) (hχ : Monotone χ) (s r : SimplexCategoryᵒᵖ) :
    (Σ c : (nerve P).obj r, (TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c)))).obj s) →
      (∐ smallCoverFib χ s).obj r := fun ⟨c, τ⟩ ↦
  let σ : (smallSimplices χ : SSet.{u}).obj s :=
    ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app s τ,
      show ∃ p : P, Set.range ((TopCat.toSSet.map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app s τ).down.hom ⊆ (χ p : Set X) from
        ⟨nerveObjZero c, by rintro _ ⟨t, rfl⟩; exact (τ.down.hom t).2⟩⟩
  let d : (smallCoverFib χ s σ).obj r := ComposableArrows.mkOfObjOfMapSucc
    (fun i ↦ ⟨Functor.obj (c : ComposableArrows P r.unop.len) i, fun x hx ↦
      hχ (nerveObj_le c (Fin.zero_le i)) (by
        rcases hx with ⟨t, rfl⟩; exact (τ.down.hom t).2)⟩)
    (fun i ↦ homOfLE (nerveObj_le c (Fin.castSucc_le_succ i)))
  (Sigma.ι (smallCoverFib χ s) σ).app r d

private def openCoverBorelTransposeInv {X : Type u} [TopologicalSpace X] {P : Type u}
    [PartialOrder P] (χ : P → TopologicalSpace.Opens X) (hχ : Monotone χ) (s : SimplexCategoryᵒᵖ) :
    (transposeBisimplicial (openCoverBorel χ hχ)).obj s ⟶ (∐ smallCoverFib χ s) where
  app r := (openCoverBorelEvalIso χ s r).hom ≫ TypeCat.ofHom (openCoverBorelTransposeInvFun χ hχ s r)
  naturality r₁ r₂ α := by
    ext x
    rcases hp : (openCoverBorelEvalIso χ s r₁).hom x with ⟨c, τ⟩
    have hx' : x = (Sigma.ι (fun c' : (nerve P).obj r₁ ↦
        TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c).app s τ := by
      apply (ConcreteCategory.bijective_of_isIso (openCoverBorelEvalIso χ s r₁).hom).1
      rw [openCoverBorelEvalIso_ι, hp]
    subst hx'
    have h2 : (((openCoverBorel χ hχ).map α).app s)
        ((Sigma.ι (fun c' : (nerve P).obj r₁ ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c).app s τ) =
        (Sigma.ι (fun c' : (nerve P).obj r₂ ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c'))))
          ((nerve P).map α c)).app s
          ((TopCat.toSSet.map (TopCat.ofHom
            ⟨fun x : ↥(χ (nerveObjZero c)) ↦
                ⟨x.1, hχ (nerveObj_le c (Fin.zero_le (α.unop.toOrderHom 0))) x.2⟩,
              continuous_subtype_val.subtype_mk _⟩)).app s τ) :=
      ConcreteCategory.congr_hom
        (congrArg (fun t : TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c))) ⟶
            (openCoverBorel χ hχ).obj r₂ ↦ t.app s)
          (openCoverBorel_map_ι χ hχ α c)) τ
    change openCoverBorelTransposeInvFun χ hχ s r₂ ((openCoverBorelEvalIso χ s r₂).hom ((((openCoverBorel χ hχ).map α).app s)
        ((Sigma.ι (fun c' : (nerve P).obj r₁ ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c).app s τ))) =
      ((∐ smallCoverFib χ s).map α) (openCoverBorelTransposeInvFun χ hχ s r₁ ((openCoverBorelEvalIso χ s r₁).hom
        ((Sigma.ι (fun c' : (nerve P).obj r₁ ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c).app s τ)))
    rw [h2, openCoverBorelEvalIso_ι, openCoverBorelEvalIso_ι]
    dsimp only [openCoverBorelTransposeInvFun]
    let σ₁ : (smallSimplices χ : SSet.{u}).obj s :=
      ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app s τ,
        show ∃ p : P, Set.range ((TopCat.toSSet.map
            (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app s τ).down.hom ⊆ (χ p : Set X) from
          ⟨nerveObjZero c, by rintro _ ⟨t, rfl⟩; exact (τ.down.hom t).2⟩⟩
    let d₁ : (smallCoverFib χ s σ₁).obj r₁ := ComposableArrows.mkOfObjOfMapSucc
      (fun i ↦ ⟨Functor.obj (c : ComposableArrows P r₁.unop.len) i, fun x hx ↦
        hχ (nerveObj_le c (Fin.zero_le i)) (by
          rcases hx with ⟨t, rfl⟩; exact (τ.down.hom t).2)⟩)
      (fun i ↦ homOfLE (nerveObj_le c (Fin.castSucc_le_succ i)))
    have hnat : ((∐ smallCoverFib χ s).map α) ((Sigma.ι (smallCoverFib χ s) σ₁).app r₁ d₁) =
        (Sigma.ι (smallCoverFib χ s) σ₁).app r₂ ((smallCoverFib χ s σ₁).map α d₁) :=
      (ConcreteCategory.congr_hom ((Sigma.ι (smallCoverFib χ s) σ₁).naturality α) d₁).symm
    change (Sigma.ι (smallCoverFib χ s) σ₁).app r₂ _ = ((∐ smallCoverFib χ s).map α) ((Sigma.ι (smallCoverFib χ s) σ₁).app r₁ d₁)
    rw [hnat]
    congr 1

private def openCoverBorelTransposeIso {X : Type u} [TopologicalSpace X] {P : Type u}
    [PartialOrder P] (χ : P → TopologicalSpace.Opens X) (hχ : Monotone χ) (s : SimplexCategoryᵒᵖ) :
    (∐ smallCoverFib χ s) ≅ (transposeBisimplicial (openCoverBorel χ hχ)).obj s where
  hom := openCoverBorelTransposeHom χ hχ s
  inv := openCoverBorelTransposeInv χ hχ s
  hom_inv_id := by
    apply Sigma.hom_ext
    intro σ
    ext r d
    change openCoverBorelTransposeInvFun χ hχ s r ((openCoverBorelEvalIso χ s r).hom
        ((Sigma.ι (smallCoverFib χ s) σ ≫ openCoverBorelTransposeHom χ hχ s).app r d)) = _
    rw [openCoverBorelTransposeHom_ι_app, openCoverBorelEvalIso_ι]
    dsimp only [openCoverBorelTransposeInvFun]
    congr 1
  inv_hom_id := by
    ext r x
    rcases hp : (openCoverBorelEvalIso χ s r).hom x with ⟨c, τ⟩
    have hx' : x = (Sigma.ι (fun c' : (nerve P).obj r ↦
        TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c).app s τ := by
      apply (ConcreteCategory.bijective_of_isIso (openCoverBorelEvalIso χ s r).hom).1
      rw [openCoverBorelEvalIso_ι, hp]
    subst hx'
    change (openCoverBorelTransposeHom χ hχ s).app r (openCoverBorelTransposeInvFun χ hχ s r
        ((openCoverBorelEvalIso χ s r).hom
          ((Sigma.ι (fun c' : (nerve P).obj r ↦ TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c).app s τ))) = _
    rw [openCoverBorelEvalIso_ι]
    dsimp only [openCoverBorelTransposeInvFun]
    let σ₁ : (smallSimplices χ : SSet.{u}).obj s :=
      ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app s τ,
        show ∃ p : P, Set.range ((TopCat.toSSet.map
            (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app s τ).down.hom ⊆ (χ p : Set X) from
          ⟨nerveObjZero c, by rintro _ ⟨t, rfl⟩; exact (τ.down.hom t).2⟩⟩
    let d₁ : (smallCoverFib χ s σ₁).obj r := ComposableArrows.mkOfObjOfMapSucc
      (fun i ↦ ⟨Functor.obj (c : ComposableArrows P r.unop.len) i, fun x hx ↦
        hχ (nerveObj_le c (Fin.zero_le i)) (by
          rcases hx with ⟨t, rfl⟩; exact (τ.down.hom t).2)⟩)
      (fun i ↦ homOfLE (nerveObj_le c (Fin.castSucc_le_succ i)))
    apply (ConcreteCategory.bijective_of_isIso (openCoverBorelEvalIso χ s r).hom).1
    rw [show (openCoverBorelTransposeHom χ hχ s).app r ((Sigma.ι (smallCoverFib χ s) σ₁).app r d₁) =
        (Sigma.ι (smallCoverFib χ s) σ₁ ≫ openCoverBorelTransposeHom χ hχ s).app r d₁ from rfl,
      openCoverBorelTransposeHom_ι_app, openCoverBorelEvalIso_ι]
    change _ = (openCoverBorelEvalIso χ s r).hom ((Sigma.ι (fun c' : (nerve P).obj r ↦
        TopCat.toSSet.obj (TopCat.of ↥(χ (nerveObjZero c')))) c).app s τ)
    rw [openCoverBorelEvalIso_ι]
    refine Sigma.ext (by ext i; rfl) ?_
    apply heq_of_eqRec_eq (by rfl)
    apply ULift.ext
    apply ConcreteCategory.hom_ext
    intro t
    exact Subtype.ext rfl

private def openCoverBorelConstIso (S : Type u) :
    (∐ fun _ : S ↦ (Δ[0] : SSet.{u})) ≅ (Functor.const SimplexCategoryᵒᵖ).obj S := by
  have hSub0 : ∀ (m : SimplexCategoryᵒᵖ), Subsingleton ((Δ[0] : SSet.{u}).obj m) := fun m ↦
    ⟨fun x y ↦ stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun t ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm)))⟩
  let constPt (σ' : S) : (Δ[0] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S :=
    { app := fun _ ↦ TypeCat.ofHom fun _ ↦ σ'
      naturality := fun _ _ _ ↦ rfl }
  exact
    { hom := Sigma.desc constPt
      inv :=
        { app := fun r ↦ TypeCat.ofHom fun (σ : S) ↦
            (Sigma.ι (fun _ : S ↦ (Δ[0] : SSet.{u})) σ).app r (stdSimplex.objEquiv.symm
              (SimplexCategory.Hom.mk (OrderHom.const _ 0)))
          naturality := fun r₁ r₂ α ↦ by
            ext (σ : S)
            have h := ConcreteCategory.congr_hom
              ((Sigma.ι (fun _ : S ↦ (Δ[0] : SSet.{u})) σ).naturality α)
              (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (OrderHom.const _ 0)))
            dsimp only [CategoryTheory.types_comp_apply, TypeCat.Fun.toFun_apply] at h ⊢
            change (Sigma.ι (fun _ : S ↦ (Δ[0] : SSet.{u})) σ).app r₂ _ =
              ((∐ fun _ : S ↦ (Δ[0] : SSet.{u})).map α)
                ((Sigma.ι (fun _ : S ↦ (Δ[0] : SSet.{u})) σ).app r₁ _)
            rw [← h]
            exact congrArg _ ((hSub0 r₂).elim _ _) }
      hom_inv_id := by
        apply Sigma.hom_ext
        intro σ
        ext r x
        have h := ConcreteCategory.congr_hom
          (congrArg (fun t : (Δ[0] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S ↦ t.app r)
            (Sigma.ι_comp_desc constPt σ)) x
        change (Sigma.ι (fun _ : S ↦ (Δ[0] : SSet.{u}))
          ((Sigma.desc constPt).app r ((Sigma.ι (fun _ : S ↦ (Δ[0] : SSet.{u})) σ).app r x))).app r _ =
          (Sigma.ι (fun _ : S ↦ (Δ[0] : SSet.{u})) σ).app r x
        have hσ : (Sigma.desc constPt).app r
            ((Sigma.ι (fun _ : S ↦ (Δ[0] : SSet.{u})) σ).app r x) = σ := h
        rw [hσ]
        congr 1
        exact (hSub0 r).elim _ _
      inv_hom_id := by
        ext r σ
        exact ConcreteCategory.congr_hom
          (congrArg (fun t : (Δ[0] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S ↦ t.app r)
            (Sigma.ι_comp_desc constPt σ)) _ }

private theorem openCoverBorelConstIso_hom_ι_app (S : Type u) (σ : S) (r : SimplexCategoryᵒᵖ)
    (x : (Δ[0] : SSet.{u}).obj r) :
    (Sigma.ι (fun _ : S ↦ (Δ[0] : SSet.{u})) σ ≫ (openCoverBorelConstIso S).hom).app r x = σ := by
  let constPt (σ' : S) : (Δ[0] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S :=
    { app := fun _ ↦ TypeCat.ofHom fun _ ↦ σ'
      naturality := fun _ _ _ ↦ rfl }
  exact ConcreteCategory.congr_hom
    (congrArg (fun t : (Δ[0] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S ↦ t.app r)
      (Sigma.ι_comp_desc constPt σ)) x

attribute [local instance] kanQuillenModelCategory in
/-- If for every `χ`-small singular simplex `σ : |Δ^s| → X`, the poset `{ p : P | range σ ⊆ χ p }`
has weakly contractible nerve, then `openCoverBorelToSmall χ hχ` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_openCoverBorelToSmall
    {X : Type u} [TopologicalSpace X] {P : Type u} [PartialOrder P]
    (χ : P → TopologicalSpace.Opens X) (hχ : Monotone χ)
    (hcover : ∀ (s : SimplexCategoryᵒᵖ) (σ : (smallSimplices χ : SSet.{u}).obj s),
      IsWeaklyContractible (nerve { p : P // Set.range σ.1.down.hom ⊆ (χ p : Set X) })) :
    simplicialGeometricWeakEquivalences (openCoverBorelToSmall χ hχ) := by
  let B := openCoverBorel χ hχ
  let C := (Functor.const SimplexCategoryᵒᵖ).obj (smallSimplices χ : SSet.{u})
  let η : B ⟶ C := openCoverBorelNat χ hχ
  have hsq : diagonal.map η ≫ (diagonalTransposeIso C).hom =
      (diagonalTransposeIso B).hom ≫ diagonal.map (transposeBisimplicialMap η) := by
    ext n x; rfl
  suffices hdiag : simplicialGeometricWeakEquivalences (diagonal.map (transposeBisimplicialMap η)) by
    exact simplicialGeometricWeakEquivalences.of_postcomp _ (diagonalTransposeIso C).hom
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (hsq.symm ▸ simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _) hdiag)
  refine (HomotopicalAlgebra.weakEquivalence_iff
    (WeakExponentialLimit.Dugger.bisimplicialDiagonal.map (transposeBisimplicialMap η))).1 ?_
  apply WeakExponentialLimit.Dugger.bisimplicialDiagonal_map_weakEquivalence
  intro s
  refine (HomotopicalAlgebra.weakEquivalence_iff ((transposeBisimplicialMap η).app s)).2 ?_
  change simplicialGeometricWeakEquivalences ((transposeBisimplicialMap η).app s)
  let S_s := (smallSimplices χ : SSet.{u}).obj s
  let Fib (σ : S_s) : SSet.{u} := nerve { p : P // Set.range σ.1.down.hom ⊆ (χ p : Set X) }
  let eB := openCoverBorelTransposeIso χ hχ s
  let eC : (∐ fun _ : S_s ↦ (Δ[0] : SSet.{u})) ≅ (transposeBisimplicial C).obj s :=
    openCoverBorelConstIso S_s
  let toPt (σ : S_s) : Fib σ ⟶ (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.from (Fib σ)
  have hcomm : eB.hom ≫ (transposeBisimplicialMap η).app s = Limits.Sigma.map toPt ≫ eC.hom := by
    apply Sigma.hom_ext
    intro σ
    rw [Limits.Sigma.ι_map_assoc]
    ext r d
    change ((openCoverBorelNat χ hχ).app r).app s
        ((Sigma.ι (smallCoverFib χ s) σ ≫ openCoverBorelTransposeHom χ hχ s).app r d) =
      (Sigma.ι (fun _ : S_s ↦ (Δ[0] : SSet.{u})) σ ≫ (openCoverBorelConstIso S_s).hom).app r ((toPt σ).app r d)
    rw [openCoverBorelTransposeHom_ι_app, openCoverBorelConstIso_hom_ι_app,
      openCoverBorelNat_ι_app]
    apply Subtype.ext
    apply ULift.ext
    apply ConcreteCategory.hom_ext
    intro t
    rfl
  have hsigma : simplicialGeometricWeakEquivalences (Limits.Sigma.map toPt) := by
    apply simplicialGeometricWeakEquivalences_sigmaMap
    intro σ
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1 (hcover s σ))
  have : IsIso eB.hom := Iso.isIso_hom eB
  have : IsIso eC.hom := Iso.isIso_hom eC
  exact simplicialGeometricWeakEquivalences.of_precomp eB.hom _
    (simplicialGeometricWeakEquivalences.of_isIso eB.hom)
    (hcomm.symm ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ hsigma
      (simplicialGeometricWeakEquivalences.of_isIso eC.hom))

end

end HigherAlgebra.Topology
