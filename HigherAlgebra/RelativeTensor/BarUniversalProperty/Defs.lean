module

public import HASpec.Ch04.S08.S04.I003
public import HigherAlgebra.Operad.TensorFunctor
public import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
public import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.NerveCartesianFibrations
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation

/-!
# Foundations for the universal property of the relative tensor product

This module provides basic bridges between the `HASpec` definitions for HA Lemma 4.8.4.3 and the
`HigherAlgebra.Operad` / `HigherToposTheory` APIs:

* exact compatibility of `IsInfinityOperad`, `IsEdgeTransport`, and `IsTensorFunctor`;
* strongly coCartesian inert morphisms in `Assoc^⊗`, `RM^⊗`, and `LM^⊗`, and the identification of
  inert edges over inert morphisms with coCartesian edges;
* the isomorphism `functorSSet A E ≅ (ihom A).obj E` and its compatibility with precomposition,
  `funColimSubcomplex`, and pointwise colimits in functor quasicategories;
* homotopy and composition invariance of `PreservesColimitsSeparatelyInFactors`.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra HigherToposTheory
open HigherToposTheory.ColimitPreservingBifunctors (PreservesColimitsSeparatelyIndexedBy sliceLeft
  sliceRight)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open Ch04S08S04I001Helpers Ch04S08S04I002Helpers Ch04S08S04I003Helpers Ch04S08S04I010Helpers
open scoped Simplicial

universe u

namespace HigherAlgebra.RelativeTensor.BarUniversalProperty

/-! ### Bridges to `HigherAlgebra.Operad` and `HigherAlgebra.Quasicategory` -/

/-- `Ch04S08S04I001Helpers.IsInfinityOperad` implies `HigherAlgebra.Operad.IsInfinityOperad`. -/
theorem isInfinityOperad_of_spec {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (h : Ch04S08S04I001Helpers.IsInfinityOperad X p) :
    HigherAlgebra.Operad.IsInfinityOperad p := by
  refine ⟨h.1, h.2.1, h.2.2⟩

/-- `Ch04S08S04I002Helpers.IsEdgeTransport` agrees with `HigherAlgebra.Quasicategory.IsEdgeTransport`. -/
theorem isEdgeTransport_iff_spec {X O : SSet.{u}} {p : X ⟶ O} {T U : O _⦋0⦌} (g : Edge T U)
    (F : strictFiber p T ⟶ strictFiber p U) :
    Ch04S08S04I002Helpers.IsEdgeTransport p g F ↔
      ∃ H, HigherAlgebra.Quasicategory.IsEdgeTransport p g F H :=
  ⟨fun ⟨H, h₀, h₁, hp, hc⟩ ↦ ⟨H, ⟨h₀, h₁, hp, hc⟩⟩,
   fun ⟨H, hH⟩ ↦ ⟨H, hH.ι₀_comp, hH.ι₁_comp, hH.comp_eq, hH.isCocartesianEdge⟩⟩

/-- `Ch04S08S04I002Helpers.IsTensorFunctor` agrees with `HigherAlgebra.Operad.IsTensorFunctor`. -/
theorem isTensorFunctor_iff_spec {X O : SSet.{u}} {p : X ⟶ O} {J : Type u} {T U : O _⦋0⦌}
    {T' : J → O _⦋0⦌} (g : ∀ j, Edge T (T' j)) (f : Edge T U)
    (G : (∏ᶜ fun j ↦ strictFiber p (T' j)) ⟶ strictFiber p U) :
    Ch04S08S04I002Helpers.IsTensorFunctor p g f G ↔
      HigherAlgebra.Operad.IsTensorFunctor p g f G := by
  constructor
  · rintro ⟨F, L, hF, hL, hG⟩
    exact ⟨F, L, fun j ↦ (isEdgeTransport_iff_spec (g j) (F j)).1 (hF j),
      (isEdgeTransport_iff_spec f L).1 hL, hG⟩
  · rintro ⟨F, L, hF, hL, hG⟩
    exact ⟨F, L, fun j ↦ (isEdgeTransport_iff_spec (g j) (F j)).2 (hF j),
      (isEdgeTransport_iff_spec f L).2 hL, hG⟩

/-! ### Strongly coCartesian inert morphisms in `RM^⊗` and `LM^⊗` -/

private theorem exists_eq_some_fin {M N : FinitePointed.{u}} (f : M ⟶ N)
    {x : Option (ULift.{u} (Fin M.arity))} {i : ULift.{u} (Fin N.arity)}
    (h : f.toFun x = some i) : ∃ j, x = some j := by
  cases x with
  | none => exact absurd (h.symm.trans f.map_point) (Option.some_ne_none i)
  | some j => exact ⟨j, rfl⟩

/-- Every inert morphism in `RMOperators` is strongly coCartesian for `RMOperators.projection`. -/
theorem rmOperators_isStronglyCocartesian_of_isInert {A B : RMOperators.{u}} (φ : A ⟶ B)
    (hφ : isInertFin (RMOperators.projection.map φ)) :
    RMOperators.projection.IsStronglyCocartesian (RMOperators.projection.map φ) φ where
  universal_property' {C} g ψ hψ := by
    have hψeq : ψ.1.1 = φ.1.1 ≫ g :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ RMOperators.projection A C (φ.1.1 ≫ g) ψ hψ).symm
    obtain ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, hψcol⟩ := ψ.2
    rw [hψeq] at h₁ h₂ h₅
    have hex : ∀ i, ∃ a, φ.1.1.toFun (some a) = some i := fun i ↦ by
      obtain ⟨x, hx, -⟩ := hφ i
      obtain ⟨a, rfl⟩ := exists_eq_some_fin φ.1.1 hx
      exact ⟨a, hx⟩
    choose s hs using hex
    have hs' {a i} (ha : φ.1.1.toFun (some a) = some i) : a = s i :=
      Option.some.inj ((hφ i).unique ha (hs i))
    have hg (i) : (φ.1.1 ≫ g).toFun (some (s i)) = g.toFun (some i) := congrArg g.toFun (hs i)
    have hsi {i j} (h : s i = s j) : i = j :=
      Option.some.inj ((hs i).symm.trans ((congrArg (fun t ↦ φ.1.1.toFun (some t)) h).trans (hs j)))
    have hcol_s (i) : A.2 (s i) = B.2 i := by
      cases hBi : B.2 i with
      | alg => exact (φ.2.2 i).1 hBi (s i) (hs i)
      | mod =>
        obtain ⟨a₀, ha₀, hca₀, -, -⟩ := (φ.2.2 i).2 hBi
        have : s i = a₀ := (hs' ha₀).symm
        rw [this, hca₀]
    let χ : B ⟶ C := ⟨(g, fun i j ↦ ψ.1.2 (s i) (s j)),
      ⟨fun i j hij ↦ by
        obtain ⟨k, hi, hj⟩ := h₁ _ _ hij
        exact ⟨k, (hg i).symm.trans hi, (hg j).symm.trans hj⟩,
      fun i j hi ↦ h₂ _ j ((hg i).trans hi), fun _ _ _ ↦ h₃ _ _ _,
      fun i j h h' ↦ hsi (h₄ _ _ h h'),
      fun i j k hi hj ↦ h₅ _ _ k ((hg i).trans hi) ((hg j).trans hj)⟩,
      fun k ↦ ⟨fun hk i hi ↦ by
        rw [← hcol_s i]
        exact (hψcol k).1 hk (s i) (by rw [hψeq, hg i]; exact hi),
      fun hk ↦ by
        obtain ⟨a₀, ha₀, hca₀, ha₀u, ha₀min⟩ := (hψcol k).2 hk
        rw [hψeq] at ha₀
        obtain ⟨i₀, hi₀⟩ := exists_eq_some_fin g (x := φ.1.1.toFun (some a₀)) ha₀
        have hs0 : a₀ = s i₀ := hs' hi₀
        refine ⟨i₀, hi₀ ▸ ha₀, by rw [← hcol_s i₀, ← hs0, hca₀], fun i hi hci ↦ ?_,
          fun i hi ↦ ?_⟩
        · have : s i = a₀ := ha₀u (s i) (by rw [hψeq, hg i]; exact hi) (by rw [hcol_s i, hci])
          exact hsi (this.trans hs0)
        · dsimp only
          rw [← hs0]
          exact ha₀min (s i) (by rw [hψeq, hg i]; exact hi)⟩⟩
    refine ⟨χ, ⟨IsHomLift.map (p := RMOperators.projection) χ,
      RMOperators.hom_ext hψeq.symm fun a b ↦ ⟨?_, fun hab ↦ ?_⟩⟩,
      fun χ' ⟨h, h'⟩ ↦ ?_⟩
    · rintro ⟨i, j, hi, hj, hij, -⟩
      rw [hs' hi, hs' hj]
      exact hij
    · obtain ⟨k, ha, hb⟩ := h₁ _ _ hab
      obtain ⟨i, hi⟩ := exists_eq_some_fin g (x := φ.1.1.toFun (some a)) ha
      obtain ⟨j, hj⟩ := exists_eq_some_fin g (x := φ.1.1.toFun (some b)) hb
      refine ⟨i, j, hi, hj, ?_, ?_⟩
      · change ψ.1.2 (s i) (s j)
        rwa [← hs' hi, ← hs' hj]
      · rintro rfl
        have : a = b := Option.some.inj ((hφ i).unique hi hj)
        subst this
        exact φ.2.1.2.1 a i hi
    · refine RMOperators.hom_ext
        (@IsHomLift.eq_of_isHomLift _ _ _ _ RMOperators.projection B C g χ' h).symm
        fun i j ↦ ?_
      change χ'.1.2 i j ↔ ψ.1.2 (s i) (s j)
      rw [← h']
      refine ⟨fun hij ↦ ⟨i, j, hs i, hs j, hij, ?_⟩, ?_⟩
      · rintro rfl
        exact φ.2.1.2.1 _ _ (hs _)
      · rintro ⟨i', j', hi, hj, hij, -⟩
        obtain rfl := Option.some.inj ((hs i).symm.trans hi)
        obtain rfl := Option.some.inj ((hs j).symm.trans hj)
        exact hij

/-- Every inert morphism in `LMOperators` is strongly coCartesian for `LMOperators.projection`. -/
theorem lmOperators_isStronglyCocartesian_of_isInert {A B : LMOperators.{u}} (φ : A ⟶ B)
    (hφ : isInertFin (LMOperators.projection.map φ)) :
    LMOperators.projection.IsStronglyCocartesian (LMOperators.projection.map φ) φ where
  universal_property' {C} g ψ hψ := by
    have hψeq : ψ.1.1 = φ.1.1 ≫ g :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ LMOperators.projection A C (φ.1.1 ≫ g) ψ hψ).symm
    obtain ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, hψcol⟩ := ψ.2
    rw [hψeq] at h₁ h₂ h₅
    have hex : ∀ i, ∃ a, φ.1.1.toFun (some a) = some i := fun i ↦ by
      obtain ⟨x, hx, -⟩ := hφ i
      obtain ⟨a, rfl⟩ := exists_eq_some_fin φ.1.1 hx
      exact ⟨a, hx⟩
    choose s hs using hex
    have hs' {a i} (ha : φ.1.1.toFun (some a) = some i) : a = s i :=
      Option.some.inj ((hφ i).unique ha (hs i))
    have hg (i) : (φ.1.1 ≫ g).toFun (some (s i)) = g.toFun (some i) := congrArg g.toFun (hs i)
    have hsi {i j} (h : s i = s j) : i = j :=
      Option.some.inj ((hs i).symm.trans ((congrArg (fun t ↦ φ.1.1.toFun (some t)) h).trans (hs j)))
    have hcol_s (i) : A.2 (s i) = B.2 i := by
      cases hBi : B.2 i with
      | alg => exact (φ.2.2 i).1 hBi (s i) (hs i)
      | mod =>
        obtain ⟨a₀, ha₀, hca₀, -, -⟩ := (φ.2.2 i).2 hBi
        have : s i = a₀ := (hs' ha₀).symm
        rw [this, hca₀]
    let χ : B ⟶ C := ⟨(g, fun i j ↦ ψ.1.2 (s i) (s j)),
      ⟨fun i j hij ↦ by
        obtain ⟨k, hi, hj⟩ := h₁ _ _ hij
        exact ⟨k, (hg i).symm.trans hi, (hg j).symm.trans hj⟩,
      fun i j hi ↦ h₂ _ j ((hg i).trans hi), fun _ _ _ ↦ h₃ _ _ _,
      fun i j h h' ↦ hsi (h₄ _ _ h h'),
      fun i j k hi hj ↦ h₅ _ _ k ((hg i).trans hi) ((hg j).trans hj)⟩,
      fun k ↦ ⟨fun hk i hi ↦ by
        rw [← hcol_s i]
        exact (hψcol k).1 hk (s i) (by rw [hψeq, hg i]; exact hi),
      fun hk ↦ by
        obtain ⟨a₀, ha₀, hca₀, ha₀u, ha₀max⟩ := (hψcol k).2 hk
        rw [hψeq] at ha₀
        obtain ⟨i₀, hi₀⟩ := exists_eq_some_fin g (x := φ.1.1.toFun (some a₀)) ha₀
        have hs0 : a₀ = s i₀ := hs' hi₀
        refine ⟨i₀, hi₀ ▸ ha₀, by rw [← hcol_s i₀, ← hs0, hca₀], fun i hi hci ↦ ?_,
          fun i hi ↦ ?_⟩
        · have : s i = a₀ := ha₀u (s i) (by rw [hψeq, hg i]; exact hi) (by rw [hcol_s i, hci])
          exact hsi (this.trans hs0)
        · dsimp only
          rw [← hs0]
          exact ha₀max (s i) (by rw [hψeq, hg i]; exact hi)⟩⟩
    refine ⟨χ, ⟨IsHomLift.map (p := LMOperators.projection) χ,
      LMOperators.hom_ext hψeq.symm fun a b ↦ ⟨?_, fun hab ↦ ?_⟩⟩,
      fun χ' ⟨h, h'⟩ ↦ ?_⟩
    · rintro ⟨i, j, hi, hj, hij, -⟩
      rw [hs' hi, hs' hj]
      exact hij
    · obtain ⟨k, ha, hb⟩ := h₁ _ _ hab
      obtain ⟨i, hi⟩ := exists_eq_some_fin g (x := φ.1.1.toFun (some a)) ha
      obtain ⟨j, hj⟩ := exists_eq_some_fin g (x := φ.1.1.toFun (some b)) hb
      refine ⟨i, j, hi, hj, ?_, ?_⟩
      · change ψ.1.2 (s i) (s j)
        rwa [← hs' hi, ← hs' hj]
      · rintro rfl
        have : a = b := Option.some.inj ((hφ i).unique hi hj)
        subst this
        exact φ.2.1.2.1 a i hi
    · refine LMOperators.hom_ext
        (@IsHomLift.eq_of_isHomLift _ _ _ _ LMOperators.projection B C g χ' h).symm
        fun i j ↦ ?_
      change χ'.1.2 i j ↔ ψ.1.2 (s i) (s j)
      rw [← h']
      refine ⟨fun hij ↦ ⟨i, j, hs i, hs j, hij, ?_⟩, ?_⟩
      · rintro rfl
        exact φ.2.1.2.1 _ _ (hs _)
      · rintro ⟨i', j', hi, hj, hij, -⟩
        obtain rfl := Option.some.inj ((hs i).symm.trans hi)
        obtain rfl := Option.some.inj ((hs j).symm.trans hj)
        exact hij

/-- `rGammaComponent k : RCut([k]) ⟶ ofAssoc(Cut([k]))` has inert underlying pointed map. -/
theorem isInertFin_rGammaComponent (k : SimplexCategory) :
    isInertFin (RMOperators.projection.map (rGammaComponent.{u} k)) := by
  intro i
  refine ⟨some ⟨i.down.succ⟩, ?_, ?_⟩
  · change (rGammaComponentFun k).toFun (some ⟨i.down.succ⟩) = some i
    simp only [rGammaComponentFun, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte, Nat.add_sub_cancel]
    rfl
  · intro x hx
    cases x with
    | none => cases hx
    | some a =>
      change (rGammaComponentFun k).toFun (some a) = some i at hx
      by_cases ha : a.down.1 = 0
      · simp only [rGammaComponentFun, ha, ↓reduceDIte] at hx; cases hx
      · simp only [rGammaComponentFun, ha, ↓reduceDIte] at hx
        have h1 := Option.some.inj hx
        have h2 := congrArg (fun z : ULift.{u} (Fin k.len) ↦ z.down.1) h1
        dsimp at h2
        exact congrArg some (ULift.ext (Fin.ext (by simp only [Fin.val_succ]; omega)))

/-- `gammaComponent k : LCut([k]) ⟶ ofAssoc(Cut([k]))` has inert underlying pointed map. -/
theorem isInertFin_gammaComponent (k : SimplexCategory) :
    isInertFin (LMOperators.projection.map (gammaComponent.{u} k)) := by
  intro i
  refine ⟨some ⟨i.down.castSucc⟩, ?_, ?_⟩
  · change (gammaComponentFun k).toFun (some ⟨i.down.castSucc⟩) = some i
    have hilt : i.down.1 < k.len := i.down.2
    simp only [gammaComponentFun, Fin.val_castSucc, hilt, ↓reduceDIte]
    rfl
  · intro x hx
    cases x with
    | none => cases hx
    | some a =>
      change (gammaComponentFun k).toFun (some a) = some i at hx
      by_cases ha : a.down.1 < k.len
      · simp only [gammaComponentFun, ha, ↓reduceDIte] at hx
        have h1 := Option.some.inj hx
        have h2 := congrArg (fun z : ULift.{u} (Fin k.len) ↦ z.down.1) h1
        dsimp at h2
        exact congrArg some (ULift.ext (Fin.ext (by simp only [Fin.val_castSucc]; exact h2)))
      · simp only [gammaComponentFun, ha, ↓reduceDIte] at hx; cases hx

/-! ### Functor simplicial sets and `(ihom A).obj E` -/

/-- Canonical isomorphism `functorSSet A E ≅ (ihom A).obj E`. -/
noncomputable def functorSSetIsoIhom (A E : SSet.{u}) :
    functorSSet A E ≅ (ihom A).obj E where
  hom :=
    { app n := ↾fun F ↦ SSet.yonedaEquiv (MonoidalClosed.curry ((β_ A _).hom ≫ F))
      naturality m n s := ConcreteCategory.hom_ext _ _ fun F ↦ by
        cases m with | op m =>
        cases n with | op n =>
        let f : n ⟶ m := s.unop
        have hs : s = f.op := rfl
        rw [hs]
        change SSet.yonedaEquiv (MonoidalClosed.curry ((β_ A _).hom ≫
            (stdSimplex.map f ▷ A) ≫ F)) =
          ((ihom A).obj E).map f.op (SSet.yonedaEquiv (MonoidalClosed.curry ((β_ A _).hom ≫ F)))
        rw [SSet.yonedaEquiv_naturality]
        congr 1 }
  inv :=
    { app n := ↾fun f ↦ (β_ _ A).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f)
      naturality m n s := ConcreteCategory.hom_ext _ _ fun f ↦ by
        cases m with | op m =>
        cases n with | op n =>
        let g : n ⟶ m := s.unop
        have hs : s = g.op := rfl
        rw [hs]
        change (β_ _ A).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
            (((ihom A).obj E).map g.op f)) =
          (stdSimplex.map g ▷ A) ≫ (β_ _ A).hom ≫
            MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f)
        have hy : SSet.yonedaEquiv.symm (((ihom A).obj E).map g.op f) =
            stdSimplex.map g ≫ SSet.yonedaEquiv.symm f := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        rw [hy, MonoidalClosed.uncurry_natural_left]
        have hbraid : (β_ (stdSimplex.obj n) A).hom ≫ (A ◁ stdSimplex.map g) =
            (stdSimplex.map g ▷ A) ≫ (β_ (stdSimplex.obj m) A).hom := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, hbraid, Category.assoc] }
  hom_inv_id := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun F ↦ by
    change (β_ _ A).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
        (SSet.yonedaEquiv (MonoidalClosed.curry ((β_ A _).hom ≫ F)))) = F
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, ← Category.assoc,
      SymmetricCategory.symmetry, Category.id_comp])
  inv_hom_id := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun f ↦ by
    change SSet.yonedaEquiv (MonoidalClosed.curry ((β_ A _).hom ≫
        (β_ _ A).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f))) = f
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp,
      MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply])

/-- `functorSSetIsoIhom` intertwines `precompFun μ E` with `(MonoidalClosed.pre μ).app E`. -/
theorem functorSSetIsoIhom_precompFun {X Y : SSet.{u}} (μ : X ⟶ Y) (E : SSet.{u}) :
    precompFun μ E ≫ (functorSSetIsoIhom X E).hom =
      (functorSSetIsoIhom Y E).hom ≫ (MonoidalClosed.pre μ).app E := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun F ↦ ?_)
  change SSet.yonedaEquiv (MonoidalClosed.curry ((β_ X _).hom ≫
      (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ μ) ≫ F)) =
    ((MonoidalClosed.pre μ).app E).app n (SSet.yonedaEquiv (MonoidalClosed.curry ((β_ Y _).hom ≫ F)))
  rw [← SSet.yonedaEquiv_comp]
  congr 1

/-- Action of `functorSSetIsoIhom` on `0`-simplices agrees with `evalFunctorVertex`. -/
theorem functionSpaceVertexEquiv_symm_functorSSetIsoIhom {A E : SSet.{u}}
    (F : (functorSSet A E) _⦋0⦌) :
    (SSet.functionSpaceVertexEquiv A E).symm ((functorSSetIsoIhom A E).hom.app (op ⦋0⦌) F) =
      evalFunctorVertex F (𝟙 (Δ[0] : SSet.{u})) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
  dsimp [SSet.functionSpaceVertexEquiv, functorSSetIsoIhom, evalFunctorVertex]
  rfl

/-- Isomorphism `(funColimSubcomplex 𝒦 A E : SSet.{u}) ≅ (functorsPreservingColimits 𝒦 A E : SSet.{u})`
compatible with `functorSSetIsoIhom`. -/
noncomputable def funColimSubcomplexIso (𝒦 : ObjectProperty SSet.{u}) (A E : SSet.{u}) :
    (funColimSubcomplex 𝒦 A E : SSet.{u}) ≅ (functorsPreservingColimits 𝒦 A E : SSet.{u}) where
  hom :=
    Subcomplex.lift ((funColimSubcomplex 𝒦 A E).ι ≫ (functorSSetIsoIhom A E).hom)
      (by
        refine range_le_fullSubcategory_of_vertices _ _ fun F ↦ ?_
        have hF : PreservesColimitsIndexedBy 𝒦 (evalFunctorVertex F.1 (𝟙 (Δ[0] : SSet.{u}))) :=
          F.2 (𝟙 (Δ[0] : SSet.{u}))
        rw [← functionSpaceVertexEquiv_symm_functorSSetIsoIhom F.1] at hF
        exact hF)
  inv :=
    Subcomplex.lift ((functorsPreservingColimits 𝒦 A E).ι ≫ (functorSSetIsoIhom A E).inv)
      (by
        rintro n _ ⟨F, rfl⟩ v
        let w : ⦋0⦌ ⟶ n.unop := stdSimplex.objEquiv (SSet.yonedaEquiv v)
        have hv : v = stdSimplex.map w := by
          apply SSet.yonedaEquiv.injective
          exact (Equiv.apply_symm_apply _ _).symm
        have hF0 : PreservesColimitsIndexedBy 𝒦
            ((SSet.functionSpaceVertexEquiv A E).symm (((ihom A).obj E).map w.op F.1)) := by
          have hmem : ((ihom A).obj E).map w.op F.1 ∈
              (functorsPreservingColimits 𝒦 A E).obj (op ⦋0⦌) :=
            (functorsPreservingColimits 𝒦 A E).map w.op F.2
          exact (mem_fullSubcategory_obj_zero _ _).1 hmem
        have heval : evalFunctorVertex ((functorSSetIsoIhom A E).inv.app n F.1) v =
            (SSet.functionSpaceVertexEquiv A E).symm (((ihom A).obj E).map w.op F.1) := by
          have h1 : (functorSSetIsoIhom A E).hom.app (op ⦋0⦌)
              ((functorSSet A E).map w.op ((functorSSetIsoIhom A E).inv.app n F.1)) =
              ((ihom A).obj E).map w.op F.1 := by
            have hnat' := ConcreteCategory.congr_hom
              ((functorSSetIsoIhom A E).hom.naturality w.op)
              ((functorSSetIsoIhom A E).inv.app n F.1)
            have hinv := ConcreteCategory.congr_hom
              (congr_app (functorSSetIsoIhom A E).inv_hom_id n) F.1
            simpa [hinv] using hnat'
          rw [← h1, functionSpaceVertexEquiv_symm_functorSSetIsoIhom]
          rw [hv]
          change lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.map w) (𝟙 A) ≫ _ =
            lift (stdSimplex.isTerminalObj₀.from A ≫ 𝟙 Δ[0]) (𝟙 A) ≫
              (stdSimplex.map w ▷ A) ≫ _
          rw [← Category.assoc]
          congr 1
        change PreservesColimitsIndexedBy 𝒦
          (evalFunctorVertex ((functorSSetIsoIhom A E).inv.app n F.1) v)
        rw [heval]
        exact hF0)
  hom_inv_id := by
    rw [← cancel_mono (funColimSubcomplex 𝒦 A E).ι, Category.id_comp, Category.assoc,
      Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    rw [← cancel_mono (functorsPreservingColimits 𝒦 A E).ι, Category.id_comp, Category.assoc,
      Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

/-- `funColimSubcomplexIso` is compatible with `functorSSetIsoIhom`. -/
theorem funColimSubcomplexIso_hom_ι (𝒦 : ObjectProperty SSet.{u}) (A E : SSet.{u}) :
    (funColimSubcomplexIso 𝒦 A E).hom ≫ (functorsPreservingColimits 𝒦 A E).ι =
      (funColimSubcomplex 𝒦 A E).ι ≫ (functorSSetIsoIhom A E).hom := by
  dsimp only [funColimSubcomplexIso]
  exact Subcomplex.lift_ι _ _

/-- `functorSSet A E` is a quasicategory whenever `E` is. -/
instance quasicategory_functorSSet (A E : SSet.{u}) [E.Quasicategory] :
    (functorSSet A E).Quasicategory := by
  have : InnerFibration (functorSSetIsoIhom A E).hom :=
    (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact quasicategory_of_innerFibration (functorSSetIsoIhom A E).hom

/-- If `E` admits `𝒦`-indexed colimits, then so does `(ihom K).obj E` for any simplicial set `K`. -/
theorem admitsColimitsIndexedBy_ihom {𝒦 : ObjectProperty SSet.{u}} {K E : SSet.{u}}
    [E.Quasicategory] (hE : AdmitsColimitsIndexedBy 𝒦 E) :
    AdmitsColimitsIndexedBy 𝒦 ((ihom K).obj E) := by
  intro L hL d
  exact exists_colimitDiagram_functorSimplicialSet d (fun _ ↦ hE hL _)

/-! ### Invariance properties of `PreservesColimitsSeparatelyInFactors` -/

/-- `PreservesColimitsSeparatelyInFactors` is invariant under homotopy. -/
theorem PreservesColimitsSeparatelyInFactors.of_areHomotopic {𝒦 : ObjectProperty SSet.{u}}
    {I : Type u} {X : I → SSet.{u}} {E : SSet.{u}} [E.Quasicategory]
    {F G : (∏ᶜ X) ⟶ E} (h : AreHomotopic F G)
    (hF : PreservesColimitsSeparatelyInFactors 𝒦 F) :
    PreservesColimitsSeparatelyInFactors 𝒦 G :=
  fun i₀ x ↦ (hF i₀ x).of_areHomotopic (h.comp_left _)

/-- Postcomposing with a `𝒦`-colimit-preserving functor preserves
`PreservesColimitsSeparatelyInFactors`. -/
theorem PreservesColimitsSeparatelyInFactors.comp_right {𝒦 : ObjectProperty SSet.{u}}
    {I : Type u} {X : I → SSet.{u}} {E E' : SSet.{u}}
    {F : (∏ᶜ X) ⟶ E} {G : E ⟶ E'}
    (hF : PreservesColimitsSeparatelyInFactors 𝒦 F) (hG : PreservesColimitsIndexedBy 𝒦 G) :
    PreservesColimitsSeparatelyInFactors 𝒦 (F ≫ G) :=
  fun i₀ x ↦ by
    rw [← Category.assoc]
    exact (hF i₀ x).comp hG

/-- Canonical binary-to-Pi morphism `X ⟨0⟩ ⊗ X ⟨1⟩ ⟶ ∏ᶜ X` for a 2-factor family. -/
noncomputable def pairToPiTwo (X : ULift.{u} (Fin 2) → SSet.{u}) :
    X ⟨0⟩ ⊗ X ⟨1⟩ ⟶ ∏ᶜ X :=
  Limits.Pi.lift fun i : ULift.{u} (Fin 2) ↦
    match i with
    | ⟨⟨0, _⟩⟩ => fst (X ⟨0⟩) (X ⟨1⟩)
    | ⟨⟨1, _⟩⟩ => snd (X ⟨0⟩) (X ⟨1⟩)

/-- Compatibility of `PreservesColimitsSeparatelyInFactors` for a 2-factor product with
`PreservesColimitsSeparatelyIndexedBy`. -/
theorem preservesColimitsSeparatelyInFactors_iff_binary {𝒦 : ObjectProperty SSet.{u}}
    {X : ULift.{u} (Fin 2) → SSet.{u}} {E : SSet.{u}} (F : (∏ᶜ X) ⟶ E) :
    PreservesColimitsSeparatelyInFactors 𝒦 F ↔
      PreservesColimitsSeparatelyIndexedBy 𝒦 (pairToPiTwo X ≫ F) := by
  have h0 (x₁ : (X ⟨1⟩) _⦋0⦌) (x : ∀ i : ULift.{u} (Fin 2), (X i) _⦋0⦌)
      (hx : x ⟨1⟩ = x₁) :
      sliceLeft (pairToPiTwo X ≫ F) x₁ = coordSliceSmall X ⟨0⟩ x ≫ F := by
    rw [sliceLeft, ← Category.assoc]
    congr 1
    apply Limits.Pi.hom_ext
    rintro ⟨⟨k, hk⟩⟩
    match k, hk with
    | 0, _ =>
      rw [Category.assoc, pairToPiTwo, Limits.Pi.lift_comp_π, coordSliceSmall, Limits.Pi.lift_comp_π]
      simp
    | 1, _ =>
      rw [Category.assoc, pairToPiTwo, Limits.Pi.lift_comp_π, coordSliceSmall, Limits.Pi.lift_comp_π]
      simp [hx]
  have h1 (x₀ : (X ⟨0⟩) _⦋0⦌) (x : ∀ i : ULift.{u} (Fin 2), (X i) _⦋0⦌)
      (hx : x ⟨0⟩ = x₀) :
      sliceRight (pairToPiTwo X ≫ F) x₀ = coordSliceSmall X ⟨1⟩ x ≫ F := by
    rw [sliceRight, ← Category.assoc]
    congr 1
    apply Limits.Pi.hom_ext
    rintro ⟨⟨k, hk⟩⟩
    match k, hk with
    | 0, _ =>
      rw [Category.assoc, pairToPiTwo, Limits.Pi.lift_comp_π, coordSliceSmall, Limits.Pi.lift_comp_π]
      simp [hx]
    | 1, _ =>
      rw [Category.assoc, pairToPiTwo, Limits.Pi.lift_comp_π, coordSliceSmall, Limits.Pi.lift_comp_π]
      simp
  constructor
  · intro h
    refine ⟨fun x₁ ↦ ?_, fun x₀ ↦ ?_⟩
    · intro L hL q hq
      have x₀ : (X ⟨0⟩) _⦋0⦌ := q.app (op ⦋0⦌) (simplicialRightConeVertex L)
      let x : ∀ i : ULift.{u} (Fin 2), (X i) _⦋0⦌ := fun i ↦
        match i with
        | ⟨⟨0, _⟩⟩ => x₀
        | ⟨⟨1, _⟩⟩ => x₁
      rw [h0 x₁ x rfl]
      exact h ⟨0⟩ x hL q hq
    · intro L hL q hq
      have x₁ : (X ⟨1⟩) _⦋0⦌ := q.app (op ⦋0⦌) (simplicialRightConeVertex L)
      let x : ∀ i : ULift.{u} (Fin 2), (X i) _⦋0⦌ := fun i ↦
        match i with
        | ⟨⟨0, _⟩⟩ => x₀
        | ⟨⟨1, _⟩⟩ => x₁
      rw [h1 x₀ x rfl]
      exact h ⟨1⟩ x hL q hq
  · rintro ⟨hL, hR⟩ ⟨k⟩ x
    fin_cases k
    · change PreservesColimitsIndexedBy 𝒦 (coordSliceSmall X ⟨0⟩ x ≫ F)
      rw [← h0 (x ⟨1⟩) x rfl]
      exact hL (x ⟨1⟩)
    · change PreservesColimitsIndexedBy 𝒦 (coordSliceSmall X ⟨1⟩ x ≫ F)
      rw [← h1 (x ⟨0⟩) x rfl]
      exact hR (x ⟨0⟩)

end HigherAlgebra.RelativeTensor.BarUniversalProperty
