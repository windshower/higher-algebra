module

public import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter4.ConcreteJoin
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinRecognition

/-!
# Simplices of a join

A simplex of `X ⋆ Y` is a simplex of `X`, a simplex of `Y`, or it is mixed: then it consists of a
front face in `X` and a back face in `Y`. A mixed simplex exists for every choice of the two faces,
and it is unique.

For monomorphisms `i : K ⟶ A` and `j : S ⟶ T` we use this to describe the simplices of `A ⋆ T` that
do not belong to `K ⋆ T` (`exists_vertex_zero_of_notMem_range`), and the simplices that belong to
both `A ⋆ S` and `K ⋆ T` (`exists_of_simplicialJoin_map_eq`).
-/

public section

open CategoryTheory Opposite HigherToposTheory SSet
open HigherToposTheory.DiagramDecomposition
open AugmentedSimplexCategory (inl' inr')
open LeanFormalizations.Quasicategories (UniqueMixedSimplices)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.SimplicialSet

variable {X Y K A S T : SSet.{u}}

/-- A simplex of `X` and a simplex of `Y` are the front face and the back face of exactly one
simplex of the join. -/
private theorem uniqueMixedSimplices_simplicialJoin (X Y : SSet.{u}) :
    UniqueMixedSimplices (simplicialJoinInl X Y) (simplicialJoinInr X Y) := by
  intro p q x y
  let e := concreteJoinIso X Y
  have hl : simplicialJoinInl X Y ≫ e.hom = concreteJoinInl :=
    simplicialJoinInl_concreteJoinComparison
  have hr : simplicialJoinInr X Y ≫ e.hom = concreteJoinInr :=
    simplicialJoinInr_concreteJoinComparison
  obtain ⟨t, ⟨h₁, h₂⟩, hu⟩ := uniqueMixedSimplices_concreteJoin x y
  refine ⟨t ≫ e.inv, ⟨?_, ?_⟩, fun s hs ↦ ?_⟩
  · rw [← Category.assoc, h₁, Category.assoc, ← hl, Category.assoc, e.hom_inv_id, Category.comp_id]
  · rw [← Category.assoc, h₂, Category.assoc, ← hr, Category.assoc, e.hom_inv_id, Category.comp_id]
  · rw [Iso.eq_comp_inv]
    refine hu _ ⟨?_, ?_⟩
    · rw [← Category.assoc, hs.1, Category.assoc, hl]
    · rw [← Category.assoc, hs.2, Category.assoc, hr]

/-- The three kinds of simplices of a join. -/
private inductive JoinCases (X Y : SSet.{u}) :
    ∀ {n : ℕ}, ((Δ[n] : SSet.{u}) ⟶ simplicialJoin X Y) → Prop where
  /-- A simplex of the first factor. -/
  | inl {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ X) : JoinCases X Y (x ≫ simplicialJoinInl X Y)
  /-- A simplex of the second factor. -/
  | inr {n : ℕ} (y : (Δ[n] : SSet.{u}) ⟶ Y) : JoinCases X Y (y ≫ simplicialJoinInr X Y)
  /-- A simplex with a front face in the first factor and a back face in the second. -/
  | mixed {p q : ℕ} (w : (Δ[p + q + 1] : SSet.{u}) ⟶ simplicialJoin X Y)
      (x : (Δ[p] : SSet.{u}) ⟶ X) (y : (Δ[q] : SSet.{u}) ⟶ Y)
      (hl : stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ w = x ≫ simplicialJoinInl X Y)
      (hr : stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ w = y ≫ simplicialJoinInr X Y) : JoinCases X Y w

private theorem joinCases {n : ℕ} (w : (Δ[n] : SSet.{u}) ⟶ simplicialJoin X Y) :
    JoinCases X Y w := by
  let e := concreteJoinIso X Y
  have hl {k : ℕ} (x : X _⦋k⦌) : yonedaEquiv.symm (concreteJoinInl.app _ x) ≫ e.inv =
      yonedaEquiv.symm x ≫ simplicialJoinInl X Y := by
    rw [← yonedaEquiv_symm_comp, Category.assoc]
    exact congrArg (_ ≫ ·) concreteJoinInl_comp_inv
  have hr {k : ℕ} (y : Y _⦋k⦌) : yonedaEquiv.symm (concreteJoinInr.app _ y) ≫ e.inv =
      yonedaEquiv.symm y ≫ simplicialJoinInr X Y := by
    rw [← yonedaEquiv_symm_comp, Category.assoc]
    exact congrArg (_ ≫ ·) concreteJoinInr_comp_inv
  obtain ⟨w, rfl⟩ : ∃ t, w = t ≫ e.inv := ⟨w ≫ e.hom, by simp⟩
  obtain ⟨t, rfl⟩ := yonedaEquiv.symm.surjective w
  obtain ⟨s, hs, d⟩ := (t : (joinFamily X Y).Simplex n)
  cases s with
  | leftOnly k =>
    obtain rfl : k = n := Nat.succ_injective hs
    exact (hl d).symm ▸ JoinCases.inl _
  | rightOnly k =>
    obtain rfl : k = n := Nat.succ_injective ((Nat.zero_add _).symm.trans hs)
    exact (hr d).symm ▸ JoinCases.inr _
  | mixed p q =>
    obtain rfl : n = p + q + 1 := by
      change p + 1 + (q + 1) = n + 1 at hs
      omega
    refine JoinCases.mixed _ (yonedaEquiv.symm (d.1 : X _⦋p⦌))
      (yonedaEquiv.symm (d.2 : Y _⦋q⦌)) ?_ ?_
    · rw [← hl, ← Category.assoc]
      refine congrArg (· ≫ e.inv) ((yonedaEquiv_symm_naturality_left _ _).trans ?_)
      exact congrArg (fun t : (concreteJoin X Y) _⦋_⦌ ↦ yonedaEquiv.symm t)
        (app_mixed_restrict_inl (D := joinFamily X Y) (𝟙 _) d.1 d.2 hs)
    · rw [← hr, ← Category.assoc]
      refine congrArg (· ≫ e.inv) ((yonedaEquiv_symm_naturality_left _ _).trans ?_)
      exact congrArg (fun t : (concreteJoin X Y) _⦋_⦌ ↦ yonedaEquiv.symm t)
        (app_mixed_restrict_inr (D := joinFamily X Y) (𝟙 _) d.1 d.2 hs)

/-- Let `i : K ⟶ A` be a map. A simplex of `A ⋆ T` that does not come from `K ⋆ T` has a front face
in `A` that does not come from `K`. In particular its first vertex is the first vertex of this
face. -/
theorem exists_vertex_zero_of_notMem_range (i : K ⟶ A) {n : ℕ} (w : (simplicialJoin A T) _⦋n⦌)
    (hw : ∀ z, (simplicialJoinBifunctor.map (i ×ₘ 𝟙 T)).app _ z ≠ w) :
    ∃ (m : ℕ) (a : A _⦋m⦌), (∀ k, i.app _ k ≠ a) ∧
      (simplicialJoin A T).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op w =
        (simplicialJoinInl A T).app _ (A.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op a) := by
  have hw' (z : (Δ[n] : SSet.{u}) ⟶ simplicialJoin K T) :
      z ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 T) ≠ yonedaEquiv.symm w := fun h ↦ by
    refine hw (yonedaEquiv z) ?_
    rw [← yonedaEquiv_comp, h, Equiv.apply_symm_apply]
  have hl := simplicialJoinInl_naturality i (𝟙 T)
  have hr := (simplicialJoinInr_naturality i (𝟙 T)).trans (Category.id_comp _)
  obtain ⟨t, rfl⟩ := yonedaEquiv.surjective w
  rw [Equiv.symm_apply_apply] at hw'
  cases joinCases t with
  | inl x =>
    refine ⟨n, yonedaEquiv x, fun k hk ↦ hw' (yonedaEquiv.symm k ≫ simplicialJoinInl K T) ?_, ?_⟩
    · rw [Category.assoc, hl, ← Category.assoc, yonedaEquiv_symm_comp, hk, Equiv.symm_apply_apply]
    · rw [yonedaEquiv_comp, NatTrans.naturality_apply]
  | inr y => exact (hw' (y ≫ simplicialJoinInr K T) (by rw [Category.assoc, hr])).elim
  | @mixed p q _ x y h₁ h₂ =>
    refine ⟨p, yonedaEquiv x, fun k hk ↦ ?_, ?_⟩
    · obtain ⟨z, ⟨z₁, z₂⟩, -⟩ := uniqueMixedSimplices_simplicialJoin K T (yonedaEquiv.symm k) y
      refine hw' z ((uniqueMixedSimplices_simplicialJoin A T x y).unique ⟨?_, ?_⟩ ⟨h₁, h₂⟩)
      · rw [← Category.assoc, z₁, Category.assoc, hl, ← Category.assoc, yonedaEquiv_symm_comp, hk,
          Equiv.symm_apply_apply]
      · rw [← Category.assoc, z₂, Category.assoc, hr]
    · have h := congrArg SSet.yonedaEquiv h₁
      rw [← yonedaEquiv_naturality, yonedaEquiv_comp] at h
      rw [NatTrans.naturality_apply, ← h, ← Functor.map_comp_apply, ← op_comp]
      congr 3
      ext : 3
      exact funext fun _ ↦ (AugmentedSimplexCategory.inl'_eval ⦋p⦌ ⦋q⦌ 0).symm

/-- Let `i : K ⟶ A` and `j : S ⟶ T` be monomorphisms. If a simplex of `A ⋆ S` and a simplex of
`K ⋆ T` agree in `A ⋆ T`, then they come from one simplex of `K ⋆ S`. -/
theorem exists_of_simplicialJoin_map_eq (i : K ⟶ A) (j : S ⟶ T) [Mono i] [Mono j]
    {d : SimplexCategoryᵒᵖ} (y : (simplicialJoin A S).obj d) (z : (simplicialJoin K T).obj d)
    (h : (simplicialJoinBifunctor.map (𝟙 A ×ₘ j)).app d y =
      (simplicialJoinBifunctor.map (i ×ₘ 𝟙 T)).app d z) :
    ∃ x : (simplicialJoin K S).obj d, (simplicialJoinBifunctor.map (i ×ₘ 𝟙 S)).app d x = y ∧
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)).app d x = z := by
  have h₁ : Mono (simplicialJoinBifunctor.map (𝟙 A ×ₘ j)) := simplicialJoin_map_mono _ _
  have h₂ : Mono (simplicialJoinBifunctor.map (i ×ₘ 𝟙 T)) := simplicialJoin_map_mono _ _
  have e₁ : simplicialJoinBifunctor.map (i ×ₘ 𝟙 S) ≫ simplicialJoinBifunctor.map (𝟙 A ×ₘ j) =
      simplicialJoinBifunctor.map (i ×ₘ j) := by
    rw [← Functor.map_comp]
    congr 1
  have e₂ : simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 T) =
      simplicialJoinBifunctor.map (i ×ₘ j) := by
    rw [← Functor.map_comp]
    congr 1
  let w := (simplicialJoinBifunctor.map (𝟙 A ×ₘ j)).app d y
  obtain ⟨x, hx⟩ : w ∈ Set.range ((simplicialJoinBifunctor.map (i ×ₘ j)).app d) := by
    have hy : w ∈ Set.range ((simplicialJoinBifunctor.map (𝟙 A ×ₘ j)).app d) := ⟨y, rfl⟩
    have hz : w ∈ Set.range ((simplicialJoinBifunctor.map (i ×ₘ 𝟙 T)).app d) := ⟨z, h.symm⟩
    obtain ⟨⟨c, p⟩, hp⟩ :=
      (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv A T d).surjective w
    rw [← hp] at hy hz ⊢
    exact (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff i j d c p).2
      ⟨((LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff i (𝟙 T) d c p).1 hz).1,
        ((LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff (𝟙 A) j d c p).1
          hy).2⟩
  refine ⟨x, (mono_iff_injective ((simplicialJoinBifunctor.map (𝟙 A ×ₘ j)).app d)).1
    inferInstance ?_, (mono_iff_injective ((simplicialJoinBifunctor.map (i ×ₘ 𝟙 T)).app d)).1
      inferInstance ?_⟩
  · rw [← NatTrans.comp_app_apply, e₁, hx]
  · rw [← NatTrans.comp_app_apply, e₂, hx, ← h]

end HigherAlgebra.SimplicialSet
