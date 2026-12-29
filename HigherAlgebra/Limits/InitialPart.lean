module

public import HigherAlgebra.Limits.ColimitConeAt
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Quasicategories.CellExtension
import HigherAlgebra.SimplicialSet.JoinSimplices
import HigherToposTheory.Chapter6.CartesianEdgeColimits
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Colimits ignore a part with initial values

Let `c` be a cone in a quasicategory on a shape `X`, and let `Y` be a simplicial subset of `X` that
contains the cone point. Suppose that every simplex of `X` outside `Y` starts at a vertex where `c`
is an initial object. Then `c` is a colimit cone if and only if its restriction to `Y` is a colimit
cone (`isColimitConeAt_comp_iff_of_isInitial`). In particular, a cone of initial objects is a
colimit cone (`isColimitConeAt_of_forall_isInitial`).

For the proof we test a colimit diagram `A ⋆ Δ[0] ⟶ C` on the inclusions of `A ⋆ ∂Δ[n]` into
`A ⋆ Δ[n]`. The simplices outside `A ⋆ ∂Δ[n]` and `K ⋆ Δ[n]` start at initial objects, so maps can
be extended over them.
-/

public section

open CategoryTheory Opposite HigherToposTheory SSet
open HigherAlgebra.SimplicialSet
open HigherAlgebra.Quasicategories (exists_extension_of_family)
open HigherToposTheory.CartesianEdgeColimits (isColimitDiagram_iff_boundaryExtension)
open LeanFormalizations.Quasicategories (IsInitial boundaryFirstVertex mono_rightConeInclusion)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u}}

private theorem exists_lift {K A S T : SSet.{u}} (i : K ⟶ A) [Mono i] (j : S ⟶ T) [Mono j]
    (mark : A _⦋0⦌ → Prop)
    (hA : ∀ n (a : A _⦋n⦌), (∀ k, i.app _ k ≠ a) →
      mark (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op a))
    (f : simplicialJoin A S ⟶ C) (g : simplicialJoin K T ⟶ C)
    (hfg : simplicialJoinBifunctor.map (i ×ₘ 𝟙 S) ≫ f =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ g)
    (hf : ∀ a, mark a → IsInitial C ((simplicialJoinInl A S ≫ f).app (op ⦋0⦌) a)) :
    ∃ F : simplicialJoin A T ⟶ C, simplicialJoinBifunctor.map (𝟙 A ×ₘ j) ≫ F = f ∧
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 T) ≫ F = g := by
  have m₁ : Mono (simplicialJoinBifunctor.map (𝟙 A ×ₘ j)) := simplicialJoin_map_mono _ _
  have m₂ : Mono (simplicialJoinBifunctor.map (i ×ₘ 𝟙 T)) := simplicialJoin_map_mono _ _
  have agree n (y : (simplicialJoin A S).obj n) (z : (simplicialJoin K T).obj n)
      (h : (simplicialJoinBifunctor.map (𝟙 A ×ₘ j)).app n y =
        (simplicialJoinBifunctor.map (i ×ₘ 𝟙 T)).app n z) : f.app n y = g.app n z := by
    obtain ⟨x, rfl, rfl⟩ := exists_of_simplicialJoin_map_eq i j y z h
    exact ConcreteCategory.congr_hom (congr_app hfg n) x
  have hl (a : A _⦋0⦌) : (simplicialJoinBifunctor.map (𝟙 A ×ₘ j)).app _
      ((simplicialJoinInl A S).app _ a) = (simplicialJoinInl A T).app _ a :=
    ConcreteCategory.congr_hom (congr_app ((simplicialJoinInl_naturality (𝟙 A) j).trans
      (Category.id_comp _)) (op ⦋0⦌)) a
  obtain ⟨F, hF⟩ := exists_extension_of_family (J := Bool)
    (K := fun b ↦ cond b (simplicialJoin A S) (simplicialJoin K T))
    (Bool.rec (simplicialJoinBifunctor.map (i ×ₘ 𝟙 T)) (simplicialJoinBifunctor.map (𝟙 A ×ₘ j)))
    (Bool.rec g f) (by
      rintro (_ | _) (_ | _) n x y h
      · exact congrArg _ ((mono_iff_injective (NatTrans.app _ _)).1 inferInstance h)
      · exact (agree _ _ _ h.symm).symm
      · exact agree _ _ _ h
      · exact congrArg _ ((mono_iff_injective (NatTrans.app _ _)).1 inferInstance h)) fun n x ↦ by
    by_cases hx₁ : ∃ y, (simplicialJoinBifunctor.map (𝟙 A ×ₘ j)).app _ y = x
    · exact .inl ⟨true, hx₁⟩
    by_cases hx₂ : ∃ y, (simplicialJoinBifunctor.map (i ×ₘ 𝟙 T)).app _ y = x
    · exact .inl ⟨false, hx₂⟩
    obtain ⟨m, a, ha, h⟩ := exists_vertex_zero_of_notMem_range i x (not_exists.1 hx₂)
    exact .inr (.inl ⟨true, _, (hl _).trans h.symm, hf _ (hA m a ha)⟩)
  exact ⟨F, hF true, hF false⟩

private theorem isColimitDiagram_map_comp_iff {K A : SSet.{u}} (i : K ⟶ A) [Mono i]
    (mark : A _⦋0⦌ → Prop)
    (hA : ∀ n (a : A _⦋n⦌), (∀ k, i.app _ k ≠ a) →
      mark (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op a))
    (c : simplicialJoin A (Δ[0] : SSet.{u}) ⟶ C)
    (hc : ∀ a, mark a → IsInitial C ((simplicialJoinInl A Δ[0] ≫ c).app (op ⦋0⦌) a)) :
    IsColimitDiagram (simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c) ↔
      IsColimitDiagram c := by
  have hswap {S T : SSet.{u}} (j : S ⟶ T) {Z : SSet.{u}} (f : simplicialJoin A T ⟶ Z) :
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 S) ≫ simplicialJoinBifunctor.map (𝟙 A ×ₘ j) ≫ f =
        simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 T) ≫ f := by
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    congr 2
  have hbase {S T : SSet.{u}} (j : S ⟶ T) (f : simplicialJoin A T ⟶ C) :
      simplicialJoinInl A S ≫ simplicialJoinBifunctor.map (𝟙 A ×ₘ j) ≫ f =
        simplicialJoinInl A T ≫ f := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  rw [isColimitDiagram_iff_boundaryExtension, isColimitDiagram_iff_boundaryExtension]
  refine ⟨fun h n f hf ↦ ?_, fun h n f hf ↦ ?_⟩
  · -- Restrict to `K`, extend there, and extend the result to `A`.
    obtain ⟨g, hg⟩ := h n (simplicialJoinBifunctor.map (i ×ₘ 𝟙 _) ≫ f) (by rw [← hswap, hf])
    obtain ⟨F, hF, -⟩ := exists_lift i ∂Δ[n + 1].ι mark hA f g hg.symm fun a ha ↦ by
      rw [← hbase (SSet.const (boundaryFirstVertex n)), hf]
      exact hc a ha
    exact ⟨F, hF⟩
  · -- Extend to `A`, extend there, and restrict the result to `K`.
    have : Mono (SSet.const (boundaryFirstVertex n) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u})) :=
      ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    obtain ⟨F, hF, hF'⟩ := exists_lift i (SSet.const (boundaryFirstVertex n)) mark hA c f
      hf.symm hc
    obtain ⟨g, hg⟩ := h n F hF
    exact ⟨simplicialJoinBifunctor.map (i ×ₘ 𝟙 _) ≫ g, by rw [← hswap, hg, hF']⟩

/-- Let `j : Y ⟶ X` be a monomorphism that sends the right cone point `w` to the right cone point
`v`, and mark some vertices of `X`. Suppose that every simplex of `X` outside `Y` starts at a marked
vertex. If a map `c` from `X` sends the marked vertices to initial objects, then `c` is a colimit
cone if and only if its restriction to `Y` is a colimit cone. -/
theorem isColimitConeAt_comp_iff_of_isInitial {X Y : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ X}
    {w : (Δ[0] : SSet.{u}) ⟶ Y} (hv : IsRightConePoint v) (hw : IsRightConePoint w) (j : Y ⟶ X)
    [Mono j] (hj : w ≫ j = v) (mark : X _⦋0⦌ → Prop)
    (hX : ∀ n (x : X _⦋n⦌), (∀ y, j.app _ y ≠ x) →
      mark (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x))
    (c : X ⟶ C) (hc : ∀ x, mark x → IsInitial C (c.app _ x)) :
    IsColimitConeAt w (j ≫ c) ↔ IsColimitConeAt v c := by
  obtain ⟨A, e, he⟩ := hv
  obtain ⟨K, g, hg⟩ := hw
  obtain ⟨i, hi, h⟩ := exists_base_mono (g.hom ≫ j ≫ e.inv) (by
    rw [← Category.assoc, hg, ← Category.assoc, hj, Iso.comp_inv_eq, he])
  rw [isColimitConeAt_iff hg, isColimitConeAt_iff he, ← isColimitDiagram_map_comp_iff i
    (fun a ↦ mark (e.hom.app _ ((simplicialJoinInl A Δ[0]).app _ a))) (fun n a ha ↦ ?_) (e.hom ≫ c)
    fun a ha ↦ hc _ ha]
  · rw [← Category.assoc]
    refine iff_of_eq (congrArg _ ?_)
    rw [← Category.assoc]
    refine congrArg (· ≫ c) ?_
    rw [← Iso.comp_inv_eq, Category.assoc]
    exact h.symm
  · rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    refine hX n _ fun y hy ↦ ?_
    obtain ⟨z, rfl⟩ : ∃ z, g.hom.app _ z = y := ⟨g.inv.app _ y, by
      rw [← NatTrans.comp_app_apply, g.inv_hom_id]
      rfl⟩
    have hz : (g.hom ≫ j ≫ e.inv).app _ z = (simplicialJoinInl A Δ[0]).app _ a := by
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hy, ← NatTrans.comp_app_apply,
        e.hom_inv_id]
      rfl
    have hz' := (mem_puncture_simplicialJoinInr_iff A _).2 ⟨a, hz.symm⟩
    have : Mono (g.hom ≫ j ≫ e.inv) := inferInstance
    rw [app_mem_puncture_iff (g.hom ≫ j ≫ e.inv) (v := simplicialJoinInr K Δ[0]) (by
      rw [← Category.assoc, hg, ← Category.assoc, hj, Iso.comp_inv_eq, he]),
      mem_puncture_simplicialJoinInr_iff] at hz'
    obtain ⟨k, rfl⟩ := hz'
    have := mono_rightConeInclusion A
    have : Mono ((simplicialJoinInl A (Δ[0] : SSet.{u})).app (op ⦋n⦌)) := inferInstanceAs (Mono
      ((LeanFormalizations.Quasicategories.simplicialJoinInl A (Δ[0] : SSet.{u})).app _))
    refine ha k ((mono_iff_injective _).1 this ?_)
    rw [← hz, ← h]
    exact (ConcreteCategory.congr_hom
      (congr_app (simplicialJoinInl_naturality i (𝟙 Δ[0])) _) k).symm

/-- A cone of initial objects is a colimit cone. -/
theorem isColimitConeAt_of_forall_isInitial {X : SSet.{u}} [C.Quasicategory]
    {v : (Δ[0] : SSet.{u}) ⟶ X} (hv : IsRightConePoint v) (c : X ⟶ C)
    (hc : ∀ x, IsInitial C (c.app _ x)) : IsColimitConeAt v c := by
  have : Mono v := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  rw [← isColimitConeAt_comp_iff_of_isInitial hv isRightConePoint_id v (Category.id_comp v)
    (fun _ ↦ True) (fun _ _ _ ↦ trivial) c fun x _ ↦ hc x,
    isColimitConeAt_iff_isInitial isRightConePoint_id fun x ↦ SSet.yonedaEquiv.symm.injective
      (stdSimplex.isTerminalObj₀.hom_ext _ _), Category.id_comp, yonedaEquiv_comp]
  exact hc _

end HigherAlgebra.Limits
