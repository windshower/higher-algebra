module

public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Colimits of sequences of simplicial sets

The boundary of a simplex is finitely presentable. So a map from the colimit of a sequence of
simplicial sets is a trivial Kan fibration if for each `m` its restrictions to the later objects of
the sequence lift against `∂Δᵐ ⟶ Δᵐ` (`trivialKanFibrations_of_isColimit_sequence`).
-/

public section

open CategoryTheory Limits

universe u v

namespace HigherAlgebra.SimplicialSet

variable {F : ULift.{v} ℕ ⥤ SSet.{u}} {c : Cocone F}

/-- A map from a finitely presentable simplicial set to the colimit of a sequence comes from a map
to an object of the sequence. This is `IsFinitelyPresentable.exists_hom_of_isColimit` for an index
category `ULift ℕ` in any universe. -/
theorem exists_comp_ι_eq_of_isColimit_sequence (hc : IsColimit c) {K : SSet.{u}}
    [IsFinitelyPresentable.{u} K] (f : K ⟶ c.pt) :
    ∃ (n : ℕ) (a : K ⟶ F.obj (ULift.up n)), a ≫ c.ι.app (ULift.up n) = f := by
  let E : ULift.{u} ℕ ≌ ULift.{v} ℕ := ULift.orderIso.equivalence.trans
    ULift.orderIso.equivalence.symm
  obtain ⟨⟨n⟩, a, ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (IsColimit.whiskerEquivalence hc E) f
  exact ⟨n, a, ha⟩

/-- Let `q` be a map out of the colimit of a sequence of simplicial sets. If for all `m` the
restrictions of `q` to the later objects of the sequence lift against `∂Δᵐ ⟶ Δᵐ`, then `q` is a
trivial Kan fibration. -/
theorem trivialKanFibrations_of_isColimit_sequence (hc : IsColimit c) {Y : SSet.{u}} (q : c.pt ⟶ Y)
    (h : ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      HasLiftingProperty (SSet.boundary.{u} m).ι (c.ι.app (ULift.up n) ≫ q)) :
    HigherToposTheory.trivialKanFibrations q := by
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨j, a, ha⟩ := exists_comp_ι_eq_of_isColimit_sequence hc f
  obtain ⟨n₀, hn₀⟩ := h m
  have := hn₀ (max j n₀) (le_max_right _ _)
  let t : (ULift.up j : ULift.{v} ℕ) ⟶ ULift.up (max j n₀) :=
    homOfLE (ULift.up_le.2 (le_max_left _ _))
  have sq' : CommSq (a ≫ F.map t) (SSet.boundary.{u} m).ι (c.ι.app _ ≫ q) g := ⟨by
    rw [Category.assoc, ← Category.assoc (F.map t), c.w, ← Category.assoc, ha, sq.w]⟩
  refine ⟨⟨sq'.lift ≫ c.ι.app _, ?_, ?_⟩⟩
  · rw [← Category.assoc, sq'.fac_left, Category.assoc, c.w, ha]
  · rw [Category.assoc, sq'.fac_right]

end HigherAlgebra.SimplicialSet
