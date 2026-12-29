module

public import HigherAlgebra.Limits.ProductDiagrams
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.FunctorCategory
import HigherToposTheory.Chapter5.PresheafSequentialColimits

/-!
# Zero objects and cofiber sequences of functors

Let `C` be a stable quasicategory and `K` a simplicial set. A functor from `K` to `C` is a zero
object of the functor quasicategory exactly when all its values are zero objects
(`isZero_functor_iff`), and a square of functors is a cofiber sequence exactly when it is one at
each vertex of `K` (`isCofiberSequence_functor_iff`). Both statements hold because colimits of
functors are computed at each vertex.

A square of functors is the same as a family of squares `R : K ⊗ Δ[1] ⊗ Δ[1] ⟶ C`. We restate the
second result in this form (`isCofiberSequence_iff_sliceRight_uncurry`), and we show that every
family of arrows is the family of top edges of a family of cofiber sequences
(`IsStable.exists_family_isCofiberSequence`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsPointed IsZero IsInitial)
open HigherAlgebra.Limits HigherAlgebra.Pointed
open HigherToposTheory.ColimitPreservingBifunctors (sliceRight sliceRight_uncurry)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {K : SSet.{u}}

/-- A functor to a pointed quasicategory is a zero object exactly when all its values are. -/
theorem isZero_functor_iff (hC : IsPointed C) (F : ((ihom K).obj C) _⦋0⦌) :
    IsZero ((ihom K).obj C) F ↔ ∀ k : K _⦋0⦌, IsZero C ((evalAtVertex k C).app _ F) := by
  have : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  have h : IsInitial ((ihom K).obj C) F ↔
      ∀ k : K _⦋0⦌, IsInitial C ((evalAtVertex k C).app _ F) := by
    obtain ⟨z, hz⟩ := hC
    refine (isInitial_iff_isColimitDiagram_empty F).trans
      ((isColimitDiagram_functorSimplicialSet_iff _ fun k ↦
        ⟨(simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
          SSet.const z, initialIsInitial.hom_ext _ _,
          (isInitial_iff_isColimitDiagram_empty z).1 hz.1⟩).trans (forall_congr' fun k ↦ ?_))
    refine Iff.trans (iff_of_eq (congrArg IsColimitDiagram ?_))
      (isInitial_iff_isColimitDiagram_empty ((evalAtVertex k C).app _ F)).symm
    exact (Category.assoc _ _ _).trans (congrArg _ (SSet.const_comp _ _))
  refine ⟨fun hF k ↦ isZero_of_isInitial hC (h.1 hF.1 k), fun hF ↦ ?_⟩
  obtain ⟨z, hz⟩ := hC
  exact isZero_of_isInitial ⟨_, isZero_functionSpaceVertexEquiv_const K hz⟩
    (h.2 fun k ↦ (hF k).1)

/-- A square of functors to a stable quasicategory is a cofiber sequence exactly when it is a
cofiber sequence at each vertex. -/
theorem isCofiberSequence_functor_iff (hC : IsStable C)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C) :
    IsCofiberSequence σ ↔ ∀ k : K _⦋0⦌, IsCofiberSequence (σ ≫ evalAtVertex k C) := by
  have h := isStable_iff_admitsPullbacks_and_admitsPushouts.1 hC
  exact (and_congr (isZero_functor_iff hC.1 _)
    (isColimitDiagram_functorSimplicialSet_iff (horn20RightConeIsoSquare.hom ≫ σ)
      fun _ ↦ h.2.2.1 _)).trans forall_and.symm

/-- A square of functors is a cofiber sequence exactly when the corresponding family of squares
consists of cofiber sequences. -/
theorem isCofiberSequence_iff_sliceRight_uncurry (hC : IsStable C)
    (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C) :
    IsCofiberSequence S ↔ ∀ k : K _⦋0⦌, IsCofiberSequence (sliceRight (uncurry S) k) :=
  (isCofiberSequence_functor_iff hC S).trans (forall_congr' fun _ ↦ by rw [sliceRight_uncurry])

/-- Every family of arrows in a stable quasicategory is the family of top edges of a family of
cofiber sequences. -/
theorem IsStable.exists_family_isCofiberSequence (hC : IsStable C)
    (g : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) : ∃ R : K ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C,
      K ◁ SSet.ι₀ ≫ R = g ∧ ∀ k, IsCofiberSequence (sliceRight R k) := by
  obtain ⟨S, hS, h⟩ := (hC.functorCategory K).hasCofiber (curry g)
  refine ⟨uncurry S, ?_, (isCofiberSequence_iff_sliceRight_uncurry hC S).1 hS⟩
  rw [← uncurry_natural_left]
  exact (congrArg uncurry h).trans (uncurry_curry g)

end HigherAlgebra.Stable
