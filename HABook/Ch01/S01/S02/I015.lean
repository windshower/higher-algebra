module

public import HASpec.Ch01.S01.S02.I015
import HigherAlgebra.Stable.SuspensionEquivalence

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Stable
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Remark 1.1.2.15. A pointed quasicategory with cofibers is stable exactly when
its suspension functor is an equivalence. -/
theorem stableHomotopyCategoryTriangulated : HASpec.stableHomotopyCategoryTriangulated.{u} := by
  intro C _ Cofibers SuspensionSection
  have key (hC : LeanFormalizations.Quasicategories.IsPointed C) (h : ∀ f, HasCofiber f) {s}
      (hs : SuspensionSection s) := isStable_iff_categoricalEquivalences_suspension hC h
        (isSuspensionSection_iff.2 hs)
  refine ⟨fun hC => ?_, fun hC h s hs => (key hC (fun f => ?_) hs).2⟩
  · replace hC : IsStable C := hC
    refine ⟨hC.1, fun f => ?_, ?_, fun s hs => (key hC.1 hC.hasCofiber hs).1 hC⟩
    · obtain ⟨ρ, ⟨h₁, h₂⟩, h₃⟩ := hC.hasCofiber f
      exact ⟨ρ, h₁, h₂, h₃⟩
    · obtain ⟨s, hs⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
      exact ⟨s, isSuspensionSection_iff.1 hs⟩
  · obtain ⟨ρ, h₁, h₂, h₃⟩ := h f
    exact ⟨ρ, ⟨h₁, h₂⟩, h₃⟩

end HABook
