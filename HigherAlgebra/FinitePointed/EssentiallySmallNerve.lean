module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter5.EssentiallySmallInfinityCategories
public import Mathlib.CategoryTheory.Countable
import HigherAlgebra.Nerve.Countable

/-!
# The nerve of the category of finite pointed sets is essentially small

The category of finite pointed sets is countable in every universe. So its nerve is essentially
small with respect to every universe.
-/

public section

open CategoryTheory SSet
open HigherToposTheory.EssentiallySmallInfinityCategories (IsEssentiallySmall
  isEssentiallySmall_iff_isEssentiallySmallQuasicategory)

universe u v

namespace HigherAlgebra.FinitePointed

/-- There are countably many finite pointed sets `⟨n⟩` and countably many maps between them. -/
instance : CountableCategory FinitePointed.{v} where
  countableObj := Function.Injective.countable (f := arity) fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h
  countableHom _ _ := Function.Injective.countable (f := Pointed.Hom.toFun)
    fun _ _ h ↦ Pointed.Hom.ext h

/-- The nerve of the category of finite pointed sets is essentially small. -/
theorem isEssentiallySmall_nerve : IsEssentiallySmall.{u, v} nerve.{v} := by
  refine (isEssentiallySmall_iff_isEssentiallySmallQuasicategory _).2
    ⟨_, fun n ↦ ?_, inferInstance, 𝟙 _, SSet.categoricalEquivalences.of_isIso _⟩
  have := HigherAlgebra.Nerve.countable_nerve_obj FinitePointed.{v} n
  exact Countable.toSmall _

end HigherAlgebra.FinitePointed
