module

public import HASpec.Ch01.S03.S02.I010
import HigherAlgebra.DGCategory.Nerve.ChainComplexesStable

/-! # Proof of Higher Algebra, Proposition 1.3.2.10 -/

public section

open CategoryTheory HigherAlgebra HigherAlgebra.DGCategory HigherAlgebra.DGNerve

universe v u

/-- Higher Algebra, Proposition 1.3.2.10. The differential graded nerve of the category of chain
complexes in an additive category is a stable ∞-category. -/
theorem HABook.complexesStable : HASpec.complexesStable.{v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op corner FiberSequence CofiberSequence Stable N e nat
  let D := chainComplexDGCategory A
  have hE : ∀ {n : ℕ} (x : Fam n), D.IsCoherent x ↔ Eqn x := isCoherent_chainComplexDGCategory_iff
  have hop : ∀ {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : Fam n), D.pullback α x = op α x :=
    pullback_chainComplexDGCategory
  exact quasicategory_and_isStable_of_chainComplexes
    ⟨N, fun n => (e n).trans (Equiv.subtypeEquivRight fun x => (hE x).symm),
      fun m n α s => (nat m n α s).trans (hop _ _).symm⟩
