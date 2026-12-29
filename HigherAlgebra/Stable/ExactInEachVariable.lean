module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.SuspensionObjects
import HigherToposTheory.Chapter6.ProductConnectivity

/-!
# Functors of several variables that are exact in each variable

Let `C j` be a family of ∞-categories and let `G` be a functor from their product to `D`. The
functor `G` is exact in each variable if it becomes exact when all variables except one are fixed
(`IsExactInEachVariable G`).

Suppose that the `C j` and `D` are stable and that the index set is finite. If `G` carries families
of objects of classes `A j` to objects of a class `B`, then it carries families of objects of the
shifts `A j[n j]` to objects of `B[∑ j, n j]` (`IsExactInEachVariable.shift_sum`). The proof changes
one variable at a time. An exact functor takes suspensions to suspensions, so a shift in one
variable gives the same shift of the value.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Pointed
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- An exact functor between stable ∞-categories takes suspensions to suspensions. -/
theorem IsExact.isSuspension_app {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsStable C) (hD : IsStable D) {F : C ⟶ D} (hF : IsExact F) {x y : C _⦋0⦌}
    (h : IsSuspension x y) : IsSuspension (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) := by
  obtain ⟨σ, hσ, h₁, rfl, rfl⟩ := h
  exact ⟨σ ≫ F, hF.isCofiberSequence_comp hC hD hσ, hF.isZero_app h₁, rfl, rfl⟩

variable {J : Type u} {C : J → SSet.{u}} {D : SSet.{u}}

/-- The functor `G` is exact in each variable: its composite with a map from one factor to the
product is exact if this map is the identity in this factor and constant in the others. -/
@[expose] def IsExactInEachVariable (G : ∏ᶜ C ⟶ D) : Prop :=
  ∀ (i : J) (s : C i ⟶ ∏ᶜ C), s ≫ Pi.π C i = 𝟙 _ →
    (∀ j, j ≠ i → ∃ c, s ≫ Pi.π C j = SSet.const c) → IsExact (s ≫ G)

/-- The map from a factor to the product that is constant in the other variables. -/
private theorem exists_section (i : J) (c : (∏ᶜ C) _⦋0⦌) : ∃ s : C i ⟶ ∏ᶜ C,
    s ≫ Pi.π C i = 𝟙 _ ∧
      ∀ j, j ≠ i → s ≫ Pi.π C j = SSet.const ((Pi.π C j).app (op ⦋0⦌) c) := by
  classical
  let f (j : J) : C i ⟶ C j :=
    if h : j = i then eqToHom (congrArg C h.symm) else SSet.const ((Pi.π C j).app (op ⦋0⦌) c)
  refine ⟨Pi.lift f, ?_, fun j hj ↦ ?_⟩
  · rw [Pi.lift_comp_π]
    exact dite_eq_left rfl
  · rw [Pi.lift_comp_π]
    exact dite_eq_right hj

/-- Let `G` be exact in each variable, and suppose that it carries families of objects of the
classes `A j` to objects of `B`. Then it carries families of objects of the shifts by `n j` of these
classes to objects of the shift of `B` by the sum of the `n j`. -/
theorem IsExactInEachVariable.shift_sum [Fintype J] [∀ j, (C j).Quasicategory] [D.Quasicategory]
    (hC : ∀ j, IsStable (C j)) (hD : IsStable D) {G : ∏ᶜ C ⟶ D} (hG : IsExactInEachVariable G)
    {A : ∀ j, ObjectProperty (C j).HomotopyCategory} {B : ObjectProperty D.HomotopyCategory}
    (hB : B.IsClosedUnderIsomorphisms)
    (h : ∀ c : (∏ᶜ C) _⦋0⦌, (∀ j, A j (mk ((Pi.π C j).app (op ⦋0⦌) c))) →
      B (mk (G.app (op ⦋0⦌) c))) (n : J → ℤ) {c : (∏ᶜ C) _⦋0⦌}
    (hc : ∀ j, shift (A j) (n j) (mk ((Pi.π C j).app (op ⦋0⦌) c))) :
    shift B (∑ j, n j) (mk (G.app (op ⦋0⦌) c)) := by
  classical
  -- Shift the variables in a finite set `S` and leave the other ones in the classes `A j`.
  suffices H : ∀ (S : Finset J) (c : (∏ᶜ C) _⦋0⦌),
      (∀ j ∈ S, shift (A j) (n j) (mk ((Pi.π C j).app (op ⦋0⦌) c))) →
        (∀ j ∉ S, A j (mk ((Pi.π C j).app (op ⦋0⦌) c))) →
          shift B (∑ j ∈ S, n j) (mk (G.app (op ⦋0⦌) c)) from
    H Finset.univ c (fun j _ ↦ hc j) fun j hj ↦ absurd (Finset.mem_univ j) hj
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro c _ hA
    rw [Finset.sum_empty, shift_zero hD hB]
    exact h c fun j ↦ hA j (Finset.notMem_empty j)
  | insert i S hi ih =>
    intro c hc hA
    obtain ⟨s, hs, hs'⟩ := exists_section i c
    have hsi (x) : (Pi.π C i).app (op ⦋0⦌) (s.app (op ⦋0⦌) x) = x :=
      ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) x
    have hsj (x) (j) (hj : j ≠ i) : (Pi.π C j).app (op ⦋0⦌) (s.app (op ⦋0⦌) x) =
        (Pi.π C j).app (op ⦋0⦌) c :=
      (ConcreteCategory.congr_hom (congr_app (hs' j hj) (op ⦋0⦌)) x).trans (by simp [SSet.const])
    obtain ⟨t, ht, h₀, htn⟩ := hc i (Finset.mem_insert_self i S)
    have hF : IsSuspensionFamily fun k ↦ (s ≫ G).app (op ⦋0⦌) (t k) := fun k ↦
      (hG i s hs fun j hj ↦ ⟨_, hs' j hj⟩).isSuspension_app (hC i) hD (ht k)
    have key : shift B (∑ j ∈ S, n j) (mk ((s ≫ G).app (op ⦋0⦌) (t 0))) := by
      refine ih (s.app (op ⦋0⦌) (t 0)) (fun j hj ↦ ?_) fun j hj ↦ ?_
      · rw [hsj _ j fun h ↦ hi (h ▸ hj)]
        exact hc j (Finset.mem_insert_of_mem hj)
      · obtain rfl | hj' := eq_or_ne j i
        · rwa [hsi]
        · rw [hsj _ j hj']
          exact hA j fun h ↦ (Finset.mem_insert.1 h).elim hj' hj
    have h₁ := (hF.shift_iff hD (isClosedUnderIsomorphisms_shift hD hB _) 0 (n i)).2 key
    rw [shift_shift hD hB, zero_add, add_comm, ← Finset.sum_insert hi] at h₁
    have e : s.app (op ⦋0⦌) (t (n i)) = c := by
      refine HigherToposTheory.pi_simplex_ext fun j ↦ ?_
      obtain rfl | hj := eq_or_ne j i
      · exact (hsi _).trans (congrArg SSet.HomotopyCategory.objEquiv htn)
      · exact hsj _ j hj
    exact (congrArg (fun z ↦ shift B _ (mk (G.app (op ⦋0⦌) z))) e).mp h₁

end HigherAlgebra.Stable
