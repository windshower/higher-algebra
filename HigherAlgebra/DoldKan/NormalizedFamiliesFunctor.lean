module

public import HigherAlgebra.DoldKan.NormalizedFamilies
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import HigherAlgebra.DoldKan.MappingSpacePushout
import HigherAlgebra.Homology.TruncationPullback
import HigherToposTheory.Chapter4.DoldKanMappingFibers

/-!
# The functor of normalized families

The simplicial set of normalized families of a chain complex is the Dold–Kan construction of its
truncation. We prove that the functor `normalizedFamiliesFunctor` sends chain maps that are
surjective in positive degrees to Kan fibrations, and that it preserves pullback squares.

We also describe the Alexander–Whitney product with the family of a cycle `e` of degree `0`. If
one factor is `SimplexFamily.unit n e`, then the product applies the pairing with `e` to each
element of the other factor.
-/

public section

open CategoryTheory HomotopicalAlgebra AlgebraicTopology.DoldKan
open HigherAlgebra.Homology HigherAlgebra.SimplicialAbelian
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace HigherAlgebra.DoldKan

variable {k : Type u} [CommRing k] {M N P Q : ChainComplex (ModuleCat.{v} k) ℤ}

namespace SimplexFamily

variable {n : ℕ}

/-- The product with the family of `e` on the left is the pairing with `e` in each degree. -/
theorem unit_prod_apply (b : ComplexPairing M N P) (e : M.X 0) (y : SimplexFamily N n) (m : ℕ)
    (α : ⦋m⦌ ⟶ ⦋n⦌) : prod b (unit n e) y m α = b (zero_add (m : ℤ)) e (y m α) := by
  refine (Finset.sum_eq_single (0 : Fin (m + 1)) (fun p _ hp => ?_) (by simp)).trans ?_
  · obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.2 hp
    exact LinearMap.congr_fun (map_zero (b _)) _
  · refine congrArg (fun β : ⦋m⦌ ⟶ ⦋n⦌ => b (zero_add (m : ℤ)) e (y m β)) ?_
    ext j : 3
    exact congrArg α.toOrderHom (Fin.ext (Nat.zero_add _))

/-- The product with the family of `e` on the right is the pairing with `e` in each degree. -/
theorem prod_unit_apply (b : ComplexPairing M N P) (x : SimplexFamily M n) (e : N.X 0) (m : ℕ)
    (α : ⦋m⦌ ⟶ ⦋n⦌) : prod b x (unit n e) m α = b (add_zero (m : ℤ)) (x m α) e := by
  have key {c : ℕ} (hc : c = 0) (h : (m : ℤ) + c = m) (z : M.X m) (w : ⦋c⦌ ⟶ ⦋n⦌) :
      b h z (unit n e c w) = b (add_zero (m : ℤ)) z e := by
    subst hc; rfl
  refine (Finset.sum_eq_single (Fin.last m) (fun p _ hp => ?_) (by simp)).trans ?_
  · obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt (Fin.val_lt_last hp))
    have h0 (w : ⦋m - p⦌ ⟶ ⦋n⦌) : unit n e (m - p) w = 0 := by
      revert w; rw [hc]; exact fun _ => rfl
    rw [h0, map_zero]
  · refine (key (Nat.sub_self m) _ _ _).trans ?_
    refine congrArg (fun β : ⦋m⦌ ⟶ ⦋n⦌ => b (add_zero (m : ℤ)) (x m β) e) ?_
    ext j : 3
    exact congrArg α.toOrderHom (Fin.ext (Nat.zero_add _))

end SimplexFamily

section

variable {S T : ChainComplex AddCommGrpCat.{v} ℕ} {iM : ∀ n : ℕ, S.X n →+ M.X n}
  {iN : ∀ n : ℕ, T.X n →+ N.X n}

private theorem gammaIso_naturality (hM : IsTruncation M S iM) (hN : IsTruncation N T iN)
    {φ : M ⟶ N} {t : S ⟶ T} (ht : ∀ n x, iN n (t.f n x) = φ.f n (iM n x)) :
    (gammaIso hM).hom ≫ (normalizedFamiliesFunctor k).map φ =
      toSSet.map (Γ₀.map t) ≫ (gammaIso hN).hom :=
  normalizedFamilies_hom_ext fun _ y => (gammaEquiv_naturality hM hN φ t ht y).symm

end

/-- A chain map that is surjective in positive degrees gives a Kan fibration of simplicial sets of
normalized families. -/
theorem fibration_normalizedFamiliesFunctor_map (φ : M ⟶ N)
    (h : ∀ p : ℤ, 0 < p → Function.Surjective (φ.f p)) :
    Fibration ((normalizedFamiliesFunctor k).map φ) := by
  obtain ⟨S, iM, hM⟩ := exists_isTruncation M
  obtain ⟨T, iN, hN⟩ := exists_isTruncation N
  obtain ⟨t, ht⟩ := hM.exists_map hN φ
  have ht' : Fibration (toSSet.map (Γ₀.map t)) :=
    HigherToposTheory.DoldKanMappingFibers.fibration_Γ_map t fun n =>
      hM.surjective_map hN ht n.succ_pos (h _ (by lia))
  rw [fibration_iff] at ht' ⊢
  exact ((fibrations SSet).arrow_mk_iso_iff (Arrow.isoMk (f := .mk (toSSet.map (Γ₀.map t)))
    (g := .mk ((normalizedFamiliesFunctor k).map φ)) (gammaIso hM) (gammaIso hN)
    (gammaIso_naturality hM hN ht))).1 ht'

/-- The functor of normalized families preserves pullback squares. -/
theorem isPullback_normalizedFamiliesFunctor_map {φ : M ⟶ N} {ψ : M ⟶ P} {α : N ⟶ Q}
    {β : P ⟶ Q} (w : φ ≫ α = ψ ≫ β) (inj : ∀ p x y, φ.f p x = φ.f p y → ψ.f p x = ψ.f p y → x = y)
    (surj : ∀ p x y, α.f p x = β.f p y → ∃ z, φ.f p z = x ∧ ψ.f p z = y) :
    IsPullback ((normalizedFamiliesFunctor k).map φ) ((normalizedFamiliesFunctor k).map ψ)
      ((normalizedFamiliesFunctor k).map α) ((normalizedFamiliesFunctor k).map β) := by
  obtain ⟨_, _, hM⟩ := exists_isTruncation M
  obtain ⟨_, _, hN⟩ := exists_isTruncation N
  obtain ⟨_, _, hP⟩ := exists_isTruncation P
  obtain ⟨_, _, hQ⟩ := exists_isTruncation Q
  obtain ⟨_, hf⟩ := hM.exists_map hN φ
  obtain ⟨_, hg⟩ := hM.exists_map hP ψ
  obtain ⟨_, ha⟩ := hN.exists_map hQ α
  obtain ⟨_, hb⟩ := hP.exists_map hQ β
  exact (isPullback_toSSet_map_gamma (hM.isPullback hN hP hQ w inj surj hf hg ha hb)).of_iso
    (gammaIso hM) (gammaIso hN) (gammaIso hP) (gammaIso hQ) (gammaIso_naturality hM hN hf).symm
    (gammaIso_naturality hM hP hg).symm (gammaIso_naturality hN hQ ha).symm
    (gammaIso_naturality hP hQ hb).symm

end HigherAlgebra.DoldKan
