module

public import HigherAlgebra.DGCategory.Nerve.ChainComplexes
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.DGCategory.Nerve.ChainComplexesUnderlying
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.DGCategory.Nerve.StrictSquares
import HigherAlgebra.Homology.SplitReplacement
import HigherAlgebra.Stable.BicartesianSequences

/-!
# The ∞-category of chain complexes is stable

Let `A` be a preadditive category with finite biproducts. We prove that the differential graded
nerve of the category of chain complexes in `A` is a stable quasicategory.

A degreewise split short exact sequence `X ⟶ T ⟶ K` of chain complexes gives a square in the nerve
with a zero complex in the remaining corner. The splittings show that the mapping complexes out of
the square and into the square form pullback squares, and that the two maps which have to be
surjective are surjective. So the square is both a fiber sequence and a cofiber sequence. Every
chain map is homotopic to the first map of such a sequence and to the second map of another one.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareBottomEdge squareRightEdge)
open HigherAlgebra.DGCategory HigherAlgebra.MappingComplex HigherAlgebra.Pointed
open scoped Simplicial

universe v u

namespace HigherAlgebra

variable {A : Type u} [Category.{v} A] [Preadditive A]

local notation "U" => chainComplexUnderlyingCategory A

section SplitSequence

variable {X T K Z : ChainComplex A ℤ} {a : X ⟶ T} {p : T ⟶ K} {w : a ≫ p = 0}

private theorem commSq (_ : IsZero Z) (w : a ≫ p = 0) : CommSq a (0 : X ⟶ Z) p (0 : Z ⟶ K) :=
  ⟨by rw [w, zero_comp]⟩

private theorem isMappingPushout (h : Homology.IsDegreewiseSplit (.mk a p w)) (hZ : IsZero Z) :
    (chainComplexUnderlyingCategory A).IsMappingPushout (commSq hZ w) where
  ext {Q q x y} h₁ _ := by
    funext n
    obtain ⟨-, s, -, hs, -⟩ := h.exists_splitting n
    have h₃ : p.f n ≫ (x : Family K Q q) n = p.f n ≫ (y : Family K Q q) n :=
      (comp_chainMapEquivZeroCycles_right p x n).symm.trans ((congrFun h₁ n).trans
        (comp_chainMapEquivZeroCycles_right p y n))
    have h₄ := s ≫= h₃
    rwa [← Category.assoc, ← Category.assoc, hs, Category.id_comp, Category.id_comp] at h₄
  exists_eq {Q q} x y hxy := by
    have hx (n : ℤ) : a.f n ≫ (x : Family T Q q) n = 0 :=
      (comp_chainMapEquivZeroCycles_right a x n).symm.trans ((congrFun hxy n).trans
        ((comp_chainMapEquivZeroCycles_right (0 : X ⟶ Z) y n).trans zero_comp))
    choose r s _ _ hrs using h.exists_splitting
    refine ⟨(fun n => s n ≫ (x : Family T Q q) n : Family K Q q), funext fun n => ?_,
      funext fun n => (isZero_X_of_isZero hZ n).eq_of_src _ _⟩
    refine (comp_chainMapEquivZeroCycles_right p _ n).trans ?_
    have h₂ := hrs n =≫ (x : Family T Q q) n
    rwa [Preadditive.add_comp, Category.assoc, Category.assoc, hx, comp_zero, zero_add,
      Category.id_comp] at h₂

private theorem isMappingPullback (h : Homology.IsDegreewiseSplit (.mk a p w)) (hZ : IsZero Z) :
    (chainComplexUnderlyingCategory A).IsMappingPullback (commSq hZ w) where
  ext {Q q x y} h₁ _ := by
    funext n
    obtain ⟨r, -, hr, -, -⟩ := h.exists_splitting (n + q)
    have h₃ : (x : Family Q X q) n ≫ a.f (n + q) = (y : Family Q X q) n ≫ a.f (n + q) :=
      (comp_chainMapEquivZeroCycles_left a x n).symm.trans ((congrFun h₁ n).trans
        (comp_chainMapEquivZeroCycles_left a y n))
    have h₄ := h₃ =≫ r
    rwa [Category.assoc, Category.assoc, hr, Category.comp_id, Category.comp_id] at h₄
  exists_eq {Q q} x y hxy := by
    have hx (n : ℤ) : (x : Family Q T q) n ≫ p.f (n + q) = 0 :=
      (comp_chainMapEquivZeroCycles_left p x n).symm.trans ((congrFun hxy n).trans
        ((comp_chainMapEquivZeroCycles_left (0 : Z ⟶ K) y n).trans comp_zero))
    choose r s _ _ hrs using h.exists_splitting
    refine ⟨(fun n => (x : Family Q T q) n ≫ r (n + q) : Family Q X q),
      funext fun n => ?_, funext fun n => (isZero_X_of_isZero hZ (n + q)).eq_of_tgt _ _⟩
    refine (comp_chainMapEquivZeroCycles_left a _ n).trans ?_
    have h₂ := (x : Family Q T q) n ≫= hrs (n + q)
    rwa [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hx, zero_comp, add_zero,
      Category.comp_id] at h₂

variable (M : (chainComplexDGCategory A).NerveModel)

private theorem isFiberSequence_and_isCofiberSequence
    (h : Homology.IsDegreewiseSplit (.mk a p w)) (hZ : IsZero Z) :
    IsFiberSequence (M.square U (commSq hZ w)) ∧ IsCofiberSequence (M.square U (commSq hZ w)) := by
  have h₀ := M.isZero_of_isZero_chainComplex hZ (M.vertex_square_zero_one U (commSq hZ w))
  refine ⟨⟨h₀, M.isPullbackSquare_square U _ (isMappingPullback h hZ) fun Q q y => ?_⟩,
    ⟨h₀, M.isPushoutSquare_square_of_top U _ (isMappingPushout h hZ) fun Q q y => ?_⟩⟩
  · choose r s _ hs _ using h.exists_splitting
    refine ⟨(fun n => (y : Family Q K q) n ≫ s (n + q) : Family Q T q),
      funext fun n => (comp_chainMapEquivZeroCycles_left p _ n).trans ?_⟩
    exact (Category.assoc _ _ _).trans ((congrArg _ (hs (n + q))).trans (Category.comp_id _))
  · choose r s hr _ _ using h.exists_splitting
    refine ⟨(fun n => r n ≫ (y : Family X Q q) n : Family T Q q),
      funext fun n => (comp_chainMapEquivZeroCycles_right a _ n).trans ?_⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (y : Family X Q q) n) (hr n)).trans (Category.id_comp _))

end SplitSequence

/-- The differential graded nerve of the category of chain complexes in a preadditive category with
finite biproducts is a stable quasicategory. -/
theorem quasicategory_and_isStable_of_chainComplexes [HasFiniteBiproducts A]
    (M : (chainComplexDGCategory A).NerveModel) :
    M.toSSet.Quasicategory ∧ Stable.IsStable M.toSSet := by
  have := M.quasicategory
  have := hasBinaryBiproducts_of_finite_biproducts A
  have := hasZeroObject_of_hasFiniteBiproducts A
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := ChainComplex A ℤ)
  -- every arrow is given by a chain map
  have key (f : Δ[1] ⟶ M.toSSet) : ∃ (X Y : ChainComplex A ℤ) (φ : X ⟶ Y),
      M.edge (SSet.yonedaEquiv f) = ⟨X, Y, ((chainComplexUnderlyingCategory A).equiv φ).1⟩ := by
    have h := (M.exists_edge_eq_iff _ _ _).1 ⟨SSet.yonedaEquiv f, rfl⟩
    obtain ⟨φ, hφ⟩ := chainMapEquivZeroCycles.surjective ⟨_, h⟩
    exact ⟨_, _, φ, Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
      (congrArg Subtype.val hφ.symm))))⟩
  have ext {f g : Δ[1] ⟶ M.toSSet}
      (h : M.edge (SSet.yonedaEquiv f) = M.edge (SSet.yonedaEquiv g)) : f = g :=
    SSet.yonedaEquiv.injective (M.edge_injective h)
  refine ⟨M.quasicategory, Stable.isStable_of_exists_areHomotopic
    ⟨_, M.isZero_of_isZero_chainComplex hZ (M.vertex_ofObject Z)⟩ (fun f => ?_) fun f => ?_⟩
  · obtain ⟨Y, Q, φ, hφ⟩ := key f
    obtain ⟨X, T, a, p, w, q, q', h, h₁, h₂, H⟩ :=
      Homology.exists_isDegreewiseSplit_comp_g_eq (fun j => ⟨j - 1, by simp⟩) φ
    obtain ⟨h₃, h₄⟩ := isFiberSequence_and_isCofiberSequence M h hZ
    refine ⟨_, h₃, h₄, ?_⟩
    have sq : CommSq φ q (𝟙 Q) p := ⟨by rw [Category.comp_id, h₁]⟩
    have h₅ := M.areHomotopic_square U sq (isHomotopyInverse_chainComplex ⟨.ofEq h₂⟩ H)
      ((chainComplexUnderlyingCategory A).isHomotopyInverse_id Q)
    have e₁ := ext ((M.edge_squareTopEdge_square U sq).trans hφ.symm)
    have e₂ := ext ((M.edge_squareBottomEdge_square U sq).trans
      (M.edge_squareRightEdge_square U (commSq hZ w)).symm)
    rw [e₁, e₂] at h₅
    exact h₅.symm
  · obtain ⟨X, Q, φ, hφ⟩ := key f
    obtain ⟨T, K, a, p, w, q, q', h, h₁, h₂, H⟩ :=
      Homology.exists_isDegreewiseSplit_f_comp_eq (fun j => ⟨j + 1, by simp⟩) φ
    obtain ⟨h₃, h₄⟩ := isFiberSequence_and_isCofiberSequence M h hZ
    refine ⟨_, h₃, h₄, ?_⟩
    have sq : CommSq a (𝟙 X) q φ := ⟨by rw [Category.id_comp, h₁]⟩
    have h₅ := M.areHomotopic_square U sq
      ((chainComplexUnderlyingCategory A).isHomotopyInverse_id X)
      (isHomotopyInverse_chainComplex H ⟨.ofEq h₂⟩)
    have e₁ := ext ((M.edge_squareTopEdge_square U sq).trans
      (M.edge_squareTopEdge_square U (commSq hZ w)).symm)
    have e₂ := ext ((M.edge_squareBottomEdge_square U sq).trans hφ.symm)
    rw [e₁, e₂] at h₅
    exact h₅

end HigherAlgebra
