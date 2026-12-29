module

import HigherAlgebra.Additive.MatrixSum
public import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.OfBiproducts

/-!
# Categories with complements of sections

A category with zero morphisms has complements of sections if every retraction `f : B ⟶ A` has a
morphism `k : K ⟶ B` with `k ≫ f = 0`, such that `B` is the coproduct of `A` and `K` through `s` and
`k`, for every section `s` of `f`. The object `K` plays the role of a kernel of `f`.

Suppose that such a category has binary biproducts. Then an idempotent `e` of `X` splits if
countably many copies of `X` have a coproduct `B`. The endomorphism `1 - e s` of `B` is a section,
where `s` is the shift of the copies. Its complement is an image of `e`. The negatives of morphisms
that are needed here exist: the inclusion and the diagonal are two sections of the first projection
`Y ⊞ Y ⟶ Y`, and they have the same complement.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace HigherAlgebra.Additive

variable {D : Type u} [Category.{v} D]

/-- Every retraction `f` has a morphism `k` with `k ≫ f = 0` that is a complement of every section
of `f`. -/
@[expose] def HasComplementsOfSections (D : Type u) [Category.{v} D] [HasZeroMorphisms D] : Prop :=
  ∀ ⦃A B : D⦄ (f : B ⟶ A), (∃ s, s ≫ f = 𝟙 A) → ∃ (K : D) (k : K ⟶ B), k ≫ f = 0 ∧
    ∀ s, s ≫ f = 𝟙 A → Nonempty (IsColimit (BinaryCofan.mk s k))

/-- If sections have complements, then the identity of every object has a negative for the sum of
morphisms given by binary biproducts. -/
private theorem exists_negative [HasZeroMorphisms D] [HasBinaryBiproducts D]
    (H : HasComplementsOfSections D) (Y : D) :
    ∃ m : Y ⟶ Y, biprod.lift (𝟙 Y) (𝟙 Y) ≫ biprod.desc m (𝟙 Y) = 0 := by
  obtain ⟨K, k, hk, h⟩ := H (biprod.fst : Y ⊞ Y ⟶ Y) ⟨biprod.inl, biprod.inl_fst⟩
  obtain ⟨c⟩ := h biprod.inl biprod.inl_fst
  obtain ⟨d⟩ := h (biprod.lift (𝟙 Y) (𝟙 Y)) (biprod.lift_fst _ _)
  obtain ⟨v, hv₁, hv₂⟩ := BinaryCofan.IsColimit.desc' c (0 : Y ⟶ K) (𝟙 K)
  obtain ⟨m, hm₁, hm₂⟩ := BinaryCofan.IsColimit.desc' d (0 : Y ⟶ Y) (k ≫ biprod.snd)
  change biprod.inl ≫ v = 0 at hv₁
  change k ≫ v = 𝟙 K at hv₂
  change biprod.lift (𝟙 Y) (𝟙 Y) ≫ m = 0 at hm₁
  change k ≫ m = k ≫ biprod.snd at hm₂
  have hk' : k = (k ≫ biprod.snd) ≫ biprod.inr := by
    apply biprod.hom_ext <;> simp [hk]
  have hvk : v ≫ k = biprod.snd ≫ biprod.inr := by
    refine BinaryCofan.IsColimit.hom_ext c ?_ ?_
    · change biprod.inl ≫ v ≫ k = biprod.inl ≫ biprod.snd ≫ biprod.inr
      rw [reassoc_of% hv₁, zero_comp, biprod.inl_snd_assoc, zero_comp]
    · change k ≫ v ≫ k = k ≫ biprod.snd ≫ biprod.inr
      rw [reassoc_of% hv₂, ← Category.assoc, ← hk']
  have hm : biprod.inr ≫ m = 𝟙 Y := by
    have h₁ : biprod.inr ≫ v ≫ k = (biprod.inr : Y ⟶ Y ⊞ Y) := by
      rw [hvk, biprod.inr_snd_assoc]
    calc biprod.inr ≫ m = biprod.inr ≫ v ≫ k ≫ m := by rw [← reassoc_of% h₁]
      _ = (biprod.inr ≫ v ≫ k) ≫ biprod.snd := by rw [hm₂]; simp only [Category.assoc]
      _ = 𝟙 Y := by rw [h₁, biprod.inr_snd]
  refine ⟨biprod.inl ≫ m, ?_⟩
  rw [← hm₁]
  congr 1
  apply biprod.hom_ext' <;> simp [hm]

/-- The sum given by binary biproducts and the negatives form a preadditive structure. -/
private theorem nonempty_preadditive [HasZeroMorphisms D] [HasBinaryBiproducts D]
    (H : HasComplementsOfSections D) : Nonempty (Preadditive D) := by
  have := fun X Y : D => isIso_identityMatrix X Y
  obtain ⟨h, -⟩ := exists_preadditive_add_eq_matrixSum (A := D) fun X Y f => by
    let := SemiadditiveOfBinaryBiproducts.addCommMonoidHomOfHasBinaryBiproducts X Y
    let := SemiadditiveOfBinaryBiproducts.addCommMonoidHomOfHasBinaryBiproducts Y Y
    obtain ⟨m, hm⟩ := exists_negative H Y
    refine ⟨f ≫ m, ?_⟩
    have h : 𝟙 Y + m = 0 := by
      rw [add_comm, SemiadditiveOfBinaryBiproducts.add_eq_right_addition, hm]
    rw [matrixSum_eq_lift_desc, ← SemiadditiveOfBinaryBiproducts.add_eq_left_addition]
    calc f + f ≫ m = f ≫ (𝟙 Y + m) := by
          rw [SemiadditiveOfBinaryBiproducts.comp_add, Category.comp_id]
      _ = 0 := by rw [h, comp_zero]
  exact ⟨h⟩

/-- Let `e` be an idempotent of `X` in a category with binary biproducts and complements of
sections. If countably many copies of `X` have a coproduct, then `e` splits. -/
theorem HasComplementsOfSections.exists_splitting [h₀ : HasZeroMorphisms D] [HasBinaryBiproducts D]
    (H : HasComplementsOfSections D)
    {ι : Type w} (n : ι ≃ ℕ) {X : D} {c : Cofan fun _ : ι => X} (hc : IsColimit c) (e : X ⟶ X)
    (he : e ≫ e = e) : ∃ (Z : D) (i : Z ⟶ X) (r : X ⟶ Z), i ≫ r = 𝟙 Z ∧ r ≫ i = e := by
  obtain ⟨P, rfl⟩ : ∃ P : Preadditive D, h₀ = Preadditive.preadditiveHasZeroMorphisms :=
    (nonempty_preadditive H).elim fun P => ⟨P, Subsingleton.elim _ _⟩
  let j (k : ℕ) : X ⟶ c.pt := c.inj (n.symm k)
  have ex {V : D} (φ : ℕ → (X ⟶ V)) : ∃ f : c.pt ⟶ V, ∀ k, j k ≫ f = φ k :=
    ⟨Cofan.IsColimit.desc hc fun a => φ (n a), fun k => by simp [j]⟩
  have ext {V : D} {f g : c.pt ⟶ V} (h : ∀ k, j k ≫ f = j k ≫ g) : f = g :=
    Cofan.IsColimit.hom_ext hc _ _ fun a => by simpa [j] using h (n a)
  obtain ⟨F, hF⟩ := ex fun k => j k - e ≫ j (k + 1)
  obtain ⟨β, hβ⟩ := ex fun _ => e
  obtain ⟨G, hG⟩ := ex fun k => j k - e ≫ ∑ l ∈ Finset.range (k + 1), j l
  have he' {V : D} (x : X ⟶ V) : e ≫ e ≫ x = e ≫ x := by rw [← Category.assoc, he]
  have hFG : F ≫ G = 𝟙 c.pt := ext fun k => by
    rw [← Category.assoc, hF, Preadditive.sub_comp, Category.assoc, hG, hG,
      Finset.sum_range_succ _ (k + 1), Category.comp_id]
    simp only [Preadditive.comp_sub, Preadditive.comp_add, he']
    abel
  have hFβ : F ≫ β = 0 := ext fun k => by
    rw [← Category.assoc, hF, Preadditive.sub_comp, Category.assoc, hβ, hβ, he, sub_self,
      comp_zero]
  -- the complement `Z` of `F` is a cokernel of `F` with the projection `p`
  obtain ⟨Z, k, -, h⟩ := H G ⟨F, hFG⟩
  obtain ⟨d⟩ := h F hFG
  obtain ⟨p, hp₁, hp₂⟩ := BinaryCofan.IsColimit.desc' d (0 : c.pt ⟶ Z) (𝟙 Z)
  change F ≫ p = 0 at hp₁
  change k ≫ p = 𝟙 Z at hp₂
  have hi : p ≫ k ≫ β = β := BinaryCofan.IsColimit.hom_ext d
    (show F ≫ p ≫ k ≫ β = F ≫ β by rw [reassoc_of% hp₁, zero_comp, hFβ])
    (show k ≫ p ≫ k ≫ β = k ≫ β by rw [reassoc_of% hp₂])
  -- all copies of `X` have the same morphism to `Z`
  have s₁ (l : ℕ) : j l ≫ p = e ≫ j (l + 1) ≫ p := by
    have : j l ≫ F ≫ p = 0 := by rw [hp₁, comp_zero]
    rwa [← Category.assoc, hF, Preadditive.sub_comp, sub_eq_zero, Category.assoc] at this
  have s₂ (l : ℕ) : e ≫ j l ≫ p = j l ≫ p := by rw [s₁ l, he']
  have s₃ (l : ℕ) : j l ≫ p = j 0 ≫ p := by
    induction l with
    | zero => rfl
    | succ l ih => rw [← ih, s₁ l, s₂]
  refine ⟨Z, k ≫ β, j 0 ≫ p, ?_, ?_⟩
  · have : p ≫ (k ≫ β) ≫ j 0 ≫ p = p ≫ 𝟙 Z := ext fun l => by
      rw [Category.assoc, reassoc_of% hi, reassoc_of% hβ l, s₂, Category.comp_id, s₃ l]
    have := congrArg (k ≫ ·) this
    simpa only [reassoc_of% hp₂, hp₂, Category.assoc, Category.comp_id] using this
  · rw [Category.assoc, hi, hβ]

end HigherAlgebra.Additive
