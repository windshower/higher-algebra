module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import HigherAlgebra.Homology.SplitReplacement
import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# Mapping cones of chain complexes

Let `f : M ⟶ M'` be a map of chain complexes that are indexed by the integers, in a preadditive
category. The mapping cone of `f` has in degree `n` the direct sum of `M'.X n` and `M.X (n - 1)`,
and its differential sends `x` in `M.X (n - 1)` to `f x - d x`. The predicate `IsMappingCone f i j`
says that a complex `K` with the inclusions `i` and `j` of the summands is a mapping cone of `f`.

We prove that mapping cones exist and describe the maps out of them. The mapping cone of `f` is the
pushout of `f` along the inclusion of `M` in the mapping cone of its identity. The mapping cone of
an identity is contractible.

Mathlib has the construction `HomologicalComplex.homotopyCofiber`. The predicate describes all
complexes that are isomorphic to it, with explicit indices `n - 1`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HigherAlgebra

variable {A : Type u} [Category.{v} A] [Preadditive A] {M M' K Q : ChainComplex A ℤ}

/-- The complex `K` is a mapping cone of `f`. In degree `n` it is the direct sum of `M'.X n` and
`M.X (n - 1)`, with the inclusions `i.f n` and `j n`, and its differential sends `x` in
`M.X (n - 1)` to `f x - d x`. -/
def IsMappingCone (f : M ⟶ M') (i : M' ⟶ K) (j : ∀ n : ℤ, M.X (n - 1) ⟶ K.X n) : Prop :=
  ∀ n : ℤ, Nonempty (IsColimit (BinaryCofan.mk (i.f n) (j n))) ∧
    j n ≫ K.d n (n - 1) = f.f (n - 1) ≫ i.f (n - 1) - M.d (n - 1) (n - 1 - 1) ≫ j (n - 1)

open HomologicalComplex in
private theorem isMappingCone_homotopyCofiber [HasBinaryBiproducts A] (f : M ⟶ M') :
    IsMappingCone f (homotopyCofiber.inr f)
      fun n => homotopyCofiber.inlX f (n - 1) n (by simp) := by
  have h (n : ℤ) : (ComplexShape.down ℤ).Rel n (n - 1) := by simp
  let l (n : ℤ) {T : A} (a : M'.X n ⟶ T) (b : M.X (n - 1) ⟶ T) :
      (homotopyCofiber f).X n ⟶ T :=
    homotopyCofiber.sndX f n ≫ a + homotopyCofiber.fstX f n _ (h n) ≫ b
  refine fun n => ⟨⟨BinaryCofan.IsColimit.mk _ (l n)
    (fun a b => ?_) (fun a b => ?_) fun a b m h₁ h₂ => ?_⟩, ?_⟩
  · simp [l]
  · simp [l]
  · apply homotopyCofiber.ext_from_X f _ _ (h n)
    · simpa [l] using h₂
    · simpa [l] using h₁
  · exact (homotopyCofiber.inlX_d f n (n - 1) (n - 1 - 1) (h n) (h (n - 1))).trans
      (neg_add_eq_sub _ _)

/-- Every map of chain complexes has a mapping cone. -/
theorem exists_isMappingCone [HasBinaryBiproducts A] (f : M ⟶ M') :
    ∃ (K : ChainComplex A ℤ) (i : M' ⟶ K) (j : ∀ n : ℤ, M.X (n - 1) ⟶ K.X n),
      IsMappingCone f i j :=
  ⟨_, _, _, isMappingCone_homotopyCofiber f⟩

namespace IsMappingCone

variable {f : M ⟶ M'} {i : M' ⟶ K} {j : ∀ n : ℤ, M.X (n - 1) ⟶ K.X n}

/-- Two maps out of one term of a mapping cone are equal if they agree on both summands. -/
theorem hom_ext_f (h : IsMappingCone f i j) {n : ℤ} {Y : A} {a b : K.X n ⟶ Y}
    (hi : i.f n ≫ a = i.f n ≫ b) (hj : j n ≫ a = j n ≫ b) : a = b :=
  BinaryCofan.IsColimit.hom_ext (h n).1.some hi hj

/-- Two maps out of a mapping cone are equal if they agree on both summands. -/
theorem hom_ext (h : IsMappingCone f i j) {a b : K ⟶ Q} (hi : i ≫ a = i ≫ b)
    (hj : ∀ n, j n ≫ a.f n = j n ≫ b.f n) : a = b :=
  HomologicalComplex.hom_ext _ _ fun n =>
    h.hom_ext_f (HomologicalComplex.congr_hom hi n) (hj n)

/-- The inclusion of the target of `f` in the mapping cone has a retraction in each degree. -/
theorem exists_retraction (h : IsMappingCone f i j) (n : ℤ) :
    ∃ r : K.X n ⟶ M'.X n, i.f n ≫ r = 𝟙 _ :=
  ⟨(h n).1.some.desc (BinaryCofan.mk (𝟙 _) 0), (h n).1.some.fac _ ⟨.left⟩⟩

/-- A chain map on `M'` and a family of maps on the terms of `M` give a chain map on the mapping
cone, if the family satisfies the formula for the differential. -/
theorem exists_desc (h : IsMappingCone f i j) (a : M' ⟶ Q) (b : ∀ n : ℤ, M.X (n - 1) ⟶ Q.X n)
    (hb : ∀ n, b n ≫ Q.d n (n - 1) =
      f.f (n - 1) ≫ a.f (n - 1) - M.d (n - 1) (n - 1 - 1) ≫ b (n - 1)) :
    ∃ g : K ⟶ Q, i ≫ g = a ∧ ∀ n, j n ≫ g.f n = b n := by
  let g (n : ℤ) : K.X n ⟶ Q.X n := (h n).1.some.desc (BinaryCofan.mk (a.f n) (b n))
  have hi (n : ℤ) : i.f n ≫ g n = a.f n := (h n).1.some.fac _ ⟨.left⟩
  have hj (n : ℤ) : j n ≫ g n = b n := (h n).1.some.fac _ ⟨.right⟩
  refine ⟨{ f := g, comm' := ?_ }, HomologicalComplex.hom_ext _ _ hi, hj⟩
  intro m n hmn
  obtain rfl : n = m - 1 := by simp at hmn; lia
  refine h.hom_ext_f ?_ ?_
  · rw [← Category.assoc, hi, a.comm, ← Category.assoc, i.comm, Category.assoc, hi]
  · rw [← Category.assoc, hj, hb, ← Category.assoc, (h m).2, Preadditive.sub_comp, Category.assoc,
      Category.assoc, hi, hj]

variable {E : ChainComplex A ℤ} {i₀ : M ⟶ E} {j₀ : ∀ n : ℤ, M.X (n - 1) ⟶ E.X n}

/-- Let `E` be a mapping cone of the identity of `M` and `K` a mapping cone of `f`. There is a map
from `E` to `K` that is the identity on the summands `M.X (n - 1)`, and it makes `K` the pushout of
`f` along the inclusion of `M` in `E`. -/
theorem exists_isPushout (h₀ : IsMappingCone (𝟙 M) i₀ j₀) (h : IsMappingCone f i j) :
    ∃ g : E ⟶ K, (∀ n, j₀ n ≫ g.f n = j n) ∧ IsPushout f i₀ i g := by
  obtain ⟨g, hi, hj⟩ := h₀.exists_desc (f ≫ i) j fun n => by
    rw [(h n).2, HomologicalComplex.id_f, Category.id_comp, HomologicalComplex.comp_f]
  have key (s : PushoutCocone f i₀) : ∃ l : K ⟶ s.pt, i ≫ l = s.inl ∧ g ≫ l = s.inr := by
    obtain ⟨l, hl, hl'⟩ := h.exists_desc s.inl (fun n => j₀ n ≫ s.inr.f n) fun n => by
      rw [Category.assoc, s.inr.comm, ← Category.assoc, (h₀ n).2, Preadditive.sub_comp,
        HomologicalComplex.id_f, Category.id_comp, Category.assoc]
      exact congrArg (· - _) (HomologicalComplex.congr_hom s.condition (n - 1)).symm
    refine ⟨l, hl, h₀.hom_ext ?_ fun n => ?_⟩
    · rw [← Category.assoc, hi, Category.assoc, hl, s.condition]
    · rw [HomologicalComplex.comp_f, ← Category.assoc, hj, hl']
  refine ⟨g, hj, ⟨⟨hi.symm⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => (key s).choose)
    (fun s => (key s).choose_spec.1) (fun s => (key s).choose_spec.2) fun s m h₁ h₂ => ?_⟩⟩⟩
  refine h.hom_ext (h₁.trans (key s).choose_spec.1.symm) fun n => ?_
  have h₃ := HomologicalComplex.congr_hom (h₂.trans (key s).choose_spec.2.symm) n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h₃
  rw [← hj, Category.assoc, Category.assoc, h₃]

/-- The mapping cone of an identity is contractible. -/
theorem nonempty_homotopy_id_zero [HasBinaryBiproducts A] (h : IsMappingCone (𝟙 M) i₀ j₀) :
    Nonempty (Homotopy (𝟙 E) 0) := by
  have h' := isMappingCone_homotopyCofiber (𝟙 M)
  obtain ⟨a, ha, ha'⟩ := h.exists_desc (Q := HomologicalComplex.homotopyCofiber (𝟙 M))
    (HomologicalComplex.homotopyCofiber.inr (𝟙 M))
    (fun n => HomologicalComplex.homotopyCofiber.inlX (𝟙 M) (n - 1) n (by simp))
    fun n => (h' n).2
  obtain ⟨b, hb, hb'⟩ := h'.exists_desc i₀ j₀ fun n => (h n).2
  obtain ⟨H⟩ := Homology.nonempty_homotopy_id_homotopyCofiber_zero
    (c := ComplexShape.down ℤ) (fun j => ⟨j + 1, by simp⟩) M
  have hab : 𝟙 E = a ≫ 𝟙 _ ≫ b := h.hom_ext
    (by rw [Category.id_comp, ← Category.assoc, ha, hb, Category.comp_id]) fun n => by
      rw [Category.id_comp, HomologicalComplex.comp_f, ← Category.assoc, ha', hb',
        HomologicalComplex.id_f, Category.comp_id]
  exact ⟨(Homotopy.ofEq hab).trans (((H.compRight b).compLeft a).trans
    (Homotopy.ofEq (by rw [zero_comp, comp_zero])))⟩

end IsMappingCone

end HigherAlgebra
