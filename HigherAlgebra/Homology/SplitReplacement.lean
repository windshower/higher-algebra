module

public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.Opposite

/-!
# Replacement of a map of complexes by a degreewise split map

We consider complexes in a preadditive category with binary biproducts. We prove that every map
`f : X ⟶ M` is the composite of a map `a : X ⟶ T` and a map `q : T ⟶ M`, where `a` is the first map
of a degreewise split short exact sequence `X ⟶ T ⟶ K` and `q` has a homotopy inverse. We take
`T = M ⊞ E`, where `E` is the mapping cone of the identity of `X`. Then `K` is the mapping cone of
`f`. The complex `E` is contractible, so the projection from `T` to `M` has a homotopy inverse.

The dual statement writes `f : Y ⟶ W` as a map with a homotopy inverse followed by the second map
of a degreewise split short exact sequence. We get it from the first statement in the opposite
category.

Mathlib has the mapping cone for all complex shapes as `HomologicalComplex.homotopyCofiber`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace HigherAlgebra.Homology

variable {A : Type u} [Category.{v} A] [Preadditive A] {ι : Type*} {c : ComplexShape ι}

/-- A short complex of complexes is degreewise split if it is a split short exact sequence in every
degree. -/
def IsDegreewiseSplit (S : ShortComplex (HomologicalComplex A c)) : Prop :=
  ∀ n, Nonempty (S.map (eval A c n)).Splitting

/-- The splittings of a degreewise split short complex, in terms of the maps of complexes. -/
theorem IsDegreewiseSplit.exists_splitting {X T K : HomologicalComplex A c} {a : X ⟶ T}
    {p : T ⟶ K} {w : a ≫ p = 0} (h : IsDegreewiseSplit (.mk a p w)) (n : ι) :
    ∃ (r : T.X n ⟶ X.X n) (s : K.X n ⟶ T.X n), a.f n ≫ r = 𝟙 _ ∧ s ≫ p.f n = 𝟙 _ ∧
      r ≫ a.f n + p.f n ≫ s = 𝟙 _ :=
  ⟨(h n).some.r, (h n).some.s, (h n).some.f_r, (h n).some.s_g, (h n).some.id⟩

variable [HasBinaryBiproducts A]

section Contraction

variable [DecidableRel c.Rel]

/-- The mapping cone of an identity is contractible. -/
theorem nonempty_homotopy_id_homotopyCofiber_zero (hc : ∀ j, ∃ i, c.Rel i j)
    (X : HomologicalComplex A c) :
    Nonempty (Homotopy (𝟙 (homotopyCofiber (𝟙 X))) 0) := by
  refine ⟨{ hom := fun i j => if h : c.Rel j i then
              homotopyCofiber.sndX (𝟙 X) i ≫ homotopyCofiber.inlX (𝟙 X) i j h else 0
            zero := fun i j h => dite_eq_right h
            comm := fun j => ?_ }⟩
  obtain ⟨i, hi⟩ := hc j
  rw [prevD_eq _ hi, dite_eq_left hi]
  by_cases hj : c.Rel j (c.next j)
  · rw [dNext_eq _ hj, dite_eq_left hj]
    apply homotopyCofiber.ext_from_X (𝟙 X) _ _ hj
    · simp [homotopyCofiber.d_sndX_assoc (𝟙 X) _ _ hj]
    · simp [homotopyCofiber.inlX_d (𝟙 X) _ _ _ hi hj]
  · rw [dNext_eq_zero _ _ hj]
    apply homotopyCofiber.ext_from_X' (𝟙 X) _ hj
    simp [homotopyCofiber.inlX_d' (𝟙 X) _ _ hi hj]

end Contraction

/-- Every map of complexes is the first map of a degreewise split short exact sequence, followed by
a map with a homotopy inverse. -/
theorem exists_isDegreewiseSplit_f_comp_eq (hc : ∀ j, ∃ i, c.Rel i j)
    {X M : HomologicalComplex A c} (f : X ⟶ M) :
    ∃ (T K : HomologicalComplex A c) (a : X ⟶ T) (p : T ⟶ K) (w : a ≫ p = 0) (q : T ⟶ M)
      (q' : M ⟶ T), IsDegreewiseSplit (.mk a p w) ∧ a ≫ q = f ∧ q' ≫ q = 𝟙 M ∧
        Nonempty (Homotopy (q ≫ q') (𝟙 T)) := by
  classical
  let E := homotopyCofiber (𝟙 X)
  let g : E ⟶ homotopyCofiber f := homotopyCofiber.desc (𝟙 X) (f ≫ homotopyCofiber.inr f)
    ((Homotopy.ofEq (Category.id_comp _)).trans (homotopyCofiber.inrCompHomotopy f hc))
  have ha (n : ι) : (biprod.lift f (homotopyCofiber.inr (𝟙 X)) : X ⟶ M ⊞ E).f n =
      f.f n ≫ (biprod.inl : M ⟶ M ⊞ E).f n +
        homotopyCofiber.inrX (𝟙 X) n ≫ (biprod.inr : E ⟶ M ⊞ E).f n := by
    apply biprodX_ext_to
    · simp
    · simp
      exact (Category.comp_id _).symm
  refine ⟨M ⊞ E, homotopyCofiber f, biprod.lift f (homotopyCofiber.inr _),
    biprod.desc (homotopyCofiber.inr f) (-g), ?_, biprod.fst, biprod.inl, fun n => ⟨?_⟩,
    biprod.lift_fst _ _, biprod.inl_fst, ?_⟩
  · simp [g]
  · exact
      { r := (biprod.snd : M ⊞ E ⟶ E).f n ≫ homotopyCofiber.sndX (𝟙 X) n
        s := homotopyCofiber.sndX f n ≫ (biprod.inl : M ⟶ M ⊞ E).f n -
          if h : c.Rel n (c.next n) then homotopyCofiber.fstX f n _ h ≫
            homotopyCofiber.inlX (𝟙 X) _ n h ≫ (biprod.inr : E ⟶ M ⊞ E).f n else 0
        f_r := by
          dsimp
          rw [biprod_lift_snd_f_assoc]
          simp
        s_g := by
          dsimp
          by_cases h : c.Rel n (c.next n)
          · rw [dite_eq_left h]
            apply homotopyCofiber.ext_from_X f _ _ h
            · simp [g, homotopyCofiber.inrCompHomotopy_hom f hc _ _ h]
            · simp [g]
          · rw [dite_eq_right h]
            apply homotopyCofiber.ext_from_X' f _ h
            simp
        id := by
          dsimp
          apply biprodX_ext_from
          · by_cases h : c.Rel n (c.next n) <;> simp [h]
          · by_cases h : c.Rel n (c.next n)
            · rw [dite_eq_left h]
              apply homotopyCofiber.ext_from_X (𝟙 X) _ _ h
              · simp [g, homotopyCofiber.inrCompHomotopy_hom f hc _ _ h]
              · simp [g, ha]
            · rw [dite_eq_right h]
              apply homotopyCofiber.ext_from_X' (𝟙 X) _ h
              simp [g, ha] }
  · obtain ⟨H⟩ := nonempty_homotopy_id_homotopyCofiber_zero hc X
    refine ⟨Homotopy.symm ?_⟩
    have e : 𝟙 (M ⊞ E) = biprod.fst ≫ biprod.inl + biprod.snd ≫ 𝟙 E ≫ biprod.inr := by simp
    have e' : (biprod.fst ≫ biprod.inl : M ⊞ E ⟶ M ⊞ E) =
      biprod.fst ≫ biprod.inl + biprod.snd ≫ 0 ≫ biprod.inr := by simp
    exact (Homotopy.ofEq e).trans (((Homotopy.refl _).add
      ((H.compRight _).compLeft _)).trans (Homotopy.ofEq e'.symm))

/-- Every map of complexes is a map with a homotopy inverse, followed by the second map of a
degreewise split short exact sequence. -/
theorem exists_isDegreewiseSplit_comp_g_eq (hc : ∀ j, ∃ i, c.Rel j i)
    {Y Q : HomologicalComplex A c} (f : Y ⟶ Q) :
    ∃ (X T : HomologicalComplex A c) (a : X ⟶ T) (p : T ⟶ Q) (w : a ≫ p = 0) (q : Y ⟶ T)
      (q' : T ⟶ Y), IsDegreewiseSplit (.mk a p w) ∧ q ≫ p = f ∧ q ≫ q' = 𝟙 Y ∧
        Nonempty (Homotopy (q' ≫ q) (𝟙 T)) := by
  obtain ⟨T, K, a, p, w, q, q', h, h₁, h₂, ⟨H⟩⟩ :=
    exists_isDegreewiseSplit_f_comp_eq (A := Aᵒᵖ) (c := c.symm) hc ((opFunctor A c).map f.op)
  let F := unopFunctor A c.symm
  refine ⟨F.obj (.op K), F.obj (.op T), F.map p.op, F.map a.op, ?_, F.map q.op, F.map q'.op,
    fun n => ⟨?_⟩, ?_, ?_, ⟨?_⟩⟩
  · rw [← F.map_comp, ← op_comp, w]; exact F.map_zero _ _
  · exact (h n).some.unop
  · rw [← F.map_comp, ← op_comp, h₁]; rfl
  · rw [← F.map_comp, ← op_comp, h₂]; rfl
  · have H' := H.unop
    rw [op_comp, F.map_comp] at H'
    exact H'

end HigherAlgebra.Homology
