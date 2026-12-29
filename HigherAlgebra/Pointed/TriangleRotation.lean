module

public import HigherAlgebra.Pointed.TriangleRectangles
import HigherAlgebra.Limits.SquareInvariance
import HigherAlgebra.Quasicategories.ReplaceVertices
import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent

/-!
# Isomorphisms and rotations of distinguished triangles

Distinguished triangles in the homotopy category of a pointed quasicategory are invariant under
isomorphisms. If all arrows have cofibers, then the rotation of a distinguished triangle is
distinguished. In the rotated triangle the last map is composed with the endomorphism of the
suspension that comes from exchanging the two coordinates of a suspension square. If the homotopy
category is additive, then this endomorphism is `-1`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge isPushoutSquare_braiding_iff)
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory] {A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
  {s s' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌} {X Y Z S X' Y' Z' S' : C _⦋0⦌}
  {f : mk X ⟶ mk Y} {g : mk Y ⟶ mk Z} {f' : mk X' ⟶ mk Y'} {g' : mk Y' ⟶ mk Z'}

/-- Let `f` and `g` be represented by a cofiber sequence. If `f'` and `g'` are isomorphic to `f` and
`g`, then they are represented by a cofiber sequence, too. -/
private theorem exists_of_isIso (h : RepresentsCofiberSequence A f g)
    (a : mk X ⟶ mk X') (b : mk Y ⟶ mk Y') (c : mk Z ⟶ mk Z') [IsIso a] [IsIso b] [IsIso c]
    (w : f ≫ b = a ≫ f') (w' : g ≫ c = b ≫ g') :
    ∃ A' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, RepresentsCofiberSequence A' f' g' ∧
      HasSquareMap (SSet.functionSpaceVertexEquiv _ C A) (SSet.functionSpaceVertexEquiv _ C A')
        a c := by
  have ne {i j k l : Fin 2} (h : (i, j) ≠ (k, l)) :
      (squareShapeVertex i j : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) ≠ squareShapeVertex k l := by
    intro e
    exact h (Prod.ext (SSet.stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.fst e))
      (SSet.stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.snd e)))
  obtain ⟨α, hα⟩ := exists_arrow_represents a
  obtain ⟨β, hβ⟩ := exists_arrow_represents b
  obtain ⟨γ, hγ⟩ := exists_arrow_represents c
  have key (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) : ∃ x : (Δ[1] : SSet.{u}) ⟶ C,
      x.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = A.app (op ⦋0⦌) v ∧
      IsEquivalenceEdge x ∧ (v = squareShapeVertex 0 0 → x = α) ∧
      (v = squareShapeVertex 1 0 → x = β) ∧ (v = squareShapeVertex 1 1 → x = γ) ∧
      (v = squareShapeVertex 0 1 → x = SSet.const (A.app (op ⦋0⦌) v)) := by
    by_cases h₀₀ : v = squareShapeVertex 0 0
    · subst h₀₀
      exact ⟨α, hα.app_zero.trans h.app_zero_zero.symm, hα.isEquivalenceEdge_iff.2 inferInstance,
        fun _ => rfl, fun e => (ne (by decide) e).elim, fun e => (ne (by decide) e).elim,
        fun e => (ne (by decide) e).elim⟩
    by_cases h₁₀ : v = squareShapeVertex 1 0
    · subst h₁₀
      exact ⟨β, hβ.app_zero.trans h.top.app_one.symm, hβ.isEquivalenceEdge_iff.2 inferInstance,
        fun e => (ne (by decide) e).elim, fun _ => rfl, fun e => (ne (by decide) e).elim,
        fun e => (ne (by decide) e).elim⟩
    by_cases h₁₁ : v = squareShapeVertex 1 1
    · subst h₁₁
      exact ⟨γ, hγ.app_zero.trans h.app_one_one.symm, hγ.isEquivalenceEdge_iff.2 inferInstance,
        fun e => (ne (by decide) e).elim, fun e => (ne (by decide) e).elim, fun _ => rfl,
        fun e => (ne (by decide) e).elim⟩
    · exact ⟨SSet.const (A.app (op ⦋0⦌) v), (represents_const _).app_zero,
        (represents_const _).isEquivalenceEdge_iff.2 inferInstance, fun e => (h₀₀ e).elim,
        fun e => (h₁₀ e).elim, fun e => (h₁₁ e).elim, fun _ => rfl⟩
  choose x hx₀ hx h₀₀ h₁₀ h₁₁ h₀₁ using key
  obtain ⟨N, hN, hNx, hA⟩ := exists_homotopy_of_equivalences A x hx₀ hx
  have ha := (congrArg (Represents · a) ((hNx _).trans (h₀₀ _ rfl))).mpr hα
  have hb := (congrArg (Represents · b) ((hNx _).trans (h₁₀ _ rfl))).mpr hβ
  have hc := (congrArg (Represents · c) ((hNx _).trans (h₁₁ _ rfl))).mpr hγ
  obtain ⟨f₁, hf₁⟩ := exists_represents (squareTopEdge (SSet.ι₁ ≫ N)) ha.app_one hb.app_one
  obtain ⟨g₁, hg₁⟩ := exists_represents (squareRightEdge (SSet.ι₁ ≫ N)) hb.app_one hc.app_one
  have hf : f₁ = f' := by
    rw [← cancel_epi a, ← w]
    refine (comp_eq_comp_of_homotopy N SSet.ι₀ ?_ hf₁ ha hb).symm
    rw [hN]
    exact h.top
  have hg : g₁ = g' := by
    rw [← cancel_epi b, ← w']
    refine (comp_eq_comp_of_homotopy N (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _))
      ?_ hg₁ hb hc).symm
    rw [hN]
    exact h.right
  subst hf hg
  refine ⟨SSet.ι₁ ≫ N, ⟨⟨?_, ?_⟩, hf₁, hg₁⟩,
    hasSquareMap_iff_exists_represents.2 ⟨N, hN, rfl, ha, hc⟩⟩
  · have h₁ := (congrArg (·.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1))
      ((hNx (squareShapeVertex 0 1)).trans (h₀₁ _ rfl))).trans (represents_const _).app_one
    exact (congrArg (IsZero C) h₁).mpr h.isCofiberSequence.1
  · exact (isPushoutSquare_iff_of_areHomotopic hA).1 h.isCofiberSequence.2

/-- Let `A` be a cofiber sequence `X ⟶ Y ⟶ Z` and `B` a cofiber sequence `Y ⟶ Z ⟶ W` that share the
arrow `Y ⟶ Z`. Then `W` is a suspension of `X`. The isomorphism `θ` from the suspension `S` to `W`
identifies the boundary map `h` of `A` with `k : Z ⟶ W`. It identifies the boundary map `l` of `B`
with the map `τ` of suspensions induced by `f`, followed by the map `ν` that comes from exchanging
the coordinates of a suspension square. -/
theorem RepresentsCofiberSequence.exists_isIso {B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {W : C _⦋0⦌}
    {k : mk Z ⟶ mk W} (hA : RepresentsCofiberSequence A f g) (hB : RepresentsCofiberSequence B g k)
    (e : squareTopEdge B = squareRightEdge A) (hs : IsSuspensionSquare X S s)
    (hs' : IsZeroSquare Y S' s') {h : mk Z ⟶ mk S} (hh : IsBoundaryMap X A s h)
    {l : mk W ⟶ mk S'} (hl : IsBoundaryMap Y B s' l) {τ : mk S ⟶ mk S'}
    (hτ : HasSquareMap s s' f τ) {ν : mk S' ⟶ mk S'}
    (hν : HasSquareMap s' (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C).app _ s') (𝟙 (mk Y)) ν) :
    ∃ θ : mk S ⟶ mk W, IsIso θ ∧ h ≫ θ = k ∧ θ ≫ l = τ ≫ ν := by
  obtain ⟨P, rfl, hP⟩ := exists_rectangle A ((β_ _ _).hom ≫ B) e.symm
  have hz : IsZero C ((rightSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 1 0)) :=
    hP ▸ hB.isCofiberSequence.1
  have hr : IsPushoutSquare (rightSquareInclusion ≫ P) :=
    hP ▸ (isPushoutSquare_braiding_iff B).2 hB.isCofiberSequence.2
  have hk : Represents (squareBottomEdge (rightSquareInclusion ≫ P)) k := by
    rw [hP]
    exact hB.right
  have ho := isSuspensionSquare_outer hz hA.isCofiberSequence.1 hA.isCofiberSequence.2 hr
    hA.app_zero_zero hk.app_one
  obtain ⟨θ, hθ, -⟩ := hs.existsUnique ho.toIsZeroSquare (𝟙 _)
  have hl' : HasSquareMap (SSet.functionSpaceVertexEquiv _ C (rightSquareInclusion ≫ P))
      (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C).app _ s') (𝟙 (mk Y)) l := by
    obtain ⟨σ, rfl⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective s'
    rw [SSet.functionSpaceVertexEquiv_pre, hP]
    exact HasSquareMap.transpose hl
  refine ⟨θ, isIso_of_hasSquareMap hs ho hθ, ?_, (hs.existsUnique hs'.swap f).unique ?_ ?_⟩
  · have := hh.comp_eq_comp hA.isCofiberSequence ho.toIsZeroSquare
      (hasSquareMap_left_outer P hA.app_zero_zero hk) (.id hA.app_zero_zero hA.app_one_one) hθ
    rwa [Category.id_comp, eq_comm] at this
  · have := (hθ.comp (hasSquareMap_outer_right P hA.top hk.app_one)).comp hl'
    rwa [Category.id_comp, Category.comp_id, Category.comp_id] at this
  · have := hτ.comp hν
    rwa [Category.comp_id] at this

namespace IsDistinguishedTriangle

/-- Distinguished triangles are invariant under isomorphisms. Here `τ` is the map from `S` to `S'`
given by a map of squares from `s` to `s'`. -/
theorem of_isIso {h : mk Z ⟶ mk S} {h' : mk Z' ⟶ mk S'} (hs' : IsZeroSquare X' S' s')
    (t : IsDistinguishedTriangle s f g h) (a : mk X ⟶ mk X') (b : mk Y ⟶ mk Y')
    (c : mk Z ⟶ mk Z') [IsIso a] [IsIso b] [IsIso c] {τ : mk S ⟶ mk S'}
    (hτ : HasSquareMap s s' a τ) (w : f ≫ b = a ≫ f') (w' : g ≫ c = b ≫ g')
    (w'' : h ≫ τ = c ≫ h') : IsDistinguishedTriangle s' f' g' h' := by
  obtain ⟨A, hA, hh⟩ := t
  obtain ⟨A', hA', hc⟩ := exists_of_isIso hA a b c w w'
  obtain ⟨δ, hδ, -⟩ := hA'.existsUnique_isBoundaryMap hs'
  have := hh.comp_eq_comp hA.isCofiberSequence hs' hδ hc hτ
  rw [w'', cancel_epi] at this
  exact ⟨A', hA', this ▸ hδ⟩

/-- The rotation of a distinguished triangle. Here `τ` is the map of suspensions induced by `f`, and
`ν` is the map from the suspension square `s'` of `Y` to the square with exchanged coordinates. -/
theorem rotate (hc : ∀ a : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber a) (hs : IsSuspensionSquare X S s)
    (hs' : IsZeroSquare Y S' s') {h : mk Z ⟶ mk S} (t : IsDistinguishedTriangle s f g h)
    {τ : mk S ⟶ mk S'} (hτ : HasSquareMap s s' f τ) {ν : mk S' ⟶ mk S'}
    (hν : HasSquareMap s' (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C).app _ s') (𝟙 (mk Y)) ν) :
    IsDistinguishedTriangle s' g h (τ ≫ ν) := by
  obtain ⟨A, hA, hh⟩ := t
  obtain ⟨B, hB, hBA⟩ := hc (squareRightEdge A)
  have hg : Represents (squareTopEdge B) g := (congrArg (Represents · g) hBA).mpr hA.right
  obtain ⟨k, hk⟩ := exists_represents (squareRightEdge B) hg.app_one rfl
  have hB : RepresentsCofiberSequence B g k := ⟨hB, hg, hk⟩
  obtain ⟨l, hl, -⟩ := hB.existsUnique_isBoundaryMap hs'
  obtain ⟨θ, _, h₁, h₂⟩ := hA.exists_isIso hB hBA hs hs' hh hl hτ hν
  refine of_isIso hs' ⟨_, hB, hl⟩ (𝟙 _) (𝟙 _) (inv θ) (.id hs'.zero_zero hs'.one_one)
    (by simp) (by simp [← h₁]) ?_
  rw [Category.comp_id, ← h₂, IsIso.inv_hom_id_assoc]

end IsDistinguishedTriangle

/-- If `O` is a zero object, then `O ⟶ Y ⟶ Y` is represented by a cofiber sequence. -/
theorem exists_representsCofiberSequence_id {O : C _⦋0⦌} (hO : IsZero C O) (f : mk O ⟶ mk Y) :
    ∃ A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, RepresentsCofiberSequence A f (𝟙 (mk Y)) := by
  obtain ⟨a, ha⟩ := exists_arrow_represents f
  have hr : squareRightEdge (fst (Δ[1] : SSet.{u}) Δ[1] ≫ a) = SSet.const Y := by
    rw [← ha.app_one, ← SSet.const_comp]
    rfl
  exact ⟨fst _ _ ≫ a, ⟨(congrArg (IsZero C) ha.app_zero).mpr hO,
    (isPushoutSquare_braiding_iff _).1 (GiraudDisjointness.isPushoutSquare_snd_comp a)⟩,
    ha, (congrArg (Represents · _) hr).mpr (represents_const Y)⟩

end HigherAlgebra.Pointed
