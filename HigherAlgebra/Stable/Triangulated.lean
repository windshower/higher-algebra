module

public import HigherAlgebra.Pointed.DistinguishedTriangles
public import HigherAlgebra.Pointed.SuspensionFunctor
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherAlgebra.Triangulated.Axioms
import HigherAlgebra.Pointed.Octahedron
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Pointed.TriangleRotation
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.SuspensionEquivalence
import HigherAlgebra.Triangulated.ForwardRotation
import HigherToposTheory.Chapter6.SaturatedPushoutSquares

/-!
# The homotopy category of a stable quasicategory is triangulated

Let `C` be a stable quasicategory with a functorial choice `σ` of suspension squares. The
distinguished triangles `X ⟶ Y ⟶ Z ⟶ ΣX` of the homotopy category are given by the cofiber sequences
of `C` and their boundary maps. We prove the axioms of a triangulated category for the suspension
functor and these triangles.

Most axioms hold for all pointed quasicategories with cofibers, see
`HigherAlgebra.Pointed.IsDistinguishedTriangle`. For the octahedral axiom we use the pushout of a
cofiber `Y ⟶ U` along an arrow `Y ⟶ Z`. The rotation of triangles has the sign `-1` because the
exchange of coordinates of a suspension square acts by `-1`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open HigherAlgebra.Triangulated
open LeanFormalizations.Quasicategories (IsPointed)
open SSet.HomotopyCategory (mk homMk objEquiv)
open scoped Simplicial ZeroObject

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- The distinguished triangles of the homotopy category for a functorial choice `σ` of suspension
squares. -/
@[expose] def IsTriangle (σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    ⦃X Y Z : C.HomotopyCategory⦄ (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ (SSet.mapHomotopyCategory (suspension σ)).obj X) : Prop :=
  IsDistinguishedTriangle (X := objEquiv X) (Y := objEquiv Y) (Z := objEquiv Z)
    (S := (suspension σ).app (op ⦋0⦌) (objEquiv X)) (σ.app (op ⦋0⦌) (objEquiv X)) f g h

/-- In a stable quasicategory there are pushout squares with given left and top edges. -/
private theorem exists_isPushoutSquare (hC : IsStable C) (a b : (Δ[1] : SSet.{u}) ⟶ C)
    (h : a.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
      b.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) :
    ∃ B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare B ∧ squareTopEdge B = a ∧
      squareLeftEdge B = b := by
  obtain ⟨-, -, hp, -⟩ := isStable_iff_admitsPullbacks_and_admitsPushouts.1 hC
  refine SaturatedPushoutSquares.exists_isPushoutSquare hp a b ?_
  rw [SSet.stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.const_comp]
  exact congrArg _ h

/-- The homotopy category of a stable quasicategory satisfies the axioms of a triangulated category
for the suspension functor and the triangles that come from cofiber sequences. -/
theorem IsStable.triangulationAxioms (hC : IsStable C) [Preadditive C.HomotopyCategory]
    [HasZeroObject C.HomotopyCategory] [HasBinaryBiproducts C.HomotopyCategory]
    {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ) :
    TriangulationAxioms (SSet.mapHomotopyCategory (suspension σ)) (IsTriangle σ) := by
  have := ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
    _).2 (hC.categoricalEquivalences_suspension hσ)).isEquivalence_mapHomotopyCategory
  have hs (x : C _⦋0⦌) := hσ.isSuspensionSquare x
  refine triangulationAxioms_of_forward_rotation _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro X Y f
    obtain ⟨Z, g, h, t⟩ := exists_isDistinguishedTriangle (Y := objEquiv Y) hC.hasCofiber
      (hs (objEquiv X)).toIsZeroSquare f
    exact ⟨mk Z, g, h, t⟩
  · intro X Y Z X' Y' Z' f g h f' g' h' a b c w w' w'' t
    have ha : IsIso (X := mk (objEquiv X)) (Y := mk (objEquiv X')) a.hom := a.isIso_hom
    have hb : IsIso (X := mk (objEquiv Y)) (Y := mk (objEquiv Y')) b.hom := b.isIso_hom
    have hc : IsIso (X := mk (objEquiv Z)) (Y := mk (objEquiv Z')) c.hom := c.isIso_hom
    exact t.of_isIso (hs _).toIsZeroSquare a.hom b.hom c.hom (hσ.hasSquareMap a.hom) w w' w''
  · intro X Y Z f g h t
    have hν := (hs (objEquiv Y)).hasSquareMap_swap_neg (hs (objEquiv Y)).toIsZeroSquare
      (.id (hs _).zero_zero (hs _).one_one)
    have := t.rotate hC.hasCofiber (hs _) (hs _).toIsZeroSquare (hσ.hasSquareMap f) hν
    have e (T : C.HomotopyCategory ⥤ C.HomotopyCategory) :
        T.map f ≫ (-𝟙 (T.obj Y)) = -T.map f := by rw [Preadditive.comp_neg, Category.comp_id]
    exact (congrArg (IsTriangle σ g h) (e _)).mp this
  · intro X Y Z X' Y' Z' f g h f' g' h' a b t t' w
    exact t.exists_map hC.1 (hs _).toIsZeroSquare t' (hσ.hasSquareMap a) w
  · intro V
    obtain ⟨z, hz⟩ := hC.1
    obtain ⟨A, hA⟩ := exists_representsCofiberSequence_id hz
      ((isZero_homotopyCategory hz).to_ (mk (objEquiv V)))
    obtain ⟨h, hh, -⟩ := hA.existsUnique_isBoundaryMap (hs z).toIsZeroSquare
    exact ⟨mk z, _, h, isZero_homotopyCategory hz, A, hA, hh⟩
  · intro X Y Z f g
    obtain ⟨U, u, d, A, hA, hd⟩ := exists_isDistinguishedTriangle (Y := objEquiv Y) hC.hasCofiber
      (hs (objEquiv X)).toIsZeroSquare f
    obtain ⟨b, hb⟩ := exists_arrow_represents (X := objEquiv Y) (Y := objEquiv Z) g
    obtain ⟨B, hB, rfl, hBA⟩ := exists_isPushoutSquare hC b (squareRightEdge A)
      (hb.app_zero.trans hA.right.app_zero.symm)
    obtain ⟨V, W, d', w, d'', φ, ψ, h⟩ := exists_octahedron (hs _).toIsZeroSquare
      (hs _).toIsZeroSquare (hs U).toIsZeroSquare hA hd hB hBA.symm hb (hC.hasCofiber _)
      (hσ.hasSquareMap f) (hσ.hasSquareMap u)
    exact ⟨mk U, mk V, mk W, u, d, w ≫ ψ, d', w, d'', φ, ψ, ⟨A, hA, hd⟩, h.1, h.2.1, h.2.2.1,
      h.2.2.2.1, h.2.2.2.2.1, rfl, h.2.2.2.2.2⟩

/-- Let `C` be a pointed quasicategory in which all arrows have cofibers. If the suspension functor
is an equivalence, then the homotopy category is additive and satisfies the axioms of a triangulated
category for the suspension functor and the triangles that come from cofiber sequences. -/
theorem exists_triangulationAxioms (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f)
    {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ)
    (he : SSet.categoricalEquivalences (suspension σ)) :
    ∃ (_ : Preadditive C.HomotopyCategory) (_ : HasFiniteProducts C.HomotopyCategory)
      (_ : HasZeroObject C.HomotopyCategory),
      (SSet.mapHomotopyCategory (suspension σ)).IsEquivalence ∧
        TriangulationAxioms (SSet.mapHomotopyCategory (suspension σ)) (IsTriangle σ) := by
  have := ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
    _).2 he).isEquivalence_mapHomotopyCategory
  obtain ⟨_, ⟨_⟩⟩ := hσ.hasFiniteProducts_and_nonempty_preadditive hC h
  have : HasZeroObject C.HomotopyCategory := hasZeroObject_of_hasTerminal_object
  have : HasBinaryBiproducts C.HomotopyCategory := .of_hasBinaryProducts
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    (isStable_of_categoricalEquivalences_suspension hC h hσ he).triangulationAxioms hσ⟩

end HigherAlgebra.Stable
