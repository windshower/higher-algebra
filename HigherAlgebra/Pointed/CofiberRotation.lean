module

public import HigherAlgebra.Pointed.SuspensionFunctor
public import HigherAlgebra.Limits.SquareFamilies
import HigherAlgebra.Pointed.CofiberChoices
import HigherAlgebra.Pointed.FunctorCofibers
import HigherAlgebra.Pointed.TriangleRotation
import HigherAlgebra.Stable.FunctorCategory
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence

/-!
# Rotation of cofiber sequences as a functor

Let `C` be a pointed quasicategory in which all arrows have cofibers. Rotation sends an arrow
`X ⟶ Y` with cofiber `Z` to the arrow `Y ⟶ Z`. It is a functor from `Fun(Δ¹, C)` to itself. We show
that the third power of this functor is homotopic to the suspension of arrows. So if the suspension
of `C` is an equivalence, then rotation is an equivalence, too. This means that a cofiber sequence
is determined by its second arrow.

The proof takes three cofiber sequences in the quasicategory of functors from `Fun(Δ¹, C)` to `C`,
where the first one starts with the universal arrow.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge isPushoutSquare_braiding_iff)
open HigherToposTheory.SliceClassification (swapFamily swapFamily_swapFamily)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory]

/-- Take three cofiber sequences such that the second arrow of each one is the first arrow of the
next one. Then the second arrow of the last one is the suspension of the first arrow of the first
one, up to homotopy. -/
private theorem areHomotopic_of_three_cofiberSequences (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f) {A₁ A₂ A₃ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h₁ : IsCofiberSequence A₁) (h₂ : IsCofiberSequence A₂) (h₃ : IsCofiberSequence A₃)
    (e₂ : squareTopEdge A₂ = squareRightEdge A₁) (e₃ : squareTopEdge A₃ = squareRightEdge A₂)
    {X Y S S' : C _⦋0⦌} {s s' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hs : IsSuspensionSquare X S s) (hs' : IsSuspensionSquare Y S' s') {f : mk X ⟶ mk Y}
    {τ : mk S ⟶ mk S'} (hτ : HasSquareMap s s' f τ) (hf : Represents (squareTopEdge A₁) f)
    {v : (Δ[1] : SSet.{u}) ⟶ C} (hv : Represents v τ) : AreHomotopic (squareRightEdge A₃) v := by
  obtain ⟨g₁, hg₁⟩ := exists_represents (squareRightEdge A₁) hf.app_one rfl
  have hg₁' : Represents (squareTopEdge A₂) g₁ := (congrArg (Represents · g₁) e₂).mpr hg₁
  obtain ⟨g₂, hg₂⟩ := exists_represents (squareRightEdge A₂) hg₁'.app_one rfl
  have hg₂' : Represents (squareTopEdge A₃) g₂ := (congrArg (Represents · g₂) e₃).mpr hg₂
  obtain ⟨g₃, hg₃⟩ := exists_represents (squareRightEdge A₃) hg₂'.app_one rfl
  have H₁ : RepresentsCofiberSequence A₁ f g₁ := ⟨h₁, hf, hg₁⟩
  have H₂ : RepresentsCofiberSequence A₂ g₁ g₂ := ⟨h₂, hg₁', hg₂⟩
  have H₃ : RepresentsCofiberSequence A₃ g₂ g₃ := ⟨h₃, hg₂', hg₃⟩
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hC h
  have hs'' := hσ.isSuspensionSquare (A₁.app _ (squareShapeVertex 1 1))
  obtain ⟨d₁, hd₁, -⟩ := H₁.existsUnique_isBoundaryMap hs.toIsZeroSquare
  obtain ⟨d₂, hd₂, -⟩ := H₂.existsUnique_isBoundaryMap hs'.toIsZeroSquare
  obtain ⟨d₃, hd₃, -⟩ := H₃.existsUnique_isBoundaryMap hs''.toIsZeroSquare
  obtain ⟨τ', hτ', -⟩ := hs'.existsUnique hs''.toIsZeroSquare g₁
  obtain ⟨ν, hν, -⟩ := hs'.existsUnique hs'.swap (𝟙 _)
  obtain ⟨ν', hν', -⟩ := hs''.existsUnique hs''.swap (𝟙 _)
  obtain ⟨θ, _, -, hθ⟩ := H₁.exists_isIso H₂ e₂ hs hs'.toIsZeroSquare hd₁ hd₂ hτ hν
  obtain ⟨θ', _, hθ', -⟩ := H₂.exists_isIso H₃ e₃ hs' hs''.toIsZeroSquare hd₂ hd₃ hτ' hν'
  have : IsIso ν := isIso_of_hasSquareMap hs' ⟨hs'.toIsZeroSquare.swap,
    (isPushoutSquare_braiding_iff ((SSet.functionSpaceVertexEquiv _ C).symm s')).2
      hs'.isPushoutSquare⟩ hν
  obtain ⟨a, ha, ha'⟩ := hv
  obtain ⟨b, hb, hb'⟩ := hg₃
  rw [← ha, ← hb]
  refine (areHomotopic_of_commSq (asIso θ) (asIso (ν ≫ θ')) ?_).symm
  rw [ha', hb', asIso_hom, asIso_hom, ← hθ', reassoc_of% hθ]

omit [C.Quasicategory] in
/-- If the third power of an endofunctor is an equivalence, then the endofunctor is one. -/
private theorem categoricalEquivalences_of_comp_comp {q : C ⟶ C}
    (h : SSet.categoricalEquivalences (q ≫ q ≫ q)) : SSet.categoricalEquivalences q := by
  intro Q _
  have h := h Q
  rw [pre_map, pre_map, NatTrans.comp_app, NatTrans.comp_app, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp] at h
  set φ := (SSet.hoFunctor ⋙ isomorphismClasses).map ((pre q).app Q)
  refine ⟨fun x y hxy => h.1 (congrArg (fun z => φ (φ z)) hxy), fun y => ?_⟩
  obtain ⟨x, hx⟩ := h.2 y
  exact ⟨φ (φ x), hx⟩

omit [C.Quasicategory] in
/-- Exchange of variables commutes with composition with a functor. -/
private theorem swapFamily_comp_map {D K L : SSet.{u}} (b : K ⟶ (ihom L).obj C) (F : C ⟶ D) :
    swapFamily (b ≫ (ihom L).map F) = swapFamily b ≫ (ihom K).map F := by
  rw [swapFamily, swapFamily, uncurry_natural_right, ← curry_natural_right, Category.assoc]

/-- Suppose that the suspension functor of `C` is an equivalence. Then the functor from the cofiber
sequences to their second arrows is an equivalence. -/
theorem categoricalEquivalences_rightEdge (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f)
    {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ)
    (he : SSet.categoricalEquivalences (suspension σ)) :
    SSet.categoricalEquivalences ((cofiberSequences C).ι ≫ rightEdge C) := by
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) C
  have hT := trivialKanFibrations_topEdge hC h
  obtain ⟨r, hr⟩ := exists_section_of_trivialKanFibrations hT
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hT
  have hr' : SSet.categoricalEquivalences r :=
    SSet.categoricalEquivalences.of_postcomp r _
      (SSet.categoricalEquivalence_of_rlp_monomorphisms hT)
      (hr ▸ SSet.categoricalEquivalences.of_isIso _)
  let R := (cofiberSequences C).ι ≫ rightEdge C
  let q := r ≫ R
  suffices hq : SSet.categoricalEquivalences q from
    SSet.categoricalEquivalences.of_precomp r _ hr' hq
  apply categoricalEquivalences_of_comp_comp
  let E := (ihom (Δ[1] : SSet.{u})).obj C
  have := functorSimplicialSet_quasicategory E C
  have hE : IsPointed ((ihom E).obj C) := by
    obtain ⟨z, hz⟩ := hC
    exact ⟨_, Stable.isZero_functionSpaceVertexEquiv_const E hz⟩
  have top (x : E ⟶ E) : squareTopEdge (swapFamily ((x ≫ r) ≫ (cofiberSequences C).ι)) =
      swapFamily x := by
    rw [squareTopEdge_swapFamily, Category.assoc, hr, Category.comp_id]
  have right (x : E ⟶ E) : squareRightEdge (swapFamily ((x ≫ r) ≫ (cofiberSequences C).ι)) =
      swapFamily (x ≫ q) := by
    rw [squareRightEdge_swapFamily, Category.assoc]
  obtain ⟨f, hf⟩ := exists_represents (swapFamily (𝟙 E)) rfl rfl
  obtain ⟨S, S', s, s', τ, hs, hs', hτ, hv⟩ := exists_hasSquareMap_functorCategory hC hσ hf
  have key := areHomotopic_of_three_cofiberSequences hE (hasCofiber_functorCategory hC h)
    (isCofiberSequence_swapFamily hC (𝟙 E ≫ r)) (isCofiberSequence_swapFamily hC (q ≫ r))
    (isCofiberSequence_swapFamily hC ((q ≫ q) ≫ r)) (by rw [top, right, Category.id_comp])
    (by rw [top, right]) hs hs' hτ (by rwa [top]) hv
  rw [right, ← swapFamily_comp_map, Category.id_comp] at key
  have key := SliceClassification.areHomotopic_swapFamily key
  rw [swapFamily_swapFamily, swapFamily_swapFamily, Category.assoc] at key
  exact (categoricalEquivalences_iff_of_areHomotopic key).2
    (PresheafToposCotensors.categoricalEquivalences_ihom_map he)

end HigherAlgebra.Pointed
