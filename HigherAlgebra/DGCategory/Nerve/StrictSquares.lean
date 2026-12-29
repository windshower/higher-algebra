module

public import HigherAlgebra.DGCategory.Nerve.StrictDiagrams
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.StrictPushoutSquares
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.DGCategory.SimplicialSquares
import HigherAlgebra.Limits.SquareInvariance
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.SaturatedPushoutSquares
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Strict pushout and pullback squares in the differential graded nerve

Let `D` be a differential graded category with an underlying category `C`. A commutative square in
`C` gives a square in the differential graded nerve. We prove two criteria.

* `NerveModel.isPushoutSquare_square_of_left`: the square is a pushout square if the complexes of
  morphisms out of it form pullback squares, and if composition with the left map is surjective.
  `NerveModel.isPushoutSquare_square_of_top` is the same for the top map.
* `NerveModel.isPullbackSquare_square`: the square is a pullback square if the complexes of
  morphisms into it form pullback squares, and if composition with the right map is surjective.

In the homotopy coherent nerve of the simplicial category of `D` the hypotheses say that the
mapping spaces form a pullback square in which one map is a Kan fibration, and this is a homotopy
pullback. The comparison map to the differential graded nerve is a categorical equivalence, so it
preserves pushout and pullback squares.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory HomotopicalAlgebra
open HigherAlgebra.DoldKan HigherAlgebra.DGNerve
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge)
open scoped Simplicial SSet.modelCategoryQuillen

universe w v u

namespace HigherAlgebra.DGCategory

variable {k : Type u} [CommRing k] {C : Type (max w v)} {D : DGCategory.{max w v, v} k C}
  [Category.{v} C] (U : D.UnderlyingCategory)

section

variable {X Y Z T : C} {f : X ⟶ Y} {g : X ⟶ Z} {f' : Y ⟶ T} {g' : Z ⟶ T}

/-- The complexes of morphisms out of a square form pullback squares of modules in each degree. -/
structure UnderlyingCategory.IsMappingPushout (_ : CommSq f g f' g') : Prop where
  /-- An element is determined by its two composites. -/
  ext {K : C} {p : ℤ} {x y : (D.Map T K).X p}
    (h : D.comp (add_zero p) x (U.equiv f').1 = D.comp (add_zero p) y (U.equiv f').1)
    (h' : D.comp (add_zero p) x (U.equiv g').1 = D.comp (add_zero p) y (U.equiv g').1) : x = y
  /-- Elements that agree on `X` come from an element on `T`. -/
  exists_eq {K : C} {p : ℤ} (x : (D.Map Y K).X p) (y : (D.Map Z K).X p)
    (h : D.comp (add_zero p) x (U.equiv f).1 = D.comp (add_zero p) y (U.equiv g).1) :
    ∃ z : (D.Map T K).X p, D.comp (add_zero p) z (U.equiv f').1 = x ∧
      D.comp (add_zero p) z (U.equiv g').1 = y

/-- The complexes of morphisms into a square form pullback squares of modules in each degree. -/
structure UnderlyingCategory.IsMappingPullback (_ : CommSq f g f' g') : Prop where
  /-- An element is determined by its two composites. -/
  ext {K : C} {p : ℤ} {x y : (D.Map K X).X p}
    (h : D.comp (zero_add p) (U.equiv f).1 x = D.comp (zero_add p) (U.equiv f).1 y)
    (h' : D.comp (zero_add p) (U.equiv g).1 x = D.comp (zero_add p) (U.equiv g).1 y) : x = y
  /-- Elements that agree in `T` come from an element in `X`. -/
  exists_eq {K : C} {p : ℤ} (x : (D.Map K Y).X p) (y : (D.Map K Z).X p)
    (h : D.comp (zero_add p) (U.equiv f').1 x = D.comp (zero_add p) (U.equiv g').1 y) :
    ∃ z : (D.Map K X).X p, D.comp (zero_add p) (U.equiv f).1 z = x ∧
      D.comp (zero_add p) (U.equiv g).1 z = y

variable {U}

/-- The condition on the complexes out of a square is symmetric. -/
theorem UnderlyingCategory.IsMappingPushout.flip {sq : CommSq f g f' g'}
    (h : U.IsMappingPushout sq) : U.IsMappingPushout sq.flip where
  ext h₁ h₂ := h.ext h₂ h₁
  exists_eq x y hxy := (h.exists_eq y x hxy.symm).imp fun _ => And.symm

end

namespace NerveModel

variable (M : D.NerveModel)

/-- The square in the differential graded nerve that is given by a commutative square in the
underlying category. The map `f` belongs to the first coordinate and `g` to the second. -/
noncomputable def square {X Y Z T : C} {f : X ⟶ Y} {g : X ⟶ Z} {f' : Y ⟶ T} {g' : Z ⟶ T}
    (sq : CommSq f g f' g') : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ M.toSSet :=
  squareIsoNerve.hom ≫ M.ofDiagram U (commSquareDiagram f g f' g' sq.w)

section Criteria

variable (G : SquarePoset.{max w v} ⥤ C)
  {f : G.obj ⟨(0, 0)⟩ ⟶ G.obj ⟨(1, 0)⟩} {g : G.obj ⟨(0, 0)⟩ ⟶ G.obj ⟨(0, 1)⟩}
  {f' : G.obj ⟨(1, 0)⟩ ⟶ G.obj ⟨(1, 1)⟩} {g' : G.obj ⟨(0, 1)⟩ ⟶ G.obj ⟨(1, 1)⟩}
  {sq : CommSq f g f' g'} (ha : ∀ a, G.map a = f) (hb : ∀ b, G.map b = g)
  (hc : ∀ c, G.map c = f') (hd : ∀ d, G.map d = g')

include ha hb hc hd

private theorem isPushoutSquare_ofDiagram (h : U.IsMappingPushout sq)
    (hs : ∀ (K : C) (p : ℤ) (y : (D.Map (G.obj ⟨(0, 0)⟩) K).X p),
      ∃ x, D.comp (add_zero p) x (U.equiv g).1 = y) :
    IsPushoutSquare (squareIsoNerve.hom ≫ M.ofDiagram U G) := by
  let a : (⟨(0, 0)⟩ : SquarePoset.{max w v}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let b : (⟨(0, 0)⟩ : SquarePoset.{max w v}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let c : (⟨(1, 0)⟩ : SquarePoset.{max w v}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let d : (⟨(0, 1)⟩ : SquarePoset.{max w v}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  obtain rfl := ha a
  obtain rfl := hb b
  obtain rfl := hc c
  obtain rfl := hd d
  have := D.ulift.cycleModel.quasicategory_simplicialNerve
  have := M.ulift.quasicategory
  rw [M.ofDiagram_eq_comp_comparison U G]
  refine (Limits.isPushoutSquare_comp_iff_of_categoricalEquivalences
    (D.ulift.cycleModel.categoricalEquivalences_comparison M.ulift)
    (squareIsoNerve.hom ≫ nerveMap (G ⋙ U.toCycleCategory) ≫
      ordinaryToSimplicialNerve D.ulift.CycleCategory)).2 ?_
  refine isPushoutSquare_of_cyclePrecomp D.ulift (G ⋙ U.toCycleCategory) (a := a) (b := b)
    (c := c) (d := d) rfl rfl rfl rfl (fun K => ?_) (fun K p x y h₁ h₂ => ?_)
    (fun K p x y hxy => ?_) fun K p _ y => ?_
  · refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine congrArg ULift.up ?_
    have key (x : (D.Map (G.obj ⟨(1, 1)⟩) K).X p) :
        D.comp (add_zero p) (D.comp (add_zero p) x (U.equiv (G.map d)).1) (U.equiv (G.map b)).1 =
          D.comp (add_zero p) (D.comp (add_zero p) x (U.equiv (G.map c)).1)
            (U.equiv (G.map a)).1 := by
      rw [U.comp_comp_right, U.comp_comp_right, sq.w]
    exact key x.down
  · exact congrArg ULift.up (h.ext (congrArg ULift.down h₂) (congrArg ULift.down h₁))
  · obtain ⟨z, h₁, h₂⟩ := h.exists_eq y.down x.down (congrArg ULift.down hxy).symm
    exact ⟨ULift.up z, congrArg ULift.up h₂, congrArg ULift.up h₁⟩
  · obtain ⟨x, hx⟩ := hs K p y.down
    exact ⟨ULift.up x, congrArg ULift.up hx⟩

private theorem isPullbackSquare_ofDiagram (h : U.IsMappingPullback sq)
    (hs : ∀ (K : C) (p : ℤ) (y : (D.Map K (G.obj ⟨(1, 1)⟩)).X p),
      ∃ x, D.comp (zero_add p) (U.equiv f').1 x = y) :
    IsPullbackSquare (squareIsoNerve.hom ≫ M.ofDiagram U G) := by
  let a : (⟨(0, 0)⟩ : SquarePoset.{max w v}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let b : (⟨(0, 0)⟩ : SquarePoset.{max w v}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let c : (⟨(1, 0)⟩ : SquarePoset.{max w v}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let d : (⟨(0, 1)⟩ : SquarePoset.{max w v}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  obtain rfl := ha a
  obtain rfl := hb b
  obtain rfl := hc c
  obtain rfl := hd d
  have := D.ulift.cycleModel.quasicategory_simplicialNerve
  have := M.ulift.quasicategory
  rw [M.ofDiagram_eq_comp_comparison U G]
  refine (Limits.isPullbackSquare_comp_iff_of_categoricalEquivalences
    (D.ulift.cycleModel.categoricalEquivalences_comparison M.ulift)
    (squareIsoNerve.hom ≫ nerveMap (G ⋙ U.toCycleCategory) ≫
      ordinaryToSimplicialNerve D.ulift.CycleCategory)).2 ?_
  refine isPullbackSquare_of_cyclePostcomp D.ulift (G ⋙ U.toCycleCategory) (a := a) (b := b)
    (c := c) (d := d) rfl rfl rfl rfl (fun K => ?_) (fun K p x y h₁ h₂ => ?_)
    (fun K p x y hxy => ?_) fun K p _ y => ?_
  · refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine congrArg ULift.up ?_
    have key (x : (D.Map K (G.obj ⟨(0, 0)⟩)).X p) :
        D.comp (zero_add p) (U.equiv (G.map c)).1 (D.comp (zero_add p) (U.equiv (G.map a)).1 x) =
          D.comp (zero_add p) (U.equiv (G.map d)).1
            (D.comp (zero_add p) (U.equiv (G.map b)).1 x) := by
      rw [U.comp_comp_left, U.comp_comp_left, sq.w]
    exact key x.down
  · exact congrArg ULift.up (h.ext (congrArg ULift.down h₁) (congrArg ULift.down h₂))
  · obtain ⟨z, h₁, h₂⟩ := h.exists_eq x.down y.down (congrArg ULift.down hxy)
    exact ⟨ULift.up z, congrArg ULift.up h₁, congrArg ULift.up h₂⟩
  · obtain ⟨x, hx⟩ := hs K p y.down
    exact ⟨ULift.up x, congrArg ULift.up hx⟩

end Criteria

variable {X Y Z T : C} {f : X ⟶ Y} {g : X ⟶ Z} {f' : Y ⟶ T} {g' : Z ⟶ T}
  (sq : CommSq f g f' g')

/-- The square of a commutative square is a pushout square if the complexes of morphisms out of it
form pullback squares, and if composition with the map `g` is surjective. -/
theorem isPushoutSquare_square_of_left (h : U.IsMappingPushout sq)
    (hg : ∀ (K : C) (p : ℤ) (y : (D.Map X K).X p),
      ∃ x, D.comp (add_zero p) x (U.equiv g).1 = y) : IsPushoutSquare (M.square U sq) :=
  M.isPushoutSquare_ofDiagram U _ (sq := sq)
    (commSquareDiagram_map₁ f g f' g' sq.w)
    (commSquareDiagram_map₂ f g f' g' sq.w)
    (commSquareDiagram_map₃ f g f' g' sq.w)
    (commSquareDiagram_map₄ f g f' g' sq.w) h hg

/-- The square of a commutative square is a pullback square if the complexes of morphisms into it
form pullback squares, and if composition with the map `f'` is surjective. -/
theorem isPullbackSquare_square (h : U.IsMappingPullback sq)
    (hf' : ∀ (K : C) (p : ℤ) (y : (D.Map K T).X p),
      ∃ x, D.comp (zero_add p) (U.equiv f').1 x = y) : IsPullbackSquare (M.square U sq) :=
  M.isPullbackSquare_ofDiagram U _ (sq := sq)
    (commSquareDiagram_map₁ f g f' g' sq.w)
    (commSquareDiagram_map₂ f g f' g' sq.w)
    (commSquareDiagram_map₃ f g f' g' sq.w)
    (commSquareDiagram_map₄ f g f' g' sq.w) h hf'

/-- The interchange of the two coordinates of the square. -/
private def swapPoset : SquarePoset.{w} ⥤ SquarePoset.{w} where
  obj p := ⟨(p.down.2, p.down.1)⟩
  map h := homOfLE (show (⟨_⟩ : SquarePoset.{w}) ≤ ⟨_⟩ from ⟨(leOfHom h).2, (leOfHom h).1⟩)

private theorem braiding_squareIsoNerve :
    (β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ squareIsoNerve.{w}.hom =
      squareIsoNerve.{w}.hom ≫ nerveMap swapPoset :=
  nerve_poset_hom_ext fun _ => rfl

/-- The square of a commutative square is a pushout square if the complexes of morphisms out of it
form pullback squares, and if composition with the map `f` is surjective. -/
theorem isPushoutSquare_square_of_top (h : U.IsMappingPushout sq)
    (hf : ∀ (K : C) (p : ℤ) (y : (D.Map X K).X p),
      ∃ x, D.comp (add_zero p) x (U.equiv f).1 = y) : IsPushoutSquare (M.square U sq) := by
  refine (SaturatedPushoutSquares.isPushoutSquare_swap_iff _).1 ?_
  rw [square, ← Category.assoc, braiding_squareIsoNerve, Category.assoc, nerveMap_ofDiagram]
  exact M.isPushoutSquare_ofDiagram U _ (sq := sq.flip)
    (fun a => commSquareDiagram_map₂ f g f' g' sq.w (swapPoset.map a))
    (fun a => commSquareDiagram_map₁ f g f' g' sq.w (swapPoset.map a))
    (fun a => commSquareDiagram_map₄ f g f' g' sq.w (swapPoset.map a))
    (fun a => commSquareDiagram_map₃ f g f' g' sq.w (swapPoset.map a)) h.flip hf

/-- The object at the vertex `(0, 1)`. -/
theorem vertex_square_zero_one :
    M.vertex ((M.square U sq).app (op ⦋0⦌) (squareShapeVertex 0 1)) = Z :=
  M.vertex_ofDiagram U _ _

/-- The two triangles of the square are the strict simplices of `f`, `f'` and of `g`, `g'`. -/
theorem equiv_square_triangles :
    (M.equiv 2 ((M.square U sq).app (op ⦋2⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1),
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0)))).1 =
        ofComposableArrows U.equiv (ComposableArrows.mk₂ f f') ∧
      (M.equiv 2 ((M.square U sq).app (op ⦋2⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0),
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1)))).1 =
        ofComposableArrows U.equiv (ComposableArrows.mk₂ g g') := by
  have (X Y : C) (u : X ⟶ Y) : u = 𝟙 X ≫ u ≫ 𝟙 Y := by simp
  constructor
  · refine (M.equiv_ofDiagram U _ _).trans (congrArg _ ?_)
    exact ComposableArrows.ext₂ rfl rfl rfl
      ((commSquareDiagram_map₁.{max w v} f g f' g' sq.w (homOfLE (ULift.up_le.2 (by decide)))).trans
        (this _ _ _))
      ((commSquareDiagram_map₃.{max w v} f g f' g' sq.w (homOfLE (ULift.up_le.2 (by decide)))).trans
        (this _ _ _))
  · refine (M.equiv_ofDiagram U _ _).trans (congrArg _ ?_)
    exact ComposableArrows.ext₂ rfl rfl rfl
      ((commSquareDiagram_map₂.{max w v} f g f' g' sq.w (homOfLE (ULift.up_le.2 (by decide)))).trans
        (this _ _ _))
      ((commSquareDiagram_map₄.{max w v} f g f' g' sq.w (homOfLE (ULift.up_le.2 (by decide)))).trans
        (this _ _ _))

private theorem edge_eq {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : Arrow.mk f = Arrow.mk f') :
    (⟨X, Y, (U.equiv f).1⟩ : Σ X Y : C, (D.Map X Y).X 0) = ⟨X', Y', (U.equiv f').1⟩ := by
  cases h; rfl

/-- The top edge of the square is `f`. -/
theorem edge_squareTopEdge_square :
    M.edge (SSet.yonedaEquiv (squareTopEdge (M.square U sq))) = ⟨X, Y, (U.equiv f).1⟩ :=
  (M.edge_ofDiagram U _ _).trans (edge_eq U
    (congrArg Arrow.mk (commSquareDiagram_map₁ f g f' g' sq.w _)))

/-- The bottom edge of the square is `g'`. -/
theorem edge_squareBottomEdge_square :
    M.edge (SSet.yonedaEquiv (squareBottomEdge (M.square U sq))) = ⟨Z, T, (U.equiv g').1⟩ :=
  (M.edge_ofDiagram U _ _).trans (edge_eq U
    (congrArg Arrow.mk (commSquareDiagram_map₄ f g f' g' sq.w _)))

/-- The left edge of the square is `g`. -/
theorem edge_squareLeftEdge_square :
    M.edge (SSet.yonedaEquiv (squareLeftEdge (M.square U sq))) = ⟨X, Z, (U.equiv g).1⟩ :=
  (M.edge_ofDiagram U _ _).trans (edge_eq U
    (congrArg Arrow.mk (commSquareDiagram_map₂ f g f' g' sq.w _)))

/-- The right edge of the square is `f'`. -/
theorem edge_squareRightEdge_square :
    M.edge (SSet.yonedaEquiv (squareRightEdge (M.square U sq))) = ⟨Y, T, (U.equiv f').1⟩ :=
  (M.edge_ofDiagram U _ _).trans (edge_eq U
    (congrArg Arrow.mk (commSquareDiagram_map₃ f g f' g' sq.w _)))

/-- If the vertical maps of a commutative square have homotopy inverses, then its top edge and its
bottom edge are homotopic. -/
theorem areHomotopic_square {g₁ : Z ⟶ X} (hg : U.IsHomotopyInverse g g₁) {f₁ : T ⟶ Y}
    (hf : U.IsHomotopyInverse f' f₁) :
    AreHomotopic (squareTopEdge (M.square U sq)) (squareBottomEdge (M.square U sq)) := by
  have := M.quasicategory
  let H : SSet.Homotopy (squareTopEdge (M.square U sq)) (squareBottomEdge (M.square U sq)) :=
    { h := M.square U sq
      h₀ := rfl
      h₁ := rfl
      rel := by ext n ⟨⟨x, hx⟩, _⟩; exact hx.elim }
  refine SliceClassification.areHomotopic_of_homotopy H fun x => ?_
  have hx := SliceClassification.homEdge_yoneda H x
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i
  · refine isIso_homMk_of_edge_eq hg _ ((congrArg M.edge ?_).trans
      (M.edge_squareLeftEdge_square U sq))
    exact SSet.yonedaEquiv.symm.injective (hx.trans (Equiv.symm_apply_apply _ _).symm)
  · refine isIso_homMk_of_edge_eq hf _ ((congrArg M.edge ?_).trans
      (M.edge_squareRightEdge_square U sq))
    exact SSet.yonedaEquiv.symm.injective (hx.trans (Equiv.symm_apply_apply _ _).symm)

end NerveModel

end HigherAlgebra.DGCategory
