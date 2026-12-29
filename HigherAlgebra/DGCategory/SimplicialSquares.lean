module

public import HigherAlgebra.DGCategory.CycleWhiskering
public import HigherToposTheory.Chapter6.StrictPushoutSquares
import HigherAlgebra.SimplicialAbelian.FibrantSimplicialCategory
import HigherToposTheory.Chapter6.CartesianSectionColimitComparison

/-!
# Pushout and pullback squares in the coherent nerve of a differential graded category

Let `D` be a differential graded category and `F` a commutative square in the category underlying
its simplicial category. The maps of `F` are given by cycles of degree `0`. We show that `F` gives a
pushout square in the homotopy coherent nerve if the complexes of morphisms out of `F` form
pullback squares and one of the maps is surjective in positive degrees. There is a dual criterion
for pullback squares.

The functor of normalized families sends the complexes to the mapping spaces. It preserves pullback
squares and sends the surjective map to a Kan fibration. So the mapping spaces form homotopy
pullback squares.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HomotopicalAlgebra HigherAlgebra.DoldKan
open scoped Simplicial SSet.modelCategoryQuillen

universe w v u

namespace HigherAlgebra.DGCategory

variable {k : Type u} [CommRing k]

private theorem isPullback_congr {P X Y Z : SSet.{v}} {f f₁ : P ⟶ X} {g g₁ : P ⟶ Y}
    {f' f'₁ : X ⟶ Z} {g' g'₁ : Y ⟶ Z} (h : IsPullback f g f' g') (hf : f₁ = f) (hg : g₁ = g)
    (hf' : f'₁ = f') (hg' : g'₁ = g') : IsPullback f₁ g₁ f'₁ g'₁ := by
  subst hf hg hf' hg'; exact h

/-- The mapping spaces of the simplicial category of `D` are Kan complexes. -/
theorem kanComplex_cycleCategory {C : Type w} (D : DGCategory.{w, v} k C) (X Y : D.CycleCategory) :
    (X ⟶[SSet.{v}] Y).KanComplex := by
  obtain ⟨T, i, hi⟩ := Homology.exists_isTruncation (DGCategory.Map D X Y)
  exact SimplicialAbelian.kanComplex_of_iso_forget (gammaIso hi).symm

variable {C : Type w} (D : DGCategory.{w, w} k C) (F : SquarePoset.{w} ⥤ D.CycleCategory)
  {a : (⟨(0, 0)⟩ : SquarePoset.{w}) ⟶ ⟨(1, 0)⟩} {b : (⟨(0, 0)⟩ : SquarePoset.{w}) ⟶ ⟨(0, 1)⟩}
  {c : (⟨(1, 0)⟩ : SquarePoset.{w}) ⟶ ⟨(1, 1)⟩} {d : (⟨(0, 1)⟩ : SquarePoset.{w}) ⟶ ⟨(1, 1)⟩}
  {f : (D.Map (F.obj ⟨(0, 0)⟩) (F.obj ⟨(1, 0)⟩)).X 0}
  {g : (D.Map (F.obj ⟨(0, 0)⟩) (F.obj ⟨(0, 1)⟩)).X 0}
  {f' : (D.Map (F.obj ⟨(1, 0)⟩) (F.obj ⟨(1, 1)⟩)).X 0}
  {g' : (D.Map (F.obj ⟨(0, 1)⟩) (F.obj ⟨(1, 1)⟩)).X 0}
  {hf : (D.Map (F.obj ⟨(0, 0)⟩) (F.obj ⟨(1, 0)⟩)).d 0 (-1) f = 0}
  {hg : (D.Map (F.obj ⟨(0, 0)⟩) (F.obj ⟨(0, 1)⟩)).d 0 (-1) g = 0}
  {hf' : (D.Map (F.obj ⟨(1, 0)⟩) (F.obj ⟨(1, 1)⟩)).d 0 (-1) f' = 0}
  {hg' : (D.Map (F.obj ⟨(0, 1)⟩) (F.obj ⟨(1, 1)⟩)).d 0 (-1) g' = 0}
  (ha : F.map a = D.cycleHom hf) (hb : F.map b = D.cycleHom hg)
  (hc : F.map c = D.cycleHom hf') (hd : F.map d = D.cycleHom hg')

include ha hb hc hd

/-- The square of `F` is a pushout square in the homotopy coherent nerve if the complexes of
morphisms out of `F` form pullback squares, and if composition with the cycle of
`(0, 0) ⟶ (0, 1)` is surjective in positive degrees. -/
theorem isPushoutSquare_of_cyclePrecomp
    (w : ∀ K, D.cyclePrecomp hg' K ≫ D.cyclePrecomp hg K =
      D.cyclePrecomp hf' K ≫ D.cyclePrecomp hf K)
    (inj : ∀ K p x y, (D.cyclePrecomp hg' K).f p x = (D.cyclePrecomp hg' K).f p y →
      (D.cyclePrecomp hf' K).f p x = (D.cyclePrecomp hf' K).f p y → x = y)
    (surj : ∀ K p x y, (D.cyclePrecomp hg K).f p x = (D.cyclePrecomp hf K).f p y →
      ∃ z, (D.cyclePrecomp hg' K).f p z = x ∧ (D.cyclePrecomp hf' K).f p z = y)
    (hfib : ∀ K (p : ℤ), 0 < p → Function.Surjective ((D.cyclePrecomp hg K).f p)) :
    IsPushoutSquare (squareIsoNerve.hom ≫ nerveMap F ≫
      ordinaryToSimplicialNerve D.CycleCategory) := by
  let := D.simplicialCategory
  refine isPushoutSquare_of_homotopyPullback (B := EnrichedCat.of SSet.{w} C)
    D.kanComplex_cycleCategory F b a d c (fun K => ?_) fun K => ?_
  · rw [hb]
    exact (D.eHomWhiskerRight_cycleHom hg K).symm ▸
      fibration_normalizedFamiliesFunctor_map _ (hfib K)
  · have h := isPullback_normalizedFamiliesFunctor_map (w K) (inj K) (surj K)
    have h' : IsPullback (eHomWhiskerRight SSet.{w} (F.map d) K)
        (eHomWhiskerRight SSet.{w} (F.map c) K) (eHomWhiskerRight SSet.{w} (F.map b) K)
        (eHomWhiskerRight SSet.{w} (F.map a) K) := by
      rw [ha, hb, hc, hd]
      exact isPullback_congr h (D.eHomWhiskerRight_cycleHom hg' K)
        (D.eHomWhiskerRight_cycleHom hf' K) (D.eHomWhiskerRight_cycleHom hg K)
        (D.eHomWhiskerRight_cycleHom hf K)
    exact ⟨h'.isoPullback.hom, CartesianSectionComparison.hasSimplicialHomotopyInverse_iso_hom _,
      h'.isoPullback_hom_fst, h'.isoPullback_hom_snd⟩

/-- The square of `F` is a pullback square in the homotopy coherent nerve if the complexes of
morphisms into `F` form pullback squares, and if composition with the cycle of
`(1, 0) ⟶ (1, 1)` is surjective in positive degrees. -/
theorem isPullbackSquare_of_cyclePostcomp
    (w : ∀ K, D.cyclePostcomp K hf ≫ D.cyclePostcomp K hf' =
      D.cyclePostcomp K hg ≫ D.cyclePostcomp K hg')
    (inj : ∀ K p x y, (D.cyclePostcomp K hf).f p x = (D.cyclePostcomp K hf).f p y →
      (D.cyclePostcomp K hg).f p x = (D.cyclePostcomp K hg).f p y → x = y)
    (surj : ∀ K p x y, (D.cyclePostcomp K hf').f p x = (D.cyclePostcomp K hg').f p y →
      ∃ z, (D.cyclePostcomp K hf).f p z = x ∧ (D.cyclePostcomp K hg).f p z = y)
    (hfib : ∀ K (p : ℤ), 0 < p → Function.Surjective ((D.cyclePostcomp K hf').f p)) :
    IsPullbackSquare (squareIsoNerve.hom ≫ nerveMap F ≫
      ordinaryToSimplicialNerve D.CycleCategory) := by
  let := D.simplicialCategory
  let B := EnrichedCat.of SSet.{w} C
  refine isLimitDiagram_strictCoherentCone_of_strictKanCone (B := B)
    D.kanComplex_cycleCategory F squareConeChart fun K => ?_
  let H := enrichedDiagramHomFunctor B F K
  have h := isPullback_normalizedFamiliesFunctor_map (w K) (inj K) (surj K)
  have e₁ : H.map a = (normalizedFamiliesFunctor k).map (D.cyclePostcomp K hf) :=
    (congrArg (eHomWhiskerLeft SSet.{w} K) ha).trans (D.eHomWhiskerLeft_cycleHom K hf)
  have e₂ : H.map b = (normalizedFamiliesFunctor k).map (D.cyclePostcomp K hg) :=
    (congrArg (eHomWhiskerLeft SSet.{w} K) hb).trans (D.eHomWhiskerLeft_cycleHom K hg)
  have e₃ : H.map c = (normalizedFamiliesFunctor k).map (D.cyclePostcomp K hf') :=
    (congrArg (eHomWhiskerLeft SSet.{w} K) hc).trans (D.eHomWhiskerLeft_cycleHom K hf')
  have e₄ : H.map d = (normalizedFamiliesFunctor k).map (D.cyclePostcomp K hg') :=
    (congrArg (eHomWhiskerLeft SSet.{w} K) hd).trans (D.eHomWhiskerLeft_cycleHom K hg')
  have h' : IsPullback (H.map a) (H.map b) (H.map c) (H.map d) :=
    isPullback_congr h e₁ e₂ e₃ e₄
  have hfib' : Fibration (H.map c) :=
    e₃.symm ▸ fibration_normalizedFamiliesFunctor_map _ (hfib K)
  exact isLimitDiagram_strictKanCone_square_of_homotopyPullback H _ a b c d hfib'
    h'.isoPullback.hom (CartesianSectionComparison.hasSimplicialHomotopyInverse_iso_hom _)
    h'.isoPullback_hom_fst h'.isoPullback_hom_snd

end HigherAlgebra.DGCategory
