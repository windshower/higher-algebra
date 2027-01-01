module

public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.Pushforward
public import HigherAlgebra.MarkedSimplicialSet.PatternBaseChange
public import HigherAlgebra.ModelCategory.QuillenFibrantTest
import HigherAlgebra.MarkedSimplicialSet.Cofibrations

/-!
# Cofibrations, trivial fibrations, and Quillen reduction for correspondence pullback-pushforward

For maps of marked simplicial sets `π : K ⟶ C` and `π' : K ⟶ C'`, the composite functor
`F = toOver C ⋙ Over.pullback π ⋙ Over.map π' ⋙ fromOver C'` admits the right adjoint
`G = toOver C' ⋙ Over.pullback π' ⋙ markedPushforward π ⋙ fromOver C`.

`F` preserves underlying monomorphisms (cofibrations) and trivial fibrations (maps with the RLP
against underlying monomorphisms), so by `isQuillenAdjunction_of_fibrant_pullback`, `F ⊣ G` is a
Quillen adjunction whenever `G` preserves fibrant objects.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen

noncomputable section

/-- A map of marked simplicial sets has the RLP against all maps with monomorphic underlying
simplicial map if and only if its underlying simplicial map is a trivial Kan fibration and it
reflects marked edges. -/
theorem rlp_markedMonos_iff {X Y : MarkedSSet.{u}} (p : X ⟶ Y) :
    ((MorphismProperty.monomorphisms SSet.{u}).inverseImage MarkedSSet.forget).rlp p ↔
      HigherToposTheory.trivialKanFibrations p.hom ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj, e ≫ p.hom ∈ Y.marked → e ∈ X.marked := by
  constructor
  · intro hp
    constructor
    · rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms]
      intro A B i hi
      have hlift : HasLiftingProperty (MarkedSSet.flat.map i) p := hp _ hi
      refine ⟨fun {f g} sq ↦ ?_⟩
      have sq' : CommSq ((MarkedSSet.flatAdjunction.homEquiv A X).symm f)
          (MarkedSSet.flat.map i) p ((MarkedSSet.flatAdjunction.homEquiv B Y).symm g) :=
        ⟨MarkedSSet.hom_ext sq.w⟩
      refine ⟨⟨⟨sq'.lift.hom, congrArg MarkedSSet.Hom.hom sq'.fac_left,
        congrArg MarkedSSet.Hom.hom sq'.fac_right⟩⟩⟩
    · intro e he
      have hmono : Mono (MarkedSSet.flatToSharp.app (Δ[1] : SSet.{u})).hom :=
        inferInstanceAs (Mono (𝟙 (Δ[1] : SSet.{u})))
      have hlift : HasLiftingProperty (MarkedSSet.flatToSharp.app (Δ[1] : SSet.{u})) p :=
        hp _ hmono
      let top : MarkedSSet.flat.obj Δ[1] ⟶ X :=
        (MarkedSSet.flatAdjunction.homEquiv Δ[1] X).symm e
      let bot : MarkedSSet.sharp.obj Δ[1] ⟶ Y :=
        ⟨e ≫ p.hom, fun {k} _ ↦ by
          rcases endomorphism_stdSimplex_one k with rfl | ⟨v, rfl⟩
          · rw [Category.id_comp]; exact he
          · rw [SSet.const_comp]; exact Y.const_mem _⟩
      have sq : CommSq top (MarkedSSet.flatToSharp.app Δ[1]) p bot :=
        ⟨MarkedSSet.hom_ext (Category.id_comp _).symm⟩
      have hl : sq.lift.hom = e :=
        (Category.id_comp sq.lift.hom).symm.trans (congrArg MarkedSSet.Hom.hom sq.fac_left)
      have hmem : (𝟙 (Δ[1] : SSet.{u})) ≫ sq.lift.hom ∈ X.marked :=
        sq.lift.map_mem trivial
      rwa [Category.id_comp, hl] at hmem
  · rintro ⟨htk, hrefl⟩ A B i hi
    rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at htk
    have hlift : HasLiftingProperty i.hom p.hom := htk i.hom hi
    refine ⟨fun {f g} sq ↦ ?_⟩
    have sq' : CommSq f.hom i.hom p.hom g.hom := ⟨congrArg MarkedSSet.Hom.hom sq.w⟩
    let l : B ⟶ X := ⟨sq'.lift, fun {e} he ↦ hrefl _ (by
      rw [Category.assoc, sq'.fac_right]
      exact g.map_mem he)⟩
    exact ⟨⟨⟨l, MarkedSSet.hom_ext sq'.fac_left, MarkedSSet.hom_ext sq'.fac_right⟩⟩⟩

/-- Pullback square relating `(Over.pullback π).map f` to `f.left`. -/
private theorem isPullback_overPullback_map {K C : MarkedSSet.{u}} (π : K ⟶ C)
    {X Y : Over C} (f : X ⟶ Y) :
    IsPullback ((Over.pullback π).map f).left (pullback.fst X.hom π)
      (pullback.fst Y.hom π) f.left := by
  have h1 : IsPullback (((Over.pullback π).map f).left ≫ pullback.snd Y.hom π)
      (pullback.fst X.hom π) π (f.left ≫ Y.hom) := by
    have htop : ((Over.pullback π).map f).left ≫ pullback.snd Y.hom π = pullback.snd X.hom π := by
      simp [Over.pullback_map_left]
    rw [htop, Over.w f]
    exact (IsPullback.of_hasPullback X.hom π).flip
  have h2 : IsPullback (pullback.snd Y.hom π) (pullback.fst Y.hom π) π Y.hom :=
    (IsPullback.of_hasPullback Y.hom π).flip
  exact IsPullback.of_right h1 (by simp [Over.pullback_map_left]) h2

/-- Pullback in `MarkedSSet` preserves maps having the RLP against underlying monomorphisms. -/
theorem rlp_markedMonos_overPullback {K C : MarkedSSet.{u}} (π : K ⟶ C)
    {X Y : Over C} (p : X ⟶ Y)
    (hp : ((MorphismProperty.monomorphisms SSet.{u}).inverseImage MarkedSSet.forget).rlp p.left) :
    ((MorphismProperty.monomorphisms SSet.{u}).inverseImage MarkedSSet.forget).rlp
      ((Over.pullback π).map p).left := by
  rw [rlp_markedMonos_iff] at hp ⊢
  obtain ⟨htk, hrefl⟩ := hp
  have hsq := isPullback_overPullback_map π p
  have hsq₀ := hsq.map MarkedSSet.forget
  constructor
  · rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at htk ⊢
    exact (MorphismProperty.monomorphisms SSet.{u}).rlp.of_isPullback hsq₀.flip htk
  · intro e he
    change e ∈ (pullback X.hom π).marked
    change e ≫ ((Over.pullback π).map p).left.hom ∈ (pullback Y.hom π).marked at he
    rw [MarkedSSet.mem_marked_iff_of_isPullback (IsPullback.of_hasPullback X.hom π)]
    rw [MarkedSSet.mem_marked_iff_of_isPullback (IsPullback.of_hasPullback Y.hom π)] at he
    refine ⟨hrefl _ ?_, ?_⟩
    · have hfst : (e ≫ ((Over.pullback π).map p).left.hom) ≫ (pullback.fst Y.hom π).hom =
          (e ≫ (pullback.fst X.hom π).hom) ≫ p.left.hom := by
        rw [Category.assoc, Category.assoc]
        exact congrArg (e ≫ ·) (congrArg MarkedSSet.Hom.hom hsq.w)
      rw [← hfst]
      exact he.1
    · have hsnd : (e ≫ ((Over.pullback π).map p).left.hom) ≫ (pullback.snd Y.hom π).hom =
          e ≫ (pullback.snd X.hom π).hom := by
        rw [Category.assoc]
        refine congrArg (e ≫ ·) ?_
        have h : ((Over.pullback π).map p).left ≫ pullback.snd Y.hom π = pullback.snd X.hom π := by
          simp [Over.pullback_map_left]
        exact congrArg MarkedSSet.Hom.hom h
      rw [← hsnd]
      exact he.2

/-- Pullback in `MarkedSSet` preserves underlying monomorphisms. -/
theorem mono_overPullback {K C : MarkedSSet.{u}} (π : K ⟶ C)
    {X Y : Over C} (i : X ⟶ Y) (hi : Mono i.left.hom) :
    Mono ((Over.pullback π).map i).left.hom :=
  (MorphismProperty.monomorphisms SSet.{u}).of_isPullback
    ((isPullback_overPullback_map π i).map MarkedSSet.forget).flip hi

def markedOverEquiv (B : MarkedSSet.{u}) : MarkedOver B.marked ≌ Over B :=
  CategoryTheory.Equivalence.mk (toOver B) (fromOver B) (Iso.refl _) (Iso.refl _)

/-- The correspondence pullback-pushforward functor `X ↦ π'_!(π^* X)` on marked slices. -/
def correspondenceLeftFunctor {C C' K : MarkedSSet.{u}} (π : K ⟶ C) (π' : K ⟶ C') :
    MarkedOver C.marked ⥤ MarkedOver C'.marked :=
  toOver C ⋙ Over.pullback π ⋙ Over.map π' ⋙ fromOver C'

/-- The right adjoint `Z ↦ π_*(π'^* Z)` to `correspondenceLeftFunctor`. -/
def correspondenceRightFunctor {C C' K : MarkedSSet.{u}} (π : K ⟶ C) (π' : K ⟶ C') :
    MarkedOver C'.marked ⥤ MarkedOver C.marked :=
  toOver C' ⋙ Over.pullback π' ⋙ markedPushforward π ⋙ fromOver C

/-- The adjunction `correspondenceLeftFunctor π π' ⊣ correspondenceRightFunctor π π'`. -/
def correspondenceAdjunction {C C' K : MarkedSSet.{u}} (π : K ⟶ C) (π' : K ⟶ C') :
    correspondenceLeftFunctor π π' ⊣ correspondenceRightFunctor π π' :=
  let adj₁ := (markedOverEquiv C).toAdjunction
  let adj₂ := markedPullbackPushforwardAdj π
  let adj₃ := Over.mapPullbackAdj π'
  let adj₄ := (markedOverEquiv C').symm.toAdjunction
  ((adj₁.comp adj₂).comp adj₃).comp adj₄

private theorem trivialFibrations_markedOver_iff (B : MarkedSSet.{u})
    [ModelCategory (MarkedOver B.marked)]
    (h : ∀ ⦃X Y : MarkedOver B.marked⦄ (i : X ⟶ Y), Cofibration i ↔ Mono i.hom.left.hom)
    {X Y : MarkedOver B.marked} (g : X ⟶ Y) :
    trivialFibrations (MarkedOver B.marked) g ↔
      ((MorphismProperty.monomorphisms SSet.{u}).inverseImage MarkedSSet.forget).rlp
        g.hom.left := by
  let M := (MorphismProperty.monomorphisms SSet.{u}).inverseImage MarkedSSet.forget
  have eq : HomotopicalAlgebra.cofibrations (MarkedOver B.marked) =
      M.inverseImage (forgetBase B.marked) := by
    ext A D i
    exact (cofibration_iff i).symm.trans (h i)
  rw [← cofibrations_rlp, eq]
  exact rlp_inverseImage_forgetBase_iff M g

/-- Quillen criterion for correspondence pullback-pushforward: since `F` preserves cofibrations
and trivial fibrations, `correspondenceAdjunction π π'` is a Quillen adjunction as soon as the
right adjoint preserves fibrant objects. -/
theorem isQuillenAdjunction_correspondence_of_fibrant {C C' K : MarkedSSet.{u}}
    (π : K ⟶ C) (π' : K ⟶ C')
    [ModelCategory (MarkedOver C.marked)] [ModelCategory (MarkedOver C'.marked)]
    (hc : ∀ ⦃X Y : MarkedOver C.marked⦄ (i : X ⟶ Y), Cofibration i ↔ Mono i.hom.left.hom)
    (hc' : ∀ ⦃X Y : MarkedOver C'.marked⦄ (i : X ⟶ Y), Cofibration i ↔ Mono i.hom.left.hom)
    (hf : ∀ Z : MarkedOver C'.marked, IsFibrant Z →
      IsFibrant ((correspondenceRightFunctor π π').obj Z)) :
    IsQuillenAdjunction (correspondenceAdjunction π π') := by
  refine isQuillenAdjunction_of_fibrant_pullback (correspondenceAdjunction π π') ?_ ?_ hf
  · intro X Y i hi
    have hmono : Mono i.hom.left.hom := (hc i).mp ((cofibration_iff i).mpr hi)
    have hpb : Mono ((Over.pullback π).map ((toOver C).map i)).left.hom :=
      mono_overPullback π ((toOver C).map i) hmono
    exact (cofibration_iff _).mp ((hc' _).mpr hpb)
  · intro X Y g hg
    have hrlp := (trivialFibrations_markedOver_iff C hc g).mp hg
    have hpb := rlp_markedMonos_overPullback π ((toOver C).map g) hrlp
    exact ((mem_trivialFibrations_iff _).mp
      ((trivialFibrations_markedOver_iff C' hc' _).mpr hpb)).2

end

end HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
