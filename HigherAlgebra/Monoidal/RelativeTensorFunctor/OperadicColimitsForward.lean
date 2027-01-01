module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.Defs
public import HigherAlgebra.Monoidal.RelativeTensorFunctor.RelativeColimits
import all HigherAlgebra.Monoidal.RelativeTensorFunctor.RelativeColimits
public import HigherAlgebra.Operad.StrictConcatenation
import all HigherAlgebra.Operad.StrictConcatenation
public import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.RelativeUndercategories
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.AdjointFunctorCategories.InitialRowPrism
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.SimplicialJoin

/-!
# Forward direction: relative colimits imply operadic colimits

Identifies `activeSubcomplex` with `StrictConcatenation.actSub`, establishes the pullback and
inner-fibration properties of `activeSubcomplex`, builds `exists_isAddRightFunctor`, and proves
`isOperadicColimit_of_isRelativeColimitDiagram`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalClosed
open SSet.HomotopyCategory (homMk)
open HigherAlgebra.Operad (IsInfinityOperad)
open HigherAlgebra.Operad
open HigherAlgebra.FinitePointed (ρ)
open HigherAlgebra.Quasicategory
open HigherToposTheory hiding simplicialJoin simplicialJoinBifunctor
  simplicialJoinInl simplicialJoinInr
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinBifunctor
  simplicialJoinInl simplicialJoinInr)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

private theorem uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv' {A B : SSet.{u}} (g : A ⟶ B) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B g)) = fst A (Δ[0] : SSet.{u}) ≫ g := by
  have h1 : fst A (Δ[0] : SSet.{u}) ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) =
      𝟙 (A ⊗ (Δ[0] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h2 : lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
      uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B g)) = g := by
    change lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
      HigherToposTheory.functorSimplicialSetSimplexEquiv A B ⦋0⦌
        ((HigherToposTheory.functorSimplicialSetVertexEquiv A B).symm g) = g
    rw [← HigherToposTheory.functorSimplicialSetVertexEquiv_apply]
    exact Equiv.apply_symm_apply (HigherToposTheory.functorSimplicialSetVertexEquiv A B) g
  calc uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B g))
      = (fst A (Δ[0] : SSet.{u}) ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)) ≫
          uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B g)) := by
        rw [h1, Category.id_comp]
    _ = fst A (Δ[0] : SSet.{u}) ≫ g := by rw [Category.assoc, h2]

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

theorem activeSubcomplex_eq_actSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
    activeSubcomplex p = StrictConcatenation.actSub p := by
  ext n s
  change (∀ θ : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      p.app (op ⦋1⦌) (X.map θ.op s) = ComposableArrows.mk₁ f ∧ isActive f) ↔
    (∀ θ : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      SSet.yonedaEquiv.symm (X.map θ.op s) ≫ p = nerveEdge f ∧ f.toFun ⁻¹' {none} = {none})
  refine forall_congr' fun θ ↦ exists_congr fun M ↦ exists_congr fun N ↦ exists_congr fun f ↦ ?_
  rw [isActive_iff_preimage]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro h; apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, HigherToposTheory.yonedaEquiv_nerveEdge]; exact h
  · intro h; have := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, HigherToposTheory.yonedaEquiv_nerveEdge] at this

theorem activeMap_ι {X Y : SSet.{u}} {pX : X ⟶ FinitePointed.nerve.{u}}
    {pY : Y ⟶ FinitePointed.nerve.{u}} (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    activeMap f hf ≫ (activeSubcomplex pY).ι = (activeSubcomplex pX).ι ≫ f := rfl

omit [O.Quasicategory] [C.Quasicategory] in
theorem isPullback_activeSubcomplex (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) :
    IsPullback (activeSubcomplex (q ≫ r)).ι (activeMap q rfl) q (activeSubcomplex r).ι := by
  have hpre : activeSubcomplex (q ≫ r) = (activeSubcomplex r).preimage q := by
    ext n s; refine forall_congr' fun θ ↦ exists_congr fun M ↦ exists_congr fun N ↦
      exists_congr fun f ↦ and_congr_left fun _ ↦ ?_
    have hn := ConcreteCategory.congr_hom (q.naturality θ.op) s
    simp only [types_comp_apply] at hn
    change r.app (op ⦋1⦌) (q.app (op ⦋1⦌) (C.map θ.op s)) = _ ↔
      r.app (op ⦋1⦌) (O.map θ.op (q.app n s)) = _
    rw [hn]
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk _ _ (activeMap_ι q rfl).symm) fun s ↦ ?_)
  have hr : Subcomplex.range s.fst ≤ activeSubcomplex (q ≫ r) := by
    rw [hpre]; rintro n _ ⟨x, rfl⟩
    have hc := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) x
    simp only [NatTrans.comp_app, types_comp_apply] at hc
    change q.app n (s.fst.app n x) ∈ (activeSubcomplex r).obj n
    rw [hc]; exact (s.snd.app n x).2
  refine ⟨Subcomplex.lift s.fst hr, Subcomplex.lift_ι s.fst hr,
    (cancel_mono (activeSubcomplex r).ι).1 (by
      change Subcomplex.lift s.fst hr ≫ activeMap q rfl ≫ (activeSubcomplex r).ι =
        s.snd ≫ (activeSubcomplex r).ι
      rw [activeMap_ι, ← Category.assoc, Subcomplex.lift_ι, s.condition]),
    fun {m} hm1 _ ↦ (cancel_mono (activeSubcomplex (q ≫ r)).ι).1 (hm1.trans (Subcomplex.lift_ι _ _).symm)⟩

theorem innerFibration_activeSubcomplex {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
    InnerFibration (activeSubcomplex p).ι := by
  let W : MorphismProperty FinitePointed.{u} := fun _ _ f ↦ f.toFun ⁻¹' {none} = {none}
  let : W.IsMultiplicative :=
    { id_mem := fun _ ↦ rfl
      comp_mem := fun _ _ hf hg ↦ FinitePointed.active_comp _ _ _ _ _ hf hg }
  let F := wideSubcategoryInclusion W
  let iN : nerve (WideSubcategory W) ⟶ FinitePointed.nerve.{u} := nerveMap F
  let : Mono iN := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [CategoryTheory.mono_iff_injective]
    intro a b h
    have hObj (i : Fin (n.unop.len + 1)) : a.obj i = b.obj i := by
      have hi : (a.obj i).obj = (b.obj i).obj :=
        congrArg (fun c : ComposableArrows FinitePointed.{u} n.unop.len ↦ c.obj i) h
      cases h1 : a.obj i; cases h2 : b.obj i
      rw [h1, h2] at hi; exact congrArg WideSubcategory.mk hi
    refine CategoryTheory.Functor.ext hObj fun i j f ↦ ?_
    apply WideSubcategory.hom_ext W
    have hEq {x y : WideSubcategory W} (e : x = y) :
        (eqToHom e).hom = eqToHom (congrArg WideSubcategory.obj e) := by subst e; rfl
    change (a.map f).hom = (eqToHom (hObj i)).hom ≫ (b.map f).hom ≫ (eqToHom (hObj j).symm).hom
    rw [hEq, hEq]
    exact CategoryTheory.Functor.congr_hom h f
  let R := Subcomplex.range iN
  have hpre : activeSubcomplex p = R.preimage p := by
    rw [activeSubcomplex_eq_actSub]
    ext n s
    change (∀ α : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        SSet.yonedaEquiv.symm (X.map α.op s) ≫ p = nerveEdge f ∧ W f) ↔ p.app n s ∈ R.obj n
    constructor
    · intro h
      have hall {a b : Fin (n.unop.len + 1)} (f : a ⟶ b) : W ((p.app n s).map f) := by
        let α : ⦋1⦌ ⟶ n.unop := SimplexCategory.Hom.mk ⟨![a, b], fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all [leOfHom f]⟩
        obtain ⟨M, N, g, hg, hW⟩ := h α
        have hcomp : SSet.yonedaEquiv.symm (X.map α.op s) ≫ p =
            SSet.yonedaEquiv.symm (p.app (op ⦋1⦌) (X.map α.op s)) :=
          SSet.yonedaEquiv_symm_comp _ _
        rw [hcomp] at hg
        have heq := congrArg SSet.yonedaEquiv hg
        rw [Equiv.apply_symm_apply, HigherToposTheory.yonedaEquiv_nerveEdge] at heq
        have heq' : FinitePointed.nerve.map α.op (p.app n s) = ComposableArrows.mk₁ g :=
          (ConcreteCategory.congr_hom (p.naturality α.op) s).symm.trans heq
        have hArr := congrArg ComposableArrows.arrowEquiv heq'
        exact Eq.mpr (congrArg (fun A : Arrow FinitePointed.{u} ↦ W A.hom) hArr) hW
      refine ⟨{ obj a := ⟨(p.app n s).obj a⟩
                map f := ⟨(p.app n s).map f, hall f⟩
                map_id a := WideSubcategory.hom_ext W ((p.app n s).map_id a)
                map_comp f g := WideSubcategory.hom_ext W ((p.app n s).map_comp f g) }, ?_⟩
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ ?_
      change ((p.app n s).map f) = eqToHom rfl ≫ ((p.app n s).map f) ≫ eqToHom rfl
      simp
    · rintro ⟨v, hv⟩ α
      obtain ⟨M, N, f, hf⟩ := ComposableArrows.mk₁_surjective ((nerve (WideSubcategory W)).map α.op v)
      refine ⟨M.obj, N.obj, F.map f, ?_, f.property⟩
      rw [SSet.yonedaEquiv_symm_comp]
      have hnat := ConcreteCategory.congr_hom (p.naturality α.op) s
      simp only [types_comp_apply] at hnat
      have hnat_iN := ConcreteCategory.congr_hom (iN.naturality α.op) v
      simp only [types_comp_apply] at hnat_iN
      change SSet.yonedaEquiv.symm (p.app (op ⦋1⦌) (X.map α.op s)) = _
      rw [hnat, ← hv, ← hnat_iN, hf]
      apply SSet.yonedaEquiv.injective
      dsimp only [nerveEdge]
      rw [Equiv.apply_symm_apply]
      change (iN.app (op ⦋1⦌)) (ComposableArrows.mk₁ f) =
        SSet.yonedaEquiv (X := FinitePointed.nerve) (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (F.map f)))
      have h1 : (iN.app (op ⦋1⦌)) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ (F.map f) :=
        ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ by
          have hi0 : i = 0 := by dsimp at hi; omega
          subst hi0; simp only [ComposableArrows.map', ComposableArrows.mk₁]; rfl)
      exact h1.trans (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := FinitePointed.nerve))
        (ComposableArrows.mk₁ (F.map f))).symm
  rw [hpre]
  let e := asIso (Subcomplex.toRange iN)
  have hR : SSet.innerFibrations R.ι :=
    (SSet.innerFibrations.arrow_mk_iso_iff
      (Arrow.isoMk e (Iso.refl _) (by
        change Subcomplex.toRange iN ≫ R.ι = iN ≫ 𝟙 _; rw [Category.comp_id, Subcomplex.toRange_ι]) :
        Arrow.mk iN ≅ Arrow.mk R.ι)).1 ((SSet.innerFibration_iff _).1 (innerFibration_nerveMap F))
  have hpbR : IsPullback (R.preimage p).ι
      (Subcomplex.lift ((R.preimage p).ι ≫ p) (by rintro n _ ⟨x, rfl⟩; exact x.2)) p R.ι := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (R.preimage p).ι
        (Subcomplex.lift ((R.preimage p).ι ≫ p) (by rintro n _ ⟨x, rfl⟩; exact x.2))
        (Subcomplex.lift_ι _ _).symm) fun s ↦ ?_)
    have hr : Subcomplex.range s.fst ≤ R.preimage p := by
      rintro n _ ⟨x, rfl⟩
      have hc := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) x
      simp only [NatTrans.comp_app, types_comp_apply] at hc
      change p.app n (s.fst.app n x) ∈ R.obj n
      rw [hc]; exact (s.snd.app n x).2
    refine ⟨Subcomplex.lift s.fst hr, Subcomplex.lift_ι s.fst hr,
      (cancel_mono R.ι).1 (by
        change Subcomplex.lift s.fst hr ≫
            Subcomplex.lift ((R.preimage p).ι ≫ p) (by rintro n _ ⟨x, rfl⟩; exact x.2) ≫ R.ι =
          s.snd ≫ R.ι
        erw [Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι]; exact s.condition),
      fun {m} hm1 _ ↦ (cancel_mono (R.preimage p).ι).1 (hm1.trans (Subcomplex.lift_ι _ _).symm)⟩
  exact (SSet.innerFibration_iff _).2 (SSet.innerFibrations.of_isPullback hpbR.flip hR)

private theorem simplicialUndercategoryChange_congr {K K' X Y : SSet.{u}}
    (d : K ⟶ X) {d' : K' ⟶ Y} {f₁ f₂ : K' ⟶ K} {g₁ g₂ : X ⟶ Y}
    (hf : f₁ = f₂) (hg : g₁ = g₂)
    (h₁ : f₁ ≫ d ≫ g₁ = d') (h₂ : f₂ ≫ d ≫ g₂ = d') :
    simplicialUndercategoryChange d f₁ g₁ h₁ = simplicialUndercategoryChange d f₂ g₂ h₂ := by
  subst hf hg; rfl

omit [O.Quasicategory] [C.Quasicategory] in
/-- If `p ≫ ι` is an ordinary `q`-colimit diagram in `C`, then `p` is a weak operadic `q`-colimit. -/
theorem isWeakOperadicColimit_of_isRelativeColimitDiagram {K : SSet.{u}}
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}))
    (hp : IsRelativeColimitDiagram q (p ≫ (activeSubcomplex (q ≫ r)).ι)) :
    isWeakOperadicColimit r q p := by
  let qAct := activeMap (pX := q ≫ r) (pY := r) q rfl
  let i := simplicialJoinInl K (Δ[0] : SSet.{u})
  let iC := (activeSubcomplex (q ≫ r)).ι
  let iO := (activeSubcomplex r).ι
  let ψAct := simplicialUndercategoryRelativeComparison i p qAct
  let ψ := simplicialUndercategoryRelativeComparison i (p ≫ iC) q
  let top : simplicialUndercategory p ⟶ simplicialUndercategory (p ≫ iC) :=
    simplicialUndercategoryChange p (𝟙 _) iC (Category.id_comp _)
  let bot : relativeSimplicialUndercategory i p qAct ⟶ relativeSimplicialUndercategory i (p ≫ iC) q :=
    pullback.map _ _ _ _
      (simplicialUndercategoryChange (i ≫ p) (𝟙 K) iC (by simp))
      (simplicialUndercategoryChange (p ≫ qAct) (𝟙 _) iO
        (by rw [Category.id_comp, Category.assoc, activeMap_ι, ← Category.assoc]))
      (simplicialUndercategoryChange (i ≫ p ≫ qAct) (𝟙 K) iO
        (by simp only [Category.id_comp, Category.assoc, iC, iO, qAct, activeMap_ι]))
      (by
        rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
        exact simplicialUndercategoryChange_congr (i ≫ p) rfl (activeMap_ι q rfl).symm _ _)
      (by
        rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
        exact simplicialUndercategoryChange_congr (p ≫ qAct) (by simp) (by simp) _ _)
  have hsq : top ≫ ψ = ψAct ≫ bot := by
    apply pullback.hom_ext
    · simp only [Category.assoc, ψ, ψAct, top, bot, pullback.map, pullback.lift_fst,
        simplicialUndercategoryRelativeComparison_fst, simplicialUndercategoryRelativeComparison_fst_assoc,
        simplicialUndercategoryChange_comp]
      exact simplicialUndercategoryChange_congr p (by simp) (by simp) _ _
    · simp only [Category.assoc, ψ, ψAct, top, bot, pullback.map, pullback.lift_snd,
        simplicialUndercategoryRelativeComparison_snd, simplicialUndercategoryRelativeComparison_snd_assoc,
        simplicialUndercategoryChange_comp]
      exact simplicialUndercategoryChange_congr p (by simp) (activeMap_ι q rfl).symm _ _
  have hpb : IsPullback top ψAct ψ bot := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hsq) fun s ↦ ?_)
    let fCone := (simplicialUndercategoryHomEquiv (p ≫ iC) s.pt s.fst).val
    let gCone := (simplicialUndercategoryHomEquiv (p ≫ qAct) s.pt (s.snd ≫ pullback.snd _ _)).val
    have hfg : fCone ≫ q = gCone ≫ iO := by
      have h1 : s.fst ≫
          (simplicialUndercategoryChange (p ≫ iC) (𝟙 _) q (Category.id_comp _) :
            simplicialUndercategory (p ≫ iC) ⟶ simplicialUndercategory ((p ≫ iC) ≫ q)) =
          (s.snd ≫ pullback.snd _ _) ≫
            (simplicialUndercategoryChange (p ≫ qAct) (𝟙 _) iO
              (by rw [Category.id_comp, Category.assoc, activeMap_ι, ← Category.assoc]) :
              simplicialUndercategory (p ≫ qAct) ⟶ simplicialUndercategory ((p ≫ iC) ≫ q)) := by
        simpa only [Category.assoc, ψ, bot, pullback.map, pullback.lift_snd,
          simplicialUndercategoryRelativeComparison_snd] using
          congrArg (· ≫ pullback.snd _ _) s.condition
      have h2 := congrArg (fun m ↦ (simplicialUndercategoryHomEquiv ((p ≫ iC) ≫ q) s.pt m).val) h1
      rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change] at h2
      have hmap : HigherToposTheory.simplicialJoinBifunctor.map
          (𝟙 (simplicialJoin K (Δ[0] : SSet.{u})) ×ₘ 𝟙 s.pt) = 𝟙 _ :=
        HigherToposTheory.simplicialJoinBifunctor.map_id (simplicialJoin K (Δ[0] : SSet.{u}), s.pt)
      simpa only [hmap, Category.id_comp, fCone, gCone] using h2
    let pbAct := isPullback_activeSubcomplex r q
    let fAct := pbAct.lift fCone gCone hfg
    have hfAct_inl : simplicialJoinInl _ _ ≫ fAct = p := by
      apply (cancel_mono iC).1
      dsimp only [fAct, iC]
      erw [Category.assoc, pbAct.lift_fst]
      exact (simplicialUndercategoryHomEquiv (p ≫ iC) s.pt s.fst).property
    let l : s.pt ⟶ simplicialUndercategory p :=
      (simplicialUndercategoryHomEquiv p s.pt).symm ⟨fAct, hfAct_inl⟩
    refine ⟨l, ?_, ?_, fun {m} hm1 _ ↦ ?_⟩
    · apply (simplicialUndercategoryHomEquiv (p ≫ iC) s.pt).injective; apply Subtype.ext
      dsimp only [PullbackCone.mk_fst, top, l]
      rw [simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply]
      have hmap : HigherToposTheory.simplicialJoinBifunctor.map
          (𝟙 (simplicialJoin K (Δ[0] : SSet.{u})) ×ₘ 𝟙 s.pt) = 𝟙 _ :=
        HigherToposTheory.simplicialJoinBifunctor.map_id (simplicialJoin K (Δ[0] : SSet.{u}), s.pt)
      dsimp only [fAct, iC]; rw [hmap, Category.id_comp]; exact pbAct.lift_fst _ _ _
    · apply pullback.hom_ext
      · apply (simplicialUndercategoryHomEquiv (i ≫ p) s.pt).injective; apply Subtype.ext
        apply (cancel_mono iC).1
        have h1 : s.fst ≫
            (simplicialUndercategoryChange (p ≫ iC) i (𝟙 C) (by simp) :
              simplicialUndercategory (p ≫ iC) ⟶ simplicialUndercategory (i ≫ p ≫ iC)) =
            (s.snd ≫ pullback.fst _ _) ≫
              (simplicialUndercategoryChange (i ≫ p) (𝟙 K) iC (by simp) :
                simplicialUndercategory (i ≫ p) ⟶ simplicialUndercategory (i ≫ p ≫ iC)) := by
          simpa only [Category.assoc, ψ, bot, pullback.map, pullback.lift_fst,
            simplicialUndercategoryRelativeComparison_fst] using
            congrArg (· ≫ pullback.fst _ _) s.condition
        have h2 := congrArg (fun m ↦ (simplicialUndercategoryHomEquiv (i ≫ p ≫ iC) s.pt m).val) h1
        rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change] at h2
        dsimp only [PullbackCone.mk_snd, l]
        simp only [ψAct, Category.assoc, simplicialUndercategoryRelativeComparison_fst,
          simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply]
        dsimp only [fAct, iC]
        erw [pbAct.lift_fst]
        have hmap : HigherToposTheory.simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 s.pt) = 𝟙 _ :=
          HigherToposTheory.simplicialJoinBifunctor.map_id (K, s.pt)
        simpa only [hmap, Category.id_comp, Category.comp_id] using h2
      · apply (simplicialUndercategoryHomEquiv (p ≫ qAct) s.pt).injective; apply Subtype.ext
        dsimp only [PullbackCone.mk_snd, l]
        simp only [ψAct, Category.assoc, simplicialUndercategoryRelativeComparison_snd,
          simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply]
        have hmap : HigherToposTheory.simplicialJoinBifunctor.map
            (𝟙 (simplicialJoin K (Δ[0] : SSet.{u})) ×ₘ 𝟙 s.pt) = 𝟙 _ :=
          HigherToposTheory.simplicialJoinBifunctor.map_id (simplicialJoin K (Δ[0] : SSet.{u}), s.pt)
        dsimp only [fAct]; rw [hmap, Category.id_comp]; exact pbAct.lift_snd _ _ _
    · apply (simplicialUndercategoryHomEquiv p s.pt).injective; apply Subtype.ext
      apply (cancel_mono iC).1
      have hm1' := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (p ≫ iC) s.pt z).val) hm1
      dsimp only [PullbackCone.mk_fst, top] at hm1'
      rw [simplicialUndercategoryHomEquiv_change] at hm1'
      have hmap : HigherToposTheory.simplicialJoinBifunctor.map
          (𝟙 (simplicialJoin K (Δ[0] : SSet.{u})) ×ₘ 𝟙 s.pt) = 𝟙 _ :=
        HigherToposTheory.simplicialJoinBifunctor.map_id (simplicialJoin K (Δ[0] : SSet.{u}), s.pt)
      rw [hmap, Category.id_comp] at hm1'
      dsimp only [l, fAct, iC]; rw [Equiv.apply_symm_apply]; erw [pbAct.lift_fst]; exact hm1'
  have hψAct : trivialKanFibrations ψAct := trivialKanFibrations.of_isPullback hpb hp
  exact trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback ψAct _) hψAct

private theorem finSigmaFinEquiv_fin2_zero {f : Fin 2 → ℕ} (x : Fin (f 0)) :
    (finSigmaFinEquiv (⟨0, x⟩ : Σ i : Fin 2, Fin (f i))).val = x.val := by
  rw [finSigmaFinEquiv]
  simp only [Trans.trans]
  have hs0 : (finSumFinEquiv (m := 1) (n := 1)).sigmaCongrLeft.symm
      (⟨0, x⟩ : Σ i : Fin 2, Fin (f i)) = ⟨Sum.inl 0, x⟩ :=
    (Equiv.symm_apply_eq _).2 rfl
  erw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, hs0]
  rw [finCongr_apply, Fin.val_cast]
  dsimp only [Equiv.sumSigmaDistrib, Equiv.sumCongr, Equiv.uniqueSigma, Equiv.coe_fn_mk, Sum.map_inl]
  erw [finSumFinEquiv_apply_left, Fin.val_castAdd, finSigmaFinEquiv]
  simp only [Trans.trans]
  have hs1 : (finSumFinEquiv (m := 0) (n := 1)).sigmaCongrLeft.symm
      (⟨0, x⟩ : Σ i : Fin 1, Fin (f (finSumFinEquiv (m := 1) (n := 1) (Sum.inl i)))) =
      (⟨Sum.inr 0, x⟩ : Σ a : Fin 0 ⊕ Fin 1,
        Fin (f (finSumFinEquiv (m := 1) (n := 1) (Sum.inl (finSumFinEquiv (m := 0) (n := 1) a))))) := by
    apply (Equiv.symm_apply_eq _).2
    exact Sigma.ext (Fin.ext (by simp)) HEq.rfl
  erw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, hs1]
  rw [finCongr_apply, Fin.val_cast]
  dsimp only [Equiv.sumSigmaDistrib, Equiv.sumCongr, Equiv.uniqueSigma, Equiv.coe_fn_mk, Sum.map_inr]
  erw [finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.sum_univ_zero, zero_add]

private theorem finSigmaFinEquiv_fin2_one {f : Fin 2 → ℕ} (y : Fin (f 1)) :
    (finSigmaFinEquiv (⟨1, y⟩ : Σ i : Fin 2, Fin (f i))).val = f 0 + y.val := by
  rw [finSigmaFinEquiv]
  simp only [Trans.trans]
  have hs1 : (finSumFinEquiv (m := 1) (n := 1)).sigmaCongrLeft.symm
      (⟨1, y⟩ : Σ i : Fin 2, Fin (f i)) = ⟨Sum.inr 0, y⟩ :=
    (Equiv.symm_apply_eq _).2 rfl
  erw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, hs1]
  rw [finCongr_apply, Fin.val_cast]
  dsimp only [Equiv.sumSigmaDistrib, Equiv.sumCongr, Equiv.uniqueSigma, Equiv.coe_fn_mk, Sum.map_inr]
  erw [finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.sum_univ_one]
  rfl

private theorem eqToHom_fin_apply {m n : ℕ} (h : FinitePointed.obj m = FinitePointed.obj n)
    (i : Fin m) :
    (eqToHom h).toFun (some ⟨i⟩) = some ⟨Fin.cast (congrArg FinitePointed.arity h) i⟩ := by
  cases h; rfl

/-- Arithmetic identification of `finSigmaFinEquiv` for `Fin 2`. -/
private theorem finSigmaFinEquiv_fin2_symm {f : Fin 2 → ℕ} (k : Fin (f 0 + f 1)) :
    let e : ∑ i : Fin 2, f i = f 0 + f 1 := Fin.sum_univ_two f
    let p := finSigmaFinEquiv.symm (Fin.cast e.symm k)
    (∀ h : k.val < f 0, p = ⟨0, ⟨k.val, h⟩⟩) ∧
    (∀ h : f 0 ≤ k.val, p = ⟨1, ⟨k.val - f 0, by have := k.isLt; omega⟩⟩) := by
  intro e p
  constructor
  · intro h
    apply finSigmaFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext; exact (finSigmaFinEquiv_fin2_zero (f := f) ⟨k.val, h⟩).symm
  · intro h
    apply finSigmaFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext; change k.val = (finSigmaFinEquiv (⟨1, ⟨k.val - f 0, _⟩⟩ : Σ i : Fin 2, Fin (f i))).val
    rw [finSigmaFinEquiv_fin2_one (f := f) ⟨k.val - f 0, by have := k.isLt; omega⟩]; dsimp; omega

/-- Existence of a right-concatenation endofunctor `G` for any vertex `Y` of an ∞-operad,
obtained by specializing `StrictConcatenation.exists_isConcat` at arity `2`. -/
theorem exists_isAddRightFunctor {X : SSet.{u}} [X.Quasicategory]
    {pX : X ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad pX) (Y : X _⦋0⦌) :
    ∃ G : (activeSubcomplex pX : SSet.{u}) ⟶ (activeSubcomplex pX : SSet.{u}),
      isAddRightFunctor pX Y G := by
  obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective (pX.app (op ⦋0⦌) Y)
  obtain ⟨F, hFbase, hFproj⟩ := StrictConcatenation.exists_isConcat hp 2
  let eAct : (activeSubcomplex pX : SSet.{u}) ≅ (StrictConcatenation.actSub pX : SSet.{u}) :=
    Subcomplex.eqToIso (activeSubcomplex_eq_actSub pX)
  have hYact : Y ∈ (StrictConcatenation.actSub pX).obj (op ⦋0⦌) := by
    intro α
    refine ⟨N, N, 𝟙 N, ?_, rfl⟩
    have hα : α = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by ext i; exact congrArg Fin.val (Fin.eq_zero _)
    subst hα
    apply SSet.yonedaEquiv.injective
    have hnat := ConcreteCategory.congr_hom (pX.naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) Y
    simp only [types_comp_apply] at hnat
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, HigherToposTheory.yonedaEquiv_nerveEdge,
      hnat, hN]
    exact nerve.σ₀_mk₀_eq N
  let Yact : (StrictConcatenation.actSub pX : SSet.{u}) _⦋0⦌ := ⟨Y, hYact⟩
  let ins : (activeSubcomplex pX : SSet.{u}) ⟶ ∏ᶜ (fun _ : Fin 2 ↦ (StrictConcatenation.actSub pX : SSet.{u})) :=
    Pi.lift ![eAct.hom, SSet.const Yact]
  let G : (activeSubcomplex pX : SSet.{u}) ⟶ (activeSubcomplex pX : SSet.{u}) :=
    ins ≫ F ≫ eAct.inv
  obtain ⟨H₀, hH0_0, hH0_1, hH0_p, hH0_coc⟩ := hFproj 0
  obtain ⟨H₁, hH1_0, hH1_1, hH1_p, hH1_coc⟩ := hFproj 1
  have heAct_ι : eAct.inv ≫ (activeSubcomplex pX).ι = (StrictConcatenation.actSub pX).ι := rfl
  have heAct_hom_ι : eAct.hom ≫ (StrictConcatenation.actSub pX).ι = (activeSubcomplex pX).ι := rfl
  let π₁ : SSet.Homotopy (G ≫ (activeSubcomplex pX).ι) (activeSubcomplex pX).ι :=
    { h := (ins ▷ Δ[1]) ≫ H₀
      h₀ := by
        rw [SSet.ι₀_comp_assoc, hH0_0]; rfl
      h₁ := by
        rw [SSet.ι₁_comp_assoc, hH0_1, ← Category.assoc]
        change (ins ≫ Pi.π _ 0) ≫ (StrictConcatenation.actSub pX).ι = _
        rw [Pi.lift_comp_π]; exact heAct_hom_ι
      rel := by ext _ ⟨x, _⟩; exact x.property.elim }
  let π₂ : SSet.Homotopy (G ≫ (activeSubcomplex pX).ι) (SSet.const Y) :=
    { h := (ins ▷ Δ[1]) ≫ H₁
      h₀ := by
        rw [SSet.ι₀_comp_assoc, hH1_0]; rfl
      h₁ := by
        rw [SSet.ι₁_comp_assoc, hH1_1, ← Category.assoc]
        change (ins ≫ Pi.π _ 1) ≫ (StrictConcatenation.actSub pX).ι = _
        rw [Pi.lift_comp_π]; exact SSet.const_comp _ _
      rel := by ext _ ⟨x, _⟩; exact x.property.elim }
  refine ⟨G, N, hN, π₁, π₂, ?_, ?_⟩
  · intro x M hM
    have hsum : ∑ j : Fin 2, (![M, N] j).arity = M.arity + N.arity := Fin.sum_univ_two _
    have hobj : StrictConcatenation.finConcatObj ![M, N] = FinitePointed.obj (M.arity + N.arity) :=
      congrArg FinitePointed.obj hsum
    have harg : (fun j : Fin 2 ↦
        ((Pi.π (fun _ : Fin 2 ↦ FinitePointed.nerve.{u}) j).app (op ⦋0⦌)
          ((Limits.Pi.map fun _ : Fin 2 ↦ (StrictConcatenation.actSub pX).ι ≫ pX).app (op ⦋0⦌)
            (ins.app (op ⦋0⦌) x))).obj 0) = ![M, N] := by
      funext j; fin_cases j
      · have hπ := ConcreteCategory.congr_hom (NatTrans.congr_app
          (show ins ≫ Limits.Pi.map (fun _ : Fin 2 ↦ (StrictConcatenation.actSub pX).ι ≫ pX) ≫
            Pi.π _ 0 = (activeSubcomplex pX).ι ≫ pX by
            rw [Limits.Pi.map_π, ← Category.assoc, Pi.lift_comp_π]; rfl) (op ⦋0⦌)) x
        exact congrArg (fun z : ComposableArrows FinitePointed.{u} 0 ↦ z.obj 0) (hπ.trans hM)
      · have hπ := ConcreteCategory.congr_hom (NatTrans.congr_app
          (show ins ≫ Limits.Pi.map (fun _ : Fin 2 ↦ (StrictConcatenation.actSub pX).ι ≫ pX) ≫
            Pi.π _ 1 = SSet.const Y ≫ pX by
            rw [Limits.Pi.map_π, ← Category.assoc, Pi.lift_comp_π]; simp [SSet.const_comp]; rfl) (op ⦋0⦌)) x
        rw [SSet.const_comp] at hπ
        have hY0 : (SSet.const (pX.app (op ⦋0⦌) Y) :
            (activeSubcomplex pX : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app (op ⦋0⦌) x =
            pX.app (op ⦋0⦌) Y := by
          simp [SSet.const_app]
        rw [hY0] at hπ
        exact congrArg (fun z : ComposableArrows FinitePointed.{u} 0 ↦ z.obj 0) (hπ.trans hN)
    have hG0 : pX.app (op ⦋0⦌) (G.app (op ⦋0⦌) x).1 =
        ComposableArrows.mk₀ (FinitePointed.obj (M.arity + N.arity)) := by
      have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app hFbase (op ⦋0⦌)) (ins.app (op ⦋0⦌) x)
      have hlhs : pX.app (op ⦋0⦌) (G.app (op ⦋0⦌) x).1 =
          ((F ≫ (StrictConcatenation.actSub pX).ι ≫ pX).app (op ⦋0⦌)) (ins.app (op ⦋0⦌) x) := rfl
      rw [hlhs, hcomp]
      apply ComposableArrows.ext₀
      change StrictConcatenation.finConcatObj (fun j : Fin 2 ↦
        ((Pi.π (fun _ : Fin 2 ↦ FinitePointed.nerve.{u}) j).app (op ⦋0⦌)
          ((Limits.Pi.map fun _ : Fin 2 ↦ (StrictConcatenation.actSub pX).ι ≫ pX).app (op ⦋0⦌)
            (ins.app (op ⦋0⦌) x))).obj 0) = FinitePointed.obj (M.arity + N.arity)
      rw [harg]; exact hobj
    refine ⟨hG0, ?_, ?_, ?_, ?_⟩
    · change (lift (SSet.const x) (𝟙 Δ[1]) ≫ (ins ▷ Δ[1]) ≫ H₀) ≫ pX = nerveEdge (finProj₁ M N)
      rw [Category.assoc, Category.assoc, hH0_p, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
        SSet.const_comp, ← Category.assoc, MonoidalCategory.tensorHom_id,
        CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      rw [HigherToposTheory.yonedaEquiv_nerveEdge, SSet.yonedaEquiv_comp]
      have hproj : StrictConcatenation.orderedBlockProjection ![M, N] 0 =
          eqToHom hobj ≫ finProj₁ M N := by
        apply Pointed.Hom.ext; funext a; cases a with
        | none => rfl
        | some k =>
          rcases k with ⟨k⟩
          let k' : Fin (M.arity + N.arity) := Fin.cast hsum k
          have hk : k = Fin.cast hsum.symm k' := by ext; rfl
          rw [hk]
          dsimp only [StrictConcatenation.orderedBlockProjection]
          change (let b := finSigmaFinEquiv.symm (Fin.cast hsum.symm k')
            if h : b.1 = 0 then some (ULift.up (h ▸ b.2 : Fin ((![M, N] 0).arity))) else none) =
            (finProj₁ M N).toFun ((eqToHom hobj).toFun (some ⟨Fin.cast hsum.symm k'⟩))
          rw [eqToHom_fin_apply]; dsimp only [finProj₁]
          have hcast : Fin.cast (congrArg FinitePointed.arity hobj) (Fin.cast hsum.symm k') = k' := by
            ext; rfl
          rw [hcast]; simp only [Option.bind_some]
          by_cases hlt : k'.val < M.arity
          · rw [show finSigmaFinEquiv.symm (Fin.cast hsum.symm k') = ⟨0, ⟨k'.val, hlt⟩⟩ from
              (finSigmaFinEquiv_fin2_symm (f := fun i ↦ (![M, N] i).arity) k').1 hlt]; simp [hlt]
          · rw [show finSigmaFinEquiv.symm (Fin.cast hsum.symm k') =
              ⟨1, ⟨k'.val - M.arity, by have := k'.isLt; change k'.val - M.arity < N.arity; omega⟩⟩ from
              (finSigmaFinEquiv_fin2_symm (f := fun i ↦ (![M, N] i).arity) k').2 (Nat.le_of_not_lt hlt)]
            simp [hlt]
      have hslice := StrictConcatenation.finProjNerve_slice
        ((Limits.Pi.map fun _ : Fin 2 ↦ (StrictConcatenation.actSub pX).ι ≫ pX).app (op ⦋0⦌)
          (ins.app (op ⦋0⦌) x)) 0
      have hslice' := congrArg SSet.yonedaEquiv hslice
      rw [HigherToposTheory.yonedaEquiv_nerveEdge] at hslice'
      rw [← SSet.yonedaEquiv_comp, hslice']
      have heq_arr : ComposableArrows.mk₁ (StrictConcatenation.orderedBlockProjection ![M, N] 0) =
          ComposableArrows.mk₁ (finProj₁ M N) := by
        refine ComposableArrows.ext (fun i ↦ by fin_cases i; exact hobj; rfl) (fun i hi ↦ ?_)
        have hi0 : i = 0 := by omega
        subst hi0
        change StrictConcatenation.orderedBlockProjection ![M, N] 0 =
          eqToHom hobj ≫ finProj₁ M N ≫ eqToHom rfl
        rw [eqToHom_refl, Category.comp_id]; exact hproj
      have htr : ∀ g : Fin 2 → FinitePointed.{u}, g = ![M, N] →
          ComposableArrows.mk₁ (StrictConcatenation.orderedBlockProjection g 0) =
            ComposableArrows.mk₁ (finProj₁ M N) := by
        rintro _ rfl; exact heq_arr
      exact htr _ harg
    · change IsCocartesianEdge pX (lift (SSet.const x) (𝟙 Δ[1]) ≫ (ins ▷ Δ[1]) ≫ H₀)
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact hH0_coc (ins.app (op ⦋0⦌) x)
    · change (lift (SSet.const x) (𝟙 Δ[1]) ≫ (ins ▷ Δ[1]) ≫ H₁) ≫ pX = nerveEdge (finProj₂ M N)
      rw [Category.assoc, Category.assoc, hH1_p, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
        SSet.const_comp, ← Category.assoc, MonoidalCategory.tensorHom_id,
        CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      rw [HigherToposTheory.yonedaEquiv_nerveEdge, SSet.yonedaEquiv_comp]
      have hproj : StrictConcatenation.orderedBlockProjection ![M, N] 1 =
          eqToHom hobj ≫ finProj₂ M N := by
        apply Pointed.Hom.ext; funext a; cases a with
        | none => rfl
        | some k =>
          rcases k with ⟨k⟩
          let k' : Fin (M.arity + N.arity) := Fin.cast hsum k
          have hk : k = Fin.cast hsum.symm k' := by ext; rfl
          rw [hk]
          dsimp only [StrictConcatenation.orderedBlockProjection]
          change (let b := finSigmaFinEquiv.symm (Fin.cast hsum.symm k')
            if h : b.1 = 1 then some (ULift.up (h ▸ b.2 : Fin ((![M, N] 1).arity))) else none) =
            (finProj₂ M N).toFun ((eqToHom hobj).toFun (some ⟨Fin.cast hsum.symm k'⟩))
          rw [eqToHom_fin_apply]; dsimp only [finProj₂]
          have hcast : Fin.cast (congrArg FinitePointed.arity hobj) (Fin.cast hsum.symm k') = k' := by
            ext; rfl
          rw [hcast]; simp only [Option.bind_some]
          by_cases hlt : k'.val < M.arity
          · rw [show finSigmaFinEquiv.symm (Fin.cast hsum.symm k') = ⟨0, ⟨k'.val, hlt⟩⟩ from
              (finSigmaFinEquiv_fin2_symm (f := fun i ↦ (![M, N] i).arity) k').1 hlt]
            have hge : ¬ M.arity ≤ k'.val := by omega
            simp [hge]
          · have hge : M.arity ≤ k'.val := Nat.le_of_not_lt hlt
            rw [show finSigmaFinEquiv.symm (Fin.cast hsum.symm k') =
              ⟨1, ⟨k'.val - M.arity, by have := k'.isLt; change k'.val - M.arity < N.arity; omega⟩⟩ from
              (finSigmaFinEquiv_fin2_symm (f := fun i ↦ (![M, N] i).arity) k').2 hge]; simp [hge]
      have hslice := StrictConcatenation.finProjNerve_slice
        ((Limits.Pi.map fun _ : Fin 2 ↦ (StrictConcatenation.actSub pX).ι ≫ pX).app (op ⦋0⦌)
          (ins.app (op ⦋0⦌) x)) 1
      have hslice' := congrArg SSet.yonedaEquiv hslice
      rw [HigherToposTheory.yonedaEquiv_nerveEdge] at hslice'
      rw [← SSet.yonedaEquiv_comp, hslice']
      have heq_arr : ComposableArrows.mk₁ (StrictConcatenation.orderedBlockProjection ![M, N] 1) =
          ComposableArrows.mk₁ (finProj₂ M N) := by
        refine ComposableArrows.ext (fun i ↦ by fin_cases i; exact hobj; rfl) (fun i hi ↦ ?_)
        have hi0 : i = 0 := by omega
        subst hi0
        change StrictConcatenation.orderedBlockProjection ![M, N] 1 =
          eqToHom hobj ≫ finProj₂ M N ≫ eqToHom rfl
        rw [eqToHom_refl, Category.comp_id]; exact hproj
      have htr : ∀ g : Fin 2 → FinitePointed.{u}, g = ![M, N] →
          ComposableArrows.mk₁ (StrictConcatenation.orderedBlockProjection g 1) =
            ComposableArrows.mk₁ (finProj₂ M N) := by
        rintro _ rfl; exact heq_arr
      exact htr _ harg
    · change IsCocartesianEdge pX (lift (SSet.const x) (𝟙 Δ[1]) ≫ (ins ▷ Δ[1]) ≫ H₁)
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact hH1_coc (ins.app (op ⦋0⦌) x)
  · intro e M M' α he
    have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app hFbase (op ⦋1⦌)) (ins.app (op ⦋1⦌) e)
    have hlhs : pX.app (op ⦋1⦌) (G.app (op ⦋1⦌) e).1 =
        ((F ≫ (StrictConcatenation.actSub pX).ι ≫ pX).app (op ⦋1⦌)) (ins.app (op ⦋1⦌) e) := rfl
    rw [hlhs, hcomp]
    have harg : (fun j : Fin 2 ↦
        (Pi.π (fun _ : Fin 2 ↦ FinitePointed.nerve.{u}) j).app (op ⦋1⦌)
          ((Limits.Pi.map fun _ : Fin 2 ↦ (StrictConcatenation.actSub pX).ι ≫ pX).app (op ⦋1⦌)
            (ins.app (op ⦋1⦌) e))) = ![ComposableArrows.mk₁ α, ComposableArrows.mk₁ (𝟙 N)] := by
      funext j; fin_cases j
      · have hπ := ConcreteCategory.congr_hom (NatTrans.congr_app
          (show ins ≫ Limits.Pi.map (fun _ : Fin 2 ↦ (StrictConcatenation.actSub pX).ι ≫ pX) ≫
            Pi.π _ 0 = (activeSubcomplex pX).ι ≫ pX by
            rw [Limits.Pi.map_π, ← Category.assoc, Pi.lift_comp_π]; rfl) (op ⦋1⦌)) e
        exact hπ.trans he
      · have hπ := ConcreteCategory.congr_hom (NatTrans.congr_app
          (show ins ≫ Limits.Pi.map (fun _ : Fin 2 ↦ (StrictConcatenation.actSub pX).ι ≫ pX) ≫
            Pi.π _ 1 = SSet.const Y ≫ pX by
            rw [Limits.Pi.map_π, ← Category.assoc, Pi.lift_comp_π]; simp [SSet.const_comp]; rfl) (op ⦋1⦌)) e
        refine hπ.trans ?_
        rw [SSet.const_comp]
        have hY1 : (SSet.const (pX.app (op ⦋0⦌) Y) : (activeSubcomplex pX : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app (op ⦋1⦌) e =
            FinitePointed.nerve.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ N) := by
          rw [← hN]; rfl
        rw [hY1]; exact nerve.σ₀_mk₀_eq N
    change Functor.pi' (fun j : Fin 2 ↦
      (Pi.π (fun _ : Fin 2 ↦ FinitePointed.nerve.{u}) j).app (op ⦋1⦌)
        ((Limits.Pi.map fun _ : Fin 2 ↦ (StrictConcatenation.actSub pX).ι ≫ pX).app (op ⦋1⦌)
          (ins.app (op ⦋1⦌) e))) ⋙
        StrictConcatenation.finConcatFunctor 2 = ComposableArrows.mk₁ (addActive α N)
    rw [harg]
    let αPair : (j : Fin 2) → (![M, N] j) ⟶ (![M', N] j) :=
      Fin.cases α (Fin.cases (𝟙 N) finZeroElim)
    have hpiEq : Functor.pi' ![ComposableArrows.mk₁ α, ComposableArrows.mk₁ (𝟙 N)] =
        ComposableArrows.mk₁ (X₀ := ![M, N]) (X₁ := ![M', N]) αPair := by
      refine ComposableArrows.ext (fun i ↦ by funext j; fin_cases i <;> fin_cases j <;> rfl) (fun i hi ↦ ?_)
      have hi0 : i = 0 := by omega
      subst hi0
      have hpiEqToHom : ∀ (A B : Fin 2 → FinitePointed.{u}) (h : A = B) (j : Fin 2),
          (eqToHom h : A ⟶ B) j = eqToHom (congrFun h j) := by rintro _ _ rfl _; rfl
      funext j
      rw [CategoryTheory.Pi.comp_apply, CategoryTheory.Pi.comp_apply, hpiEqToHom, hpiEqToHom]
      fin_cases j
      · change α = eqToHom rfl ≫ α ≫ eqToHom rfl; simp
      · change 𝟙 N = eqToHom rfl ≫ 𝟙 N ≫ eqToHom rfl; simp
    rw [hpiEq]
    have hsum1 : ∑ j : Fin 2, (![M, N] j).arity = M.arity + N.arity := Fin.sum_univ_two _
    have hsum2 : ∑ j : Fin 2, (![M', N] j).arity = M'.arity + N.arity := Fin.sum_univ_two _
    have ho1 : StrictConcatenation.finConcatObj ![M, N] = FinitePointed.obj (M.arity + N.arity) :=
      congrArg FinitePointed.obj hsum1
    have ho2 : StrictConcatenation.finConcatObj ![M', N] = FinitePointed.obj (M'.arity + N.arity) :=
      congrArg FinitePointed.obj hsum2
    refine ComposableArrows.ext (fun i ↦ by fin_cases i; exact ho1; exact ho2) (fun i hi ↦ ?_)
    have hi0 : i = 0 := by dsimp at hi; omega
    subst hi0
    apply Pointed.Hom.ext; funext a; cases a with
    | none => rfl
    | some k =>
      rcases k with ⟨k⟩
      let k' : Fin (M.arity + N.arity) := Fin.cast hsum1 k
      have hk : k = Fin.cast hsum1.symm k' := by ext; rfl
      rw [hk]
      change (StrictConcatenation.finConcatMap (M := ![M, N]) (N := ![M', N]) αPair).toFun
          (some ⟨Fin.cast hsum1.symm k'⟩) =
        (eqToHom ho2.symm).toFun ((addActive α N).toFun ((eqToHom ho1).toFun (some ⟨Fin.cast hsum1.symm k'⟩)))
      rw [eqToHom_fin_apply]; dsimp only [StrictConcatenation.finConcatMap, addActive]
      have hcast1 : Fin.cast (congrArg FinitePointed.arity ho1) (Fin.cast hsum1.symm k') = k' := by
        ext; rfl
      rw [hcast1]; simp only [Option.bind_some]
      by_cases hlt : k'.val < M.arity
      · rw [show finSigmaFinEquiv.symm (Fin.cast hsum1.symm k') = ⟨0, ⟨k'.val, hlt⟩⟩ from
          (finSigmaFinEquiv_fin2_symm (f := fun i ↦ (![M, N] i).arity) k').1 hlt]
        have hα0 : αPair 0 = α := rfl
        simp only [hlt, ↓reduceDIte, hα0]
        cases hα : α.toFun (some ⟨⟨k'.val, hlt⟩⟩) with
        | none => erw [hα]; exact (eqToHom ho2.symm).map_point.symm
        | some j =>
          rcases j with ⟨j⟩; erw [hα]; simp only [Option.map_some]
          rw [eqToHom_fin_apply]
          apply congrArg (fun v ↦ some (ULift.up v))
          apply Fin.ext
          exact finSigmaFinEquiv_fin2_zero (f := fun i ↦ (![M', N] i).arity) j
      · have hge : M.arity ≤ k'.val := Nat.le_of_not_lt hlt
        rw [show finSigmaFinEquiv.symm (Fin.cast hsum1.symm k') =
          ⟨1, ⟨k'.val - M.arity, by have := k'.isLt; change k'.val - M.arity < N.arity; omega⟩⟩ from
          (finSigmaFinEquiv_fin2_symm (f := fun i ↦ (![M, N] i).arity) k').2 hge]
        have hα1 : αPair 1 = 𝟙 N := rfl
        simp only [hlt, ↓reduceDIte, hα1]
        rw [eqToHom_fin_apply]
        apply congrArg (fun v ↦ some (ULift.up v))
        apply Fin.ext
        exact finSigmaFinEquiv_fin2_one (f := fun i ↦ (![M', N] i).arity)
          ⟨k'.val - M.arity, by have := k'.isLt; dsimp at this ⊢; omega⟩

/-- Given a `q`-coCartesian homotopy `A : c ⟶ d` between cones and pushes `cFib`, `dFib` into
their apex fibers, transporting `cFib` along `(homEdge A apex).map q` is homotopic to `dFib`. -/
theorem cocartesian_square_areHomotopic {K : SSet.{u}}
    (hq : IsCocartesianFibration q)
    {c d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C}
    (A : SSet.Homotopy c d)
    (hAcoc : ∀ x, IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge A x).edge))
    {cFib : simplicialJoin K (Δ[0] : SSet.{u}) ⟶
      strictFiber q ((c ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K))}
    (Hc : SSet.Homotopy c (cFib ≫ pullback.fst q (SSet.const _)))
    (hHcq : Hc.h ≫ q = rightConeContraction K ≫ c ≫ q)
    (hHccoc : ∀ x, IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge Hc x).edge))
    {dFib : simplicialJoin K (Δ[0] : SSet.{u}) ⟶
      strictFiber q ((d ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K))}
    (Hd : SSet.Homotopy d (dFib ≫ pullback.fst q (SSet.const _)))
    (hHdq : Hd.h ≫ q = rightConeContraction K ≫ d ≫ q)
    (hHdcoc : ∀ x, IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge Hd x).edge))
    {Fa : strictFiber q ((c ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K)) ⟶
      strictFiber q ((d ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K))}
    {HFa} (hFa : IsEdgeTransport q ((homEdge A (simplicialRightConeVertex K)).map q) Fa HFa) :
    AreHomotopic (cFib ≫ Fa) dFib := by
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let := quasicategory_strictFiber (p := q)
  let J := simplicialJoin K (Δ[0] : SSet.{u})
  let X := (c ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K)
  let Yd := (d ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K)
  let : ((ihom J).obj C).Quasicategory := inferInstance
  let : ((ihom J).obj O).Quasicategory := inferInstance
  let : InnerFibration ((ihom J).map q) := inferInstance
  let HFa_hom : SSet.Homotopy (cFib ≫ pullback.fst q (SSet.const X))
      ((cFib ≫ Fa) ≫ pullback.fst q (SSet.const Yd)) :=
    { h := (cFib ▷ Δ[1]) ≫ HFa
      h₀ := by rw [SSet.ι₀_comp_assoc, hFa.1]; rfl
      h₁ := by rw [SSet.ι₁_comp_assoc, hFa.2, Category.assoc]; rfl
      rel := by ext _ ⟨x, _⟩; exact x.property.elim }
  have hHFaq : HFa ≫ q = snd (strictFiber q X) (Δ[1] : SSet.{u}) ≫
      lift (SSet.const (simplicialRightConeVertex K : J _⦋0⦌)) (𝟙 (Δ[1] : SSet.{u})) ≫
      A.h ≫ q := by
    rw [hFa.3]; congr 1
    change SSet.yonedaEquiv.symm ((homEdge A (simplicialRightConeVertex K : J _⦋0⦌)).map q).edge =
      (lift (SSet.const (simplicialRightConeVertex K : J _⦋0⦌)) (𝟙 (Δ[1] : SSet.{u})) ≫ A.h) ≫ q
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    congr 1
    exact homEdge_yoneda A (simplicialRightConeVertex K : J _⦋0⦌)
  obtain ⟨heq_tgt, hSquareO⟩ := cone_pushforward_square_ho A rfl rfl Hc hHcq Hd hHdq hHFaq HFa_hom rfl
  let eHc : Edge (functionSpaceVertexEquiv J C c)
      (functionSpaceVertexEquiv J C (cFib ≫ pullback.fst q (SSet.const X))) :=
    (functorSimplicialSetEdgeEquiv c (cFib ≫ pullback.fst q (SSet.const X))).symm Hc
  let eFa : Edge (functionSpaceVertexEquiv J C (cFib ≫ pullback.fst q (SSet.const X)))
      (functionSpaceVertexEquiv J C ((cFib ≫ Fa) ≫ pullback.fst q (SSet.const Yd))) :=
    (functorSimplicialSetEdgeEquiv _ _).symm HFa_hom
  let eA : Edge (functionSpaceVertexEquiv J C c) (functionSpaceVertexEquiv J C d) :=
    (functorSimplicialSetEdgeEquiv c d).symm A
  let eHd : Edge (functionSpaceVertexEquiv J C d)
      (functionSpaceVertexEquiv J C (dFib ≫ pullback.fst q (SSet.const Yd))) :=
    (functorSimplicialSetEdgeEquiv d (dFib ≫ pullback.fst q (SSet.const Yd))).symm Hd
  let eFa_O : Edge (((ihom J).map q).app (op ⦋0⦌)
        (functionSpaceVertexEquiv J C (cFib ≫ pullback.fst q (SSet.const X))))
      (((ihom J).map q).app (op ⦋0⦌)
        (functionSpaceVertexEquiv J C (dFib ≫ pullback.fst q (SSet.const Yd)))) :=
    Edge.mk (eFa.map ((ihom J).map q)).edge (eFa.map ((ihom J).map q)).src_eq
      ((eFa.map ((ihom J).map q)).tgt_eq.trans heq_tgt)
  have hCoc_ihom : ∀ {a b : J ⟶ C} (H : SSet.Homotopy a b),
      (∀ x, IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge H x).edge)) →
      IsCocartesianEdge ((ihom J).map q)
        (SSet.yonedaEquiv.symm ((functorSimplicialSetEdgeEquiv a b).symm H).edge) := by
    intro a b H hH
    refine HigherToposTheory.AdjointFunctorCategories.isCocartesianEdge_ihom_of_pointwise hq _ fun x ↦ ?_
    refine (congrArg (IsCocartesianEdge q) ?_).mpr (hH x)
    exact (HigherToposTheory.comp_evalAtVertex x _).trans
      ((congrArg (lift (SSet.const x) (𝟙 _) ≫ ·)
        (congrArg (fun H' ↦ H'.h) (Equiv.apply_symm_apply (functorSimplicialSetEdgeEquiv a b) H))).trans
        (homEdge_yoneda H x).symm)
  obtain ⟨g₁, ⟨τ₁⟩⟩ := exists_compStruct eHc eFa
  obtain ⟨g₂, ⟨τ₂⟩⟩ := exists_compStruct eA eHd
  have heFac : IsCocartesianEdge ((ihom J).map q) (SSet.yonedaEquiv.symm eFa.edge) := by
    refine hCoc_ihom HFa_hom fun x ↦ ?_
    rw [homEdge_yoneda]
    have h1 : lift (SSet.const x) (𝟙 Δ[1]) ≫ (cFib ▷ Δ[1]) ≫ HFa =
        lift (SSet.const (cFib.app (op ⦋0⦌) x)) (𝟙 Δ[1]) ≫ HFa := by
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    rw [h1]; exact hFa.4 _
  have hg1c : IsCocartesianEdge ((ihom J).map q) (SSet.yonedaEquiv.symm g₁.edge) :=
    (isCocartesianEdge_iff_of_compStruct τ₁ (hCoc_ihom Hc hHccoc)).1 heFac
  have hg2c : IsCocartesianEdge ((ihom J).map q) (SSet.yonedaEquiv.symm g₂.edge) :=
    (isCocartesianEdge_iff_of_compStruct τ₂ (hCoc_ihom A hAcoc)).1 (hCoc_ihom Hd hHdcoc)
  let g₁_O : Edge (((ihom J).map q).app (op ⦋0⦌) (functionSpaceVertexEquiv J C c))
      (((ihom J).map q).app (op ⦋0⦌)
        (functionSpaceVertexEquiv J C (dFib ≫ pullback.fst q (SSet.const Yd)))) :=
    Edge.mk (g₁.map ((ihom J).map q)).edge (g₁.map ((ihom J).map q)).src_eq
      ((g₁.map ((ihom J).map q)).tgt_eq.trans heq_tgt)
  have hτ₁_O : Edge.CompStruct (eHc.map ((ihom J).map q)) eFa_O g₁_O :=
    Edge.CompStruct.mk (τ₁.map ((ihom J).map q)).simplex
      (τ₁.map ((ihom J).map q)).d₂ (τ₁.map ((ihom J).map q)).d₀ (τ₁.map ((ihom J).map q)).d₁
  have hproj_eq : homMk g₁_O = homMk (g₂.map ((ihom J).map q)) := by
    rw [← HomotopyCategory.homMk_comp_homMk hτ₁_O,
      ← HomotopyCategory.homMk_comp_homMk (τ₂.map ((ihom J).map q))]
    exact hSquareO
  obtain ⟨hO⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show homMk g₁_O ≫ homMk (Edge.id _) = homMk (g₂.map ((ihom J).map q)) by
      rw [HomotopyCategory.homMk_id, Category.comp_id, hproj_eq])
  obtain ⟨w, hwO, ⟨τw⟩⟩ := exists_edge_of_compStruct hg1c g₂ hO rfl rfl
  have hwIso : IsIso (homMk w) := by
    have hwCoc : IsCocartesianEdge ((ihom J).map q) (SSet.yonedaEquiv.symm w.edge) :=
      (isCocartesianEdge_iff_of_compStruct τw hg1c).2 hg2c
    refine (isIso_homMk_iff_nonempty_invStruct w).2 (nonempty_invStruct_of_isCocartesianEdge w hwCoc ?_)
    have : IsIso (homMk (w.map ((ihom J).map q))) :=
      (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1 (by
        rw [show SSet.yonedaEquiv.symm (w.map ((ihom J).map q)).edge =
          SSet.yonedaEquiv.symm (Edge.id _).edge from congrArg SSet.yonedaEquiv.symm hwO,
          HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff, HomotopyCategory.homMk_id]
        infer_instance)
    exact (isIso_homMk_iff_nonempty_invStruct _).1 this
  let W := (functorSimplicialSetEdgeEquiv _ _) w
  have hWq : W.h ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const Yd := by
    have hW : uncurry (SSet.yonedaEquiv.symm w.edge) = W.h := rfl
    rw [← hW, ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp, hwO]
    have hid_edge : uncurry (SSet.yonedaEquiv.symm (Edge.id (((ihom J).map q).app (op ⦋0⦌)
        (functionSpaceVertexEquiv J C (dFib ≫ pullback.fst q (SSet.const Yd))))).edge) =
        fst J Δ[1] ≫ (dFib ≫ pullback.fst q (SSet.const Yd)) ≫ q := by
      rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, uncurry_natural_left]
      have h0 : uncurry (SSet.yonedaEquiv.symm (((ihom J).map q).app (op ⦋0⦌)
          (functionSpaceVertexEquiv J C (dFib ≫ pullback.fst q (SSet.const Yd))))) =
          fst J Δ[0] ≫ (dFib ≫ pullback.fst q (SSet.const Yd)) ≫ q := by
        rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right,
          uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv', Category.assoc]
      rw [h0, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
    rw [hid_edge, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
    congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let Wfib : SSet.Homotopy (cFib ≫ Fa) dFib :=
    { h := pullback.lift W.h (stdSimplex.isTerminalObj₀.from _) hWq
      h₀ := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]; exact W.h₀
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      h₁ := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]; exact W.h₁
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rel := by ext _ ⟨x, _⟩; exact x.property.elim }
  let eWfib : Edge (functionSpaceVertexEquiv J (strictFiber q Yd) (cFib ≫ Fa))
      (functionSpaceVertexEquiv J (strictFiber q Yd) dFib) :=
    (functorSimplicialSetEdgeEquiv (cFib ≫ Fa) dFib).symm Wfib
  have hWfib_fun : IsIso (homMk eWfib) :=
    (isIso_homMk_functorSimplicialSet_iff_pointwise eWfib).2 fun x ↦ by
      rw [← HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
      have heqEdge : SSet.yonedaEquiv.symm (eWfib.map (evalAtVertex x _)).edge =
          SSet.yonedaEquiv.symm (homEdge Wfib x).edge := by
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, comp_evalAtVertex]
        rw [show uncurry (SSet.yonedaEquiv.symm eWfib.edge) = Wfib.h from
          congrArg (fun H' ↦ H'.h) (Equiv.apply_symm_apply (functorSimplicialSetEdgeEquiv _ _) Wfib)]
      rw [heqEdge, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
      have hw_x : IsIso (homMk (homEdge W x)) := by
        have h1 := (isIso_homMk_functorSimplicialSet_iff_pointwise w).1 hwIso x
        rw [← HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff] at h1 ⊢
        have hE : SSet.yonedaEquiv.symm (w.map (evalAtVertex x C)).edge =
            SSet.yonedaEquiv.symm (homEdge W x).edge := by
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, comp_evalAtVertex]; rfl
        rwa [← hE]
      have hmap : SSet.yonedaEquiv.symm ((homEdge Wfib x).map (pullback.fst q (SSet.const Yd))).edge =
          SSet.yonedaEquiv.symm (homEdge W x).edge := by
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, homEdge_yoneda, Category.assoc]
        change lift (SSet.const x) (𝟙 Δ[1]) ≫ pullback.lift W.h _ hWq ≫ pullback.fst _ _ = _
        rw [pullback.lift_fst]
      let : InnerFibration (pullback.snd q (SSet.const Yd : (Δ[0] : SSet.{u}) ⟶ O)) :=
        (innerFibration_iff _).2 (innerFibrations.of_isPullback
          (IsPullback.of_hasPullback q (SSet.const Yd : (Δ[0] : SSet.{u}) ⟶ O)) (mem_innerFibrations q))
      have hcoc : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge W x).edge) :=
        isCocartesianEdge_of_isIso_homMk q (homEdge W x)
      have hcoc' : IsCocartesianEdge (pullback.snd q (SSet.const Yd : (Δ[0] : SSet.{u}) ⟶ O))
          (SSet.yonedaEquiv.symm (homEdge Wfib x).edge) :=
        isCocartesianEdge_of_isPullback
          (IsPullback.of_hasPullback q (SSet.const Yd : (Δ[0] : SSet.{u}) ⟶ O)) _
          (by rw [SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, hmap]; exact hcoc)
      refine (isIso_homMk_iff_nonempty_invStruct _).2
        (nonempty_invStruct_of_isCocartesianEdge _ hcoc' ?_)
      have : IsIso (homMk ((homEdge Wfib x).map
          (pullback.snd q (SSet.const Yd : (Δ[0] : SSet.{u}) ⟶ O)))) :=
        (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1 (by
          let v0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
          have h : SSet.yonedaEquiv.symm ((homEdge Wfib x).map
                (pullback.snd q (SSet.const Yd : (Δ[0] : SSet.{u}) ⟶ O))).edge =
              SSet.yonedaEquiv.symm (Edge.id v0).edge :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [h, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff, HomotopyCategory.homMk_id]
          infer_instance)
      exact (isIso_homMk_iff_nonempty_invStruct _).1 this
  exact (areHomotopic_iff_functionSpaceIsoClass_eq (cFib ≫ Fa) dFib).2
    (Quotient.sound ⟨@asIso _ _ _ _ (homMk eWfib) hWfib_fun⟩)

/-- For a weakly contractible quasicategory `K` whose colimits are preserved by all edge transports
of `q`, any ordinary `q`-colimit diagram in `activeSubcomplex (q ≫ r)` is an operadic `q`-colimit. -/
theorem isOperadicColimit_of_isRelativeColimitDiagram {K : SSet.{u}} [K.Quasicategory]
    (hK : IsWeaklyContractible K) (hr : IsInfinityOperad r) (hq : IsCocartesianFibration q)
    (hqr : IsInfinityOperad (q ≫ r))
    (hPres : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H → Preserves K F)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}))
    (hp : IsRelativeColimitDiagram q (p ≫ (activeSubcomplex (q ≫ r)).ι)) :
    isOperadicColimit r q p := by
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 ‹_›
  let := quasicategory_strictFiber (p := q)
  intro Y
  obtain ⟨G, hG⟩ := exists_isAddRightFunctor hqr Y
  refine ⟨G, hG, isWeakOperadicColimit_of_isRelativeColimitDiagram (p ≫ G) ?_⟩
  obtain ⟨N, hN, π₁, π₂, hVert, -⟩ := hG
  let apex : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋0⦌ := simplicialRightConeVertex K
  let c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C := p ≫ G ≫ (activeSubcomplex (q ≫ r)).ι
  obtain ⟨cFib, Hc, hHcq, hHccoc, hHcap⟩ := exists_cocartesian_push_to_apex_fiber hq c
  change IsRelativeColimitDiagram q c
  rw [isRelativeColimitDiagram_iff_apex_fiber_colimit hq hPres c cFib Hc hHccoc hHcap]
  let X := (c ≫ q).app (op ⦋0⦌) apex
  let x₀ := p.app (op ⦋0⦌) apex
  obtain ⟨M, hM⟩ := ComposableArrows.mk₀_surjective ((q ≫ r).app (op ⦋0⦌) x₀.1)
  have hX_arity : r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj (M.arity + N.arity)) :=
    (hVert x₀ M hM).1
  obtain ⟨Z, g, -, hg⟩ := hr.1.exists_isDirectSum hX_arity
  choose F HF hF using fun i ↦ exists_isEdgeTransport hq (g i)
  let : (∏ᶜ fun i ↦ strictFiber q (Z i)).Quasicategory :=
    quasicategory_pi_of_factors fun _ ↦ inferInstance
  rw [← isColimitDiagram_comp_iff_of_categoricalEquivalences
    (hr.categoricalEquivalences_lift hq hqr hg (fun i ↦ ⟨HF i, hF i⟩)) cFib, isColimitDiagram_pi_iff]
  intro i
  change IsColimitDiagram (cFib ≫ Pi.lift F ≫ Pi.π (fun b ↦ strictFiber q (Z b)) i)
  rw [Pi.lift_comp_π]
  have hInert₁ : ∀ (M' : FinitePointed.{u}), FinitePointed.IsInert (finProj₁ M' N) := by
    intro M' j
    refine ⟨some ⟨⟨j.down.val, by have := j.down.isLt; dsimp; omega⟩⟩, ?_, fun x hx ↦ ?_⟩
    · dsimp only [finProj₁]; simp [j.down.isLt]
    · rcases x with - | ⟨⟨x⟩⟩
      · cases hx
      · dsimp only [finProj₁] at hx
        by_cases h1 : x.val < M'.arity
        · simp only [Option.bind_some, h1, ↓reduceDIte] at hx
          have hval := congrArg (fun z : ULift.{u} (Fin M'.arity) ↦ z.down.val) (Option.some.inj hx)
          exact congrArg (fun v ↦ some (ULift.up v)) (Fin.ext hval)
        · simp [Option.bind_some, h1] at hx
  have hInert₂ : ∀ (M' : FinitePointed.{u}), FinitePointed.IsInert (finProj₂ M' N) := by
    intro M' j
    refine ⟨some ⟨⟨M'.arity + j.down.val, by have := j.down.isLt; dsimp; omega⟩⟩, ?_, fun x hx ↦ ?_⟩
    · dsimp only [finProj₂]
      have hge : M'.arity ≤ M'.arity + j.down.val := Nat.le_add_right _ _
      simp only [Option.bind_some, hge, ↓reduceDIte]
      congr 1; apply ULift.ext; apply Fin.ext
      change M'.arity + j.down.val - M'.arity = j.down.val; omega
    · rcases x with - | ⟨⟨x⟩⟩
      · cases hx
      · dsimp only [finProj₂] at hx
        by_cases h1 : M'.arity ≤ x.val
        · simp only [Option.bind_some, h1, ↓reduceDIte] at hx
          have hval := congrArg (fun z : ULift.{u} (Fin N.arity) ↦ z.down.val) (Option.some.inj hx)
          dsimp at hval
          exact congrArg (fun v ↦ some (ULift.up v)) (Fin.ext (by dsimp; omega))
        · simp [Option.bind_some, h1] at hx
  have hLiftSplit : ∀ {M' N' : FinitePointed.{u}} {α : M' ⟶ N'} (_hα : FinitePointed.IsInert α)
      (e : (Δ[1] : SSet.{u}) ⟶ C), e ≫ q ≫ r = nerveEdge α → IsCocartesianEdge (q ≫ r) e →
      IsCocartesianEdge q e ∧ IsCocartesianEdge r (e ≫ q) := by
    intro M' N' α hα e he_base he_coc
    let eEdge : Edge (C.δ (1 : Fin 2) (SSet.yonedaEquiv e))
        (C.δ (0 : Fin 2) (SSet.yonedaEquiv e)) :=
      Edge.mk (SSet.yonedaEquiv e) rfl rfl
    have heOver : EdgeOver (q ≫ r) eEdge α := by
      apply (symm_edge_comp_eq_nerveEdge_iff _ _).1
      simpa [eEdge] using he_base
    have heLift : IsCocartesianLift (q ≫ r) eEdge α :=
      ⟨heOver, by simpa [eEdge] using he_coc⟩
    have hsplit := hr.1.isCocartesianLift_map hq hα heLift
    refine ⟨by simpa [eEdge] using hsplit.2, ?_⟩
    have h2 := hsplit.1.2
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] at h2
    simpa [eEdge] using h2
  let e₁ : (Δ[1] : SSet.{u}) ⟶ C := lift (SSet.const x₀) (𝟙 Δ[1]) ≫ π₁.h
  let e₂ : (Δ[1] : SSet.{u}) ⟶ C := lift (SSet.const x₀) (𝟙 Δ[1]) ≫ π₂.h
  have hπ₁_coc : ∀ v : (activeSubcomplex (q ≫ r) : SSet.{u}) _⦋0⦌,
      IsCocartesianEdge q (lift (SSet.const v) (𝟙 Δ[1]) ≫ π₁.h) := by
    intro v
    obtain ⟨Mv, hMv⟩ := ComposableArrows.mk₀_surjective ((q ≫ r).app (op ⦋0⦌) v.1)
    exact (hLiftSplit (hInert₁ Mv) _ (hVert v Mv hMv).2.1 (hVert v Mv hMv).2.2.1).1
  have hπ₂_coc : ∀ v : (activeSubcomplex (q ≫ r) : SSet.{u}) _⦋0⦌,
      IsCocartesianEdge q (lift (SSet.const v) (𝟙 Δ[1]) ≫ π₂.h) := by
    intro v
    obtain ⟨Mv, hMv⟩ := ComposableArrows.mk₀_surjective ((q ≫ r).app (op ⦋0⦌) v.1)
    exact (hLiftSplit (hInert₂ Mv) _ (hVert v Mv hMv).2.2.2.1 (hVert v Mv hMv).2.2.2.2).1
  have hvia : ∀ (d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (A : SSet.Homotopy c d),
      (∀ x, IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge A x).edge)) →
      IsRelativeColimitDiagram q d →
      (∃ (k : Edge ((d ≫ q).app (op ⦋0⦌) apex) (Z i)),
        Nonempty (Edge.CompStruct ((homEdge A apex).map q) k (g i))) →
      IsColimitDiagram (cFib ≫ F i) := by
    intro d A hAcoc hd ⟨k, ⟨τ⟩⟩
    obtain ⟨dFib, Hd, hHdq, hHdcoc, hHdap⟩ := exists_cocartesian_push_to_apex_fiber hq d
    have hdFib : IsColimitDiagram dFib :=
      (isRelativeColimitDiagram_iff_apex_fiber_colimit hq hPres d dFib Hd hHdcoc hHdap).1 hd
    obtain ⟨Fk, HFk, hFk⟩ := exists_isEdgeTransport hq k
    obtain ⟨Fa, HFa, hFa⟩ := exists_isEdgeTransport hq ((homEdge A apex).map q)
    obtain ⟨_, hFaFk⟩ := hFa.exists_comp τ hFk
    have hF_eq : AreHomotopic (Fa ≫ Fk) (F i) := hFaFk.areHomotopic hq (hF i)
    have hare : AreHomotopic (cFib ≫ Fa) dFib :=
      cocartesian_square_areHomotopic hq A hAcoc Hc hHcq hHccoc Hd hHdq hHdcoc hFa
    have h1 := hPres hFk (cFib ≫ Fa) ((isColimitDiagram_iff_of_areHomotopic hare).2 hdFib)
    change IsColimitDiagram (cFib ≫ Fa ≫ Fk) at h1
    exact (isColimitDiagram_comp_iff_of_areHomotopic hF_eq cFib).1 h1
  by_cases hlt : i.down.val < M.arity
  · let A : SSet.Homotopy c (p ≫ (activeSubcomplex (q ≫ r)).ι) :=
      { h := (p ▷ Δ[1]) ≫ π₁.h
        h₀ := by rw [SSet.ι₀_comp_assoc, π₁.h₀]; rfl
        h₁ := by rw [SSet.ι₁_comp_assoc, π₁.h₁]; rfl
        rel := by ext _ ⟨x, _⟩; exact x.property.elim }
    refine hvia (p ≫ (activeSubcomplex (q ≫ r)).ι) A (fun x ↦ ?_) hp ?_
    · rw [homEdge_yoneda]
      have h1 : lift (SSet.const x) (𝟙 Δ[1]) ≫ (p ▷ Δ[1]) ≫ π₁.h =
          lift (SSet.const (p.app (op ⦋0⦌) x)) (𝟙 Δ[1]) ≫ π₁.h := by
        rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      rw [h1]; exact hπ₁_coc _
    · have hAapex : lift (SSet.const apex) (𝟙 Δ[1]) ≫ A.h = e₁ := by
        dsimp only [A]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      have he1_over : EdgeOver r ((homEdge A apex).map q) (finProj₁ M N) := by
        apply (symm_edge_comp_eq_nerveEdge_iff _ _).1
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, hAapex, Category.assoc]
        exact (hVert x₀ M hM).2.1
      have he1_coc : IsCocartesianEdge r (SSet.yonedaEquiv.symm ((homEdge A apex).map q).edge) := by
        have h1 : SSet.yonedaEquiv.symm ((homEdge A apex).map q).edge = e₁ ≫ q := by
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, hAapex]
        rw [h1]
        exact (hLiftSplit (hInert₁ M) e₁ (hVert x₀ M hM).2.1 (hVert x₀ M hM).2.2.1).2
      have hfac : finProj₁ M N ≫ ρ M ⟨⟨i.down.val, hlt⟩⟩ = ρ (FinitePointed.obj (M.arity + N.arity)) i := by
        apply Pointed.Hom.ext; funext a; cases a with
        | none => rfl
        | some k =>
          change (ρ M ⟨⟨i.down.val, hlt⟩⟩).toFun ((finProj₁ M N).toFun (some k)) =
            (ρ (FinitePointed.obj (M.arity + N.arity)) i).toFun (some k)
          rw [FinitePointed.ρ_toFun, FinitePointed.ρ_toFun]
          dsimp only [finProj₁]
          by_cases hk : k.down.val < M.arity
          · simp only [Option.bind_some, hk, ↓reduceDIte]
            by_cases hki : k = i
            · subst hki; simp
            · have hne : (⟨⟨k.down.val, hk⟩⟩ : ULift.{u} (Fin M.arity)) ≠ ⟨⟨i.down.val, hlt⟩⟩ := by
                intro h; apply hki; apply ULift.ext; exact Fin.ext (congrArg (fun z ↦ z.down.val) h)
              simp [hne, hki]
          · simp only [Option.bind_some, hk, ↓reduceDIte]
            have hki : k ≠ i := fun h ↦ hk (h ▸ hlt)
            simp [hki]
      obtain ⟨τN⟩ := (nerve.nonempty_compStruct_iff _ _ _).2 hfac
      obtain ⟨k, _, ⟨τ⟩⟩ := exists_edge_of_compStruct he1_coc (g i) τN he1_over (hg.2 i).1
      exact ⟨k, ⟨τ⟩⟩
  · have hge : M.arity ≤ i.down.val := Nat.le_of_not_lt hlt
    let A : SSet.Homotopy c (SSet.const Y) :=
      { h := (p ▷ Δ[1]) ≫ π₂.h
        h₀ := by rw [SSet.ι₀_comp_assoc, π₂.h₀]; rfl
        h₁ := by rw [SSet.ι₁_comp_assoc, π₂.h₁, SSet.comp_const]; rfl
        rel := by ext _ ⟨x, _⟩; exact x.property.elim }
    have hconst_rel : IsRelativeColimitDiagram q (SSet.const Y : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) := by
      let yFib : (strictFiber q (q.app (op ⦋0⦌) Y)) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (SSet.const Y) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]))
      have hy : (SSet.const yFib : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber q (q.app (op ⦋0⦌) Y)) ≫
          pullback.fst q (SSet.const (q.app (op ⦋0⦌) Y) : (Δ[0] : SSet.{u}) ⟶ O) = SSet.const Y := by
        rw [SSet.const_comp]; congr 1
        have h := congrArg SSet.yonedaEquiv
          (pullback.lift_fst (f := q) (g := (SSet.const (q.app (op ⦋0⦌) Y) : (Δ[0] : SSet.{u}) ⟶ O))
            (SSet.const Y) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]))
        rw [SSet.yonedaEquiv_comp] at h
        exact h.trans (SSet.yonedaEquiv_const Y)
      rw [← hy]; erw [← fiberColimit_iff_relative hq hPres]
      exact isColimitDiagram_const_of_isWeaklyContractible hK yFib
    refine hvia (SSet.const Y) A (fun x ↦ ?_) hconst_rel ?_
    · rw [homEdge_yoneda]
      have h1 : lift (SSet.const x) (𝟙 Δ[1]) ≫ (p ▷ Δ[1]) ≫ π₂.h =
          lift (SSet.const (p.app (op ⦋0⦌) x)) (𝟙 Δ[1]) ≫ π₂.h := by
        rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      rw [h1]; exact hπ₂_coc _
    · have hAapex : lift (SSet.const apex) (𝟙 Δ[1]) ≫ A.h = e₂ := by
        dsimp only [A]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      have he2_over : EdgeOver r ((homEdge A apex).map q) (finProj₂ M N) := by
        apply (symm_edge_comp_eq_nerveEdge_iff _ _).1
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, hAapex, Category.assoc]
        exact (hVert x₀ M hM).2.2.2.1
      have he2_coc : IsCocartesianEdge r (SSet.yonedaEquiv.symm ((homEdge A apex).map q).edge) := by
        have h1 : SSet.yonedaEquiv.symm ((homEdge A apex).map q).edge = e₂ ≫ q := by
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, hAapex]
        rw [h1]
        exact (hLiftSplit (hInert₂ M) e₂ (hVert x₀ M hM).2.2.2.1 (hVert x₀ M hM).2.2.2.2).2
      have hfac : finProj₂ M N ≫ ρ N ⟨⟨i.down.val - M.arity, by have hiLt := i.down.isLt; dsimp at hiLt; omega⟩⟩ =
          ρ (FinitePointed.obj (M.arity + N.arity)) i := by
        apply Pointed.Hom.ext; funext a; cases a with
        | none => rfl
        | some k =>
          change (ρ N ⟨⟨i.down.val - M.arity, _⟩⟩).toFun ((finProj₂ M N).toFun (some k)) =
            (ρ (FinitePointed.obj (M.arity + N.arity)) i).toFun (some k)
          rw [FinitePointed.ρ_toFun, FinitePointed.ρ_toFun]
          dsimp only [finProj₂]
          by_cases hk : M.arity ≤ k.down.val
          · simp only [Option.bind_some, hk, ↓reduceDIte]
            by_cases hki : k = i
            · subst hki; simp
            · have hne : (⟨⟨k.down.val - M.arity, by have hkLt := k.down.isLt; dsimp at hkLt; omega⟩⟩ : ULift.{u} (Fin N.arity)) ≠
                  ⟨⟨i.down.val - M.arity, by have hiLt := i.down.isLt; dsimp at hiLt; omega⟩⟩ := by
                intro h; apply hki; apply ULift.ext
                have hv := congrArg (fun z ↦ z.down.val) h; dsimp at hv; exact Fin.ext (by omega)
              simp [hne, hki]
          · simp only [Option.bind_some, hk, ↓reduceDIte]
            have hki : k ≠ i := fun h ↦ hk (h ▸ hge)
            simp [hki]
      obtain ⟨τN⟩ := (nerve.nonempty_compStruct_iff _ _ _).2 hfac
      obtain ⟨k, _, ⟨τ⟩⟩ := exists_edge_of_compStruct he2_coc (g i) τN he2_over (hg.2 i).1
      exact ⟨k, ⟨τ⟩⟩

end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
