module

public import HigherAlgebra.FinitePointed.Defs
public import HigherAlgebra.Operad.CocartesianFibrationCriterion
public import HigherAlgebra.Operad.RelativeAlgebras
public import HigherAlgebra.Quasicategory.RelativeLimitFiber
public import HigherAlgebra.Quasicategory.RelativeNerveCylinder
public import HigherAlgebra.Quasicategory.RelativelyFinal
public import HigherToposTheory.Chapter3.RelativeNerveFibrations
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import HigherAlgebra.Operad.NerveCriterion
import HigherAlgebra.Quasicategory.NerveFiberIso
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter3.RelativeNerveCocartesian
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter5.AccessibleProducts
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Endomorphism monads and strict simplicial monoid actions

This module establishes the operadic coCartesian fibration properties of strict simplicial
monoid actions over `Assoc⊗` and `LM⊗`, the quasicategory properties of the resulting
categories of algebras, modules, and fibers, and the finality of an endomorphism monad
in the fiber `LMod(M) ×_M {G}` (Higher Algebra, Definition 4.7.3.2).
-/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift isTerminalTensorUnit)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv relativeNerve
  relativeNerveFiberInclusion relativeNerveFiberIso relativeNerveMap relativeNerveProjection
  relativeNerveReindex isPullback_relativeNerveFiber isPullback_relativeNerveReindex)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal boundaryLastVertex rightMappingSpace
   rightMappingSpaceMap rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

@[expose] public section

namespace HigherAlgebra.BarrBeck

noncomputable section

theorem quasicategory_of_iso {X Y : SSet.{u}} [Y.Quasicategory] (e : X ≅ Y) :
    X.Quasicategory := by
  have : InnerFibration e.hom := (innerFibration_iff _).2 (MorphismProperty.of_isIso _ _)
  exact quasicategory_of_innerFibration e.hom

/-! ### Section finality from relative finality -/

section SectionFinality

open SSet.relativeCellComplexOfMono

/-- Relative version of cellular extension along final corners: if `S ⊆ B` is a subcomplex,
`p : Y ⟶ Z` is any simplicial map, `b : B ⟶ Z`, and every simplex of `B` outside `S` has
its last vertex in `S` mapping to a `p`-relatively final object of `Y`, then `f : S ⟶ Y` over
`b` extends to `B ⟶ Y` over `b`. -/
theorem exists_extension_over_of_isRelativelyFinal {B Y Z : SSet.{u}} {p : Y ⟶ Z}
    (S : B.Subcomplex) (f : (S : SSet.{u}) ⟶ Y) (b : B ⟶ Z) (hf : f ≫ p = S.ι ≫ b)
    (h : ∀ (n : ℕ) (x : B _⦋n⦌), x ∉ S.obj (op ⦋n⦌) →
      ∃ y : (S : SSet.{u}) _⦋0⦌,
        y.1 = B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x ∧
        IsRelativelyFinal p (f.app (op ⦋0⦌) y)) :
    ∃ F : B ⟶ Y, S.ι ≫ F = f ∧ F ≫ p = b := by
  let i := S.ι
  let cells := relativeCellComplexOfMono i
  let inc (d : ℕ) : (skeletonOfMono i d : SSet.{u}) ⟶ B := (skeletonOfMono i d).ι
  let old (d : ℕ) : (S : SSet.{u}) ⟶ (skeletonOfMono i d : SSet.{u}) :=
    Subcomplex.toRange i ≫ Subcomplex.homOfLE le_sup_left
  have old_inc (d : ℕ) : old d ≫ inc d = i := rfl
  let Stage (d : ℕ) :=
    { k : (skeletonOfMono i d : SSet.{u}) ⟶ Y // old d ≫ k = f ∧ k ≫ p = inc d ≫ b }
  let isoBot : (skeletonOfMono i 0 : SSet.{u}) ≅ S := cells.isoBot
  have old_zero : old 0 = isoBot.inv :=
    (cancel_mono (inc 0)).1 ((old_inc 0).trans cells.fac.symm)
  have inc_zero : inc 0 = isoBot.hom ≫ i := by
    rw [← Iso.inv_comp_eq, ← old_zero]
    exact old_inc 0
  let start : Stage 0 :=
    ⟨isoBot.hom ≫ f, by rw [old_zero, Iso.inv_hom_id_assoc],
      by rw [Category.assoc, hf, inc_zero, Category.assoc]⟩
  have advance (d : ℕ) (prev : Stage d) : ∃ next : Stage (d + 1), r i d ≫ next.1 = prev.1 := by
    have lifts (c : Cell i d) : ∃ k : (Δ[d] : SSet.{u}) ⟶ Y,
        (boundary d).ι ≫ k = c.ιSigmaBoundary ≫ t i d ≫ prev.1 ∧ k ≫ p = c.map ≫ b := by
      have hc : c.simplex ∉ S.obj (op ⦋d⦌) := fun hx ↦ c.notMem ⟨⟨_, hx⟩, rfl⟩
      have h₁ : (c.ιSigmaBoundary ≫ t i d) ≫ inc d = (boundary d).ι ≫ c.map := by
        rw [Category.assoc, c.ι_t_ι_eq_ι_l_b_ι, c.ι_b_ι]
      have val (y : (∂Δ[d] : SSet.{u}) _⦋0⦌) (s : (S : SSet.{u}) _⦋0⦌)
          (hs : s.1 = c.map.app (op ⦋0⦌) y.1) :
          (c.ιSigmaBoundary ≫ t i d ≫ prev.1).app (op ⦋0⦌) y = f.app (op ⦋0⦌) s := by
        have h₂ : (c.ιSigmaBoundary ≫ t i d).app (op ⦋0⦌) y = (old d).app (op ⦋0⦌) s :=
          Subtype.ext ((show _ = c.map.app (op ⦋0⦌) y.1 from
            ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) y).trans hs.symm)
        exact (congrArg (prev.1.app (op ⦋0⦌)) h₂).trans
          (ConcreteCategory.congr_hom (congr_app prev.2.1 (op ⦋0⦌)) s)
      have vertex (k : Fin (d + 1)) : c.map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) =
          B.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op c.simplex :=
        yonedaEquiv_symm_app_objEquiv_symm _ _
      cases d with
      | zero =>
        refine absurd ?_ hc
        have h₀ (k : Fin 1) : B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ k).op c.simplex = c.simplex := by
          rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ k = 𝟙 _ from Subsingleton.elim _ _]
          exact ConcreteCategory.congr_hom (B.map_id _) _
        obtain ⟨y, hy, -⟩ := h 0 _ hc
        rw [h₀] at hy
        exact hy ▸ y.2
      | succ n =>
        obtain ⟨y, hy, hfin⟩ := h (n + 1) _ hc
        have hcomm : (c.ιSigmaBoundary ≫ t i (n + 1) ≫ prev.1) ≫ p =
            (boundary (n + 1)).ι ≫ c.map ≫ b := by
          rw [Category.assoc, Category.assoc, prev.2.2, ← Category.assoc, ← Category.assoc, h₁,
            Category.assoc]
        exact hfin n _ (c.map ≫ b) hcomm (val (boundaryLastVertex n) y (hy.trans (vertex _).symm))
    choose cellLift hl hp using lifts
    have hw : t i d ≫ prev.1 = l i d ≫ Sigma.desc cellLift := by
      ext c : 1
      rw [c.ι_l_assoc, Sigma.ι_comp_desc]
      exact (hl c).symm
    let next : (skeletonOfMono i (d + 1) : SSet.{u}) ⟶ Y :=
      (isPushout i d).desc prev.1 (Sigma.desc cellLift) hw
    have hnext_p : next ≫ p = inc (d + 1) ≫ b := by
      apply (isPushout i d).hom_ext
      · rw [IsPushout.inl_desc_assoc, prev.2.2]
        rfl
      · rw [IsPushout.inr_desc_assoc]
        ext c : 1
        rw [Sigma.ι_comp_desc_assoc, hp c, ← Category.assoc, ← Category.assoc]
        congr 1
        exact c.ι_b_ι.symm
    refine ⟨⟨next, (congrArg (old d ≫ ·) ((isPushout i d).inl_desc prev.1 _ hw)).trans prev.2.1,
      hnext_p⟩, (isPushout i d).inl_desc _ _ _⟩
  let build : ∀ d : ℕ, Stage d := Nat.rec start fun d prev ↦ (advance d prev).choose
  let c : Cocone cells.F := ⟨Y, NatTrans.ofSequence (fun d ↦ (build d).1) fun d ↦
    (advance d (build d)).choose_spec.trans (Category.comp_id _).symm⟩
  let F : B ⟶ Y := cells.isColimit.desc c
  refine ⟨F, (congrArg (old 0 ≫ ·) (cells.isColimit.fac c 0)).trans (build 0).2.1, ?_⟩
  apply cells.isColimit.hom_ext
  intro d
  rw [cells.isColimit.fac_assoc]
  exact (build d).2.2

/-- A section `A : B ⟶ Y` of `q : Y ⟶ B` whose values at all vertices of `B` are `q`-relatively
final is a final object of the section space `overMappingSpace (Over.mk (𝟙 B)) (Over.mk q)`. -/
theorem isFinal_sectionSpace_of_isRelativelyFinal {B Y : SSet.{u}} {q : Y ⟶ B}
    (vA : (overMappingSpace (Over.mk (𝟙 B)) (Over.mk q)) _⦋0⦌)
    (hA : ∀ b : B _⦋0⦌,
      IsRelativelyFinal q ((overMappingSpaceVertexEquiv (Over.mk (𝟙 B)) (Over.mk q) vA).left.app
        (op ⦋0⦌) b)) :
    IsFinal (overMappingSpace (Over.mk (𝟙 B)) (Over.mk q)) vA := by
  intro m a ha
  let A : B ⟶ Y := (overMappingSpaceVertexEquiv (Over.mk (𝟙 B)) (Over.mk q) vA).left
  let eqv := overMappingSpaceHomEquiv (Over.mk (𝟙 B)) (Over.mk q)
  have hnat {K₁ K₂ : SSet.{u}} (u : K₁ ⟶ K₂)
      (g : K₂ ⟶ overMappingSpace (Over.mk (𝟙 B)) (Over.mk q)) :
      (eqv K₁ (u ≫ g)).val = (B ◁ u) ≫ (eqv K₂ g).val := by
    change uncurry ((u ≫ g) ≫ pullback.fst _ _) = (B ◁ u) ≫ uncurry (g ≫ pullback.fst _ _)
    rw [Category.assoc, uncurry_natural_left]
    rfl
  let F : B ⊗ (∂Δ[m + 1] : SSet.{u}) ⟶ Y := (eqv (∂Δ[m + 1] : SSet.{u}) a).val
  have hFq : F ≫ q = fst B (∂Δ[m + 1] : SSet.{u}) := by
    simpa [Category.comp_id] using (eqv (∂Δ[m + 1] : SSet.{u}) a).property
  let S : (B ⊗ (Δ[m + 1] : SSet.{u})).Subcomplex :=
    { obj d := { x | x.2 ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d }
      map g x hx := (∂Δ[m + 1]).map g hx }
  let eS : (S : SSet.{u}) ≅ B ⊗ (∂Δ[m + 1] : SSet.{u}) :=
    { hom :=
        { app d := ↾fun x ↦ (x.1.1, ⟨x.1.2, x.2⟩)
          naturality _ _ _ := rfl }
      inv :=
        { app d := ↾fun x ↦ ⟨(x.1, x.2.1), x.2.2⟩
          naturality _ _ _ := rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have heS_ι : eS.inv ≫ S.ι = B ◁ (boundary (m + 1)).ι := rfl
  have hF_last (b : B _⦋0⦌) :
      F.app (op ⦋0⦌) (b, boundaryLastVertex m) = A.app (op ⦋0⦌) b := by
    have hpt : (SSet.const (boundaryLastVertex m) : (Δ[0] : SSet.{u}) ⟶ ∂Δ[m + 1]) ≫ a =
        SSet.yonedaEquiv.symm vA := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, ha, Equiv.apply_symm_apply]
    have h1 : (B ◁ SSet.const (boundaryLastVertex m)) ≫ F =
        (eqv Δ[0] (SSet.yonedaEquiv.symm vA)).val := by
      rw [← hpt, hnat]
    have h2 : lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫
        (eqv Δ[0] (SSet.yonedaEquiv.symm vA)).val = A := by
      change lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫
        (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv q (𝟙 B) Δ[0]
          (SSet.yonedaEquiv.symm vA)).val = _
      rfl
    have h12 : lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫
        (B ◁ SSet.const (boundaryLastVertex m)) ≫ F = A := by
      rw [h1]; exact h2
    exact ConcreteCategory.congr_hom (congr_app h12 (op ⦋0⦌)) b
  obtain ⟨L, hLF, hLq⟩ := exists_extension_over_of_isRelativelyFinal S (eS.hom ≫ F)
    (fst B Δ[m + 1]) (by
      rw [Category.assoc, hFq]
      rfl) fun k x hx ↦ by
    have hsurj : Function.Surjective (stdSimplex.objEquiv x.2).toOrderHom := by
      intro i
      by_contra hni
      refine hx ?_
      change x.2 ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋k⦌)
      rw [mem_boundary_iff_notMem_range]
      exact ⟨i, hni⟩
    obtain ⟨j, hj⟩ := hsurj (Fin.last (m + 1))
    have hlast : (stdSimplex.objEquiv x.2).toOrderHom (Fin.last k) = Fin.last (m + 1) :=
      le_antisymm (Fin.le_last _) (hj ▸ (stdSimplex.objEquiv x.2).toOrderHom.monotone (Fin.le_last j))
    let b0 : B _⦋0⦌ := B.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)).op x.1
    refine ⟨⟨(b0, (boundary (m + 1)).ι.app (op ⦋0⦌) (boundaryLastVertex m)),
      (boundaryLastVertex m).property⟩, ?_, ?_⟩
    · apply Prod.ext
      · rfl
      · apply stdSimplex.obj₀Equiv.injective
        change Fin.last (m + 1) = (stdSimplex.objEquiv x.2).toOrderHom (Fin.last k)
        exact hlast.symm
    · change IsRelativelyFinal q (F.app (op ⦋0⦌) (b0, boundaryLastVertex m))
      rw [hF_last b0]
      exact hA b0
  refine ⟨(eqv Δ[m + 1]).symm ⟨L, by simpa [Category.comp_id] using hLq⟩, ?_⟩
  apply (eqv (∂Δ[m + 1] : SSet.{u})).injective
  apply Subtype.ext
  rw [hnat, Equiv.apply_symm_apply]
  change (B ◁ (boundary (m + 1)).ι) ≫ L = F
  rw [← heS_ι, Category.assoc, hLF, Iso.inv_hom_id_assoc]

/-- A final object of `X` that lies in a full subcomplex `fullSubcategory X P` is also final in
`fullSubcategory X P`. -/
theorem isFinal_fullSubcategory_of_isFinal {X : SSet.{u}} (P : ObjectProperty X.HomotopyCategory)
    (y : (fullSubcategory X P : SSet.{u}) _⦋0⦌) (hy : IsFinal X y.1) :
    IsFinal (fullSubcategory X P : SSet.{u}) y := by
  intro n a ha
  obtain ⟨l, hl⟩ := hy n (a ≫ (fullSubcategory X P).ι) (congrArg Subtype.val ha)
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (s : (Δ[n + 1] : SSet.{u}).obj d),
      l.app d s ∈ (fullSubcategory X P).obj d := by
    intro d s
    rw [HigherToposTheory.mem_fullSubcategory_obj]
    intro v
    let w0 : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := (Δ[n + 1] : SSet.{u}).map v.op s
    have hw0 : w0 ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [mem_boundary_iff_notMem_range]
      by_contra hall
      push Not at hall
      have hle := Fintype.card_le_of_surjective _ hall
      simp at hle
    have heq : X.map v.op (l.app d s) = (a.app (op ⦋0⦌) ⟨w0, hw0⟩).1 := by
      have hn : l.app (op ⦋0⦌) ((Δ[n + 1] : SSet.{u}).map v.op s) = X.map v.op (l.app d s) :=
        ConcreteCategory.congr_hom (l.naturality v.op) s
      have hhl : l.app (op ⦋0⦌) w0 = (a.app (op ⦋0⦌) ⟨w0, hw0⟩).1 :=
        ConcreteCategory.congr_hom (congr_app hl (op ⦋0⦌)) ⟨w0, hw0⟩
      exact hn.symm.trans hhl
    rw [heq]
    exact (HigherToposTheory.mem_fullSubcategory_obj_zero P _).1 (a.app (op ⦋0⦌) ⟨w0, hw0⟩).2
  have hle : Subcomplex.range l ≤ fullSubcategory X P := by
    rintro d _ ⟨s, rfl⟩
    exact hmem d s
  refine ⟨SSet.Subcomplex.lift l hle, ?_⟩
  apply (cancel_mono (fullSubcategory X P).ι).1
  rw [Category.assoc, SSet.Subcomplex.lift_ι, hl]

/-- In a coCartesian fibration `p : X ⟶ Y` of quasicategories, an object that is final in its
strict fiber is final relative to `p`. -/
theorem isRelativelyFinal_of_isFinal_strictFiber {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ Y} (hp : IsCocartesianFibration p) {s : Y _⦋0⦌}
    (x : (strictFiber p s) _⦋0⦌) (hx : IsFinal (strictFiber p s) x) :
    IsRelativelyFinal p ((pullback.fst p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ Y)).app (op ⦋0⦌) x) := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : (strictFiber p s).Quasicategory := quasicategory_strictFiber s
  let J := PEmpty.{u + 1}
  have hJ : IsInitial (nerve (Discrete J)) :=
    SSet.isInitialOfNotNonempty (by rintro ⟨z⟩; exact (z.obj 0).as.elim)
  obtain ⟨c, ⟨hc, -⟩, -⟩ := existsUnique_discreteCone (J := J) x isEmptyElim isEmptyElim
  have hlim : HigherToposTheory.IsLimitDiagram c := by
    rw [HigherToposTheory.isLimitDiagram_iff_isFinal_of_isInitial hJ c]
    change IsFinal (strictFiber p s)
      (SSet.yonedaEquiv (HigherToposTheory.simplicialLeftConePoint.app _ ≫ c))
    rw [hc, SSet.yonedaEquiv_const]
    exact hx
  have hrel := (isLimitDiagram_fiber_iff_isRelativeLimitDiagram hp s
    (IsPullback.of_hasPullback p (SSet.const s)) c).1 hlim
  rw [← isRelativeProduct_iff_isRelativelyFinal (J := J) (f := isEmptyElim)]
  exact (isRelativeProduct_iff (c := c ≫ pullback.fst p (SSet.const s))
    (by rw [← Category.assoc, hc, SSet.const_comp]) isEmptyElim).2 hrel

end SectionFinality

/-! ### The associative and left-module categories of operators -/

/-- Objects of the ordinary category `Assoc⊗` (HA Remark 4.1.1.4). -/
structure AssocObj : Type u where
  base : FinitePointed.{u}

/-- Morphisms of `Assoc⊗`: pointed maps with a duplicate-free list ordering each fiber. -/
def AssocHom (X Y : AssocObj.{u}) : Type u :=
  { p : (X.base ⟶ Y.base) × (ULift.{u} (Fin Y.base.arity) → List (ULift.{u} (Fin X.base.arity))) //
    (∀ j, (p.2 j).Nodup) ∧ ∀ j i, i ∈ p.2 j ↔ p.1.toFun (some i) = some j }

def assocId (X : AssocObj.{u}) : AssocHom X X :=
  ⟨(𝟙 X.base, fun j ↦ [j]),
    ⟨fun _ ↦ List.nodup_singleton _, fun j i ↦ by simp [CategoryStruct.id, Pointed.Hom.id]⟩⟩

def assocComp {X Y Z : AssocObj.{u}} (α : AssocHom X Y) (β : AssocHom Y Z) : AssocHom X Z :=
  ⟨(α.1.1 ≫ β.1.1, fun k ↦ (β.1.2 k).flatMap α.1.2),
    ⟨fun k ↦ List.nodup_flatMap.2 ⟨fun j _ ↦ α.2.1 j,
      (β.2.1 k).imp fun {j1 j2} hne i hi1 hi2 ↦
        hne (Option.some.inj (((α.2.2 j1 i).1 hi1).symm.trans ((α.2.2 j2 i).1 hi2)))⟩,
    fun k i ↦ by
      simp only [List.mem_flatMap, α.2.2, β.2.2]
      constructor
      · rintro ⟨j, hj, hi⟩; change β.1.1.toFun (α.1.1.toFun (some i)) = some k; rw [hi, hj]
      · intro h
        change β.1.1.toFun (α.1.1.toFun (some i)) = some k at h
        cases h1 : α.1.1.toFun (some i) with
        | none => rw [h1, β.1.1.map_point] at h; cases h
        | some j => exact ⟨j, by rwa [h1] at h, rfl⟩⟩⟩

instance instCategoryAssocObj : SmallCategory AssocObj.{u} where
  Hom := AssocHom
  id := assocId
  comp := @assocComp
  id_comp α := Subtype.ext (Prod.ext (Category.id_comp α.1.1)
    (funext fun j ↦ by simp [assocComp, assocId]))
  comp_id α := Subtype.ext (Prod.ext (Category.comp_id α.1.1)
    (funext fun j ↦ by simp [assocComp, assocId]))
  assoc α β γ := Subtype.ext (Prod.ext (Category.assoc α.1.1 β.1.1 γ.1.1)
    (funext fun k ↦ by simp [assocComp, List.flatMap_assoc]))

/-- Objects of the ordinary category `LM⊗` (HA Notation 4.2.1.6). -/
structure LMObj : Type u where
  base : FinitePointed.{u}
  isModule : ULift.{u} (Fin base.arity) → Bool

/-- Morphisms of `LM⊗` (HA Notation 4.2.1.6). -/
def LMHom (X Y : LMObj.{u}) : Type u :=
  { α : AssocHom ⟨X.base⟩ ⟨Y.base⟩ //
    (∀ i j, X.isModule i = true → α.1.1.toFun (some i) = some j → Y.isModule j = true) ∧
    ∀ j, Y.isModule j = true →
      ∃ (es : List (ULift.{u} (Fin X.base.arity))) (m : ULift.{u} (Fin X.base.arity)),
        α.1.2 j = es ++ [m] ∧ (∀ i ∈ es, X.isModule i = false) ∧ X.isModule m = true }

def lmId (X : LMObj.{u}) : LMHom X X :=
  ⟨assocId ⟨X.base⟩,
    ⟨fun i j h1 h2 ↦ by
      simp only [assocId, CategoryStruct.id, Pointed.Hom.id, id_eq, Option.some.injEq] at h2
      subst h2; exact h1,
    fun j hj ↦ ⟨[], j, rfl, (fun _ h ↦ by cases h), hj⟩⟩⟩

def lmComp {X Y Z : LMObj.{u}} (α : LMHom X Y) (β : LMHom Y Z) : LMHom X Z :=
  ⟨assocComp α.1 β.1,
    ⟨fun i k hi hik ↦ by
      change β.1.1.1.toFun (α.1.1.1.toFun (some i)) = some k at hik
      cases h1 : α.1.1.1.toFun (some i) with
      | none => rw [h1, β.1.1.1.map_point] at hik; cases hik
      | some j => exact β.2.1 j k (α.2.1 i j hi h1) (by rwa [h1] at hik),
    fun k hk ↦ by
      obtain ⟨es2, j0, hβ, hes2, hj0⟩ := β.2.2 k hk
      obtain ⟨es1, m0, hα, hes1, hm0⟩ := α.2.2 j0 hj0
      refine ⟨es2.flatMap α.1.1.2 ++ es1, m0, ?_, ?_, hm0⟩
      · change (β.1.1.2 k).flatMap α.1.1.2 = _
        rw [hβ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hα, List.append_assoc]
      · intro i hi
        rcases List.mem_append.1 hi with hi2 | hi1
        · rw [List.mem_flatMap] at hi2
          obtain ⟨j, hj, hij⟩ := hi2
          cases hx : X.isModule i with
          | false => rfl
          | true =>
            have htrue := α.2.1 i j hx ((α.1.2.2 j i).1 hij)
            exact absurd (htrue.symm.trans (hes2 j hj)) (by decide)
        · exact hes1 i hi1⟩⟩

instance instCategoryLMObj : SmallCategory LMObj.{u} where
  Hom := LMHom
  id := lmId
  comp := @lmComp
  id_comp α := Subtype.ext (Subtype.ext (Prod.ext (Category.id_comp α.1.1.1)
    (funext fun j ↦ by simp [lmComp, lmId, assocComp, assocId])))
  comp_id α := Subtype.ext (Subtype.ext (Prod.ext (Category.comp_id α.1.1.1)
    (funext fun j ↦ by simp [lmComp, lmId, assocComp, assocId])))
  assoc α β γ := Subtype.ext (Subtype.ext (Prod.ext (Category.assoc α.1.1.1 β.1.1.1 γ.1.1.1)
    (funext fun k ↦ by simp [lmComp, assocComp, List.flatMap_assoc])))

abbrev assocForget : AssocObj.{u} ⥤ FinitePointed.{u} where
  obj X := X.base
  map α := α.1.1

abbrev lmToAssoc : LMObj.{u} ⥤ AssocObj.{u} where
  obj X := ⟨X.base⟩
  map α := α.1

abbrev assocToLM : AssocObj.{u} ⥤ LMObj.{u} where
  obj X := ⟨X.base, fun _ ↦ false⟩
  map α := ⟨α, ⟨fun _ _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩⟩

abbrev lmForget : LMObj.{u} ⥤ FinitePointed.{u} := lmToAssoc ⋙ assocForget

abbrev Assoc : SSet.{u} := nerve AssocObj.{u}
abbrev LM : SSet.{u} := nerve LMObj.{u}
def assocMap : Assoc.{u} ⟶ FinitePointed.nerve.{u} := nerveMap assocForget
def lmMap : LM.{u} ⟶ FinitePointed.nerve.{u} := nerveMap lmForget
def assocIncl : Assoc.{u} ⟶ LM.{u} := nerveMap assocToLM

abbrev objA : LMObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ false⟩
abbrev objM : LMObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ true⟩
abbrev objColor (b : Bool) : LMObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ b⟩

/-! ### `Assoc⊗` and `LM⊗` are ∞-operads -/

theorem exists_preimage_inert {M N : FinitePointed.{u}} {f : M ⟶ N}
    (hf : FinitePointed.IsInert f) (j : ULift.{u} (Fin N.arity)) :
    ∃ i : ULift.{u} (Fin M.arity), f.toFun (some i) = some j := by
  obtain ⟨_ | i, hx, -⟩ := hf j
  · exact absurd (f.map_point.symm.trans hx) (Option.some_ne_none j).symm
  · exact ⟨i, hx⟩

def inertPreimage {M N : FinitePointed.{u}} {f : M ⟶ N}
    (hf : FinitePointed.IsInert f) (j : ULift.{u} (Fin N.arity)) : ULift.{u} (Fin M.arity) :=
  (exists_preimage_inert hf j).choose

theorem toFun_inertPreimage {M N : FinitePointed.{u}} {f : M ⟶ N}
    (hf : FinitePointed.IsInert f) (j : ULift.{u} (Fin N.arity)) :
    f.toFun (some (inertPreimage hf j)) = some j :=
  (exists_preimage_inert hf j).choose_spec

theorem inertPreimage_eq {M N : FinitePointed.{u}} {f : M ⟶ N}
    (hf : FinitePointed.IsInert f) {i : ULift.{u} (Fin M.arity)} {j : ULift.{u} (Fin N.arity)}
    (h : f.toFun (some i) = some j) : inertPreimage hf j = i :=
  Option.some.inj ((hf j).unique (toFun_inertPreimage hf j) h)

/-- Canonical lift of an inert morphism in `AssocObj`. -/
def assocOfInert {M N : FinitePointed.{u}} (f : M ⟶ N) (hf : FinitePointed.IsInert f) :
    (⟨M⟩ : AssocObj.{u}) ⟶ ⟨N⟩ :=
  ⟨(f, fun j ↦ [inertPreimage hf j]),
    ⟨fun _ ↦ List.nodup_singleton _, fun j i ↦ by
      simp only [List.mem_singleton]
      exact ⟨fun h ↦ h ▸ toFun_inertPreimage hf j, fun h ↦ (inertPreimage_eq hf h).symm⟩⟩⟩

private theorem assocHom_isHomLift_iff {X Y : AssocObj.{u}} {f : X.base ⟶ Y.base}
    (φ : X ⟶ Y) : assocForget.IsHomLift f φ ↔ φ.1.1 = f :=
  ⟨fun h ↦ (@IsHomLift.eq_of_isHomLift _ _ _ _ assocForget X Y f φ h).symm,
    fun h ↦ h ▸ IsHomLift.map (p := assocForget) φ⟩

private theorem assoc_list_eq_singleton_of_inert {X Y : AssocObj.{u}} (φ : X ⟶ Y)
    (hφ : FinitePointed.IsInert φ.1.1) (j : ULift.{u} (Fin Y.base.arity)) :
    φ.1.2 j = [inertPreimage hφ j] := by
  have hmem : ∀ i, i ∈ φ.1.2 j ↔ i = inertPreimage hφ j := fun i ↦
    (φ.2.2 j i).trans ⟨fun h ↦ (inertPreimage_eq hφ h).symm,
      fun h ↦ h ▸ toFun_inertPreimage hφ j⟩
  cases hl : φ.1.2 j with
  | nil =>
    have := (hmem (inertPreimage hφ j)).2 rfl
    simp [hl] at this
  | cons a t =>
    have ha : a = inertPreimage hφ j := (hmem a).1 (by rw [hl]; exact List.mem_cons_self)
    subst ha
    cases t with
    | nil => rfl
    | cons b t' =>
      have hb : b = inertPreimage hφ j :=
        (hmem b).1 (by rw [hl]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      subst hb
      have hnd := φ.2.1 j
      rw [hl] at hnd
      exact absurd List.mem_cons_self (List.nodup_cons.1 hnd).1

/-- Every morphism in `AssocObj` over an inert morphism is strongly coCartesian. -/
theorem isStronglyCocartesian_assoc_of_inert {X Y : AssocObj.{u}} (φ : X ⟶ Y)
    (hφ : FinitePointed.IsInert φ.1.1) :
    assocForget.IsStronglyCocartesian φ.1.1 φ where
  toIsHomLift := IsHomLift.map (p := assocForget) φ
  universal_property' {Z} g ψ hψ := by
    have hψ' : ψ.1.1 = φ.1.1 ≫ g := (assocHom_isHomLift_iff ψ).1 hψ
    have hφlist : ∀ j, φ.1.2 j = [inertPreimage hφ j] := assoc_list_eq_singleton_of_inert φ hφ
    have hmap : ∀ (k : ULift.{u} (Fin Z.base.arity)) (i : ULift.{u} (Fin X.base.arity)),
        i ∈ ψ.1.2 k → ∃ j, φ.1.1.toFun (some i) = some j ∧ g.toFun (some j) = some k := by
      intro k i hi
      have h := (ψ.2.2 k i).1 hi
      rw [hψ'] at h
      change g.toFun (φ.1.1.toFun (some i)) = some k at h
      cases h1 : φ.1.1.toFun (some i) with
      | none =>
        rw [h1] at h
        exact absurd (g.map_point.symm.trans h) (Option.some_ne_none k).symm
      | some j => exact ⟨j, rfl, by rwa [h1] at h⟩
    let liftList (k : ULift.{u} (Fin Z.base.arity)) : List (ULift.{u} (Fin Y.base.arity)) :=
      (ψ.1.2 k).filterMap fun i ↦ φ.1.1.toFun (some i)
    have hflat (k) : (liftList k).flatMap φ.1.2 = ψ.1.2 k := by
      dsimp only [liftList]
      have hsub : ∀ l : List (ULift.{u} (Fin X.base.arity)),
          (∀ i ∈ l, ∃ j, φ.1.1.toFun (some i) = some j) →
          (l.filterMap fun i ↦ φ.1.1.toFun (some i)).flatMap φ.1.2 = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a t ih =>
          obtain ⟨j, hj⟩ := hl a List.mem_cons_self
          simp only [List.filterMap_cons, hj, List.flatMap_cons, hφlist j,
            inertPreimage_eq hφ hj, List.cons_append, List.nil_append]
          congr 1
          exact ih fun i hi ↦ hl i (List.mem_cons_of_mem a hi)
      exact hsub (ψ.1.2 k) fun i hi ↦ let ⟨j, hj, _⟩ := hmap k i hi; ⟨j, hj⟩
    let χ : Y ⟶ Z := ⟨(g, liftList),
      ⟨fun k ↦ by
        have hnd : ((liftList k).flatMap φ.1.2).Nodup := hflat k ▸ ψ.2.1 k
        have hmap_eq : (liftList k).flatMap φ.1.2 = (liftList k).map (inertPreimage hφ) := by
          induction (liftList k) with
          | nil => rfl
          | cons a t ih =>
            simp only [List.flatMap_cons, hφlist a, List.cons_append, List.nil_append,
              List.map_cons, ih]
        rw [hmap_eq] at hnd
        exact List.Nodup.of_map (inertPreimage hφ) hnd,
      fun k j ↦ by
        simp only [liftList, List.mem_filterMap, ψ.2.2, hψ']
        constructor
        · rintro ⟨i, hi, hij⟩
          change g.toFun (φ.1.1.toFun (some i)) = some k at hi
          rwa [hij] at hi
        · intro hgj
          refine ⟨inertPreimage hφ j, ?_, toFun_inertPreimage hφ j⟩
          change g.toFun (φ.1.1.toFun (some (inertPreimage hφ j))) = some k
          rw [toFun_inertPreimage hφ j, hgj]⟩⟩
    refine ⟨χ, ⟨(assocHom_isHomLift_iff χ).2 rfl, Subtype.ext (Prod.ext hψ'.symm
      (funext fun k ↦ hflat k))⟩, fun χ' ⟨h1, h2⟩ ↦ ?_⟩
    have hg : χ'.1.1 = g := (assocHom_isHomLift_iff χ').1 h1
    apply Subtype.ext; apply Prod.ext hg; funext k
    have hflat' : (χ'.1.2 k).flatMap φ.1.2 = ψ.1.2 k :=
      congrFun (congrArg (fun α : X ⟶ Z ↦ α.1.2) h2) k
    have hmap_eq (l : List (ULift.{u} (Fin Y.base.arity))) :
        (l.flatMap φ.1.2).filterMap (fun i ↦ φ.1.1.toFun (some i)) = l := by
      induction l with
      | nil => rfl
      | cons a t ih =>
        rw [List.flatMap_cons, hφlist a, List.cons_append, List.nil_append, List.filterMap_cons,
          toFun_inertPreimage hφ a, ih]
    rw [← hmap_eq (χ'.1.2 k), hflat']

/-- `Assoc⊗ ⟶ N(Fin∗)` is an ∞-operad. -/
theorem isInfinityOperad_assocMap : IsInfinityOperad assocMap.{u} := by
  refine isInfinityOperad_nerveMap assocForget (fun a N f hf ↦ ?_) (fun b ↦ ?_) (fun N z hz ↦ ?_)
  · exact ⟨⟨N⟩, assocOfInert f hf, isStronglyCocartesian_assoc_of_inert (assocOfInert f hf) hf⟩
  · let e (i : ULift.{u} (Fin b.base.arity)) : b ⟶ ⟨FinitePointed.obj 1⟩ :=
      assocOfInert (FinitePointed.ρ b.base i) (FinitePointed.isInert_ρ b.base i)
    refine ⟨fun _ ↦ ⟨FinitePointed.obj 1⟩, e,
      fun i ↦ isStronglyCocartesian_assoc_of_inert (e i) (FinitePointed.isInert_ρ b.base i),
      fun a f g hg ↦ ?_⟩
    have hg1 (i) : (g i).1.1 = f ≫ FinitePointed.ρ b.base i := (assocHom_isHomLift_iff (g i)).1 (hg i)
    have hρ (i x) : (f ≫ FinitePointed.ρ b.base i).toFun (some x) = some ⟨0⟩ ↔
        f.toFun (some x) = some i := FinitePointed.comp_ρ_toFun_eq_some_iff f i ⟨0⟩ (some x)
    let h : a ⟶ b := ⟨(f, fun i ↦ (g i).1.2 ⟨0⟩),
      ⟨fun i ↦ (g i).2.1 ⟨0⟩, fun i x ↦ by
        refine ((g i).2.2 ⟨0⟩ x).trans ?_
        rw [hg1 i]
        exact hρ i x⟩⟩
    have he_list (i) : (e i).1.2 ⟨0⟩ = [i] := by
      have h0 := assoc_list_eq_singleton_of_inert (e i) (FinitePointed.isInert_ρ b.base i) ⟨0⟩
      rw [h0]; congr 1
      exact inertPreimage_eq (FinitePointed.isInert_ρ b.base i)
        ((FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 b.base) i ⟨0⟩ (some i)).2 rfl)
    refine ⟨h, ⟨(assocHom_isHomLift_iff h).2 rfl, fun i ↦ Subtype.ext (Prod.ext (hg1 i).symm
      (funext fun j ↦ ?_))⟩, fun h' ⟨hh1, hh2⟩ ↦ ?_⟩
    · have hj : j = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
      subst hj
      change ((e i).1.2 ⟨0⟩).flatMap h.1.2 = (g i).1.2 ⟨0⟩
      rw [he_list i, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    · apply Subtype.ext; apply Prod.ext ((assocHom_isHomLift_iff h').1 hh1); funext i
      have hcomp := congrFun (congrArg (fun α : a ⟶ ⟨FinitePointed.obj 1⟩ ↦ α.1.2) (hh2 i)) ⟨0⟩
      change ((e i).1.2 ⟨0⟩).flatMap h'.1.2 = (g i).1.2 ⟨0⟩ at hcomp
      rw [he_list i, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hcomp
      exact hcomp
  · have hz' : z = fun _ ↦ ⟨FinitePointed.obj 1⟩ := funext fun i ↦ by
      cases hzi : z i with
      | mk base =>
        have hb : base = FinitePointed.obj 1 := by simpa [hzi] using hz i
        subst hb; rfl
    subst hz'
    exact ⟨⟨N⟩, fun i ↦ assocOfInert (FinitePointed.ρ N i) (FinitePointed.isInert_ρ N i), rfl,
      fun i ↦ isStronglyCocartesian_assoc_of_inert
        (assocOfInert (FinitePointed.ρ N i) (FinitePointed.isInert_ρ N i))
        (FinitePointed.isInert_ρ N i)⟩

/-- Canonical lift of an inert morphism in `LMObj` when colors match. -/
def lmOfInert {X Y : LMObj.{u}} (f : X.base ⟶ Y.base) (hf : FinitePointed.IsInert f)
    (hcol : ∀ i j, f.toFun (some i) = some j → X.isModule i = Y.isModule j) : X ⟶ Y :=
  ⟨assocOfInert f hf,
    ⟨fun i j hi hij ↦ (hcol i j hij).symm.trans hi,
    fun j hj ↦ ⟨[], inertPreimage hf j, rfl, (fun _ h ↦ by cases h),
      (hcol _ j (toFun_inertPreimage hf j)).trans hj⟩⟩⟩

private theorem lmHom_isHomLift_iff {X Y : LMObj.{u}} {f : X.base ⟶ Y.base}
    (φ : X ⟶ Y) : lmForget.IsHomLift f φ ↔ φ.1.1.1 = f :=
  ⟨fun h ↦ (@IsHomLift.eq_of_isHomLift _ _ _ _ lmForget X Y f φ h).symm,
    fun h ↦ h ▸ IsHomLift.map (p := lmForget) φ⟩

/-- Every morphism in `LMObj` over an inert morphism is strongly coCartesian. -/
theorem isStronglyCocartesian_lm_of_inert {X Y : LMObj.{u}} (φ : X ⟶ Y)
    (hφ : FinitePointed.IsInert φ.1.1.1) :
    lmForget.IsStronglyCocartesian (lmForget.map φ) φ where
  universal_property' {Z} g ψ hψ := by
    have hs := isStronglyCocartesian_assoc_of_inert φ.1 hφ
    have hψ' : ψ.1.1.1 = φ.1.1.1 ≫ g := (lmHom_isHomLift_iff ψ).1 hψ
    have : assocForget.IsHomLift (assocForget.map φ.1 ≫ g) ψ.1 :=
      (assocHom_isHomLift_iff ψ.1).2 hψ'
    obtain ⟨χ, ⟨hχ1, hχ2⟩, huniq⟩ := hs.universal_property' (b' := ⟨Z.base⟩) g ψ.1
    have hχg : χ.1.1 = g := (assocHom_isHomLift_iff χ).1 hχ1
    have hφlist : ∀ j, φ.1.1.2 j = [inertPreimage hφ j] := assoc_list_eq_singleton_of_inert φ.1 hφ
    have hcol : ∀ j, X.isModule (inertPreimage hφ j) = Y.isModule j := fun j ↦ by
      cases hy : Y.isModule j with
      | false =>
        cases hx : X.isModule (inertPreimage hφ j) with
        | false => rfl
        | true =>
          exact absurd ((φ.2.1 _ j hx (toFun_inertPreimage hφ j)).symm.trans hy) (by decide)
      | true =>
        obtain ⟨es, m, hlist, _, hm⟩ := φ.2.2 j hy
        rw [hφlist j] at hlist
        cases es with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, and_true] at hlist
          exact hlist ▸ hm
        | cons a t =>
          exact absurd (congrArg List.length hlist) (by simp)
    have hψlist (k) : ψ.1.1.2 k = (χ.1.2 k).map (inertPreimage hφ) := by
      have hcomp := congrFun (congrArg (fun α : (⟨X.base⟩ : AssocObj) ⟶ ⟨Z.base⟩ ↦ α.1.2) hχ2) k
      rw [← hcomp]
      change (χ.1.2 k).flatMap φ.1.1.2 = _
      induction (χ.1.2 k) with
      | nil => rfl
      | cons a t ih =>
        simp only [List.flatMap_cons, hφlist a, List.cons_append, List.nil_append,
          List.map_cons, ih]
    let χ' : Y ⟶ Z := ⟨χ,
      ⟨fun j k hj hjk ↦ by
        have hx : X.isModule (inertPreimage hφ j) = true := (hcol j).trans hj
        refine ψ.2.1 _ k hx ?_
        rw [hψ']
        change g.toFun (φ.1.1.1.toFun (some (inertPreimage hφ j))) = some k
        rw [toFun_inertPreimage hφ j, ← hχg]; exact hjk,
      fun k hk ↦ by
        obtain ⟨es, m, hlist, hes, hm⟩ := ψ.2.2 k hk
        rw [hψlist k] at hlist
        have hlen : (χ.1.2 k).length = es.length + 1 := by
          have := congrArg List.length hlist
          simpa using this
        have hne : χ.1.2 k ≠ [] := by intro h; simp [h] at hlen
        have hdl : ((χ.1.2 k).dropLast.map (inertPreimage hφ)) ++
            [inertPreimage hφ ((χ.1.2 k).getLast hne)] = es ++ [m] := by
          rw [← List.map_singleton, ← List.map_append, List.dropLast_append_getLast hne, hlist]
        refine ⟨(χ.1.2 k).dropLast, (χ.1.2 k).getLast hne, (List.dropLast_append_getLast hne).symm,
          fun j hj ↦ ?_, ?_⟩
        · have heq : (χ.1.2 k).dropLast.map (inertPreimage hφ) = es :=
            List.append_inj_left' hdl (by simp)
          exact (hcol j).symm.trans (hes _ (heq ▸ List.mem_map_of_mem hj))
        · have hlast : inertPreimage hφ ((χ.1.2 k).getLast hne) = m :=
            List.singleton_injective (List.append_inj_right' hdl (by simp))
          exact (hcol _).symm.trans (hlast ▸ hm)⟩⟩
    refine ⟨χ', ⟨(lmHom_isHomLift_iff χ').2 hχg, Subtype.ext hχ2⟩, fun χ'' ⟨h1, h2⟩ ↦
      Subtype.ext (huniq χ''.1 ⟨(assocHom_isHomLift_iff χ''.1).2 ((lmHom_isHomLift_iff χ'').1 h1),
        congrArg Subtype.val h2⟩)⟩

/-- `LM⊗ ⟶ N(Fin∗)` is an ∞-operad. -/
theorem isInfinityOperad_lmMap : IsInfinityOperad lmMap.{u} := by
  refine isInfinityOperad_nerveMap lmForget (fun a N f hf ↦ ?_) (fun b ↦ ?_) (fun N z hz ↦ ?_)
  · let b : LMObj.{u} := ⟨N, fun j ↦ a.isModule (inertPreimage hf j)⟩
    let φ : a ⟶ b := lmOfInert f hf fun i j hij ↦ congrArg a.isModule (inertPreimage_eq hf hij).symm
    exact ⟨b, φ, isStronglyCocartesian_lm_of_inert φ hf⟩
  · let e (i : ULift.{u} (Fin b.base.arity)) : b ⟶ objColor (b.isModule i) :=
      lmOfInert (FinitePointed.ρ b.base i) (FinitePointed.isInert_ρ b.base i) fun k j hkj ↦ by
        have hk : k = i := Option.some.inj
          ((FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 b.base) i j (some k)).1 hkj)
        subst hk; rfl
    refine ⟨fun i ↦ objColor (b.isModule i), e,
      fun i ↦ isStronglyCocartesian_lm_of_inert (e i) (FinitePointed.isInert_ρ b.base i),
      fun a f g hg ↦ ?_⟩
    have hg1 (i) : (g i).1.1.1 = f ≫ FinitePointed.ρ b.base i :=
      (lmHom_isHomLift_iff (g i)).1 (hg i)
    have hρ (i x) : (f ≫ FinitePointed.ρ b.base i).toFun (some x) = some ⟨0⟩ ↔
        f.toFun (some x) = some i := FinitePointed.comp_ρ_toFun_eq_some_iff f i ⟨0⟩ (some x)
    let hA : (⟨a.base⟩ : AssocObj) ⟶ ⟨b.base⟩ :=
      ⟨(f, fun i ↦ (g i).1.1.2 ⟨0⟩),
        ⟨fun i ↦ (g i).1.2.1 ⟨0⟩, fun i x ↦ by
          refine ((g i).1.2.2 ⟨0⟩ x).trans ?_
          rw [hg1 i]
          exact hρ i x⟩⟩
    let h : a ⟶ b := ⟨hA,
      ⟨fun x i hx hxi ↦ (g i).2.1 x ⟨0⟩ hx (by rw [hg1 i, hρ]; exact hxi),
      fun i hi ↦ (g i).2.2 ⟨0⟩ hi⟩⟩
    have he_list (i) : (e i).1.1.2 ⟨0⟩ = [i] := by
      have h0 := assoc_list_eq_singleton_of_inert (e i).1 (FinitePointed.isInert_ρ b.base i) ⟨0⟩
      rw [h0]; congr 1
      exact inertPreimage_eq (FinitePointed.isInert_ρ b.base i)
        ((FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 b.base) i ⟨0⟩ (some i)).2 rfl)
    refine ⟨h, ⟨(lmHom_isHomLift_iff h).2 rfl, fun i ↦ Subtype.ext (Subtype.ext (Prod.ext (hg1 i).symm
      (funext fun j ↦ ?_)))⟩, fun h' ⟨hh1, hh2⟩ ↦ ?_⟩
    · have hj : j = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
      subst hj
      change ((e i).1.1.2 ⟨0⟩).flatMap h.1.1.2 = (g i).1.1.2 ⟨0⟩
      rw [he_list i, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    · apply Subtype.ext; apply Subtype.ext; apply Prod.ext ((lmHom_isHomLift_iff h').1 hh1); funext i
      have hcomp := congrFun
        (congrArg (fun α : a ⟶ objColor (b.isModule i) ↦ α.1.1.2) (hh2 i)) ⟨0⟩
      change ((e i).1.1.2 ⟨0⟩).flatMap h'.1.1.2 = (g i).1.1.2 ⟨0⟩ at hcomp
      rw [he_list i, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hcomp
      exact hcomp
  · have hcol : ∀ i, ∃ c : Bool, z i = objColor c := fun i ↦ by
      cases hzi : z i with
      | mk base ism =>
        have hb : base = FinitePointed.obj 1 := by simpa [hzi] using hz i
        subst hb
        refine ⟨ism ⟨0⟩, ?_⟩
        congr 1; funext k
        have hk : k = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
        subst hk; rfl
    choose col hcol using hcol
    let b : LMObj.{u} := ⟨N, col⟩
    have hzeq : z = fun i ↦ objColor (b.isModule i) := funext hcol
    rw [hzeq]
    let e (i : ULift.{u} (Fin N.arity)) : b ⟶ objColor (b.isModule i) :=
      lmOfInert (FinitePointed.ρ N i) (FinitePointed.isInert_ρ N i) fun k j hkj ↦ by
        have hk : k = i := Option.some.inj
          ((FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i j (some k)).1 hkj)
        subst hk; rfl
    exact ⟨b, e, rfl, fun i ↦ isStronglyCocartesian_lm_of_inert (e i) (FinitePointed.isInert_ρ N i)⟩

/-! ### Strict simplicial monoid actions and their operadic coCartesian fibrations -/

/-- A strict simplicial monoid `E` acting strictly on the left on a simplicial set `M`. -/
structure SimplicialMonoidAction where
  E : SSet.{u}
  M : SSet.{u}
  one : ∀ d : SimplexCategoryᵒᵖ, E.obj d
  mul : ∀ {d : SimplexCategoryᵒᵖ}, E.obj d → E.obj d → E.obj d
  act : ∀ {d : SimplexCategoryᵒᵖ}, E.obj d → M.obj d → M.obj d
  one_mul : ∀ {d} (f : E.obj d), mul (one d) f = f
  mul_one : ∀ {d} (f : E.obj d), mul f (one d) = f
  mul_assoc : ∀ {d} (a b c : E.obj d), mul (mul a b) c = mul a (mul b c)
  one_nat : ∀ {d₁ d₂} (θ : d₁ ⟶ d₂), E.map θ (one d₁) = one d₂
  mul_nat : ∀ {d₁ d₂} (θ : d₁ ⟶ d₂) (g f : E.obj d₁),
    E.map θ (mul g f) = mul (E.map θ g) (E.map θ f)
  act_one : ∀ {d} (x : M.obj d), act (one d) x = x
  act_mul : ∀ {d} (g f : E.obj d) (x : M.obj d), act (mul g f) x = act g (act f x)
  act_nat : ∀ {d₁ d₂} (θ : d₁ ⟶ d₂) (f : E.obj d₁) (x : M.obj d₁),
    M.map θ (act f x) = act (E.map θ f) (M.map θ x)

namespace SimplicialMonoidAction

variable (A : SimplicialMonoidAction.{u})

def combine {d : SimplexCategoryᵒᵖ} (u v : A.E.obj d ⊕ A.M.obj d) : A.E.obj d ⊕ A.M.obj d :=
  match u, v with
  | Sum.inl g, Sum.inl f => Sum.inl (A.mul g f)
  | Sum.inl g, Sum.inr x => Sum.inr (A.act g x)
  | Sum.inr x, _ => Sum.inr x

def fiberObj (X : LMObj.{u}) : SSet.{u} where
  obj d :=
    { x : ULift.{u} (Fin X.base.arity) → A.E.obj d ⊕ A.M.obj d //
      ∀ i, (x i).isRight = X.isModule i }
  map θ := ↾fun x ↦
    ⟨fun i ↦ Sum.map (A.E.map θ) (A.M.map θ) (x.1 i), fun i ↦ by
      cases h : x.1 i <;> simpa [h] using x.2 i⟩
  map_id d := by
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
    cases h : x.1 i <;> simp [h]
  map_comp θ₁ θ₂ := by
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
    cases h : x.1 i <;> simp [h]

def functor : LMObj.{u} ⥤ SSet.{u} where
  obj X := A.fiberObj X
  map {X Y} α :=
    { app := fun d ↦ ↾fun x ↦
        ⟨fun j ↦ ((α.1.1.2 j).map x.1).foldr A.combine (Sum.inl (A.one d)), fun j ↦ by
          have hfold : ∀ l : List (A.E.obj d ⊕ A.M.obj d),
              (l.foldr A.combine (Sum.inl (A.one d))).isRight = l.any Sum.isRight := by
            intro l; induction l with
            | nil => rfl
            | cons a t ih =>
              simp only [List.foldr_cons, List.any_cons, ← ih]
              cases a <;> cases (t.foldr A.combine (Sum.inl (A.one d))) <;> rfl
          rw [hfold, List.any_map]
          cases hj : Y.isModule j with
          | false =>
            rw [List.any_eq_false]; intro i hi
            have hxf : X.isModule i = false := by
              cases hx : X.isModule i with
              | false => rfl
              | true =>
                exact absurd ((α.2.1 i j hx ((α.1.2.2 j i).1 hi)).symm.trans hj) (by decide)
            simp [x.2 i, hxf]
          | true =>
            obtain ⟨es, m0, hα, _, hm0⟩ := α.2.2 j hj
            rw [List.any_eq_true]
            exact ⟨m0, by rw [hα]; simp, by simp [x.2 m0, hm0]⟩⟩
      naturality := fun {d₁ d₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext j
        have hcnat : ∀ u v,
            Sum.map (A.E.map θ) (A.M.map θ) (A.combine u v) =
            A.combine (Sum.map (A.E.map θ) (A.M.map θ) u)
              (Sum.map (A.E.map θ) (A.M.map θ) v) := by
          intro u v; cases u with
          | inr _ => rfl
          | inl g =>
            cases v with
            | inl f => exact congrArg Sum.inl (A.mul_nat θ g f)
            | inr y => exact congrArg Sum.inr (A.act_nat θ g y)
        change ((α.1.1.2 j).map fun i ↦ Sum.map (A.E.map θ) (A.M.map θ) (x.1 i)).foldr
            A.combine (Sum.inl (A.one d₂)) =
          Sum.map (A.E.map θ) (A.M.map θ)
            (((α.1.1.2 j).map x.1).foldr A.combine (Sum.inl (A.one d₁)))
        induction (α.1.1.2 j) with
        | nil => exact congrArg Sum.inl (A.one_nat θ).symm
        | cons a t ih => simp only [List.map_cons, List.foldr_cons, hcnat, ih] }
  map_id X := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; funext j
    change A.combine (x.1 j) (Sum.inl (A.one d)) = x.1 j
    cases x.1 j with
    | inl f => exact congrArg Sum.inl (A.mul_one f)
    | inr _ => rfl
  map_comp {X Y Z} α β := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; funext k
    have hcl : ∀ z, A.combine (Sum.inl (A.one d)) z = z := fun z ↦ by
      cases z with
      | inl f => exact congrArg Sum.inl (A.one_mul f)
      | inr y => exact congrArg Sum.inr (A.act_one y)
    have hca : ∀ (a b c : A.E.obj d ⊕ A.M.obj d),
        A.combine (A.combine a b) c = A.combine a (A.combine b c) := fun a b c ↦ by
      cases a with
      | inr _ => rfl
      | inl a =>
        cases b with
        | inr _ => rfl
        | inl b =>
          cases c with
          | inl c => exact congrArg Sum.inl (A.mul_assoc a b c)
          | inr c => exact congrArg Sum.inr (A.act_mul a b c)
    have happ : ∀ (l1 l2 : List (A.E.obj d ⊕ A.M.obj d)),
        (l1 ++ l2).foldr A.combine (Sum.inl (A.one d)) =
        A.combine (l1.foldr A.combine (Sum.inl (A.one d)))
          (l2.foldr A.combine (Sum.inl (A.one d))) := by
      intro l1 l2; induction l1 with
      | nil => exact (hcl _).symm
      | cons a t ih => simp only [List.cons_append, List.foldr_cons, ih, hca]
    change (((β.1.1.2 k).flatMap α.1.1.2).map x.1).foldr A.combine (Sum.inl (A.one d)) =
      ((β.1.1.2 k).map fun j ↦
        ((α.1.1.2 j).map x.1).foldr A.combine (Sum.inl (A.one d))).foldr
        A.combine (Sum.inl (A.one d))
    induction (β.1.1.2 k) with
    | nil => rfl
    | cons j t ih =>
      simp only [List.flatMap_cons, List.map_append, happ, List.map_cons, List.foldr_cons, ih]

abbrev assocFunctor : AssocObj.{u} ⥤ SSet.{u} := assocToLM ⋙ A.functor

def getRight {α β : Type u} (u : α ⊕ β) (h : u.isRight = true) : β :=
  match u, h with
  | Sum.inr v, _ => v
  | Sum.inl _, h => False.elim (by cases h)

def getLeft {α β : Type u} (u : α ⊕ β) (h : u.isRight = false) : α :=
  match u, h with
  | Sum.inl v, _ => v
  | Sum.inr _, h => False.elim (by cases h)

/-- Single-color fiber isomorphism: `A.fiberObj (objColor b) ≅ if b then A.M else A.E`. -/
def colorIso (b : Bool) : A.fiberObj (objColor b) ≅ (if b then A.M else A.E) := by
  cases b with
  | false =>
    refine
      { hom :=
          { app d := ↾fun x ↦ getLeft (x.1 ⟨0⟩) (x.2 ⟨0⟩)
            naturality d₁ d₂ θ := by
              apply ConcreteCategory.hom_ext; intro x
              have hu : ∀ (u : A.E.obj d₁ ⊕ A.M.obj d₁) (hu : u.isRight = false)
                  (hu' : (Sum.map (A.E.map θ) (A.M.map θ) u).isRight = false),
                  getLeft (Sum.map (A.E.map θ) (A.M.map θ) u) hu' = A.E.map θ (getLeft u hu) := by
                rintro (v | _) hu hu'
                · rfl
                · cases hu
              exact hu (x.1 ⟨0⟩) (x.2 ⟨0⟩) _ }
        inv :=
          { app d := ↾fun e ↦ ⟨fun _ ↦ Sum.inl e, fun _ ↦ rfl⟩
            naturality _ _ _ := by
              apply ConcreteCategory.hom_ext; intro e; apply Subtype.ext; funext i; rfl }
        hom_inv_id := by
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
          apply Subtype.ext; funext i
          have hi : i = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
          subst hi
          have hu : ∀ (u : A.E.obj d ⊕ A.M.obj d) (hu : u.isRight = false),
              Sum.inl (getLeft u hu) = u := by
            rintro (v | _) hu
            · rfl
            · cases hu
          exact hu (x.1 ⟨0⟩) (x.2 ⟨0⟩)
        inv_hom_id := by
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro e; rfl }
  | true =>
    refine
      { hom :=
          { app d := ↾fun x ↦ getRight (x.1 ⟨0⟩) (x.2 ⟨0⟩)
            naturality d₁ d₂ θ := by
              apply ConcreteCategory.hom_ext; intro x
              have hu : ∀ (u : A.E.obj d₁ ⊕ A.M.obj d₁) (hu : u.isRight = true)
                  (hu' : (Sum.map (A.E.map θ) (A.M.map θ) u).isRight = true),
                  getRight (Sum.map (A.E.map θ) (A.M.map θ) u) hu' = A.M.map θ (getRight u hu) := by
                rintro (_ | v) hu hu'
                · cases hu
                · rfl
              exact hu (x.1 ⟨0⟩) (x.2 ⟨0⟩) _ }
        inv :=
          { app d := ↾fun m ↦ ⟨fun _ ↦ Sum.inr m, fun _ ↦ rfl⟩
            naturality _ _ _ := by
              apply ConcreteCategory.hom_ext; intro m; apply Subtype.ext; funext i; rfl }
        hom_inv_id := by
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
          apply Subtype.ext; funext i
          have hi : i = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
          subst hi
          have hu : ∀ (u : A.E.obj d ⊕ A.M.obj d) (hu : u.isRight = true),
              Sum.inr (getRight u hu) = u := by
            rintro (_ | v) hu
            · cases hu
            · rfl
          exact hu (x.1 ⟨0⟩) (x.2 ⟨0⟩)
        inv_hom_id := by
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro m; rfl }

/-- The canonical projection morphism `X ⟶ objColor (X.isModule i)` over `ρ X.base i`. -/
def lmProj (X : LMObj.{u}) (i : ULift.{u} (Fin X.base.arity)) : X ⟶ objColor (X.isModule i) :=
  lmOfInert (FinitePointed.ρ X.base i) (FinitePointed.isInert_ρ X.base i) fun k j hkj ↦ by
    have hk : k = i := Option.some.inj
      ((FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 X.base) i j (some k)).1 hkj)
    subst hk; rfl

theorem lmProj_list (X : LMObj.{u}) (i : ULift.{u} (Fin X.base.arity)) :
    (lmProj X i).1.1.2 ⟨0⟩ = [i] := by
  have h0 := assoc_list_eq_singleton_of_inert (lmProj X i).1 (FinitePointed.isInert_ρ X.base i) ⟨0⟩
  rw [h0]; congr 1
  exact inertPreimage_eq (FinitePointed.isInert_ρ X.base i)
    ((FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 X.base) i ⟨0⟩ (some i)).2 rfl)

/-- The product map `A.functor.obj X ⟶ ∏ᶜ (fun i ↦ A.functor.obj (objColor (X.isModule i)))`
induced by the inert projections `lmProj X i` is an isomorphism. -/
theorem isIso_lift_lmProj (X : LMObj.{u}) :
    IsIso (Pi.lift fun i : ULift.{u} (Fin X.base.arity) ↦ A.functor.map (lmProj X i)) := by
  let F : ULift.{u} (Fin X.base.arity) → SSet.{u} := fun i ↦ A.functor.obj (objColor (X.isModule i))
  let π (i : ULift.{u} (Fin X.base.arity)) : (∏ᶜ F) ⟶ F i := Pi.π F i
  let invMap : (∏ᶜ F) ⟶ A.functor.obj X :=
    { app d := ↾fun p ↦
        ⟨fun i ↦ ((π i).app d p).1 ⟨0⟩, fun i ↦ ((π i).app d p).2 ⟨0⟩⟩
      naturality d₁ d₂ θ := by
        apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext; funext i
        have hnat := ConcreteCategory.congr_hom ((π i).naturality θ) p
        exact congrArg (fun y ↦ y.1 ⟨0⟩) hnat }
  refine ⟨invMap, ?_, ?_⟩
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; funext i
    have hπ := ConcreteCategory.congr_hom
      (congr_app (Pi.lift_comp_π (fun i ↦ A.functor.map (lmProj X i)) i) d) x
    change ((π i).app d ((Pi.lift fun i ↦ A.functor.map (lmProj X i)).app d x)).1 ⟨0⟩ = x.1 i
    rw [show (π i).app d ((Pi.lift fun i ↦ A.functor.map (lmProj X i)).app d x) =
        (A.functor.map (lmProj X i)).app d x from hπ]
    change (((lmProj X i).1.1.2 ⟨0⟩).map x.1).foldr A.combine (Sum.inl (A.one d)) = x.1 i
    rw [lmProj_list X i]
    change A.combine (x.1 i) (Sum.inl (A.one d)) = x.1 i
    cases x.1 i with
    | inl f => exact congrArg Sum.inl (A.mul_one f)
    | inr _ => rfl
  · apply Pi.hom_ext; intro i
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro p
    apply Subtype.ext; funext j
    have hj : j = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
    subst hj
    change (((lmProj X i).1.1.2 ⟨0⟩).map _).foldr A.combine (Sum.inl (A.one d)) = ((π i).app d p).1 ⟨0⟩
    rw [lmProj_list X i]
    change A.combine (((π i).app d p).1 ⟨0⟩) (Sum.inl (A.one d)) = ((π i).app d p).1 ⟨0⟩
    cases ((π i).app d p).1 ⟨0⟩ with
    | inl f => exact congrArg Sum.inl (A.mul_one f)
    | inr _ => rfl

/-- If `E` and `M` are quasicategories, then every fiber `A.fiberObj X` is a quasicategory. -/
theorem quasicategory_fiberObj [A.E.Quasicategory] [A.M.Quasicategory] (X : LMObj.{u}) :
    (A.fiberObj X).Quasicategory := by
  have hiso : IsIso (Pi.lift fun i ↦ A.functor.map (lmProj X i)) := A.isIso_lift_lmProj X
  have hfactor : ∀ i : ULift.{u} (Fin X.base.arity),
      (A.functor.obj (objColor (X.isModule i))).Quasicategory := fun i ↦ by
    cases hb : X.isModule i with
    | false =>
      have : (if false = true then A.M else A.E).Quasicategory := ‹A.E.Quasicategory›
      exact quasicategory_of_iso (A.colorIso false)
    | true =>
      have : (if true = true then A.M else A.E).Quasicategory := ‹A.M.Quasicategory›
      exact quasicategory_of_iso (A.colorIso true)
  have : (∏ᶜ fun i ↦ A.functor.obj (objColor (X.isModule i))).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors hfactor
  exact quasicategory_of_iso (@asIso _ _ _ _ _ hiso)

/-- If `E` is a quasicategory, then every fiber `(A.assocFunctor).obj X` is a quasicategory
(without assuming `M` is a quasicategory). -/
theorem quasicategory_assocFiberObj [A.E.Quasicategory] (X : AssocObj.{u}) :
    (A.assocFunctor.obj X).Quasicategory := by
  have hiso : IsIso (Pi.lift fun i ↦ A.functor.map (lmProj (assocToLM.obj X) i)) :=
    A.isIso_lift_lmProj (assocToLM.obj X)
  have hfactor : ∀ i : ULift.{u} (Fin X.base.arity),
      (A.functor.obj (objColor false)).Quasicategory := fun _ ↦ by
    have : (if false = true then A.M else A.E).Quasicategory := ‹A.E.Quasicategory›
    exact quasicategory_of_iso (A.colorIso false)
  have : (∏ᶜ fun i : ULift.{u} (Fin X.base.arity) ↦ A.functor.obj (objColor false)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors hfactor
  exact quasicategory_of_iso (@asIso _ _ _ _ _ hiso)

/-- For a strict simplicial monoid action on quasicategories, `relativeNerve A.functor ⟶ LM`
is a coCartesian fibration of ∞-operads. -/
theorem isOperadCocartesianFibration_lm [A.E.Quasicategory] [A.M.Quasicategory] :
    ∃ _ : (relativeNerve A.functor).Quasicategory,
      IsCocartesianFibration (relativeNerveProjection A.functor) ∧
      IsInfinityOperad (relativeNerveProjection A.functor ≫ lmMap) ∧
      IsOperadMap (relativeNerveProjection A.functor ≫ lmMap) lmMap
        (relativeNerveProjection A.functor) := by
  have hq : ∀ X, (A.functor.obj X).Quasicategory := A.quasicategory_fiberObj
  have : (relativeNerve A.functor).Quasicategory :=
    HigherToposTheory.RelativeNerve.quasicategory_relativeNerve hq
  have hp : IsCocartesianFibration (relativeNerveProjection A.functor) :=
    HigherToposTheory.RelativeNerve.isCocartesianFibration_relativeNerveProjection hq
  have hop : IsInfinityOperad (relativeNerveProjection A.functor ≫ lmMap) := by
    refine isInfinityOperad_lmMap.comp_of_categoricalEquivalences hp fun N T hT ↦ ?_
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective T
    obtain rfl : X.base = N := by
      have h : ComposableArrows.mk₀ X.base = ComposableArrows.mk₀ N :=
        (ComposableArrows.ext₀ rfl).symm.trans hT
      exact congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0) h
    refine ⟨fun i ↦ nerveEquiv.symm (objColor (X.isModule i)),
      fun i ↦ nerve.edgeMk (lmProj X i),
      fun i ↦ (relativeNerveFiberIso A.functor X).hom ≫ A.functor.map (lmProj X i) ≫
        (relativeNerveFiberIso A.functor (objColor (X.isModule i))).inv,
      ⟨hT, fun i ↦ ?_⟩,
      fun i ↦ ⟨_, isEdgeTransport_relativeNerveProjection A.functor (lmProj X i) hq⟩, ?_⟩
    · have : lmForget.IsStronglyCocartesian (FinitePointed.ρ X.base i) (lmProj X i) :=
        isStronglyCocartesian_lm_of_inert (lmProj X i) (FinitePointed.isInert_ρ X.base i)
      exact isCocartesianLift_nerveMap (F := lmForget) (lmProj X i) (FinitePointed.ρ X.base i)
    · have := A.isIso_lift_lmProj X
      let E := Pi.mapIso fun i : ULift.{u} (Fin X.base.arity) ↦
        (relativeNerveFiberIso A.functor (objColor (X.isModule i))).symm
      have h : Pi.lift (fun i ↦ (relativeNerveFiberIso A.functor X).hom ≫
          A.functor.map (lmProj X i) ≫
            (relativeNerveFiberIso A.functor (objColor (X.isModule i))).inv) =
          (relativeNerveFiberIso A.functor X).hom ≫
            Pi.lift (fun i ↦ A.functor.map (lmProj X i)) ≫ E.hom :=
        Pi.hom_ext _ _ fun i ↦ by simp [E]
      rw [h]
      exact MorphismProperty.of_isIso _ _
  have hmap : IsOperadMap (relativeNerveProjection A.functor ≫ lmMap) lmMap
      (relativeNerveProjection A.functor) :=
    ⟨rfl, fun e he ↦ by
      obtain ⟨e', rfl⟩ : ∃ e', SSet.yonedaEquiv.symm (Edge.mk' e').edge = e :=
        SSet.yonedaEquiv.symm.surjective e
      obtain ⟨M, N, f, hf, hlift⟩ := isInertEdge_iff.1 he
      obtain ⟨h1, -⟩ := isInfinityOperad_lmMap.1.isCocartesianLift_map hp hf hlift
      rw [SSet.yonedaEquiv_symm_comp]
      exact isInertEdge_iff.2 ⟨M, N, f, hf, by
        simpa [Edge.map_edge, SSet.yonedaEquiv_symm_comp] using h1⟩⟩
  exact ⟨inferInstance, hp, hop, hmap⟩

/-- For a strict simplicial monoid `E` (quasicategory), `relativeNerve A.assocFunctor ⟶ Assoc`
is a coCartesian fibration of ∞-operads. -/
theorem isOperadCocartesianFibration_assoc [A.E.Quasicategory] :
    ∃ _ : (relativeNerve A.assocFunctor).Quasicategory,
      IsCocartesianFibration (relativeNerveProjection A.assocFunctor) ∧
      IsInfinityOperad (relativeNerveProjection A.assocFunctor ≫ assocMap) ∧
      IsOperadMap (relativeNerveProjection A.assocFunctor ≫ assocMap) assocMap
        (relativeNerveProjection A.assocFunctor) := by
  have hq : ∀ X, (A.assocFunctor.obj X).Quasicategory := A.quasicategory_assocFiberObj
  have : (relativeNerve A.assocFunctor).Quasicategory :=
    HigherToposTheory.RelativeNerve.quasicategory_relativeNerve hq
  have hp : IsCocartesianFibration (relativeNerveProjection A.assocFunctor) :=
    HigherToposTheory.RelativeNerve.isCocartesianFibration_relativeNerveProjection hq
  have hop : IsInfinityOperad (relativeNerveProjection A.assocFunctor ≫ assocMap) := by
    refine isInfinityOperad_assocMap.comp_of_categoricalEquivalences hp fun N T hT ↦ ?_
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective T
    obtain rfl : X.base = N := by
      have h : ComposableArrows.mk₀ X.base = ComposableArrows.mk₀ N :=
        (ComposableArrows.ext₀ rfl).symm.trans hT
      exact congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0) h
    let leg (i : ULift.{u} (Fin X.base.arity)) : X ⟶ ⟨FinitePointed.obj 1⟩ :=
      assocOfInert (FinitePointed.ρ X.base i) (FinitePointed.isInert_ρ X.base i)
    refine ⟨fun _ ↦ nerveEquiv.symm (⟨FinitePointed.obj 1⟩ : AssocObj.{u}),
      fun i ↦ nerve.edgeMk (leg i),
      fun i ↦ (relativeNerveFiberIso A.assocFunctor X).hom ≫ A.assocFunctor.map (leg i) ≫
        (relativeNerveFiberIso A.assocFunctor ⟨FinitePointed.obj 1⟩).inv,
      ⟨hT, fun i ↦ ?_⟩,
      fun i ↦ ⟨_, isEdgeTransport_relativeNerveProjection A.assocFunctor (leg i) hq⟩, ?_⟩
    · have : assocForget.IsStronglyCocartesian (FinitePointed.ρ X.base i) (leg i) :=
        isStronglyCocartesian_assoc_of_inert (leg i) (FinitePointed.isInert_ρ X.base i)
      exact isCocartesianLift_nerveMap (F := assocForget) (leg i) (FinitePointed.ρ X.base i)
    · have hleg_eq : (fun i ↦ A.assocFunctor.map (leg i)) =
          (fun i ↦ A.functor.map (lmProj (assocToLM.obj X) i)) := by
        funext i; rfl
      have : IsIso (Pi.lift fun i ↦ A.assocFunctor.map (leg i)) := by
        rw [hleg_eq]
        exact A.isIso_lift_lmProj (assocToLM.obj X)
      let E := Pi.mapIso fun _ : ULift.{u} (Fin X.base.arity) ↦
        (relativeNerveFiberIso A.assocFunctor ⟨FinitePointed.obj 1⟩).symm
      have h : Pi.lift (fun i ↦ (relativeNerveFiberIso A.assocFunctor X).hom ≫
          A.assocFunctor.map (leg i) ≫
            (relativeNerveFiberIso A.assocFunctor ⟨FinitePointed.obj 1⟩).inv) =
          (relativeNerveFiberIso A.assocFunctor X).hom ≫
            Pi.lift (fun i ↦ A.assocFunctor.map (leg i)) ≫ E.hom :=
        Pi.hom_ext _ _ fun i ↦ by simp [E]
      rw [h]
      exact MorphismProperty.of_isIso _ _
  have hmap : IsOperadMap (relativeNerveProjection A.assocFunctor ≫ assocMap) assocMap
      (relativeNerveProjection A.assocFunctor) :=
    ⟨rfl, fun e he ↦ by
      obtain ⟨e', rfl⟩ : ∃ e', SSet.yonedaEquiv.symm (Edge.mk' e').edge = e :=
        SSet.yonedaEquiv.symm.surjective e
      obtain ⟨M, N, f, hf, hlift⟩ := isInertEdge_iff.1 he
      obtain ⟨h1, -⟩ := isInfinityOperad_assocMap.1.isCocartesianLift_map hp hf hlift
      rw [SSet.yonedaEquiv_symm_comp]
      exact isInertEdge_iff.2 ⟨M, N, f, hf, by
        simpa [Edge.map_edge, SSet.yonedaEquiv_symm_comp] using h1⟩⟩
  exact ⟨inferInstance, hp, hop, hmap⟩

end SimplicialMonoidAction

end

end HigherAlgebra.BarrBeck

end
