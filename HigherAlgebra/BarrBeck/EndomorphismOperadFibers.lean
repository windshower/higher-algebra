module

public import HigherAlgebra.BarrBeck.EnrichedStringFibration
public import HigherAlgebra.BarrBeck.FixedTargetArrowEquiv
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter4.FixedTargetSliceComparison
public import HigherToposTheory.Chapter6.UniversalArrows
import HigherAlgebra.Quasicategory.MappingSpacePullback
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.RelativeNerveCocartesian
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter6.CartesianSectionColimitComparison
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality

/-!
# Fibers of the endomorphism operad over `[0]` and `[1]`

For a strict simplicial monoid action `A` with quasicategory fibers `A.E` and `A.M`,
this module identifies the strict fibers of `q_G : EndOpG A G₀ hG₀ ⟶ nerve DeltaOp`
over `n : DeltaOp` as pullbacks of `mapsOverSubcomplex` on the interval poset `PoFiber n`,
and establishes the fiber equivalences and finality criteria over `[0]` and `[1]`.
-/

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift isTerminalTensorUnit)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  IsUniversalArrowTo arrowEndpoint_eq_evalAtVertex arrowsInto arrowsIntoProjection arrowsIntoVertex
  categoricalEquivalences_of_pullbackMap
  fixedTargetArrowFiber fixedTargetSource fullSubcategory ihom_map_comp_evalAtVertex
  isUniversalArrowTo_iff_isFinal nerveEdge nerveVertex
  overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv
  relativeNerve relativeNerveFiberInclusion relativeNerveFiberIso
  relativeNerveProjection)
open HigherToposTheory.CocartesianSliceExponentials
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.ZeroToposDisjointCoproducts (isFinal_iff_of_categoricalEquivalences)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint curry_arrowEndpoint functionSpaceDiagramPoint
   isFinal_iff_rlp_monomorphisms_rightMappingSpace leftCylinderEndpoint
   rightMappingSpace rightMappingSpaceMap rightMappingSpace_kanComplex)
open scoped Simplicial

universe u

public section

namespace HigherAlgebra.BarrBeck

noncomputable section

/-! ### Part 3: Fiber posets `PoFiber n`, `Po0Fiber n`, and strict fiber identifications -/

private theorem composableArrows_map_eq_of_eq {C : Type u} [Category C] {m : ℕ}
    {c₁ c₂ : ComposableArrows C m} (h : c₁ = c₂) {i j : Fin (m + 1)} (hij : i ≤ j) :
    c₁.map (homOfLE hij) =
      eqToHom (congrArg (fun a : ComposableArrows C m ↦ a.obj i) h) ≫
        c₂.map (homOfLE hij) ≫
        eqToHom (congrArg (fun a : ComposableArrows C m ↦ a.obj j) h).symm := by
  subst h; simp

private theorem overMappingSpaceHomEquiv_nat {S : SSet.{u}} (X Y : Over S)
    {K₁ K₂ : SSet.{u}} (u : K₁ ⟶ K₂) (g : K₂ ⟶ overMappingSpace X Y) :
    (overMappingSpaceHomEquiv X Y K₁ (u ≫ g)).val =
      (X.left ◁ u) ≫ (overMappingSpaceHomEquiv X Y K₂ g).val := by
  change uncurry ((u ≫ g) ≫ pullback.fst _ _) = (X.left ◁ u) ≫ uncurry (g ≫ pullback.fst _ _)
  rw [Category.assoc, uncurry_natural_left]

/-- The fiber poset of `πPo : PoOp ⥤ DeltaOp` over `n : DeltaOp`: intervals `(i, j)` in `[n]`
ordered by reverse inclusion `(i, j) ≤ (i', j') ↔ i ≤ i' ∧ j' ≤ j`. -/
structure PoFiber (n : DeltaOp.{u}) : Type u where
  lo : Fin (n.len.down + 1)
  hi : Fin (n.len.down + 1)
  le : lo ≤ hi
  deriving DecidableEq

instance (n : DeltaOp.{u}) : PartialOrder (PoFiber n) where
  le x y := x.lo ≤ y.lo ∧ y.hi ≤ x.hi
  le_refl _ := ⟨le_refl _, le_refl _⟩
  le_trans _ _ _ h1 h2 := ⟨le_trans h1.1 h2.1, le_trans h2.2 h1.2⟩
  le_antisymm x y h1 h2 := by
    cases x; cases y
    have hlo : _ = _ := le_antisymm h1.1 h2.1
    have hhi : _ = _ := le_antisymm h2.2 h1.2
    subst hlo; subst hhi; rfl

/-- The inclusion of the fiber poset `PoFiber n` into `PoOp`. -/
@[expose] def poFiberToPo (n : DeltaOp.{u}) : PoFiber n ⥤ PoOp.{u} where
  obj x := ⟨n, x.lo, x.hi, x.le⟩
  map {x y} f := poFiberHom n (leOfHom f).1 y.le (leOfHom f).2

/-- The length functor `jPoFiber n : PoFiber n ⥤ DeltaOp` sending `(i, j)` to `[j - i]`. -/
abbrev jPoFiber (n : DeltaOp.{u}) : PoFiber n ⥤ DeltaOp.{u} :=
  poFiberToPo n ⋙ jPo.{u}

/-- The fiber of `πPo0 : Po0Op ⥤ DeltaOp` over `n`: discrete category on `ULift (Fin (n.len + 1))`. -/
abbrev Po0Fiber (n : DeltaOp.{u}) : Type u := Discrete (ULift.{u} (Fin (n.len.down + 1)))

/-- The inclusion `Po0Fiber n ⥤ PoFiber n` sending `i ↦ (i, i)`. -/
@[expose] def inclPo0Fiber (n : DeltaOp.{u}) : Po0Fiber n ⥤ PoFiber n :=
  Discrete.functor fun i ↦ ⟨i.down, i.down, le_refl i.down⟩

/-- The inclusion `Po0Fiber n ⥤ Po0Op` sending `i ↦ (n, i)`. -/
def po0FiberToPo0 (n : DeltaOp.{u}) : Po0Fiber n ⥤ Po0Op.{u} :=
  Discrete.functor fun i ↦ ⟨n, i.down⟩

abbrev jPo0Fiber (n : DeltaOp.{u}) : Po0Fiber n ⥤ DeltaOp.{u} :=
  inclPo0Fiber n ⋙ jPoFiber n

theorem po0FiberToPo0_comp_inclPo0 (n : DeltaOp.{u}) :
    po0FiberToPo0 n ⋙ inclPo0.{u} = inclPo0Fiber n ⋙ poFiberToPo n :=
  Discrete.functor_ext fun _ ↦ rfl

/-- Strict isomorphism `nerve (PoFiber n) ⊗ K ≅ pullback (nerveMap πPo) (SSet.const (nerveVertex n))`
natural in `K`. -/
def nervePoFiberTensorIso (n : DeltaOp.{u}) (K : SSet.{u}) :
    nerve (PoFiber n) ⊗ K ≅
      pullback (nerveMap πPo.{u}) (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}) where
  hom := pullback.lift (fst _ _ ≫ nerveMap (poFiberToPo n)) (snd _ _) (by
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, k⟩
    refine ComposableArrows.ext (fun _ ↦ rfl) fun i hi ↦ ?_
    change 𝟙 n = (𝟙 n ≫ 𝟙 n) ≫ 𝟙 n; simp)
  inv :=
    { app := fun ⟨d⟩ ↦ ↾fun z ↦
        let pFst := pullback.fst (nerveMap πPo.{u}) (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})
        let pSnd := pullback.snd (nerveMap πPo.{u}) (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})
        let c : ComposableArrows PoOp.{u} d.len := pFst.app (op d) z
        have hcond : (nerveMap πPo.{u}).app (op d) c =
            (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}).app (op d) (pSnd.app (op d) z) :=
          ConcreteCategory.congr_hom (congr_app
            (pullback.condition (f := nerveMap πPo.{u})
              (g := (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}))) (op d)) z
        have hbase : ∀ i : Fin (d.len + 1), (c.obj i).simplex = n := fun i ↦
          congrArg (fun a : ComposableArrows DeltaOp.{u} d.len ↦ a.obj i) hcond
        have hmap : ∀ (i j : Fin (d.len + 1)) (hij : i ≤ j),
            (c.map (homOfLE hij)).1 = eqToHom (hbase i) ≫ eqToHom (hbase j).symm := fun i j hij ↦ by
          have hm := composableArrows_map_eq_of_eq hcond hij
          have hm' : (c.map (homOfLE hij)).1 =
              eqToHom (hbase i) ≫ 𝟙 n ≫ eqToHom (hbase j).symm := hm
          simpa using hm'
        have hle_cast : ∀ {s : DeltaOp.{u}} (lo hi : Fin (s.len.down + 1)) (le : lo ≤ hi) (hx : s = n),
            cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hx) lo ≤
            cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hx) hi := by
          rintro _ lo hi le rfl; exact le
        have hmap_le : ∀ {s1 s2 : DeltaOp.{u}} {l1 h1 : Fin (s1.len.down + 1)} {le1 : l1 ≤ h1}
            {l2 h2 : Fin (s2.len.down + 1)} {le2 : l2 ≤ h2}
            (f : (⟨s1, l1, h1, le1⟩ : PoOp.{u}) ⟶ ⟨s2, l2, h2, le2⟩)
            (hx : s1 = n) (hy : s2 = n),
            f.1 = eqToHom hx ≫ eqToHom hy.symm →
            cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hx) l1 ≤
              cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hy) l2 ∧
            cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hy) h2 ≤
              cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hx) h1 := by
          rintro s1 s2 l1 h1 le1 l2 h2 le2 f rfl rfl hf
          have hf1 : f.1 = 𝟙 _ := by simpa using hf
          have h1' := f.2.1; have h2' := f.2.2
          rw [hf1] at h1' h2'
          exact ⟨h1', h2'⟩
        let cFib : ComposableArrows (PoFiber n) d.len :=
          { obj := fun i ↦
              ⟨cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) (hbase i)) (c.obj i).lo,
               cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) (hbase i)) (c.obj i).hi,
               hle_cast (c.obj i).lo (c.obj i).hi (c.obj i).le (hbase i)⟩
            map := fun {i j} f ↦ homOfLE (hmap_le (c.map f) (hbase i) (hbase j) (hmap i j (leOfHom f))) }
        (cFib, pSnd.app (op d) z)
      naturality := fun {d₁ d₂} θ ↦ by
        rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩
        apply ConcreteCategory.hom_ext; intro z
        apply Prod.ext
        · refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
          have hnat : (pullback.fst (nerveMap πPo.{u})
              (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).app (op d₂)
              ((pullback (nerveMap πPo.{u})
                (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).map θ z) =
              (nerve PoOp.{u}).map θ ((pullback.fst (nerveMap πPo.{u})
                (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).app (op d₁) z) :=
            ConcreteCategory.congr_hom
              ((pullback.fst (nerveMap πPo.{u})
                (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).naturality θ) z
          have hobj : ∀ {p₁ p₂ : PoOp.{u}} (hp : p₁ = p₂)
              (hb₁ : p₁.simplex = n) (hb₂ : p₂.simplex = n),
              (⟨cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hb₁) p₁.lo,
                cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hb₁) p₁.hi,
                by cases hb₁; exact p₁.le⟩ : PoFiber n) =
              ⟨cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hb₂) p₂.lo,
               cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hb₂) p₂.hi,
               by cases hb₂; exact p₂.le⟩ := by
            rintro _ _ rfl _ _; rfl
          have hhb : ∀ (w : (pullback (nerveMap πPo.{u})
              (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).obj (op d₂)),
              (((pullback.fst (nerveMap πPo.{u})
                (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).app (op d₂) w).obj i).simplex = n := fun w ↦ by
            have hc : (nerveMap πPo.{u}).app (op d₂)
                ((pullback.fst (nerveMap πPo.{u})
                  (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).app (op d₂) w) =
                (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}).app (op d₂)
                  ((pullback.snd (nerveMap πPo.{u})
                    (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).app (op d₂) w) :=
              ConcreteCategory.congr_hom (congr_app
                (pullback.condition (f := nerveMap πPo.{u})
                  (g := (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}))) (op d₂)) w
            exact congrArg (fun a : ComposableArrows DeltaOp.{u} d₂.len ↦ a.obj i) hc
          have hb1 := hhb ((pullback (nerveMap πPo.{u})
            (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).map θ z)
          have hb2 := (congrArg (fun c : ComposableArrows PoOp.{u} d₂.len ↦ (c.obj i).simplex) hnat).symm.trans hb1
          exact hobj (congrArg (fun c : ComposableArrows PoOp.{u} d₂.len ↦ c.obj i) hnat) hb1 hb2
        · exact ConcreteCategory.congr_hom
            ((pullback.snd (nerveMap πPo.{u})
              (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).naturality θ) z }
  hom_inv_id := by
    have hhw : (fst (nerve (PoFiber n)) K ≫ nerveMap (poFiberToPo n)) ≫ nerveMap πPo.{u} =
        snd (nerve (PoFiber n)) K ≫ (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}) := by
      apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, k⟩
      refine ComposableArrows.ext (fun _ ↦ rfl) fun i hi ↦ ?_
      change 𝟙 n = (𝟙 n ≫ 𝟙 n) ≫ 𝟙 n; simp
    have hfst_nat : pullback.lift (fst (nerve (PoFiber n)) K ≫ nerveMap (poFiberToPo n))
        (snd (nerve (PoFiber n)) K) hhw ≫
        pullback.fst (nerveMap πPo.{u})
          (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}) =
        fst (nerve (PoFiber n)) K ≫ nerveMap (poFiberToPo n) :=
      pullback.lift_fst _ _ _
    have hsnd_nat : pullback.lift (fst (nerve (PoFiber n)) K ≫ nerveMap (poFiberToPo n))
        (snd (nerve (PoFiber n)) K) hhw ≫
        pullback.snd (nerveMap πPo.{u})
          (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}) =
        snd (nerve (PoFiber n)) K :=
      pullback.lift_snd _ _ _
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, k⟩
    apply Prod.ext
    · refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      have hfst := congrArg
        (fun f : (nerve (PoFiber n) ⊗ K).obj (op d) ⟶ (nerve PoOp.{u}).obj (op d) ↦ f (x, k))
        (congr_app hfst_nat (op d))
      have hobj : ∀ {c₁ c₂ : ComposableArrows PoOp.{u} d.len} (h : c₁ = c₂)
          (hb₁ : (c₁.obj i).simplex = n) (hb₂ : (c₂.obj i).simplex = n),
          (⟨cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hb₁) (c₁.obj i).lo,
            cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hb₁) (c₁.obj i).hi,
            by cases hb₁; exact (c₁.obj i).le⟩ : PoFiber n) =
          ⟨cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hb₂) (c₂.obj i).lo,
           cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hb₂) (c₂.obj i).hi,
           by cases hb₂; exact (c₂.obj i).le⟩ := by
        rintro _ _ rfl _ _; rfl
      exact hobj hfst (congrArg (fun c : ComposableArrows PoOp.{u} d.len ↦ (c.obj i).simplex) hfst) rfl
    · exact congrArg
        (fun f : (nerve (PoFiber n) ⊗ K).obj (op d) ⟶ K.obj (op d) ↦ f (x, k))
        (congr_app hsnd_nat (op d))
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro z
      let pFst := pullback.fst (nerveMap πPo.{u}) (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})
      let pSnd := pullback.snd (nerveMap πPo.{u}) (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})
      have hcond : (nerveMap πPo.{u}).app (op d) (pFst.app (op d) z) =
          (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}).app (op d) (pSnd.app (op d) z) :=
        ConcreteCategory.congr_hom (congr_app
          (pullback.condition (f := nerveMap πPo.{u})
            (g := (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}))) (op d)) z
      have hbase : ∀ i : Fin (d.len + 1), ((pFst.app (op d) z).obj i).simplex = n :=
        fun i ↦ congrArg (fun a : ComposableArrows DeltaOp.{u} d.len ↦ a.obj i) hcond
      refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
      · have hobj : ∀ {s : DeltaOp.{u}} (lo hi : Fin (s.len.down + 1)) (le : lo ≤ hi) (h : s = n),
            (⟨n, cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) h) lo,
                 cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) h) hi,
                 by cases h; exact le⟩ : PoOp.{u}) =
            ⟨s, lo, hi, le⟩ := by
          rintro _ lo hi le rfl; rfl
        exact hobj _ _ _ (hbase i)
      · apply Subtype.ext
        let fi : Fin d.len := ⟨i, hi⟩
        have hm := composableArrows_map_eq_of_eq hcond (Fin.castSucc_le_succ fi)
        have hm' : (((pFst.app (op d) z).map (homOfLE (Fin.castSucc_le_succ fi)))).1 =
            eqToHom (hbase fi.castSucc) ≫ 𝟙 n ≫ eqToHom (hbase fi.succ).symm := hm
        have hstep : ∀ {s1 s2 : DeltaOp.{u}} {l1 h1 : Fin (s1.len.down + 1)} {le1 : l1 ≤ h1}
            {l2 h2 : Fin (s2.len.down + 1)} {le2 : l2 ≤ h2}
            (f : (⟨s1, l1, h1, le1⟩ : PoOp.{u}) ⟶ ⟨s2, l2, h2, le2⟩)
            (hx : s1 = n) (hy : s2 = n),
            f.1 = eqToHom hx ≫ 𝟙 n ≫ eqToHom hy.symm →
            (eqToHom (by cases hx; rfl) ≫ f ≫ eqToHom (by cases hy; rfl) :
              (⟨n, cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hx) l1,
                   cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hx) h1,
                   by cases hx; exact le1⟩ : PoOp.{u}) ⟶
              ⟨n, cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hy) l2,
                  cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hy) h2,
                  by cases hy; exact le2⟩).1 = 𝟙 n := by
          rintro s1 s2 l1 h1 le1 l2 h2 le2 f rfl rfl hf
          simpa using hf
        exact (hstep ((pFst.app (op d) z).map (homOfLE (Fin.castSucc_le_succ fi)))
          (hbase fi.castSucc) (hbase fi.succ) hm').symm
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]; rfl

/-- Strict isomorphism `nerve (Po0Fiber n) ⊗ K ≅ pullback (nerveMap πPo0) (SSet.const (nerveVertex n))`
natural in `K`. -/
def nervePo0FiberTensorIso (n : DeltaOp.{u}) (K : SSet.{u}) :
    nerve (Po0Fiber n) ⊗ K ≅
      pullback (nerveMap πPo0.{u}) (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}) where
  hom := pullback.lift (fst _ _ ≫ nerveMap (po0FiberToPo0 n)) (snd _ _) (by
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, k⟩
    refine ComposableArrows.ext (fun _ ↦ rfl) fun i hi ↦ ?_
    have hmap0 : ∀ (a b : Po0Fiber n) (g : a ⟶ b), πPo0.map ((po0FiberToPo0 n).map g) = 𝟙 n := by
      rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨rfl⟩⟩; rfl
    change πPo0.map ((po0FiberToPo0 n).map (x.map (homOfLE (Fin.mk_le_mk.2 (Nat.le_succ i))))) =
      eqToHom rfl ≫ 𝟙 n ≫ eqToHom rfl
    rw [hmap0]; simp only [eqToHom_refl, Category.comp_id]; rfl)
  inv :=
    { app := fun ⟨d⟩ ↦ ↾fun z ↦
        let pFst := pullback.fst (nerveMap πPo0.{u}) (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})
        let pSnd := pullback.snd (nerveMap πPo0.{u}) (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})
        let c : ComposableArrows Po0Op.{u} d.len := pFst.app (op d) z
        have hcond : (nerveMap πPo0.{u}).app (op d) c =
            (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}).app (op d) (pSnd.app (op d) z) :=
          ConcreteCategory.congr_hom (congr_app
            (pullback.condition (f := nerveMap πPo0.{u})
              (g := (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}))) (op d)) z
        have hbase : ∀ i : Fin (d.len + 1), (c.obj i).simplex = n := fun i ↦
          congrArg (fun a : ComposableArrows DeltaOp.{u} d.len ↦ a.obj i) hcond
        have hmap : ∀ (i j : Fin (d.len + 1)) (hij : i ≤ j),
            (c.map (homOfLE hij)).1 = eqToHom (hbase i) ≫ eqToHom (hbase j).symm := fun i j hij ↦ by
          have hm := composableArrows_map_eq_of_eq hcond hij
          have hm' : (c.map (homOfLE hij)).1 =
              eqToHom (hbase i) ≫ 𝟙 n ≫ eqToHom (hbase j).symm := hm
          simpa using hm'
        have hpt_eq : ∀ {s1 s2 : DeltaOp.{u}} {p1 : Fin (s1.len.down + 1)} {p2 : Fin (s2.len.down + 1)}
            (f : (⟨s1, p1⟩ : Po0Op.{u}) ⟶ ⟨s2, p2⟩) (hx : s1 = n) (hy : s2 = n),
            f.1 = eqToHom hx ≫ eqToHom hy.symm →
            cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hx) p1 =
              cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hy) p2 := by
          rintro s1 s2 p1 p2 f rfl rfl hf
          have hf1 : f.1 = 𝟙 _ := by simpa using hf
          have h2 := f.2
          rw [hf1] at h2
          exact h2.symm
        let cFib : ComposableArrows (Po0Fiber n) d.len :=
          { obj := fun i ↦
              Discrete.mk (ULift.up (cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1))
                (hbase i)) (c.obj i).pt))
            map := fun {i j} f ↦ eqToHom (congrArg (fun x ↦ Discrete.mk (ULift.up x))
              (hpt_eq (c.map f) (hbase i) (hbase j) (hmap i j (leOfHom f))))
            map_id := fun _ ↦ Subsingleton.elim _ _
            map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
        (cFib, pSnd.app (op d) z)
      naturality := fun {d₁ d₂} θ ↦ by
        rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩
        apply ConcreteCategory.hom_ext; intro z
        apply Prod.ext
        · refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
          have hnat : (pullback.fst (nerveMap πPo0.{u})
              (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).app (op d₂)
              ((pullback (nerveMap πPo0.{u})
                (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).map θ z) =
              (nerve Po0Op.{u}).map θ ((pullback.fst (nerveMap πPo0.{u})
                (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).app (op d₁) z) :=
            ConcreteCategory.congr_hom
              ((pullback.fst (nerveMap πPo0.{u})
                (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).naturality θ) z
          have hobj : ∀ {p₁ p₂ : Po0Op.{u}} (hp : p₁ = p₂)
              (hb₁ : p₁.simplex = n) (hb₂ : p₂.simplex = n),
              (Discrete.mk (ULift.up (cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hb₁)
                p₁.pt)) : Po0Fiber n) =
              Discrete.mk (ULift.up (cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hb₂)
                p₂.pt)) := by
            rintro _ _ rfl _ _; rfl
          have hhb : ∀ (w : (pullback (nerveMap πPo0.{u})
              (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).obj (op d₂)),
              (((pullback.fst (nerveMap πPo0.{u})
                (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).app (op d₂) w).obj i).simplex = n := fun w ↦ by
            have hc : (nerveMap πPo0.{u}).app (op d₂)
                ((pullback.fst (nerveMap πPo0.{u})
                  (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).app (op d₂) w) =
                (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}).app (op d₂)
                  ((pullback.snd (nerveMap πPo0.{u})
                    (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).app (op d₂) w) :=
              ConcreteCategory.congr_hom (congr_app
                (pullback.condition (f := nerveMap πPo0.{u})
                  (g := (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}))) (op d₂)) w
            exact congrArg (fun a : ComposableArrows DeltaOp.{u} d₂.len ↦ a.obj i) hc
          have hb1 := hhb ((pullback (nerveMap πPo0.{u})
            (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).map θ z)
          have hb2 := (congrArg (fun c : ComposableArrows Po0Op.{u} d₂.len ↦ (c.obj i).simplex) hnat).symm.trans hb1
          exact hobj (congrArg (fun c : ComposableArrows Po0Op.{u} d₂.len ↦ c.obj i) hnat) hb1 hb2
        · exact ConcreteCategory.congr_hom
            ((pullback.snd (nerveMap πPo0.{u})
              (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})).naturality θ) z }
  hom_inv_id := by
    have hhw : (fst (nerve (Po0Fiber n)) K ≫ nerveMap (po0FiberToPo0 n)) ≫ nerveMap πPo0.{u} =
        snd (nerve (Po0Fiber n)) K ≫ (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}) := by
      apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, k⟩
      refine ComposableArrows.ext (fun _ ↦ rfl) fun i hi ↦ ?_
      have hmap0 : ∀ (a b : Po0Fiber n) (g : a ⟶ b), πPo0.map ((po0FiberToPo0 n).map g) = 𝟙 n := by
        rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨rfl⟩⟩; rfl
      change πPo0.map ((po0FiberToPo0 n).map (x.map (homOfLE (Fin.mk_le_mk.2 (Nat.le_succ i))))) =
        eqToHom rfl ≫ 𝟙 n ≫ eqToHom rfl
      rw [hmap0]; simp only [eqToHom_refl, Category.comp_id]; rfl
    have hfst_nat : pullback.lift (fst (nerve (Po0Fiber n)) K ≫ nerveMap (po0FiberToPo0 n))
        (snd (nerve (Po0Fiber n)) K) hhw ≫
        pullback.fst (nerveMap πPo0.{u})
          (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}) =
        fst (nerve (Po0Fiber n)) K ≫ nerveMap (po0FiberToPo0 n) :=
      pullback.lift_fst _ _ _
    have hsnd_nat : pullback.lift (fst (nerve (Po0Fiber n)) K ≫ nerveMap (po0FiberToPo0 n))
        (snd (nerve (Po0Fiber n)) K) hhw ≫
        pullback.snd (nerveMap πPo0.{u})
          (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}) =
        snd (nerve (Po0Fiber n)) K :=
      pullback.lift_snd _ _ _
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, k⟩
    apply Prod.ext
    · refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      have hfst := congrArg
        (fun f : (nerve (Po0Fiber n) ⊗ K).obj (op d) ⟶ (nerve Po0Op.{u}).obj (op d) ↦ f (x, k))
        (congr_app hfst_nat (op d))
      have hobj : ∀ {c₁ c₂ : ComposableArrows Po0Op.{u} d.len} (h : c₁ = c₂)
          (hb₁ : (c₁.obj i).simplex = n) (hb₂ : (c₂.obj i).simplex = n),
          (Discrete.mk (ULift.up (cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hb₁)
            (c₁.obj i).pt)) : Po0Fiber n) =
          Discrete.mk (ULift.up (cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hb₂)
            (c₂.obj i).pt)) := by
        rintro _ _ rfl _ _; rfl
      exact hobj hfst (congrArg (fun c : ComposableArrows Po0Op.{u} d.len ↦ (c.obj i).simplex) hfst) rfl
    · exact congrArg
        (fun f : (nerve (Po0Fiber n) ⊗ K).obj (op d) ⟶ K.obj (op d) ↦ f (x, k))
        (congr_app hsnd_nat (op d))
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro z
      let pFst := pullback.fst (nerveMap πPo0.{u}) (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})
      let pSnd := pullback.snd (nerveMap πPo0.{u}) (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u})
      have hcond : (nerveMap πPo0.{u}).app (op d) (pFst.app (op d) z) =
          (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}).app (op d) (pSnd.app (op d) z) :=
        ConcreteCategory.congr_hom (congr_app
          (pullback.condition (f := nerveMap πPo0.{u})
            (g := (SSet.const (nerveVertex n) : K ⟶ nerve DeltaOp.{u}))) (op d)) z
      have hbase : ∀ i : Fin (d.len + 1), ((pFst.app (op d) z).obj i).simplex = n :=
        fun i ↦ congrArg (fun a : ComposableArrows DeltaOp.{u} d.len ↦ a.obj i) hcond
      refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
      · have hobj : ∀ {s : DeltaOp.{u}} (pt : Fin (s.len.down + 1)) (h : s = n),
            (⟨n, cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) h) pt⟩ : Po0Op.{u}) =
            ⟨s, pt⟩ := by
          rintro _ pt rfl; rfl
        exact hobj _ (hbase i)
      · apply Subtype.ext
        let fi : Fin d.len := ⟨i, hi⟩
        have hm := composableArrows_map_eq_of_eq hcond (Fin.castSucc_le_succ fi)
        have hm' : (((pFst.app (op d) z).map (homOfLE (Fin.castSucc_le_succ fi)))).1 =
            eqToHom (hbase fi.castSucc) ≫ 𝟙 n ≫ eqToHom (hbase fi.succ).symm := hm
        have hstep : ∀ {s1 s2 : DeltaOp.{u}} {p1 : Fin (s1.len.down + 1)} {p2 : Fin (s2.len.down + 1)}
            (f : (⟨s1, p1⟩ : Po0Op.{u}) ⟶ ⟨s2, p2⟩) (hx : s1 = n) (hy : s2 = n),
            f.1 = eqToHom hx ≫ 𝟙 n ≫ eqToHom hy.symm →
            (eqToHom (by cases hx; rfl) ≫ f ≫ eqToHom (by cases hy; rfl) :
              (⟨n, cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hx) p1⟩ : Po0Op.{u}) ⟶
              ⟨n, cast (congrArg (fun m : DeltaOp.{u} ↦ Fin (m.len.down + 1)) hy) p2⟩).1 = 𝟙 n := by
          rintro s1 s2 p1 p2 f rfl rfl hf
          simpa using hf
        have hmap1 : ∀ (a b : Po0Fiber n) (g : a ⟶ b), ((po0FiberToPo0 n).map g).1 = 𝟙 n := by
          rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨rfl⟩⟩; rfl
        have htriv : ∀ (c : ComposableArrows (Po0Fiber n) d.len),
            (((nerveMap (po0FiberToPo0 n)).app (op d) c).map' i (i + 1) (by omega) hi).1 = 𝟙 n :=
          fun c ↦ hmap1 _ _ (c.map (homOfLE (Fin.castSucc_le_succ fi)))
        exact (htriv _).trans
          (hstep ((pFst.app (op d) z).map (homOfLE (Fin.castSucc_le_succ fi)))
            (hbase fi.castSucc) (hbase fi.succ) hm').symm
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]; rfl

namespace SimplicialMonoidAction

variable (A : SimplicialMonoidAction.{u})

/-- Enriched-string predicate on a fiber diagram `F : nerve (PoFiber n) ⟶ A.M0`. -/
def IsEnrichedFiberDiagram (n : DeltaOp.{u}) (F : nerve (PoFiber n) ⟶ A.M0) : Prop :=
  (∀ (i i' j : Fin (n.len.down + 1)) (hi : i ≤ i') (hj : i' ≤ j),
    IsCocartesianEdge A.p0
      (nerveEdge (homOfLE (⟨hi, le_refl j⟩ : (⟨i, j, le_trans hi hj⟩ : PoFiber n) ≤ ⟨i', j, hj⟩)) ≫ F)) ∧
  (∀ (i i' j' j : Fin (n.len.down + 1)) (hi : i ≤ i') (hij' : i' ≤ j') (hj : j' ≤ j),
    IsCocartesianEdge A.pE
      (nerveEdge (homOfLE (⟨hi, hj⟩ : (⟨i, j, le_trans hi (le_trans hij' hj)⟩ : PoFiber n) ≤ ⟨i', j', hij'⟩)) ≫
        F ≫ A.L_E))

/-- The full subcomplex of enriched fiber diagrams over `n : DeltaOp`. -/
abbrev EnrichedFiberMaps (n : DeltaOp.{u}) :
    (overMappingSpace (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0)).Subcomplex :=
  mapsOverSubcomplex (nerveMap (jPoFiber n)) A.p0 (A.IsEnrichedFiberDiagram n)

/-- The constant map `nerve (Po0Fiber n) ⟶ A.M0` at `G₀`. -/
def constFiber0Map (G₀ : A.M0 _⦋0⦌) (n : DeltaOp.{u}) : nerve (Po0Fiber n) ⟶ A.M0 :=
  SSet.const G₀

theorem constFiber0Map_over (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) (n : DeltaOp.{u}) :
    A.constFiber0Map G₀ n ≫ A.p0 = nerveMap (jPo0Fiber n) := by
  rw [constFiber0Map, SSet.const_comp, hG₀]
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
  · exact (jPo0_obj ⟨n, (x.obj i).as.down⟩).symm
  · change DeltaOpHom.mk _ = DeltaOpHom.mk _
    congr 1; ext t
    have hfin : ∀ (a b : Fin ((deltaObj.{u} 0).len.down + 1)), a = b := fun a b ↦
      Fin.ext (by have := a.isLt; have := b.isLt; dsimp [deltaObj] at *; omega)
    exact congrArg Fin.val (hfin _ _)

/-- The model of the strict fiber of `q_G : EndOpG A G₀ hG₀ ⟶ nerve DeltaOp` over `n` as a
pullback of `mapsOverSubcomplex`. -/
abbrev EnrichedStringFiber (G₀ : A.M0 _⦋0⦌) (n : DeltaOp.{u}) : SSet.{u} :=
  pullback
    (mapsOverInclusion (nerveMap (jPoFiber n)) A.p0 (A.IsEnrichedFiberDiagram n) ≫
      (pre (nerveMap (inclPo0Fiber n))).app A.M0)
    (functionSpaceDiagramPoint (A.constFiber0Map G₀ n))

private theorem str0Transpose_precomp_eq {K₁ K₂ : SSet.{u}}
    (u : K₁ ⟶ K₂) (f : K₂ ⟶ A.StrM_0) (g : K₁ ⟶ A.StrM_0) (h : u ≫ f = g) :
    A.str0Transpose g =
      pullback.map (nerveMap πPo0.{u}) (g ≫ A.q_0) (nerveMap πPo0.{u}) (f ≫ A.q_0)
        (𝟙 _) u (𝟙 _) (by simp) (by simp [← h, Category.assoc]) ≫
      A.str0Transpose f := by
  subst h; exact A.str0Transpose_precomp u f

/-- Strict isomorphism `strictFiber A.q_all (nerveVertex n) ≅ overMappingSpace (nerveMap (jPoFiber n)) A.p0`. -/
def strictFiberQAllIso (n : DeltaOp.{u}) :
    strictFiber A.q_all (nerveVertex n) ≅
      overMappingSpace (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0) := by
  let S := strictFiber A.q_all (nerveVertex n)
  let O := overMappingSpace (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0)
  have hSq : pullback.fst A.q_all (SSet.const (nerveVertex n) : (Δ[0] : SSet.{u}) ⟶ _) ≫ A.q_all =
      (SSet.const (nerveVertex n) : S ⟶ _) := by
    rw [pullback.condition, SSet.comp_const]
  let homMap : S ⟶ O :=
    (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0) S).symm
      ⟨(nervePoFiberTensorIso n S).hom ≫
        pullback.map (nerveMap πPo.{u}) (SSet.const (nerveVertex n)) (nerveMap πPo.{u})
          (pullback.fst A.q_all (SSet.const (nerveVertex n)) ≫ A.q_all) (𝟙 _) (𝟙 _) (𝟙 _)
          (by simp) (by simp [hSq]) ≫
        A.strAllTranspose (pullback.fst A.q_all (SSet.const (nerveVertex n))), by
        dsimp only [Over.mk_left, Over.mk_hom]
        rw [Category.assoc, Category.assoc, A.strAllTranspose_over,
          ← Category.assoc (pullback.map _ _ _ _ _ _ _ _ _), pullback.lift_fst, Category.comp_id,
          ← Category.assoc, nervePoFiberTensorIso, pullback.lift_fst, Category.assoc,
          nerveMap_comp_eq]⟩
  let gO : pullback (nerveMap πPo.{u}) (SSet.const (nerveVertex n) : O ⟶ nerve DeltaOp.{u}) ⟶ A.M0 :=
    (nervePoFiberTensorIso n O).inv ≫
      (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0) O (𝟙 O)).val
  have hgO : gO ≫ A.p0 =
      pullback.fst (nerveMap πPo.{u}) (SSet.const (nerveVertex n)) ≫ nerveMap jPo.{u} := by
    dsimp only [gO]
    have hprop : (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0) O (𝟙 O)).val ≫ A.p0 =
        fst (nerve (PoFiber n)) O ≫ nerveMap (jPoFiber n) :=
      (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0) O (𝟙 O)).property
    rw [Category.assoc, hprop]
    have h1 : fst (nerve (PoFiber n)) O ≫ nerveMap (jPoFiber n) =
        (nervePoFiberTensorIso n O).hom ≫
          pullback.fst (nerveMap πPo.{u}) (SSet.const (nerveVertex n) : O ⟶ nerve DeltaOp.{u}) ≫
            nerveMap jPo.{u} := by
      dsimp only [nervePoFiberTensorIso]
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, nerveMap_comp_eq]
    rw [h1, Iso.inv_hom_id_assoc]
  let invMap : O ⟶ S :=
    pullback.lift (A.strAllLift (SSet.const (nerveVertex n)) gO hgO)
      (stdSimplex.isTerminalObj₀.from O) (by rw [A.strAllLift_q_all, SSet.comp_const])
  refine { hom := homMap, inv := invMap, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · have hOver : A.strAllOverMap (homMap ≫ invMap ≫ pullback.fst _ _) =
            Over.homMk (𝟙 S) (by
              simp only [Over.mk_hom, Category.assoc, hSq, SSet.comp_const]) ≫
              A.strAllOverMap (pullback.fst A.q_all (SSet.const (nerveVertex n))) := by
          apply (transposeEquiv (nerveMap πPo.{u}) _ A.M0).injective
          rw [transposeEquiv_precompose]
          change A.strAllTranspose (homMap ≫ invMap ≫ pullback.fst _ _) = _
          have hfst' : invMap ≫ pullback.fst A.q_all (SSet.const (nerveVertex n)) =
              A.strAllLift (SSet.const (nerveVertex n)) gO hgO := pullback.lift_fst _ _ _
          rw [A.strAllTranspose_precomp homMap (invMap ≫ pullback.fst A.q_all (SSet.const (nerveVertex n))),
            A.strAllTranspose_precomp_eq (𝟙 O)
              (A.strAllLift (SSet.const (nerveVertex n)) gO hgO)
              (invMap ≫ pullback.fst A.q_all (SSet.const (nerveVertex n)))
              ((Category.id_comp _).trans hfst'.symm),
            A.strAllTranspose_strAllLift]
          dsimp only [gO]
          have hmid :
              pullback.map (nerveMap πPo.{u})
                ((homMap ≫ invMap ≫ pullback.fst A.q_all (SSet.const (nerveVertex n))) ≫ A.q_all)
                (nerveMap πPo.{u}) ((invMap ≫ pullback.fst A.q_all (SSet.const (nerveVertex n))) ≫ A.q_all)
                (𝟙 _) homMap (𝟙 _) (by simp) (by simp [Category.assoc]) ≫
              pullback.map (nerveMap πPo.{u})
                ((invMap ≫ pullback.fst A.q_all (SSet.const (nerveVertex n))) ≫ A.q_all)
                (nerveMap πPo.{u}) (A.strAllLift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_all)
                (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hfst']) ≫
              pullback.map (nerveMap πPo.{u})
                (A.strAllLift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_all)
                (nerveMap πPo.{u}) (SSet.const (nerveVertex n))
                (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [A.strAllLift_q_all]) ≫
              (nervePoFiberTensorIso n O).inv =
              pullback.map (nerveMap πPo.{u})
                ((homMap ≫ invMap ≫ pullback.fst A.q_all (SSet.const (nerveVertex n))) ≫ A.q_all)
                (nerveMap πPo.{u}) (SSet.const (nerveVertex n))
                (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [Category.assoc, hSq, SSet.comp_const]) ≫
              (nervePoFiberTensorIso n S).inv ≫ (nerve (PoFiber n) ◁ homMap) := by
            rw [← cancel_mono (nervePoFiberTensorIso n O).hom]
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
            have hwh : (nerve (PoFiber n) ◁ homMap) ≫ (nervePoFiberTensorIso n O).hom =
                (nervePoFiberTensorIso n S).hom ≫
                  pullback.map (nerveMap πPo.{u}) (SSet.const (nerveVertex n))
                    (nerveMap πPo.{u}) (SSet.const (nerveVertex n)) (𝟙 _) homMap (𝟙 _)
                    (by simp) (by simp [SSet.comp_const]) := by
              apply pullback.hom_ext <;> simp [nervePoFiberTensorIso]
            rw [hwh, Iso.inv_hom_id_assoc]
            apply pullback.hom_ext <;> simp
          have hmid_ev := congrArg
            (· ≫ (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0) O (𝟙 O)).val)
            hmid
          simp only [Category.assoc] at hmid_ev
          have hev : (nerve (PoFiber n) ◁ homMap) ≫
              (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0) O (𝟙 O)).val =
              (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0) S homMap).val := by
            have := overMappingSpaceHomEquiv_nat
              (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0) homMap (𝟙 O)
            simpa [Category.comp_id] using this.symm
          refine hmid_ev.trans ?_
          rw [hev, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
          refine (Category.assoc _ _ _).symm.trans (congrArg
            (· ≫ A.strAllTranspose (pullback.fst A.q_all (SSet.const (nerveVertex n)))) ?_)
          apply pullback.hom_ext
          · simp; erw [Over.whiskerLeft_left_fst]; rfl
          · simp; erw [Over.whiskerLeft_left_snd]; simp
        have hleft := congrArg CommaMorphism.left hOver
        simpa [strAllOverMap, Category.assoc] using hleft
      · change homMap ≫ (invMap ≫ pullback.fst A.q_all (SSet.const (nerveVertex n))) ≫ A.q_all =
          (𝟙 S ≫ pullback.fst A.q_all (SSet.const (nerveVertex n))) ≫ A.q_all
        simp only [invMap, pullback.lift_fst, A.strAllLift_q_all, SSet.comp_const,
          Category.id_comp, hSq]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0) O).injective
    apply Subtype.ext
    have hnat := overMappingSpaceHomEquiv_nat
      (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0) invMap homMap
    rw [hnat, Equiv.apply_symm_apply]
    have hfst : invMap ≫ pullback.fst A.q_all (SSet.const (nerveVertex n)) =
        A.strAllLift (SSet.const (nerveVertex n)) gO hgO := pullback.lift_fst _ _ _
    have htr := A.strAllTranspose_precomp_eq invMap
      (pullback.fst A.q_all (SSet.const (nerveVertex n)))
      (A.strAllLift (SSet.const (nerveVertex n)) gO hgO) hfst
    have h1 : (nerve (PoFiber n) ◁ invMap) ≫ (nervePoFiberTensorIso n S).hom =
        (nervePoFiberTensorIso n O).hom ≫
          pullback.map (nerveMap πPo.{u}) (SSet.const (nerveVertex n))
            (nerveMap πPo.{u}) (SSet.const (nerveVertex n)) (𝟙 _) invMap (𝟙 _)
            (by simp) (by simp [SSet.comp_const]) := by
      apply pullback.hom_ext <;> simp [nervePoFiberTensorIso]
    dsimp only [Over.mk_left]
    rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, Category.assoc]
    have h2 : pullback.map (nerveMap πPo.{u}) (SSet.const (nerveVertex n))
          (nerveMap πPo.{u}) (SSet.const (nerveVertex n)) (𝟙 _) invMap (𝟙 _)
          (by simp) (by simp [SSet.comp_const]) ≫
        pullback.map (nerveMap πPo.{u}) (SSet.const (nerveVertex n))
          (nerveMap πPo.{u}) (pullback.fst A.q_all (SSet.const (nerveVertex n)) ≫ A.q_all)
          (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hSq]) =
        pullback.map (nerveMap πPo.{u}) (SSet.const (nerveVertex n))
          (nerveMap πPo.{u}) (A.strAllLift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_all)
          (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [strAllLift_q_all]) ≫
        pullback.map (nerveMap πPo.{u})
          (A.strAllLift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_all)
          (nerveMap πPo.{u}) (pullback.fst A.q_all (SSet.const (nerveVertex n)) ≫ A.q_all)
          (𝟙 _) invMap (𝟙 _) (by simp) (by simp [← hfst, Category.assoc]) := by
      apply pullback.hom_ext <;> simp
    have h2_assoc := congrArg (· ≫ A.strAllTranspose (pullback.fst A.q_all (SSet.const (nerveVertex n)))) h2
    simp only [Category.assoc] at h2_assoc
    rw [h2_assoc, ← htr, A.strAllTranspose_strAllLift]
    dsimp only [gO]
    have h3 : (nervePoFiberTensorIso n O).hom ≫
        pullback.map (nerveMap πPo.{u}) (SSet.const (nerveVertex n))
          (nerveMap πPo.{u}) (A.strAllLift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_all)
          (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [strAllLift_q_all]) ≫
        pullback.map (nerveMap πPo.{u})
          (A.strAllLift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_all)
          (nerveMap πPo.{u}) (SSet.const (nerveVertex n)) (𝟙 _) (𝟙 _) (𝟙 _)
          (by simp) (by simp [strAllLift_q_all]) ≫
        (nervePoFiberTensorIso n O).inv = 𝟙 _ := by
      have hid : pullback.map (nerveMap πPo.{u}) (SSet.const (nerveVertex n))
          (nerveMap πPo.{u}) (A.strAllLift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_all)
          (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [strAllLift_q_all]) ≫
        pullback.map (nerveMap πPo.{u})
          (A.strAllLift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_all)
          (nerveMap πPo.{u}) (SSet.const (nerveVertex n)) (𝟙 _) (𝟙 _) (𝟙 _)
          (by simp) (by simp [strAllLift_q_all]) = 𝟙 _ := by
        apply pullback.hom_ext <;> simp
      rw [← Category.assoc (pullback.map _ _ _ _ _ _ _ _ _), hid, Category.id_comp, Iso.hom_inv_id]
    simp only [← Category.assoc] at h3 ⊢
    rw [h3, Category.id_comp]

/-- Strict isomorphism `strictFiber A.q_0 (nerveVertex n) ≅ overMappingSpace (nerveMap (jPo0Fiber n)) A.p0`. -/
def strictFiberQ0Iso (n : DeltaOp.{u}) :
    strictFiber A.q_0 (nerveVertex n) ≅
      overMappingSpace (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0) := by
  let S := strictFiber A.q_0 (nerveVertex n)
  let O := overMappingSpace (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0)
  have hSq : pullback.fst A.q_0 (SSet.const (nerveVertex n) : (Δ[0] : SSet.{u}) ⟶ _) ≫ A.q_0 =
      (SSet.const (nerveVertex n) : S ⟶ _) := by
    rw [pullback.condition, SSet.comp_const]
  let homMap : S ⟶ O :=
    (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0) S).symm
      ⟨(nervePo0FiberTensorIso n S).hom ≫
        pullback.map (nerveMap πPo0.{u}) (SSet.const (nerveVertex n)) (nerveMap πPo0.{u})
          (pullback.fst A.q_0 (SSet.const (nerveVertex n)) ≫ A.q_0) (𝟙 _) (𝟙 _) (𝟙 _)
          (by simp) (by simp [hSq]) ≫
        A.str0Transpose (pullback.fst A.q_0 (SSet.const (nerveVertex n))), by
        dsimp only [Over.mk_left, Over.mk_hom]
        rw [Category.assoc, Category.assoc, A.str0Transpose_over,
          ← Category.assoc (pullback.map _ _ _ _ _ _ _ _ _), pullback.lift_fst, Category.comp_id,
          ← Category.assoc, nervePo0FiberTensorIso, pullback.lift_fst, Category.assoc,
          nerveMap_comp_eq]
        change fst _ _ ≫ nerveMap (po0FiberToPo0 n ⋙ inclPo0 ⋙ jPo) = _
        rw [← Functor.assoc, po0FiberToPo0_comp_inclPo0]; rfl⟩
  let gO : pullback (nerveMap πPo0.{u}) (SSet.const (nerveVertex n) : O ⟶ nerve DeltaOp.{u}) ⟶ A.M0 :=
    (nervePo0FiberTensorIso n O).inv ≫
      (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0) O (𝟙 O)).val
  have hgO : gO ≫ A.p0 =
      pullback.fst (nerveMap πPo0.{u}) (SSet.const (nerveVertex n)) ≫ nerveMap jPo0.{u} := by
    dsimp only [gO]
    have hprop : (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0) O (𝟙 O)).val ≫ A.p0 =
        fst (nerve (Po0Fiber n)) O ≫ nerveMap (jPo0Fiber n) :=
      (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0) O (𝟙 O)).property
    rw [Category.assoc, hprop]
    have h1 : fst (nerve (Po0Fiber n)) O ≫ nerveMap (jPo0Fiber n) =
        (nervePo0FiberTensorIso n O).hom ≫
          pullback.fst (nerveMap πPo0.{u}) (SSet.const (nerveVertex n) : O ⟶ nerve DeltaOp.{u}) ≫
            nerveMap jPo0.{u} := by
      dsimp only [nervePo0FiberTensorIso]
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, nerveMap_comp_eq]
      change fst _ _ ≫ nerveMap ((inclPo0Fiber n ⋙ poFiberToPo n) ⋙ jPo) =
        fst _ _ ≫ nerveMap ((po0FiberToPo0 n ⋙ inclPo0) ⋙ jPo)
      rw [po0FiberToPo0_comp_inclPo0]
    rw [h1, Iso.inv_hom_id_assoc]
  let invMap : O ⟶ S :=
    pullback.lift (A.str0Lift (SSet.const (nerveVertex n)) gO hgO)
      (stdSimplex.isTerminalObj₀.from O) (by rw [A.str0Lift_q_0, SSet.comp_const])
  refine { hom := homMap, inv := invMap, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · have hOver : A.str0OverMap (homMap ≫ invMap ≫ pullback.fst _ _) =
            Over.homMk (𝟙 S) (by
              simp only [Over.mk_hom, Category.assoc, hSq, SSet.comp_const]) ≫
              A.str0OverMap (pullback.fst A.q_0 (SSet.const (nerveVertex n))) := by
          apply (transposeEquiv (nerveMap πPo0.{u}) _ A.M0).injective
          rw [transposeEquiv_precompose]
          change A.str0Transpose (homMap ≫ invMap ≫ pullback.fst _ _) = _
          have hfst' : invMap ≫ pullback.fst A.q_0 (SSet.const (nerveVertex n)) =
              A.str0Lift (SSet.const (nerveVertex n)) gO hgO := pullback.lift_fst _ _ _
          rw [A.str0Transpose_precomp homMap (invMap ≫ pullback.fst A.q_0 (SSet.const (nerveVertex n))),
            A.str0Transpose_precomp_eq (𝟙 O)
              (A.str0Lift (SSet.const (nerveVertex n)) gO hgO)
              (invMap ≫ pullback.fst A.q_0 (SSet.const (nerveVertex n)))
              ((Category.id_comp _).trans hfst'.symm),
            A.str0Transpose_str0Lift]
          dsimp only [gO]
          have hmid :
              pullback.map (nerveMap πPo0.{u})
                ((homMap ≫ invMap ≫ pullback.fst A.q_0 (SSet.const (nerveVertex n))) ≫ A.q_0)
                (nerveMap πPo0.{u}) ((invMap ≫ pullback.fst A.q_0 (SSet.const (nerveVertex n))) ≫ A.q_0)
                (𝟙 _) homMap (𝟙 _) (by simp) (by simp [Category.assoc]) ≫
              pullback.map (nerveMap πPo0.{u})
                ((invMap ≫ pullback.fst A.q_0 (SSet.const (nerveVertex n))) ≫ A.q_0)
                (nerveMap πPo0.{u}) (A.str0Lift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_0)
                (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hfst']) ≫
              pullback.map (nerveMap πPo0.{u})
                (A.str0Lift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_0)
                (nerveMap πPo0.{u}) (SSet.const (nerveVertex n))
                (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [A.str0Lift_q_0]) ≫
              (nervePo0FiberTensorIso n O).inv =
              pullback.map (nerveMap πPo0.{u})
                ((homMap ≫ invMap ≫ pullback.fst A.q_0 (SSet.const (nerveVertex n))) ≫ A.q_0)
                (nerveMap πPo0.{u}) (SSet.const (nerveVertex n))
                (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [Category.assoc, hSq, SSet.comp_const]) ≫
              (nervePo0FiberTensorIso n S).inv ≫ (nerve (Po0Fiber n) ◁ homMap) := by
            rw [← cancel_mono (nervePo0FiberTensorIso n O).hom]
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
            have hwh : (nerve (Po0Fiber n) ◁ homMap) ≫ (nervePo0FiberTensorIso n O).hom =
                (nervePo0FiberTensorIso n S).hom ≫
                  pullback.map (nerveMap πPo0.{u}) (SSet.const (nerveVertex n))
                    (nerveMap πPo0.{u}) (SSet.const (nerveVertex n)) (𝟙 _) homMap (𝟙 _)
                    (by simp) (by simp [SSet.comp_const]) := by
              apply pullback.hom_ext <;> simp [nervePo0FiberTensorIso]
            rw [hwh, Iso.inv_hom_id_assoc]
            apply pullback.hom_ext <;> simp
          have hmid_ev := congrArg
            (· ≫ (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0) O (𝟙 O)).val)
            hmid
          simp only [Category.assoc] at hmid_ev
          have hev : (nerve (Po0Fiber n) ◁ homMap) ≫
              (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0) O (𝟙 O)).val =
              (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0) S homMap).val := by
            have := overMappingSpaceHomEquiv_nat
              (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0) homMap (𝟙 O)
            simpa [Category.comp_id] using this.symm
          refine hmid_ev.trans ?_
          rw [hev, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
          refine (Category.assoc _ _ _).symm.trans (congrArg
            (· ≫ A.str0Transpose (pullback.fst A.q_0 (SSet.const (nerveVertex n)))) ?_)
          apply pullback.hom_ext
          · simp; erw [Over.whiskerLeft_left_fst]; rfl
          · simp; erw [Over.whiskerLeft_left_snd]; simp
        have hleft := congrArg CommaMorphism.left hOver
        simpa [str0OverMap, Category.assoc] using hleft
      · change homMap ≫ (invMap ≫ pullback.fst A.q_0 (SSet.const (nerveVertex n))) ≫ A.q_0 =
          (𝟙 S ≫ pullback.fst A.q_0 (SSet.const (nerveVertex n))) ≫ A.q_0
        simp only [invMap, pullback.lift_fst, A.str0Lift_q_0, SSet.comp_const,
          Category.id_comp, hSq]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0) O).injective
    apply Subtype.ext
    have hnat := overMappingSpaceHomEquiv_nat
      (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0) invMap homMap
    rw [hnat, Equiv.apply_symm_apply]
    have hfst : invMap ≫ pullback.fst A.q_0 (SSet.const (nerveVertex n)) =
        A.str0Lift (SSet.const (nerveVertex n)) gO hgO := pullback.lift_fst _ _ _
    have htr := A.str0Transpose_precomp_eq invMap
      (pullback.fst A.q_0 (SSet.const (nerveVertex n)))
      (A.str0Lift (SSet.const (nerveVertex n)) gO hgO) hfst
    have h1 : (nerve (Po0Fiber n) ◁ invMap) ≫ (nervePo0FiberTensorIso n S).hom =
        (nervePo0FiberTensorIso n O).hom ≫
          pullback.map (nerveMap πPo0.{u}) (SSet.const (nerveVertex n))
            (nerveMap πPo0.{u}) (SSet.const (nerveVertex n)) (𝟙 _) invMap (𝟙 _)
            (by simp) (by simp [SSet.comp_const]) := by
      apply pullback.hom_ext <;> simp [nervePo0FiberTensorIso]
    dsimp only [Over.mk_left]
    rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, Category.assoc]
    have h2 : pullback.map (nerveMap πPo0.{u}) (SSet.const (nerveVertex n))
          (nerveMap πPo0.{u}) (SSet.const (nerveVertex n)) (𝟙 _) invMap (𝟙 _)
          (by simp) (by simp [SSet.comp_const]) ≫
        pullback.map (nerveMap πPo0.{u}) (SSet.const (nerveVertex n))
          (nerveMap πPo0.{u}) (pullback.fst A.q_0 (SSet.const (nerveVertex n)) ≫ A.q_0)
          (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [hSq]) =
        pullback.map (nerveMap πPo0.{u}) (SSet.const (nerveVertex n))
          (nerveMap πPo0.{u}) (A.str0Lift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_0)
          (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [str0Lift_q_0]) ≫
        pullback.map (nerveMap πPo0.{u})
          (A.str0Lift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_0)
          (nerveMap πPo0.{u}) (pullback.fst A.q_0 (SSet.const (nerveVertex n)) ≫ A.q_0)
          (𝟙 _) invMap (𝟙 _) (by simp) (by simp [← hfst, Category.assoc]) := by
      apply pullback.hom_ext <;> simp
    have h2_assoc := congrArg (· ≫ A.str0Transpose (pullback.fst A.q_0 (SSet.const (nerveVertex n)))) h2
    simp only [Category.assoc] at h2_assoc
    rw [h2_assoc, ← htr, A.str0Transpose_str0Lift]
    dsimp only [gO]
    have h3 : (nervePo0FiberTensorIso n O).hom ≫
        pullback.map (nerveMap πPo0.{u}) (SSet.const (nerveVertex n))
          (nerveMap πPo0.{u}) (A.str0Lift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_0)
          (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [str0Lift_q_0]) ≫
        pullback.map (nerveMap πPo0.{u})
          (A.str0Lift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_0)
          (nerveMap πPo0.{u}) (SSet.const (nerveVertex n)) (𝟙 _) (𝟙 _) (𝟙 _)
          (by simp) (by simp [str0Lift_q_0]) ≫
        (nervePo0FiberTensorIso n O).inv = 𝟙 _ := by
      have hid : pullback.map (nerveMap πPo0.{u}) (SSet.const (nerveVertex n))
          (nerveMap πPo0.{u}) (A.str0Lift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_0)
          (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [str0Lift_q_0]) ≫
        pullback.map (nerveMap πPo0.{u})
          (A.str0Lift (SSet.const (nerveVertex n)) gO hgO ≫ A.q_0)
          (nerveMap πPo0.{u}) (SSet.const (nerveVertex n)) (𝟙 _) (𝟙 _) (𝟙 _)
          (by simp) (by simp [str0Lift_q_0]) = 𝟙 _ := by
        apply pullback.hom_ext <;> simp
      rw [← Category.assoc (pullback.map _ _ _ _ _ _ _ _ _), hid, Category.id_comp, Iso.hom_inv_id]
    simp only [← Category.assoc] at h3 ⊢
    rw [h3, Category.id_comp]

/-- `strictFiberQAllIso` matches `evalFiberEdge` with evaluation of the corresponding fiber
diagram on an edge of `nerve (PoFiber n)`. -/
theorem evalFiberEdge_eq_strictFiberQAllIso (n : DeltaOp.{u})
    (x : (strictFiber A.q_all (nerveVertex n)) _⦋0⦌)
    {i i' j' j : Fin (n.len.down + 1)} (hi : i ≤ i') (hij' : i' ≤ j') (hj : j' ≤ j) :
    let v := (pullback.fst A.q_all (SSet.const (nerveVertex n))).app (op ⦋0⦌) x
    have hv : A.q_all.app (op ⦋0⦌) v = ComposableArrows.mk₀ n := by
      have h1 := ConcreteCategory.congr_hom (congr_app
        (pullback.condition (f := A.q_all) (g := SSet.const (nerveVertex n))) (op ⦋0⦌)) x
      exact h1
    let F := (overMappingSpaceVertexEquiv (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0)
      ((A.strictFiberQAllIso n).hom.app (op ⦋0⦌) x)).left
    A.evalFiberEdge v hv hi hij' hj =
      nerveEdge (homOfLE (⟨hi, hj⟩ : (⟨i, j, le_trans hi (le_trans hij' hj)⟩ : PoFiber n) ≤
        ⟨i', j', hij'⟩)) ≫ F := by
  intro v hv F
  have hF : fst (nerve (PoFiber n)) Δ[0] ≫ F =
      (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0) Δ[0]
        (SSet.const x ≫ (A.strictFiberQAllIso n).hom)).val := by
    have hx : SSet.const x ≫ (A.strictFiberQAllIso n).hom =
        SSet.yonedaEquiv.symm ((A.strictFiberQAllIso n).hom.app (op ⦋0⦌) x) := by
      rw [SSet.const_comp, SSet.yonedaEquiv_symm_zero]
    rw [hx]
    have hs : fst (nerve (PoFiber n)) Δ[0] ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    change fst (nerve (PoFiber n)) Δ[0] ≫
      (lift (𝟙 (nerve (PoFiber n))) (stdSimplex.isTerminalObj₀.from (nerve (PoFiber n))) ≫ _) = _
    rw [← Category.assoc, hs, Category.id_comp]
  have hnat := overMappingSpaceHomEquiv_nat
    (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0)
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) (A.strictFiberQAllIso n).hom
  have hFx : fst (nerve (PoFiber n)) Δ[0] ≫ F =
      (nerve (PoFiber n) ◁ SSet.const x) ≫ (nervePoFiberTensorIso n _).hom ≫
        pullback.map (nerveMap πPo.{u}) (SSet.const (nerveVertex n)) (nerveMap πPo.{u})
          (pullback.fst A.q_all (SSet.const (nerveVertex n)) ≫ A.q_all) (𝟙 _) (𝟙 _) (𝟙 _)
          (by simp) (by simp [pullback.condition, SSet.comp_const]) ≫
        A.strAllTranspose (pullback.fst A.q_all (SSet.const (nerveVertex n))) := by
    rw [hF, hnat]
    dsimp only [strictFiberQAllIso]
    rw [Equiv.apply_symm_apply]
    rfl
  have htr := A.strAllTranspose_precomp_eq (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _)
    (pullback.fst A.q_all (SSet.const (nerveVertex n))) (SSet.const v) (by rw [SSet.const_comp])
  dsimp only [evalFiberEdge]
  rw [htr]
  have hlhs : lift (nerveEdge (homOfLE (⟨hi, hj⟩ : (⟨i, j, le_trans hi (le_trans hij' hj)⟩ : PoFiber n) ≤
        ⟨i', j', hij'⟩))) (stdSimplex.isTerminalObj₀.from _) ≫
      fst (nerve (PoFiber n)) Δ[0] ≫ F =
      nerveEdge (homOfLE (⟨hi, hj⟩ : (⟨i, j, le_trans hi (le_trans hij' hj)⟩ : PoFiber n) ≤
        ⟨i', j', hij'⟩)) ≫ F := by
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst]
  rw [← hlhs, hFx]
  simp only [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.map, pullback.lift_fst, Category.comp_id,
      nervePoFiberTensorIso, CartesianMonoidalCategory.lift_fst_assoc,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, nerveEdge, nerveEdge]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine ComposableArrows.ext (fun k ↦ by fin_cases k <;> rfl) (fun k hk ↦ ?_)
    have hk0 : k = 0 := by omega
    subst hk0
    apply Subtype.ext
    change (poFiberHom n hi hij' hj).1 =
      (eqToHom rfl ≫ (poFiberToPo n).map (homOfLE (⟨hi, hj⟩ :
        (⟨i, j, le_trans hi (le_trans hij' hj)⟩ : PoFiber n) ≤ ⟨i', j', hij'⟩)) ≫ eqToHom rfl).1
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · simp only [Category.assoc, pullback.map, pullback.lift_snd, Category.comp_id,
      nervePoFiberTensorIso, SSet.comp_const]
    rw [CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
      CartesianMonoidalCategory.lift_snd, SSet.comp_const]

/-- Strict isomorphism between `strictFiber (A.q_G G₀ hG₀) (nerveVertex n)` and
`A.EnrichedStringFiber G₀ n`. -/
def strictFiberQGIso (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) (n : DeltaOp.{u}) :
    strictFiber (A.q_G G₀ hG₀) (nerveVertex n) ≅ A.EnrichedStringFiber G₀ n := by
  let S := strictFiber (A.q_G G₀ hG₀) (nerveVertex n)
  let O := overMappingSpace (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0)
  let O0 := overMappingSpace (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0)
  -- Map `S ⟶ strictFiber A.q_all (nerveVertex n)`
  let toAll : S ⟶ strictFiber A.q_all (nerveVertex n) :=
    pullback.lift
      (pullback.fst (A.q_G G₀ hG₀) (SSet.const (nerveVertex n)) ≫
        pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι)
      (pullback.snd (A.q_G G₀ hG₀) (SSet.const (nerveVertex n)))
      (by
        have hq : A.restEn ≫ A.q_0 = A.q_en := by rw [Category.assoc, A.restAll_comp_q_0]
        rw [Category.assoc, Category.assoc]
        change pullback.fst (A.q_G G₀ hG₀) (SSet.const (nerveVertex n)) ≫
          pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.q_en = _
        rw [← hq, ← Category.assoc (pullback.fst A.restEn _),
          pullback.condition, Category.assoc, A.constStr0_comp_q_0, Category.comp_id]
        exact pullback.condition)
  let toO : S ⟶ O := toAll ≫ (A.strictFiberQAllIso n).hom
  -- Check that `toO` lands in `A.EnrichedFiberMaps n`
  have htoO_mem : Subcomplex.range toO ≤ A.EnrichedFiberMaps n := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ toO fun s ↦ ?_
    let x : (strictFiber A.q_all (nerveVertex n)) _⦋0⦌ := toAll.app (op ⦋0⦌) s
    let v_en : (A.StrM_en : SSet.{u}) _⦋0⦌ :=
      (pullback.fst (A.q_G G₀ hG₀) (SSet.const (nerveVertex n)) ≫
        pullback.fst A.restEn (A.constStr0 G₀ hG₀)).app (op ⦋0⦌) s
    have hv_eq : (pullback.fst A.q_all (SSet.const (nerveVertex n))).app (op ⦋0⦌) x = v_en.1 := by
      change (toAll ≫ pullback.fst A.q_all (SSet.const (nerveVertex n))).app (op ⦋0⦌) s = _
      rw [pullback.lift_fst]; rfl
    have hen : A.IsEnrichedString v_en.1 :=
      (HigherToposTheory.mem_fullSubcategory_obj_zero _ v_en.1).1 v_en.2
    have hq_all : A.q_all.app (op ⦋0⦌) ((pullback.fst A.q_all (SSet.const (nerveVertex n))).app
        (op ⦋0⦌) x) = ComposableArrows.mk₀ n :=
      ConcreteCategory.congr_hom (congr_app
        (pullback.condition (f := A.q_all) (g := SSet.const (nerveVertex n))) (op ⦋0⦌)) x
    obtain ⟨h1, h2⟩ := hen n (hv_eq ▸ hq_all)
    constructor
    · intro i i' j hi hj
      have he := A.evalFiberEdge_eq_strictFiberQAllIso n x hi hj (le_refl j)
      erw [← he]
      simpa [hv_eq] using h1 i i' j hi hj
    · intro i i' j' j hi hij' hj
      have he := A.evalFiberEdge_eq_strictFiberQAllIso n x hi hij' hj
      rw [← Category.assoc]
      erw [← he]
      simpa [hv_eq] using h2 i i' j' j hi hij' hj
  let toEn : S ⟶ (A.EnrichedFiberMaps n : SSet.{u}) := Subcomplex.lift toO htoO_mem
  -- Check that `toEn` restricts to `constFiber0Map G₀ n` on `Po0Fiber n`
  have hcompat : ∀ (K : SSet.{u}) (f : K ⟶ strictFiber A.q_all (nerveVertex n)),
      (f ≫ (A.strictFiberQAllIso n).hom ≫
        pullback.fst ((ihom (nerve (PoFiber n))).map A.p0)
          (functionSpaceDiagramPoint (nerveMap (jPoFiber n)))) ≫
        (pre (nerveMap (inclPo0Fiber n))).app A.M0 =
      pullback.lift (f ≫ pullback.fst _ _ ≫ A.restAll) (f ≫ pullback.snd _ _)
        (by rw [Category.assoc, Category.assoc, A.restAll_comp_q_0, Category.assoc,
          pullback.condition]) ≫ (A.strictFiberQ0Iso n).hom ≫
        pullback.fst ((ihom (nerve (Po0Fiber n))).map A.p0)
          (functionSpaceDiagramPoint (nerveMap (jPo0Fiber n))) := by
    intro K f
    let f0 : K ⟶ strictFiber A.q_0 (nerveVertex n) :=
      pullback.lift (f ≫ pullback.fst _ _ ≫ A.restAll) (f ≫ pullback.snd _ _)
        (by rw [Category.assoc, Category.assoc, A.restAll_comp_q_0, Category.assoc,
          pullback.condition])
    change (f ≫ (A.strictFiberQAllIso n).hom ≫ pullback.fst _ _) ≫
        (pre (nerveMap (inclPo0Fiber n))).app A.M0 =
      f0 ≫ (A.strictFiberQ0Iso n).hom ≫ pullback.fst _ _
    apply uncurry_injective
    rw [uncurry_pre_app, ← Category.assoc f, ← Category.assoc f0]
    have hL : uncurry ((f ≫ (A.strictFiberQAllIso n).hom) ≫ pullback.fst _ _) =
        (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0) K
          (f ≫ (A.strictFiberQAllIso n).hom)).val := rfl
    have hR : uncurry ((f0 ≫ (A.strictFiberQ0Iso n).hom) ≫ pullback.fst _ _) =
        (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0) K
          (f0 ≫ (A.strictFiberQ0Iso n).hom)).val := rfl
    rw [hL, hR]
    rw [overMappingSpaceHomEquiv_nat, overMappingSpaceHomEquiv_nat]
    dsimp only [strictFiberQAllIso, strictFiberQ0Iso]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have htr0 := A.str0Transpose_precomp_eq f0
      (pullback.fst A.q_0 (SSet.const (nerveVertex n)))
      ((f ≫ pullback.fst A.q_all (SSet.const (nerveVertex n))) ≫ A.restAll)
      (by rw [pullback.lift_fst, Category.assoc])
    have htrAll := A.str0Transpose_comp_restAll (f ≫ pullback.fst A.q_all (SSet.const (nerveVertex n)))
    have htrPre := A.strAllTranspose_precomp f (pullback.fst A.q_all (SSet.const (nerveVertex n)))
    have h0eq : (nerve (Po0Fiber n) ◁ f0) ≫
        (nervePo0FiberTensorIso n _).hom ≫
        pullback.map (nerveMap πPo0.{u}) (SSet.const (nerveVertex n)) (nerveMap πPo0.{u})
          (pullback.fst A.q_0 (SSet.const (nerveVertex n)) ≫ A.q_0) (𝟙 _) (𝟙 _) (𝟙 _)
          (by simp) (by simp [pullback.condition, SSet.comp_const]) ≫
        A.str0Transpose (pullback.fst A.q_0 (SSet.const (nerveVertex n))) =
        (nervePo0FiberTensorIso n K).hom ≫
        pullback.map (nerveMap πPo0.{u}) (SSet.const (nerveVertex n)) (nerveMap πPo0.{u})
          (((f ≫ pullback.fst _ _) ≫ A.restAll) ≫ A.q_0) (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
          (by simp [Category.assoc, restAll_comp_q_0, pullback.condition, SSet.comp_const]) ≫
        A.str0Transpose ((f ≫ pullback.fst _ _) ≫ A.restAll) := by
      rw [htr0]; simp only [← Category.assoc]; congr 1
      apply pullback.hom_ext <;> simp [nervePo0FiberTensorIso]
    dsimp only [Over.mk_left]
    rw [h0eq, htrAll, htrPre]
    simp only [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp [nervePoFiberTensorIso, nervePo0FiberTensorIso, po0ToPoPullback, nerveMap_comp_eq,
        po0FiberToPo0_comp_inclPo0]
    · simp [nervePoFiberTensorIso, nervePo0FiberTensorIso, po0ToPoPullback]
  have hconst0 : (pullback.lift (SSet.const (nerveVertex n) ≫ A.constStr0 G₀ hG₀) (𝟙 Δ[0])
      (by rw [Category.assoc, A.constStr0_comp_q_0, Category.comp_id, Category.id_comp]) ≫
      (A.strictFiberQ0Iso n).hom ≫
        pullback.fst ((ihom (nerve (Po0Fiber n))).map A.p0)
          (functionSpaceDiagramPoint (nerveMap (jPo0Fiber n)))) =
      functionSpaceDiagramPoint (A.constFiber0Map G₀ n) := by
    let c0 : (Δ[0] : SSet.{u}) ⟶ strictFiber A.q_0 (nerveVertex n) :=
      pullback.lift (SSet.const (nerveVertex n) ≫ A.constStr0 G₀ hG₀) (𝟙 Δ[0])
        (by rw [Category.assoc, A.constStr0_comp_q_0, Category.comp_id, Category.id_comp])
    change c0 ≫ (A.strictFiberQ0Iso n).hom ≫ pullback.fst _ _ = _
    apply uncurry_injective
    have hfv := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
      (A.constFiber0Map G₀ n) Δ[0]
    have hR : uncurry (functionSpaceDiagramPoint (A.constFiber0Map G₀ n)) =
        fst _ _ ≫ A.constFiber0Map G₀ n := by simpa using hfv
    rw [hR, ← Category.assoc]
    change (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPo0Fiber n))) (Over.mk A.p0) Δ[0]
      (c0 ≫ (A.strictFiberQ0Iso n).hom)).val = _
    rw [overMappingSpaceHomEquiv_nat]
    dsimp only [strictFiberQ0Iso]
    rw [Equiv.apply_symm_apply]
    have htr := A.str0Transpose_precomp_eq c0
      (pullback.fst A.q_0 (SSet.const (nerveVertex n)))
      (SSet.const (nerveVertex n) ≫ A.constStr0 G₀ hG₀) (pullback.lift_fst _ _ _)
    have hc0 : A.str0Transpose (A.constStr0 G₀ hG₀) =
        pullback.map (nerveMap πPo0.{u}) (A.constStr0 G₀ hG₀ ≫ A.q_0)
          (nerveMap πPo0.{u}) (𝟙 (nerve DeltaOp.{u})) (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
          (by simp [constStr0_comp_q_0]) ≫ SSet.const G₀ :=
      A.str0Transpose_str0Lift _ _ _
    have htr2 := A.str0Transpose_precomp (SSet.const (nerveVertex n) : (Δ[0] : SSet.{u}) ⟶ _)
      (A.constStr0 G₀ hG₀)
    have hstep : (nerve (Po0Fiber n) ◁ c0) ≫
        (nervePo0FiberTensorIso n _).hom ≫
        pullback.map (nerveMap πPo0.{u}) (SSet.const (nerveVertex n)) (nerveMap πPo0.{u})
          (pullback.fst A.q_0 (SSet.const (nerveVertex n)) ≫ A.q_0) (𝟙 _) (𝟙 _) (𝟙 _)
          (by simp) (by simp [pullback.condition, SSet.comp_const]) ≫
        A.str0Transpose (pullback.fst A.q_0 (SSet.const (nerveVertex n))) =
        (nervePo0FiberTensorIso n Δ[0]).hom ≫
        pullback.map (nerveMap πPo0.{u}) (SSet.const (nerveVertex n)) (nerveMap πPo0.{u})
          ((SSet.const (nerveVertex n) ≫ A.constStr0 G₀ hG₀) ≫ A.q_0) (𝟙 _) (𝟙 _) (𝟙 _)
          (by simp) (by rw [Category.assoc, A.constStr0_comp_q_0, Category.comp_id, Category.id_comp]) ≫
        A.str0Transpose (SSet.const (nerveVertex n) ≫ A.constStr0 G₀ hG₀) := by
      rw [htr]; simp only [← Category.assoc]; congr 1
      apply pullback.hom_ext <;> simp [nervePo0FiberTensorIso]
    dsimp only [Over.mk_left]
    rw [hstep, htr2, hc0]
    simp only [SSet.comp_const]
    rfl
  let homMap : S ⟶ A.EnrichedStringFiber G₀ n :=
    pullback.lift toEn (stdSimplex.isTerminalObj₀.from S) (by
      rw [← Category.assoc, mapsOverInclusion, ← Category.assoc, Subcomplex.lift_ι]
      dsimp only [toO]
      rw [Category.assoc toAll, hcompat S toAll, ← hconst0]
      simp only [← Category.assoc]
      congr 2
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, Category.assoc (stdSimplex.isTerminalObj₀.from S),
          pullback.lift_fst, ← Category.assoc toAll, pullback.lift_fst]
        have hcond := pullback.condition (f := A.restEn) (g := A.constStr0 G₀ hG₀)
        have hcond2 := pullback.condition (f := A.q_G G₀ hG₀)
          (g := (SSet.const (nerveVertex n) : (Δ[0] : SSet.{u}) ⟶ _))
        change (pullback.fst _ _ ≫ pullback.fst _ _) ≫ A.restEn = _
        rw [Category.assoc, hcond, ← Category.assoc, hcond2, Category.assoc]
        exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
  -- Inverse map: `EnrichedStringFiber G₀ n ⟶ S`
  let E := A.EnrichedStringFiber G₀ n
  let eToAll : E ⟶ strictFiber A.q_all (nerveVertex n) :=
    pullback.fst _ _ ≫ (A.EnrichedFiberMaps n).ι ≫ (A.strictFiberQAllIso n).inv
  have heToEn : Subcomplex.range (eToAll ≫ pullback.fst A.q_all (SSet.const (nerveVertex n))) ≤
      A.StrM_en := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun z ↦ ?_
    intro n' hn'
    have hq0 : A.q_all.app (op ⦋0⦌) ((eToAll ≫ pullback.fst A.q_all
        (SSet.const (nerveVertex n))).app (op ⦋0⦌) z) = ComposableArrows.mk₀ n :=
      ConcreteCategory.congr_hom (congr_app
        (pullback.condition (f := A.q_all) (g := SSet.const (nerveVertex n))) (op ⦋0⦌))
        (eToAll.app (op ⦋0⦌) z)
    have hnn : n' = n :=
      congrArg (fun c : ComposableArrows DeltaOp.{u} 0 ↦ c.obj 0) (hn'.symm.trans hq0)
    subst n'
    let zEn : (A.EnrichedFiberMaps n : SSet.{u}) _⦋0⦌ :=
      (pullback.fst
        (mapsOverInclusion (nerveMap (jPoFiber n)) A.p0 (A.IsEnrichedFiberDiagram n) ≫
          (pre (nerveMap (inclPo0Fiber n))).app A.M0)
        (functionSpaceDiagramPoint (A.constFiber0Map G₀ n))).app (op ⦋0⦌) z
    have hprop := prop_of_mapsOverSubcomplex zEn
    rw [functionSpaceVertexEquiv_symm_mapsOverInclusion] at hprop
    have heq_O : (A.strictFiberQAllIso n).hom.app (op ⦋0⦌) (eToAll.app (op ⦋0⦌) z) = zEn.1 := by
      change (eToAll ≫ (A.strictFiberQAllIso n).hom).app (op ⦋0⦌) z = _
      dsimp only [eToAll]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
    constructor
    · intro i i' j hi hj
      have he := A.evalFiberEdge_eq_strictFiberQAllIso n (eToAll.app (op ⦋0⦌) z) hi hj (le_refl j)
      rw [heq_O] at he
      erw [he]
      exact hprop.1 i i' j hi hj
    · intro i i' j' j hi hij' hj
      have he := A.evalFiberEdge_eq_strictFiberQAllIso n (eToAll.app (op ⦋0⦌) z) hi hij' hj
      rw [heq_O] at he
      erw [he]
      rw [Category.assoc]
      exact hprop.2 i i' j' j hi hij' hj
  let eStrEn : E ⟶ (A.StrM_en : SSet.{u}) :=
    Subcomplex.lift (eToAll ≫ pullback.fst A.q_all (SSet.const (nerveVertex n))) heToEn
  have heRest : eStrEn ≫ A.restEn = SSet.const (nerveVertex n) ≫ A.constStr0 G₀ hG₀ := by
    have heToAll_w : (eToAll ≫ pullback.fst A.q_all (SSet.const (nerveVertex n)) ≫ A.restAll) ≫ A.q_0 =
        (eToAll ≫ pullback.snd A.q_all (SSet.const (nerveVertex n))) ≫ SSet.const (nerveVertex n) := by
      simp only [Category.assoc, A.restAll_comp_q_0, pullback.condition]
    have h1 : pullback.lift (eToAll ≫ pullback.fst A.q_all (SSet.const (nerveVertex n)) ≫ A.restAll)
          (eToAll ≫ pullback.snd A.q_all (SSet.const (nerveVertex n))) heToAll_w ≫
          (A.strictFiberQ0Iso n).hom ≫
            pullback.fst ((ihom (nerve (Po0Fiber n))).map A.p0)
              (functionSpaceDiagramPoint (nerveMap (jPo0Fiber n))) =
        pullback.lift (SSet.const (nerveVertex n) ≫ A.constStr0 G₀ hG₀)
          (stdSimplex.isTerminalObj₀.from E)
          (by rw [Category.assoc, A.constStr0_comp_q_0, Category.comp_id, SSet.comp_const]) ≫
          (A.strictFiberQ0Iso n).hom ≫
            pullback.fst ((ihom (nerve (Po0Fiber n))).map A.p0)
              (functionSpaceDiagramPoint (nerveMap (jPo0Fiber n))) := by
      rw [← hcompat E eToAll]
      have hL : eToAll ≫ (A.strictFiberQAllIso n).hom ≫
            pullback.fst ((ihom (nerve (PoFiber n))).map A.p0)
              (functionSpaceDiagramPoint (nerveMap (jPoFiber n))) =
          pullback.fst _ _ ≫ mapsOverInclusion (nerveMap (jPoFiber n)) A.p0
            (A.IsEnrichedFiberDiagram n) := by
        dsimp only [eToAll]
        rw [Category.assoc, Category.assoc, ← Category.assoc (A.strictFiberQAllIso n).inv,
          Iso.inv_hom_id, Category.id_comp]
        rfl
      rw [hL, Category.assoc, pullback.condition]
      refine (congrArg (pullback.snd _ _ ≫ ·) hconst0.symm).trans ?_
      simp only [← Category.assoc]
      congr 2
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc,
          SSet.comp_const]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have h2 : pullback.lift (eToAll ≫ pullback.fst A.q_all (SSet.const (nerveVertex n)) ≫ A.restAll)
          (eToAll ≫ pullback.snd A.q_all (SSet.const (nerveVertex n))) heToAll_w =
        pullback.lift (SSet.const (nerveVertex n) ≫ A.constStr0 G₀ hG₀)
          (stdSimplex.isTerminalObj₀.from E)
          (by rw [Category.assoc, A.constStr0_comp_q_0, Category.comp_id, SSet.comp_const]) := by
      have : Mono (pullback.fst ((ihom (nerve (Po0Fiber n))).map A.p0)
          (functionSpaceDiagramPoint (nerveMap (jPo0Fiber n)))) :=
        ⟨fun _ _ h ↦ pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
      have h1' : (pullback.lift (eToAll ≫ pullback.fst A.q_all (SSet.const (nerveVertex n)) ≫ A.restAll)
            (eToAll ≫ pullback.snd A.q_all (SSet.const (nerveVertex n))) heToAll_w ≫
            (A.strictFiberQ0Iso n).hom) ≫
            pullback.fst ((ihom (nerve (Po0Fiber n))).map A.p0)
              (functionSpaceDiagramPoint (nerveMap (jPo0Fiber n))) =
          (pullback.lift (SSet.const (nerveVertex n) ≫ A.constStr0 G₀ hG₀)
            (stdSimplex.isTerminalObj₀.from E)
            (by rw [Category.assoc, A.constStr0_comp_q_0, Category.comp_id, SSet.comp_const]) ≫
            (A.strictFiberQ0Iso n).hom) ≫
            pullback.fst ((ihom (nerve (Po0Fiber n))).map A.p0)
              (functionSpaceDiagramPoint (nerveMap (jPo0Fiber n))) := by
        simpa only [Category.assoc] using h1
      have h3 := (cancel_mono (pullback.fst ((ihom (nerve (Po0Fiber n))).map A.p0)
        (functionSpaceDiagramPoint (nerveMap (jPo0Fiber n))))).1 h1'
      exact (cancel_mono (A.strictFiberQ0Iso n).hom).1 h3
    have h3 := congrArg (· ≫ pullback.fst A.q_0 (SSet.const (nerveVertex n))) h2
    rw [pullback.lift_fst, pullback.lift_fst] at h3
    change eStrEn ≫ A.StrM_en.ι ≫ A.restAll = _
    rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc]
    exact h3
  let invMap : E ⟶ S :=
    pullback.lift (pullback.lift eStrEn (SSet.const (nerveVertex n)) heRest)
      (stdSimplex.isTerminalObj₀.from E)
      (by rw [pullback.lift_snd, SSet.comp_const])
  refine
    { hom := homMap
      inv := invMap
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · rw [← cancel_mono A.StrM_en.ι]
        simp only [Category.assoc, Category.id_comp, invMap, pullback.lift_fst]
        rw [Subcomplex.lift_ι]
        dsimp only [eToAll]
        rw [← Category.assoc homMap, pullback.lift_fst_assoc]
        dsimp only [toEn, toO]
        rw [Subcomplex.lift_ι_assoc, Category.assoc toAll, Iso.hom_inv_id, Category.comp_id,
          pullback.lift_fst]
      · simp only [Category.assoc, Category.id_comp, invMap, pullback.lift_fst_assoc, pullback.lift_snd]
        rw [SSet.comp_const, ← SSet.comp_const (pullback.snd (A.q_G G₀ hG₀) _)]
        exact (pullback.condition (f := A.q_G G₀ hG₀) (g := SSet.const (nerveVertex n))).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · rw [← cancel_mono (A.EnrichedFiberMaps n).ι]
      simp only [Category.assoc, Category.id_comp, homMap, pullback.lift_fst_assoc]
      dsimp only [toEn, toO]
      rw [Subcomplex.lift_ι]
      have htoAll : invMap ≫ toAll = eToAll := by
        apply pullback.hom_ext
        · simp only [Category.assoc, invMap, toAll, pullback.lift_fst, pullback.lift_fst_assoc]
          exact Subcomplex.lift_ι _ _
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc, htoAll]
      dsimp only [eToAll]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-! ### Part 4: Case `n = 0` — the strict fiber over `[0]` is isomorphic to `Δ[0]` -/

/-- Over `[0]`, `inclPo0Fiber (deltaObj 0)` is an isomorphism of categories. -/
def inclPo0FiberZeroIso : Po0Fiber (deltaObj 0) ≌ PoFiber (deltaObj 0) where
  functor := inclPo0Fiber (deltaObj 0)
  inverse :=
    { obj := fun _ ↦ Discrete.mk ⟨(0 : Fin 1)⟩
      map := fun _ ↦ 𝟙 _ }
  unitIso := NatIso.ofComponents (fun x ↦ eqToIso (by
    rcases x with ⟨⟨⟨k, hk⟩⟩⟩
    have h0 : k = 0 := Nat.lt_one_iff.1 hk
    subst h0; rfl)) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun x ↦ eqToIso (by
    rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩, le⟩
    have h1 : a = 0 := Nat.lt_one_iff.1 ha
    have h2 : b = 0 := Nat.lt_one_iff.1 hb
    subst h1; subst h2; rfl)) (fun _ ↦ Subsingleton.elim _ _)

theorem isIso_nerveMap_inclPo0Fiber_zero :
    IsIso (nerveMap (inclPo0Fiber (deltaObj 0))) := by
  let invF : PoFiber (deltaObj 0) ⥤ Po0Fiber (deltaObj 0) :=
    { obj := fun _ ↦ Discrete.mk ⟨(0 : Fin 1)⟩
      map := fun _ ↦ 𝟙 _ }
  refine ⟨nerveMap invF, ?_, ?_⟩
  · rw [nerveMap_comp_eq]
    have h : inclPo0Fiber (deltaObj 0) ⋙ invF = 𝟭 _ := by
      refine CategoryTheory.Functor.ext (fun x ↦ by
        rcases x with ⟨⟨⟨k, hk⟩⟩⟩
        have h0 : k = 0 := Nat.lt_one_iff.1 hk
        subst h0; rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [h]; rfl
  · rw [nerveMap_comp_eq]
    have h : invF ⋙ inclPo0Fiber (deltaObj 0) = 𝟭 _ := by
      refine CategoryTheory.Functor.ext (fun x ↦ by
        rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩, le⟩
        have h1 : a = 0 := Nat.lt_one_iff.1 ha
        have h2 : b = 0 := Nat.lt_one_iff.1 hb
        subst h1; subst h2; rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [h]; rfl

/-- Over `[0]`, `A.EnrichedStringFiber G₀ (deltaObj 0)` is isomorphic to `Δ[0]`. -/
def enrichedStringFiberZeroIso [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) :
    A.EnrichedStringFiber G₀ (deltaObj 0) ≅ (Δ[0] : SSet.{u}) := by
  haveI : IsIso (nerveMap (inclPo0Fiber (deltaObj 0))) := isIso_nerveMap_inclPo0Fiber_zero
  haveI : IsIso ((pre (nerveMap (inclPo0Fiber (deltaObj 0)))).app A.M0) :=
    ⟨(pre (inv (nerveMap (inclPo0Fiber (deltaObj 0))))).app A.M0, by
      rw [← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id]; rfl, by
      rw [← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id]; rfl⟩
  -- Actually `inv (nerveMap (inclPo0Fiber (deltaObj 0)))` gives the map `F0 : nerve (PoFiber [0]) ⟶ A.M0`
  let F0 : nerve (PoFiber (deltaObj 0)) ⟶ A.M0 :=
    inv (nerveMap (inclPo0Fiber (deltaObj 0))) ≫ A.constFiber0Map G₀ (deltaObj 0)
  have hF0_over : F0 ≫ A.p0 = nerveMap (jPoFiber (deltaObj 0)) := by
    dsimp only [F0]
    rw [Category.assoc, A.constFiber0Map_over G₀ hG₀, ← nerveMap_comp_eq, IsIso.inv_hom_id_assoc]
  have hF0_en : A.IsEnrichedFiberDiagram (deltaObj 0) F0 := by
    have := A.quasicategory_M0
    have := A.quasicategory_ME
    have : InnerFibration A.p0 := innerFibration_of_isCocartesianFibration A.isCocartesianFibration_p0
    have : InnerFibration A.pE := innerFibration_of_isCocartesianFibration A.isCocartesianFibration_pE
    have hconst : F0 = SSet.const G₀ := by
      dsimp only [F0, constFiber0Map]; rw [SSet.comp_const]
    constructor
    · intro i i' j hi hj
      rw [hconst, SSet.comp_const]
      refine isCocartesianEdge_of_isEquivalenceEdge A.p0 ?_
      have hc : (SSet.const G₀ : (Δ[1] : SSet.{u}) ⟶ A.M0) =
          SSet.yonedaEquiv.symm (SSet.Edge.id G₀).edge := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) G₀,
          stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]; rfl
      rw [hc]
      exact HigherToposTheory.isIso_homMk_of_edge_eq (SSet.Edge.id G₀) _
        (Equiv.apply_symm_apply _ _).symm (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
    · intro i i' j' j hi hij' hj
      rw [hconst, SSet.const_comp, SSet.comp_const]
      refine isCocartesianEdge_of_isEquivalenceEdge A.pE ?_
      have hc : (SSet.const (A.L_E.app (op ⦋0⦌) G₀) : (Δ[1] : SSet.{u}) ⟶ A.ME) =
          SSet.yonedaEquiv.symm (SSet.Edge.id (A.L_E.app (op ⦋0⦌) G₀)).edge := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) _,
          stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]; rfl
      rw [hc]
      exact HigherToposTheory.isIso_homMk_of_edge_eq (SSet.Edge.id _) _
        (Equiv.apply_symm_apply _ _).symm (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
  let t0 := (exists_mapsOverInclusion_app_eq F0 hF0_over hF0_en).choose
  have ht0 : (mapsOverInclusion (nerveMap (jPoFiber (deltaObj 0))) A.p0
      (A.IsEnrichedFiberDiagram (deltaObj 0))).app (op ⦋0⦌) t0 =
      functionSpaceVertexEquiv (nerve (PoFiber (deltaObj 0))) A.M0 F0 :=
    (exists_mapsOverInclusion_app_eq F0 hF0_over hF0_en).choose_spec.1
  let invMap : (Δ[0] : SSet.{u}) ⟶ A.EnrichedStringFiber G₀ (deltaObj 0) :=
    pullback.lift (SSet.const t0) (𝟙 Δ[0]) (by
      rw [Category.id_comp, ← Category.assoc, SSet.const_comp, ht0]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
        functionSpaceVertexEquiv_pre]
      dsimp only [F0]
      rw [IsIso.hom_inv_id_assoc])
  refine
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := invMap
      hom_inv_id := ?_
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  apply pullback.hom_ext
  · rw [← cancel_mono (mapsOverInclusion (nerveMap (jPoFiber (deltaObj 0))) A.p0
      (A.IsEnrichedFiberDiagram (deltaObj 0)))]
    rw [← cancel_mono ((pre (nerveMap (inclPo0Fiber (deltaObj 0)))).app A.M0)]
    simp only [Category.assoc, Category.id_comp, invMap, pullback.lift_fst]
    rw [← Category.assoc (stdSimplex.isTerminalObj₀.from _), SSet.comp_const,
      SSet.const_comp]
    change SSet.const (((pre (nerveMap (inclPo0Fiber (deltaObj 0)))).app A.M0).app (op ⦋0⦌)
      ((mapsOverInclusion (nerveMap (jPoFiber (deltaObj 0))) A.p0
        (A.IsEnrichedFiberDiagram (deltaObj 0))).app (op ⦋0⦌) t0)) = _
    rw [ht0, ← SSet.const_comp]
    have hcond := pullback.condition
      (f := mapsOverInclusion (nerveMap (jPoFiber (deltaObj 0))) A.p0
        (A.IsEnrichedFiberDiagram (deltaObj 0)) ≫
        (pre (nerveMap (inclPo0Fiber (deltaObj 0)))).app A.M0)
      (g := functionSpaceDiagramPoint (A.constFiber0Map G₀ (deltaObj 0)))
    rw [hcond]
    have hpt : functionSpaceDiagramPoint F0 ≫
        (pre (nerveMap (inclPo0Fiber (deltaObj 0)))).app A.M0 =
        functionSpaceDiagramPoint (A.constFiber0Map G₀ (deltaObj 0)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        functionSpaceVertexEquiv_pre]
      dsimp only [F0]; rw [IsIso.hom_inv_id_assoc]
    have hconst_eq : (SSet.const (functionSpaceVertexEquiv _ _ F0) :
        A.EnrichedStringFiber G₀ (deltaObj 0) ⟶ _) =
        stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint F0 := by
      rw [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hconst_eq, Category.assoc, hpt]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Every vertex of the strict fiber of `q_G : EndOpG A G₀ hG₀ ⟶ nerve DeltaOp` over `[0]`
is final. -/
theorem isFinal_strictFiber_q_G_zero [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (v : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 0))) _⦋0⦌) :
    IsFinal (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 0))) v := by
  let e : strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 0)) ≅ (Δ[0] : SSet.{u}) :=
    (A.strictFiberQGIso G₀ hG₀ (deltaObj 0)).trans (A.enrichedStringFiberZeroIso G₀ hG₀)
  have : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 0))).Quasicategory :=
    quasicategory_of_iso e
  have h0 : IsFinal (Δ[0] : SSet.{u}) (e.hom.app (op ⦋0⦌) v) := by
    have hv : e.hom.app (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    rw [hv]
    exact (isFinal_iff_rlp_monomorphisms_rightMappingSpace _).2 fun x ↦ by
      obtain ⟨hT⟩ := HigherAlgebra.Quasicategory.nonempty_isTerminal_rightMappingSpace_point x
        (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
      have : IsIso (terminal.from (rightMappingSpace x (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))) :=
        isIso_of_isTerminal hT terminalIsTerminal _
      exact MorphismProperty.of_isIso _ _
  exact (isFinal_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso e.hom) v).2 h0

end SimplicialMonoidAction

/-! ### Part 5: Case `n = 1` — identification with fixed-target arrows and universal arrow finality -/

/-- The face map `d₁ : [1] ⟶ [0]` in `DeltaOp` (corresponding to `0 ↦ 0 : [0] ⟶ [1]` in `Δ`). -/
def deltaFace1 : deltaObj.{u} 1 ⟶ deltaObj.{u} 0 :=
  ⟨⟨fun _ ↦ (0 : Fin 2), fun _ _ _ ↦ le_refl _⟩⟩

/-- The face map `d₀ : [1] ⟶ [0]` in `DeltaOp` (corresponding to `0 ↦ 1 : [0] ⟶ [1]` in `Δ`). -/
def deltaFace0 : deltaObj.{u} 1 ⟶ deltaObj.{u} 0 :=
  ⟨⟨fun _ ↦ (1 : Fin 2), fun _ _ _ ↦ le_refl _⟩⟩

abbrev po1_01 : PoFiber (deltaObj.{u} 1) := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
abbrev po1_00 : PoFiber (deltaObj.{u} 1) := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide⟩
abbrev po1_11 : PoFiber (deltaObj.{u} 1) := ⟨⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩

abbrev po1_u1 : po1_01.{u} ⟶ po1_00.{u} := homOfLE ⟨le_refl _, by decide⟩
abbrev po1_u0 : po1_01.{u} ⟶ po1_11.{u} := homOfLE ⟨by decide, le_refl _⟩

theorem poFiber_one_cases (x : PoFiber (deltaObj.{u} 1)) :
    x = po1_01 ∨ x = po1_00 ∨ x = po1_11 := by
  rcases x with ⟨a, b, le⟩
  fin_cases a <;> fin_cases b
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact absurd le (by decide)
  · exact Or.inr (Or.inr rfl)

theorem jPoFiber_po1_u1 :
    (jPoFiber (deltaObj.{u} 1)).map po1_u1.{u} = deltaFace1.{u} := by
  change DeltaOpHom.mk _ = DeltaOpHom.mk _
  congr 1; ext t; fin_cases t; rfl

theorem jPoFiber_po1_u0 :
    (jPoFiber (deltaObj.{u} 1)).map po1_u0.{u} = deltaFace0.{u} := by
  change DeltaOpHom.mk _ = DeltaOpHom.mk _
  congr 1; ext t; fin_cases t; rfl

private theorem po1_no_00_to_01 (h : po1_00.{u} ≤ po1_01.{u}) : False := by
  have := h.2; revert this; decide

private theorem po1_no_11_to_01 (h : po1_11.{u} ≤ po1_01.{u}) : False := by
  have := h.1; revert this; decide

private theorem po1_no_00_to_11 (h : po1_00.{u} ≤ po1_11.{u}) : False := by
  have := h.2; revert this; decide

private theorem po1_no_11_to_00 (h : po1_11.{u} ≤ po1_00.{u}) : False := by
  have := h.1; revert this; decide

private theorem nerveEdge_po1_eq_of_ne {d : SimplexCategory}
    (c : ComposableArrows (PoFiber (deltaObj.{u} 1)) d.len) :
    (∀ k, c.obj k ≠ po1_11) ∨ (∀ k, c.obj k ≠ po1_00) := by
  by_cases h : ∃ k, c.obj k = po1_00
  · left; rcases h with ⟨k, hk⟩; intro j hj
    rcases le_total k j with hkj | hjk
    · have hle : c.obj k ≤ c.obj j := leOfHom (c.map (homOfLE hkj))
      rw [hk, hj] at hle; exact po1_no_00_to_11.{u} hle
    · have hle : c.obj j ≤ c.obj k := leOfHom (c.map (homOfLE hjk))
      rw [hk, hj] at hle; exact po1_no_11_to_00.{u} hle
  · right; intro k hk; exact h ⟨k, hk⟩

private def po1Factor1 {d : SimplexCategory}
    (c : ComposableArrows (PoFiber (deltaObj.{u} 1)) d.len)
    (hc : ∀ k, c.obj k ≠ po1_11) : d ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun k ↦ if c.obj k = po1_01 then 0 else 1
      monotone' := fun a b hab ↦ by
        by_cases ha : c.obj a = po1_01
        · simp [ha]
        · have ha0 : c.obj a = po1_00 := by
            rcases poFiber_one_cases (c.obj a) with h | h | h
            · exact absurd h ha
            · exact h
            · exact absurd h (hc a)
          have hb : c.obj b ≠ po1_01 := fun hb1 ↦ by
            have hle : c.obj a ≤ c.obj b := leOfHom (c.map (homOfLE hab))
            rw [ha0, hb1] at hle; exact po1_no_00_to_01.{u} hle
          simp [ha, hb] }

private def po1Factor0 {d : SimplexCategory}
    (c : ComposableArrows (PoFiber (deltaObj.{u} 1)) d.len)
    (hc : ∀ k, c.obj k ≠ po1_00) : d ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun k ↦ if c.obj k = po1_01 then 0 else 1
      monotone' := fun a b hab ↦ by
        by_cases ha : c.obj a = po1_01
        · simp [ha]
        · have ha1 : c.obj a = po1_11 := by
            rcases poFiber_one_cases (c.obj a) with h | h | h
            · exact absurd h ha
            · exact absurd h (hc a)
            · exact h
          have hb : c.obj b ≠ po1_01 := fun hb1 ↦ by
            have hle : c.obj a ≤ c.obj b := leOfHom (c.map (homOfLE hab))
            rw [ha1, hb1] at hle; exact po1_no_11_to_01.{u} hle
          simp [ha, hb] }

private theorem nerveEdge_comp_nerveMap {C D : Type u} [Category C] [Category D]
    (F : C ⥤ D) {x y : C} (u : x ⟶ y) :
    nerveEdge u ≫ nerveMap F = nerveEdge (F.map u) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  refine ComposableArrows.ext (fun k ↦ by fin_cases k <;> rfl) (fun i hi ↦ ?_)
  change i < 1 at hi
  have hi0 : i = 0 := by omega
  subst hi0
  change F.map u = 𝟙 _ ≫ F.map u ≫ 𝟙 _
  simp

private theorem nerveEdge_app_symm {C : Type u} [Category C] {x y : C} (u : x ⟶ y)
    {d : SimplexCategory} (f : d ⟶ ⦋1⦌) :
    (nerveEdge u).app (op d) (stdSimplex.objEquiv.symm f) =
      (nerve C).map f.op (ComposableArrows.mk₁ u) := by
  have hnat := ConcreteCategory.congr_hom ((nerveEdge u).naturality f.op)
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have h1 : (Δ[1] : SSet.{u}).map f.op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      stdSimplex.objEquiv.symm f := by
    apply stdSimplex.objEquiv.injective; rw [Equiv.apply_symm_apply]; exact Category.comp_id f
  have h2 : (nerveEdge u).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      ComposableArrows.mk₁ u := by
    change SSet.yonedaEquiv (nerveEdge u) = ComposableArrows.mk₁ u
    exact Equiv.apply_symm_apply _ _
  exact (congrArg ((nerveEdge u).app (op d)) h1.symm).trans
    (hnat.trans (congrArg ((nerve C).map f.op) h2))

private theorem nerveEdge_po1_u1_app_factor1 {d : SimplexCategory}
    (c : ComposableArrows (PoFiber (deltaObj.{u} 1)) d.len) (hc : ∀ k, c.obj k ≠ po1_11) :
    (nerveEdge po1_u1.{u}).app (op d) (stdSimplex.objEquiv.symm (po1Factor1 c hc)) = c := by
  rw [nerveEdge_app_symm]
  refine ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  change (ComposableArrows.mk₁ po1_u1).obj (if c.obj k = po1_01 then 0 else 1) = c.obj k
  rcases poFiber_one_cases (c.obj k) with h | h | h
  · simp [h]
  · rw [h]; rfl
  · exact absurd h (hc k)

private theorem nerveEdge_po1_u0_app_factor0 {d : SimplexCategory}
    (c : ComposableArrows (PoFiber (deltaObj.{u} 1)) d.len) (hc : ∀ k, c.obj k ≠ po1_00) :
    (nerveEdge po1_u0.{u}).app (op d) (stdSimplex.objEquiv.symm (po1Factor0 c hc)) = c := by
  rw [nerveEdge_app_symm]
  refine ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  change (ComposableArrows.mk₁ po1_u0).obj (if c.obj k = po1_01 then 0 else 1) = c.obj k
  rcases poFiber_one_cases (c.obj k) with h | h | h
  · simp [h]
  · exact absurd h (hc k)
  · rw [h]; rfl

/-- `nerve (PoFiber (deltaObj 1))` is the strict pushout of `δ₁ : Δ[0] ⟶ Δ[1]` with itself along
the two edges `po1_u1 : (0,1) ⟶ (0,0)` and `po1_u0 : (0,1) ⟶ (1,1)`. -/
theorem isPushout_nerve_poFiber_one :
    IsPushout (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (nerveEdge po1_u1.{u}) (nerveEdge po1_u0.{u}) := by
  have hcomm : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ nerveEdge po1_u1.{u} =
      (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ nerveEdge po1_u0.{u} := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    exact ComposableArrows.ext₀ rfl
  refine IsPushout.of_isColimit' ⟨hcomm⟩ (PushoutCocone.IsColimit.mk _
    (fun s ↦
      { app := fun ⟨d⟩ ↦ ↾fun c ↦
          if h : ∀ k, c.obj k ≠ po1_11 then
            s.inl.app (op d) (stdSimplex.objEquiv.symm (po1Factor1 c h))
          else
            s.inr.app (op d) (stdSimplex.objEquiv.symm (po1Factor0 c
              ((nerveEdge_po1_eq_of_ne c).resolve_left h)))
        naturality := fun {d₁ d₂} θ ↦ by
          rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩
          apply ConcreteCategory.hom_ext; intro c
          have hconst : ∀ {d : SimplexCategory}
              (c' : ComposableArrows (PoFiber (deltaObj.{u} 1)) d.len)
              (h1 : ∀ k, c'.obj k ≠ po1_11) (h0 : ∀ k, c'.obj k ≠ po1_00),
              s.inl.app (op d) (stdSimplex.objEquiv.symm (po1Factor1 c' h1)) =
              s.inr.app (op d) (stdSimplex.objEquiv.symm (po1Factor0 c' h0)) := fun {d} c' h1 h0 ↦ by
            have hall : ∀ k, c'.obj k = po1_01 := fun k ↦ by
              rcases poFiber_one_cases (c'.obj k) with h | h | h
              · exact h
              · exact absurd h (h0 k)
              · exact absurd h (h1 k)
            have heq1 : po1Factor1 c' h1 = SimplexCategory.const d ⦋0⦌ 0 ≫ SimplexCategory.δ 1 := by
              ext k : 3
              change (if c'.obj k = po1_01 then (0 : Fin 2) else 1) =
                (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0
              rw [hall k]; decide
            have heq0 : po1Factor0 c' h0 = SimplexCategory.const d ⦋0⦌ 0 ≫ SimplexCategory.δ 1 := by
              ext k : 3
              change (if c'.obj k = po1_01 then (0 : Fin 2) else 1) =
                (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0
              rw [hall k]; decide
            have hs0 : stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0 ≫
                SimplexCategory.δ (1 : Fin 2)) =
                (stdSimplex.δ (1 : Fin 2)).app (op d)
                  (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0)) := by
              apply stdSimplex.objEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
            rw [heq1, heq0, hs0]
            exact ConcreteCategory.congr_hom (congr_app s.condition (op d)) _
          let c' : ComposableArrows (PoFiber (deltaObj.{u} 1)) d₂.len :=
            (nerve (PoFiber (deltaObj.{u} 1))).map θ c
          change (if h : ∀ k, c'.obj k ≠ po1_11 then _ else _) =
            s.pt.map θ (if h : ∀ k, c.obj k ≠ po1_11 then _ else _)
          split_ifs with h2 h1 h1
          · have hfac : po1Factor1 c' h2 = θ.unop ≫ po1Factor1 c h1 := by
              ext k : 3; rfl
            refine (congrArg (fun f ↦ s.inl.app (op d₂) (stdSimplex.objEquiv.symm f)) hfac).trans ?_
            exact ConcreteCategory.congr_hom (s.inl.naturality θ) _
          · have h0 := (nerveEdge_po1_eq_of_ne c).resolve_left h1
            have h0' : ∀ k, c'.obj k ≠ po1_00 := fun k ↦ h0 (θ.unop.toOrderHom k)
            refine (hconst c' h2 h0').trans ?_
            have hfac : po1Factor0 c' h0' = θ.unop ≫ po1Factor0 c h0 := by
              ext k : 3; rfl
            refine (congrArg (fun f ↦ s.inr.app (op d₂) (stdSimplex.objEquiv.symm f)) hfac).trans ?_
            exact ConcreteCategory.congr_hom (s.inr.naturality θ) _
          · exact absurd (fun k ↦ h1 (θ.unop.toOrderHom k)) h2
          · have h0 := (nerveEdge_po1_eq_of_ne c).resolve_left h1
            have hfac : po1Factor0 c' ((nerveEdge_po1_eq_of_ne c').resolve_left h2) =
                θ.unop ≫ po1Factor0 c h0 := by
              ext k : 3; rfl
            refine (congrArg (fun f ↦ s.inr.app (op d₂) (stdSimplex.objEquiv.symm f)) hfac).trans ?_
            exact ConcreteCategory.congr_hom (s.inr.naturality θ) _ })
    (fun s ↦ by
      apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
      let c : ComposableArrows (PoFiber (deltaObj.{u} 1)) d.len :=
        (nerveEdge po1_u1.{u}).app (op d) x
      have hx : c = (nerve (PoFiber (deltaObj.{u} 1))).map (stdSimplex.objEquiv x).op
          (ComposableArrows.mk₁ po1_u1) := by
        have h' := nerveEdge_app_symm po1_u1.{u} (stdSimplex.objEquiv x)
        rw [Equiv.symm_apply_apply] at h'; exact h'
      have hc : ∀ k, c.obj k ≠ po1_11 := fun k ↦ by
        rw [hx]
        change (ComposableArrows.mk₁ po1_u1).obj ((stdSimplex.objEquiv x).toOrderHom k) ≠ po1_11
        generalize (stdSimplex.objEquiv x).toOrderHom k = t
        fin_cases t <;> decide
      change (if h : ∀ k, c.obj k ≠ po1_11 then _ else _) = s.inl.app (op d) x
      split_ifs
      have hfac : po1Factor1 c hc = stdSimplex.objEquiv x := by
        ext k : 3
        change (if c.obj k = po1_01 then (0 : Fin 2) else 1) =
          (stdSimplex.objEquiv x).toOrderHom k
        rw [hx]
        change (if (ComposableArrows.mk₁ po1_u1).obj ((stdSimplex.objEquiv x).toOrderHom k) = po1_01
          then (0 : Fin 2) else 1) = _
        generalize (stdSimplex.objEquiv x).toOrderHom k = t
        fin_cases t <;> rfl
      refine (congrArg (fun f ↦ s.inl.app (op d) (stdSimplex.objEquiv.symm f)) hfac).trans ?_
      rw [Equiv.symm_apply_apply])
    (fun s ↦ by
      apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
      let c : ComposableArrows (PoFiber (deltaObj.{u} 1)) d.len :=
        (nerveEdge po1_u0.{u}).app (op d) x
      have hx : c = (nerve (PoFiber (deltaObj.{u} 1))).map (stdSimplex.objEquiv x).op
          (ComposableArrows.mk₁ po1_u0) := by
        have h' := nerveEdge_app_symm po1_u0.{u} (stdSimplex.objEquiv x)
        rw [Equiv.symm_apply_apply] at h'; exact h'
      have hc0 : ∀ k, c.obj k ≠ po1_00 := fun k ↦ by
        rw [hx]
        change (ComposableArrows.mk₁ po1_u0).obj ((stdSimplex.objEquiv x).toOrderHom k) ≠ po1_00
        generalize (stdSimplex.objEquiv x).toOrderHom k = t
        fin_cases t <;> decide
      change (if h : ∀ k, c.obj k ≠ po1_11 then _ else _) = s.inr.app (op d) x
      have hfac : po1Factor0 c hc0 = stdSimplex.objEquiv x := by
        ext k : 3
        change (if c.obj k = po1_01 then (0 : Fin 2) else 1) =
          (stdSimplex.objEquiv x).toOrderHom k
        rw [hx]
        change (if (ComposableArrows.mk₁ po1_u0).obj ((stdSimplex.objEquiv x).toOrderHom k) = po1_01
          then (0 : Fin 2) else 1) = _
        generalize (stdSimplex.objEquiv x).toOrderHom k = t
        fin_cases t <;> rfl
      split_ifs with h1
      · have hall : ∀ k, c.obj k = po1_01 := fun k ↦ by
          rcases poFiber_one_cases (c.obj k) with h | h | h
          · exact h
          · exact absurd h (hc0 k)
          · exact absurd h (h1 k)
        have heq1 : po1Factor1 c h1 = SimplexCategory.const d ⦋0⦌ 0 ≫ SimplexCategory.δ 1 := by
          ext k : 3
          change (if c.obj k = po1_01 then (0 : Fin 2) else 1) =
            (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0
          rw [hall k]; decide
        have heq0 : po1Factor0 c hc0 = SimplexCategory.const d ⦋0⦌ 0 ≫ SimplexCategory.δ 1 := by
          ext k : 3
          change (if c.obj k = po1_01 then (0 : Fin 2) else 1) =
            (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0
          rw [hall k]; decide
        have hs0 : stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0 ≫
            SimplexCategory.δ (1 : Fin 2)) =
            (stdSimplex.δ (1 : Fin 2)).app (op d)
              (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0)) := by
          apply stdSimplex.objEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
        refine (congrArg (fun f ↦ s.inl.app (op d) (stdSimplex.objEquiv.symm f)) heq1).trans ?_
        rw [hs0]
        refine (ConcreteCategory.congr_hom (congr_app s.condition (op d)) _).trans ?_
        change s.inr.app (op d) ((stdSimplex.δ (1 : Fin 2)).app (op d) _) = s.inr.app (op d) x
        rw [← hs0, ← heq0, hfac, Equiv.symm_apply_apply]
      · refine (congrArg (fun f ↦ s.inr.app (op d) (stdSimplex.objEquiv.symm f)) hfac).trans ?_
        rw [Equiv.symm_apply_apply])
    (fun s m hm1 hm0 ↦ by
      apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro c
      change m.app (op d) c = if h : ∀ k, c.obj k ≠ po1_11 then _ else _
      split_ifs with h1
      · calc m.app (op d) c
            = m.app (op d) ((nerveEdge po1_u1.{u}).app (op d)
                (stdSimplex.objEquiv.symm (po1Factor1 c h1))) :=
              congrArg (m.app (op d)) (nerveEdge_po1_u1_app_factor1 c h1).symm
          _ = s.inl.app (op d) (stdSimplex.objEquiv.symm (po1Factor1 c h1)) :=
              ConcreteCategory.congr_hom (congr_app hm1 (op d)) _
      · calc m.app (op d) c
            = m.app (op d) ((nerveEdge po1_u0.{u}).app (op d)
                (stdSimplex.objEquiv.symm (po1Factor0 c ((nerveEdge_po1_eq_of_ne c).resolve_left h1)))) :=
              congrArg (m.app (op d))
                (nerveEdge_po1_u0_app_factor0 c ((nerveEdge_po1_eq_of_ne c).resolve_left h1)).symm
          _ = s.inr.app (op d) (stdSimplex.objEquiv.symm
                (po1Factor0 c ((nerveEdge_po1_eq_of_ne c).resolve_left h1))) :=
              ConcreteCategory.congr_hom (congr_app hm0 (op d)) _))

namespace SimplicialMonoidAction

variable (A : SimplicialMonoidAction.{u})

/-- The action map `A.E ⊗ A.M ⟶ A.M` induced by `A.act`. -/
def actMap : A.E ⊗ A.M ⟶ A.M where
  app d := ↾fun p ↦ A.act p.1 p.2
  naturality _ _ θ := by
    apply ConcreteCategory.hom_ext; rintro ⟨e, m⟩
    exact (A.act_nat θ e m).symm

/-- The left action functor `A.actAt G' : A.E ⟶ A.M`, sending `T ↦ A.act T G'`. -/
def actAt (G' : A.M _⦋0⦌) : A.E ⟶ A.M :=
  lift (𝟙 A.E) (SSet.const G') ≫ A.actMap

theorem actAt_app_zero (G' : A.M _⦋0⦌) (T' : A.E _⦋0⦌) :
    (A.actAt G').app (op ⦋0⦌) T' = A.act T' G' := by
  change A.act T' ((SSet.const G' : A.E ⟶ A.M).app (op ⦋0⦌) T') = A.act T' G'
  have h : (SSet.const G' : A.E ⟶ A.M).app (op ⦋0⦌) T' = G' := by simp
  rw [h]

/-- Strict isomorphism `A.F0.obj (deltaObj 0) ≅ A.M`. -/
def f0ZeroIso : A.F0.obj (deltaObj.{u} 0) ≅ A.M where
  hom :=
    { app := fun _ ↦ ↾fun x ↦ getRight (x.1 ⟨⟨0, by decide⟩⟩) (x.2 ⟨⟨0, by decide⟩⟩)
      naturality := fun {d₁ d₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        have hu : ∀ (u : A.E.obj d₁ ⊕ A.M.obj d₁) (hu : u.isRight = true)
            (hu' : (Sum.map (A.E.map θ) (A.M.map θ) u).isRight = true),
            getRight (Sum.map (A.E.map θ) (A.M.map θ) u) hu' = A.M.map θ (getRight u hu) := by
          rintro (_ | v) hu hu'
          · cases hu
          · rfl
        exact hu (x.1 ⟨⟨0, by decide⟩⟩) (x.2 ⟨⟨0, by decide⟩⟩) _ }
  inv :=
    { app := fun _ ↦ ↾fun m ↦
        ⟨fun _ ↦ Sum.inr m, fun i ↦ by
          rcases i with ⟨⟨k, hk⟩⟩
          change k < 1 at hk
          rcases k with _ | k
          · rfl
          · omega⟩
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro m; apply Subtype.ext; funext i; rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; funext i
    rcases i with ⟨⟨k, hk⟩⟩
    change k < 1 at hk
    rcases k with _ | k
    · have hu : ∀ (u : A.E.obj d ⊕ A.M.obj d) (hu : u.isRight = true),
          Sum.inr (getRight u hu) = u := by
        rintro (_ | v) hu
        · cases hu
        · rfl
      exact hu (x.1 ⟨⟨0, by decide⟩⟩) (x.2 ⟨⟨0, by decide⟩⟩)
    · omega
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro m; rfl

/-- Strict isomorphism `A.F0.obj (deltaObj 1) ≅ A.E ⊗ A.M`. -/
def f0OneIso : A.F0.obj (deltaObj.{u} 1) ≅ A.E ⊗ A.M where
  hom :=
    { app := fun _ ↦ ↾fun x ↦
        (getLeft (x.1 ⟨⟨0, by decide⟩⟩) (x.2 ⟨⟨0, by decide⟩⟩),
         getRight (x.1 ⟨⟨1, by decide⟩⟩) (x.2 ⟨⟨1, by decide⟩⟩))
      naturality := fun {d₁ d₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        apply Prod.ext
        · have hu : ∀ (u : A.E.obj d₁ ⊕ A.M.obj d₁) (hu : u.isRight = false)
              (hu' : (Sum.map (A.E.map θ) (A.M.map θ) u).isRight = false),
              getLeft (Sum.map (A.E.map θ) (A.M.map θ) u) hu' = A.E.map θ (getLeft u hu) := by
            rintro (v | _) hu hu'
            · rfl
            · cases hu
          exact hu (x.1 ⟨⟨0, by decide⟩⟩) (x.2 ⟨⟨0, by decide⟩⟩) _
        · have hu : ∀ (u : A.E.obj d₁ ⊕ A.M.obj d₁) (hu : u.isRight = true)
              (hu' : (Sum.map (A.E.map θ) (A.M.map θ) u).isRight = true),
              getRight (Sum.map (A.E.map θ) (A.M.map θ) u) hu' = A.M.map θ (getRight u hu) := by
            rintro (_ | v) hu hu'
            · cases hu
            · rfl
          exact hu (x.1 ⟨⟨1, by decide⟩⟩) (x.2 ⟨⟨1, by decide⟩⟩) _ }
  inv :=
    { app := fun _ ↦ ↾fun p ↦
        ⟨fun i ↦ if i.down.val = 0 then Sum.inl p.1 else Sum.inr p.2, fun i ↦ by
          rcases i with ⟨⟨k, hk⟩⟩
          change k < 2 at hk
          rcases k with _ | _ | k
          · rfl
          · rfl
          · omega⟩
      naturality := fun {d₁ d₂} θ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨e, m⟩
        apply Subtype.ext; funext i
        rcases i with ⟨⟨k, hk⟩⟩
        change k < 2 at hk
        rcases k with _ | _ | k
        · rfl
        · rfl
        · omega }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; funext i
    rcases i with ⟨⟨k, hk⟩⟩
    change k < 2 at hk
    rcases k with _ | _ | k
    · have hu : ∀ (u : A.E.obj d ⊕ A.M.obj d) (hu : u.isRight = false),
          Sum.inl (getLeft u hu) = u := by
        rintro (v | _) hu
        · rfl
        · cases hu
      exact hu (x.1 ⟨⟨0, by decide⟩⟩) (x.2 ⟨⟨0, by decide⟩⟩)
    · have hu : ∀ (u : A.E.obj d ⊕ A.M.obj d) (hu : u.isRight = true),
          Sum.inr (getRight u hu) = u := by
        rintro (_ | v) hu
        · cases hu
        · rfl
      exact hu (x.1 ⟨⟨1, by decide⟩⟩) (x.2 ⟨⟨1, by decide⟩⟩)
    · omega
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨e, m⟩
    rfl

theorem f0OneIso_inv_comp_d1 :
    A.f0OneIso.inv ≫ A.F0.map deltaFace1 ≫ A.f0ZeroIso.hom = A.actMap := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨e, m⟩
  rfl

theorem f0OneIso_inv_comp_d0 :
    A.f0OneIso.inv ≫ A.F0.map deltaFace0 ≫ A.f0ZeroIso.hom = snd A.E A.M := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨e, m⟩
  rfl

/-- Extract the fiber vertex in `A.F0.obj (deltaObj 0)` from `G₀ : A.M0 _⦋0⦌`. -/
def m0ZeroFib (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) :
    (A.F0.obj (deltaObj.{u} 0)) _⦋0⦌ :=
  ((HigherToposTheory.isPullback_relativeNerveFiber A.F0 (deltaObj 0)).lift
    (SSet.const G₀ : (Δ[0] : SSet.{u}) ⟶ A.M0) (𝟙 Δ[0]) (by
      rw [SSet.const_comp, hG₀, Category.id_comp]; rfl)).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)

theorem relativeNerveFiberInclusion_m0ZeroFib (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) :
    (relativeNerveFiberInclusion A.F0 (deltaObj 0)).app (op ⦋0⦌) (A.m0ZeroFib G₀ hG₀) = G₀ := by
  dsimp only [m0ZeroFib]
  have h := ConcreteCategory.congr_hom (congr_app
    ((HigherToposTheory.isPullback_relativeNerveFiber A.F0 (deltaObj 0)).lift_fst
      (SSet.const G₀ : (Δ[0] : SSet.{u}) ⟶ A.M0) (𝟙 Δ[0])
      (by rw [SSet.const_comp, hG₀, Category.id_comp]; rfl)) (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)
  exact h.trans (by simp)

/-- Extract the underlying module vertex `G : A.M _⦋0⦌` from `G₀ : A.M0 _⦋0⦌`. -/
@[expose] def m0ZeroVertex (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) : A.M _⦋0⦌ :=
  A.f0ZeroIso.hom.app (op ⦋0⦌) (A.m0ZeroFib G₀ hG₀)

/-- Every edge in `A.ME` whose target lies over `deltaObj 0` is automatically `A.pE`-coCartesian,
since `A.FE.obj (deltaObj 0)` has a single simplex in every degree. -/
theorem isCocartesianEdge_pE_of_target_zero [A.E.Quasicategory] [A.M.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ A.ME)
    (he : ((SSet.yonedaEquiv e).base.obj 1) = deltaObj 0) :
    IsCocartesianEdge A.pE e := by
  apply HigherToposTheory.RelativeNerve.isCocartesianEdge_of_isEquivalenceInTarget A.quasicategory_FE
  have hsub : ∀ {b : DeltaOp.{u}} (hb : b = deltaObj 0) {d : SimplexCategoryᵒᵖ}
      (x y : (A.FE.obj b).obj d), x = y := by
    rintro _ rfl d x y
    apply Subtype.ext; funext i; exact Fin.elim0 i.down
  let v := HigherToposTheory.RelativeNerve.edgeTargetValue e
  let x₀ := v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hEq : SSet.yonedaEquiv v = (SSet.Edge.id x₀).edge := hsub he _ _
  have : (A.FE.obj ((SSet.yonedaEquiv e).base.obj 1)).Quasicategory := A.quasicategory_FE _
  exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1
    (HigherToposTheory.isIso_homMk_of_edge_eq (SSet.Edge.id x₀) _ hEq.symm
      (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance))

/-- Over `[1]`, a fiber diagram `F : nerve (PoFiber (deltaObj 1)) ⟶ A.M0` over `jPoFiber (deltaObj 1)`
is enriched if and only if its edge along `po1_u0 : (0,1) ⟶ (1,1)` is `A.p0`-coCartesian. -/
theorem isEnrichedFiberDiagram_one_iff [A.E.Quasicategory] [A.M.Quasicategory]
    (F : nerve (PoFiber (deltaObj.{u} 1)) ⟶ A.M0)
    (hF : F ≫ A.p0 = nerveMap (jPoFiber (deltaObj 1))) :
    A.IsEnrichedFiberDiagram (deltaObj 1) F ↔
      IsCocartesianEdge A.p0 (nerveEdge po1_u0.{u} ≫ F) := by
  have := A.quasicategory_M0
  have := A.quasicategory_ME
  have : InnerFibration A.p0 := innerFibration_of_isCocartesianFibration A.isCocartesianFibration_p0
  have : InnerFibration A.pE := innerFibration_of_isCocartesianFibration A.isCocartesianFibration_pE
  constructor
  · intro h; exact h.1 0 1 1 (by decide) (le_refl 1)
  · intro h0
    have hid_p0 : ∀ (x : PoFiber (deltaObj.{u} 1)),
        IsCocartesianEdge A.p0 (nerveEdge (𝟙 x) ≫ F) := fun x ↦ by
      refine isCocartesianEdge_of_isEquivalenceEdge A.p0 ?_
      let eId : (nerve (PoFiber (deltaObj.{u} 1))) _⦋1⦌ := ComposableArrows.mk₁ (𝟙 x)
      have hσ : eId =
          (nerve (PoFiber (deltaObj.{u} 1))).map (SimplexCategory.σ (0 : Fin 1)).op (nerveVertex x) := by
        refine ComposableArrows.ext (fun k ↦ by fin_cases k <;> rfl) (fun k hk ↦ ?_)
        change k < 1 at hk
        have hk0 : k = 0 := by omega
        subst hk0; exact Subsingleton.elim _ _
      have heq : nerveEdge (𝟙 x) ≫ F =
          SSet.yonedaEquiv.symm (SSet.Edge.id (F.app (op ⦋0⦌) (nerveVertex x))).edge := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        have hne : SSet.yonedaEquiv (nerveEdge (𝟙 x)) = eId := Equiv.apply_symm_apply _ _
        rw [hne, hσ]
        exact ConcreteCategory.congr_hom (F.naturality (SimplexCategory.σ (0 : Fin 1)).op) _
      rw [heq]
      exact HigherToposTheory.isIso_homMk_of_edge_eq (SSet.Edge.id _) _
        (Equiv.apply_symm_apply _ _).symm (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
    constructor
    · intro i i' j hi hj
      fin_cases i <;> fin_cases i' <;> fin_cases j
      · exact hid_p0 po1_00
      · exact hid_p0 po1_01
      · exact absurd hj (by decide)
      · exact h0
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      · exact absurd hj (by decide)
      · exact hid_p0 po1_11
    · intro i i' j' j hi hij' hj
      let src : PoFiber (deltaObj.{u} 1) := ⟨i, j, le_trans hi (le_trans hij' hj)⟩
      let tgt : PoFiber (deltaObj.{u} 1) := ⟨i', j', hij'⟩
      let u : src ⟶ tgt := homOfLE ⟨hi, hj⟩
      change IsCocartesianEdge A.pE (nerveEdge u ≫ F ≫ A.L_E)
      by_cases heq : src = tgt
      · have h1 : ∀ (a b : PoFiber (deltaObj.{u} 1)) (hab : a = b) (f : a ⟶ b),
            IsCocartesianEdge A.pE (nerveEdge f ≫ F ≫ A.L_E) := by
          rintro a _ rfl f
          have hf : f = 𝟙 a := Subsingleton.elim _ _
          rw [hf, ← Category.assoc]
          exact A.isCocartesianEdge_comp_LE (hid_p0 a)
        exact h1 src tgt heq u
      · rw [← Category.assoc]
        apply A.isCocartesianEdge_pE_of_target_zero
        have hb : (nerveEdge u ≫ F ≫ A.L_E) ≫ A.pE =
            nerveEdge ((jPoFiber (deltaObj 1)).map u) := by
          rw [Category.assoc, Category.assoc, A.L_E_comp_pE, hF]
          exact nerveEdge_comp_nerveMap (jPoFiber (deltaObj 1)) u
        have htarget : tgt = po1_00 ∨ tgt = po1_11 := by
          rcases poFiber_one_cases tgt with h | h | h
          · exfalso; apply heq
            rcases poFiber_one_cases src with h' | h' | h'
            · exact h'.trans h.symm
            · have hle : src ≤ tgt := ⟨hi, hj⟩
              rw [h', h] at hle; exact absurd hle po1_no_00_to_01.{u}
            · have hle : src ≤ tgt := ⟨hi, hj⟩
              rw [h', h] at hle; exact absurd hle po1_no_11_to_01.{u}
          · exact Or.inl h
          · exact Or.inr h
        have hobj1 : ((SSet.yonedaEquiv ((nerveEdge u ≫ F) ≫ A.L_E)).base.obj 1) =
            (jPoFiber (deltaObj 1)).obj tgt := by
          have h1 : (SSet.yonedaEquiv ((nerveEdge u ≫ F) ≫ A.L_E)).base =
              SSet.yonedaEquiv (((nerveEdge u ≫ F) ≫ A.L_E) ≫ A.pE) := by
            rw [SSet.yonedaEquiv_comp]; rfl
          rw [h1, Category.assoc (nerveEdge u), hb]; rfl
        rw [hobj1]
        rcases htarget with h | h <;> rw [h] <;> rfl

/-- The action map `A.E ⊗ fixedTargetArrowEq G ⟶ A.M` evaluating the equivalence arrow at its
source and acting by `A.E`. -/
@[expose] def actMapWithEquiv (G : A.M _⦋0⦌) : A.E ⊗ (fixedTargetArrowEq G : SSet.{u}) ⟶ A.M :=
  (A.E ◁ ((fixedTargetArrowEq G).ι ≫ fixedTargetSource (SSet.const G))) ≫ A.actMap

/-- The action map `A.E ⊗ fixedTargetArrowFiber (const G) ⟶ A.M` before restricting to
equivalences. -/
@[expose] def actMapWithArrow (G : A.M _⦋0⦌) :
    A.E ⊗ fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ A.M) ⟶ A.M :=
  (A.E ◁ fixedTargetSource (SSet.const G)) ≫ A.actMap

/-- Helper: any map of quasicategories preserves equivalence edges. -/
private theorem isEquivalenceEdge_comp_map {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (g : X ⟶ Y) (f : (Δ[1] : SSet.{u}) ⟶ X) (hf : IsEquivalenceEdge f) :
    IsEquivalenceEdge (f ≫ g) := by
  let ef : X.Edge (X.δ 1 (SSet.yonedaEquiv f)) (X.δ 0 (SSet.yonedaEquiv f)) :=
    SSet.Edge.mk (SSet.yonedaEquiv f) rfl rfl
  have : IsIso (HomotopyCategory.homMk ef) := hf
  have h1 : IsIso (HomotopyCategory.homMk (ef.map g)) :=
    (SSet.mapHomotopyCategory g).map_isIso (HomotopyCategory.homMk ef)
  exact HigherToposTheory.isIso_homMk_of_edge_eq (ef.map g) _
    (by simp [ef, SSet.Edge.map_edge, SSet.yonedaEquiv_comp]) h1

/-- Helper: `SSet.Edge` equivalence transport across an isomorphism of simplicial sets. -/
private theorem isEquivalenceEdge_comp_iso_iff {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (e : X ≅ Y) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsEquivalenceEdge (f ≫ e.hom) ↔ IsEquivalenceEdge f := by
  constructor
  · intro hf
    have h1 := isEquivalenceEdge_comp_map e.inv (f ≫ e.hom) hf
    simpa [Category.assoc] using h1
  · intro hf
    exact isEquivalenceEdge_comp_map e.hom f hf

/-- Helper: `pre h ≫ evalAtVertex a X = evalAtVertex (h a) X`. -/
private theorem pre_comp_evalAtVertex_eq {A B X : SSet.{u}} (h : A ⟶ B) (a : A _⦋0⦌) :
    (pre h).app X ≫ HigherToposTheory.evalAtVertex a X =
      HigherToposTheory.evalAtVertex (h.app (op ⦋0⦌) a) X := by
  rw [HigherToposTheory.comp_evalAtVertex, ← Category.id_comp ((pre h).app X), uncurry_pre_app,
    ← Category.assoc]
  have h1 : lift (SSet.const a : ((ihom B).obj X) ⟶ A) (𝟙 _) ≫ (h ▷ (ihom B).obj X) =
      lift (SSet.const (h.app (op ⦋0⦌) a) : ((ihom B).obj X) ⟶ B) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.const_comp]
    · simp
  rw [h1]
  have h2 := HigherToposTheory.comp_evalAtVertex (h.app (op ⦋0⦌) a) (𝟙 ((ihom B).obj X))
  simpa using h2.symm

/-- Helper: `functionSpaceDiagramPoint g ≫ evalAtVertex a X = SSet.const (g a)`. -/
private theorem diagramPoint_comp_evalAtVertex_eq {A X : SSet.{u}} (g : A ⟶ X) (a : A _⦋0⦌) :
    functionSpaceDiagramPoint g ≫ HigherToposTheory.evalAtVertex a X =
      SSet.const (g.app (op ⦋0⦌) a) := by
  rw [HigherToposTheory.comp_evalAtVertex]
  have hfv := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint g Δ[0]
  have h1 : uncurry (functionSpaceDiagramPoint g) = fst A Δ[0] ≫ g := by
    simpa [functionSpaceDiagramPoint] using hfv
  rw [h1, ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]

/-- Helper: `fixedTargetArrowFiber` is functorial under an isomorphism of ambient simplicial sets. -/
def fixedTargetArrowFiberIso {X Y : SSet.{u}} (e : X ≅ Y) (x₀ : X _⦋0⦌) :
    fixedTargetArrowFiber (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ X) ≅
      fixedTargetArrowFiber (SSet.const (e.hom.app (op ⦋0⦌) x₀) : (Δ[0] : SSet.{u}) ⟶ Y) where
  hom := pullback.map (arrowEndpoint X 1) (SSet.const x₀) (arrowEndpoint Y 1)
    (SSet.const (e.hom.app (op ⦋0⦌) x₀)) ((ihom Δ[1]).map e.hom) (𝟙 Δ[0]) e.hom
    (by
      rw [arrowEndpoint_eq_evalAtVertex, arrowEndpoint_eq_evalAtVertex]
      exact (ihom_map_comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 1) e.hom).symm)
    (by rw [Category.id_comp, SSet.const_comp])
  inv := pullback.map (arrowEndpoint Y 1) (SSet.const (e.hom.app (op ⦋0⦌) x₀))
    (arrowEndpoint X 1) (SSet.const x₀) ((ihom Δ[1]).map e.inv) (𝟙 Δ[0]) e.inv
    (by
      rw [arrowEndpoint_eq_evalAtVertex, arrowEndpoint_eq_evalAtVertex]
      exact (ihom_map_comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 1) e.inv).symm)
    (by
      rw [Category.id_comp, SSet.const_comp]
      have h : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x₀) = x₀ := by
        have := ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op ⦋0⦌)) x₀
        exact this
      rw [h])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp [← Functor.map_comp]
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · simp [← Functor.map_comp]
    · simp

theorem fixedTargetArrowFiberIso_source {X Y : SSet.{u}} (e : X ≅ Y) (x₀ : X _⦋0⦌) :
    (fixedTargetArrowFiberIso e x₀).hom ≫ fixedTargetSource (SSet.const (e.hom.app (op ⦋0⦌) x₀)) =
      fixedTargetSource (SSet.const x₀) ≫ e.hom := by
  dsimp only [fixedTargetArrowFiberIso, fixedTargetSource]
  rw [← Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc]
  exact congrArg (pullback.fst _ _ ≫ ·) (by
    rw [arrowEndpoint_eq_evalAtVertex, arrowEndpoint_eq_evalAtVertex]
    exact ihom_map_comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0) e.hom)

theorem fixedTargetArrowEdge_fixedTargetArrowFiberIso {X Y : SSet.{u}} (e : X ≅ Y) (x₀ : X _⦋0⦌)
    (v : (fixedTargetArrowFiber (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌) :
    fixedTargetArrowEdge (e.hom.app (op ⦋0⦌) x₀)
      ((fixedTargetArrowFiberIso e x₀).hom.app (op ⦋0⦌) v) =
      fixedTargetArrowEdge x₀ v ≫ e.hom := by
  apply (functionSpaceVertexEquiv Δ[1] Y).injective
  dsimp only [fixedTargetArrowEdge]
  rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (congr_app
    (pullback.lift_fst (f := arrowEndpoint Y 1)
      (g := SSet.const (e.hom.app (op ⦋0⦌) x₀)) _ _ _) (op ⦋0⦌)) v

/-- Helper extracting a single leg `R ⟶ RelNerveArrowTo A.F0 du g0Fib` from the raw `[1]`-fiber. -/
private def fiberOneRawToLeg (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    {x : PoFiber (deltaObj.{u} 1)} (hx : (jPoFiber (deltaObj 1)).obj x = deltaObj 0)
    (u : po1_01.{u} ⟶ x) (du : deltaObj.{u} 1 ⟶ deltaObj.{u} 0)
    (hdu : (jPoFiber (deltaObj 1)).map u ≫ eqToHom hx = du)
    (hu0 : ∃ t : Po0Fiber (deltaObj 1), (inclPo0Fiber (deltaObj 1)).obj t = x) :
    pullback
      (pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
        (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) ≫
        (pre (nerveMap (inclPo0Fiber (deltaObj 1)))).app A.M0)
      (functionSpaceDiagramPoint (A.constFiber0Map G₀ (deltaObj 1))) ⟶
    RelNerveArrowTo A.F0 du (A.m0ZeroFib G₀ hG₀) := by
  let g0Fib := A.m0ZeroFib G₀ hG₀
  let R := pullback
    (pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
      (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) ≫
      (pre (nerveMap (inclPo0Fiber (deltaObj 1)))).app A.M0)
    (functionSpaceDiagramPoint (A.constFiber0Map G₀ (deltaObj 1)))
  let baseF : R ⟶ overMappingSpace (Over.mk (nerveMap (jPoFiber (deltaObj 1)))) (Over.mk A.p0) :=
    pullback.fst _ _
  let baseM : R ⟶ (ihom (nerve (PoFiber (deltaObj 1)))).obj A.M0 :=
    baseF ≫ pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
      (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1))))
  let edgeM : R ⟶ (ihom (Δ[1] : SSet.{u})).obj A.M0 := baseM ≫ (pre (nerveEdge u)).app A.M0
  refine pullback.lift (pullback.lift edgeM (stdSimplex.isTerminalObj₀.from R) (by
    rw [Category.assoc, ← ((pre (nerveEdge u)).naturality A.p0), ← Category.assoc baseM]
    have hbc : baseM ≫ (ihom (nerve (PoFiber (deltaObj 1)))).map A.p0 =
        stdSimplex.isTerminalObj₀.from R ≫
          functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1))) := by
      dsimp only [baseM]
      rw [Category.assoc]
      refine (congrArg (baseF ≫ ·) (pullback.condition
        (f := (ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
        (g := functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))))).trans ?_
      rw [← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hbc, Category.assoc]
    have hpt : functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1))) ≫
        (pre (nerveEdge u)).app (nerve DeltaOp.{u}) =
        functionSpaceDiagramPoint (nerveEdge du) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        functionSpaceVertexEquiv_pre]
      congr 1
      rw [nerveEdge_comp_nerveMap]
      apply SSet.yonedaEquiv.injective
      change ComposableArrows.mk₁ ((jPoFiber (deltaObj 1)).map u) = ComposableArrows.mk₁ du
      refine ComposableArrows.ext (fun k ↦ ?_) (fun i hi ↦ ?_)
      · fin_cases k
        · rfl
        · exact hx
      · change i < 1 at hi
        have hi0 : i = 0 := by omega
        subst hi0
        have hstep : ∀ {b : DeltaOp.{u}} (hb : b = deltaObj 0) (f : deltaObj 1 ⟶ b)
            (g : deltaObj 1 ⟶ deltaObj 0), f ≫ eqToHom hb = g →
            f = eqToHom rfl ≫ g ≫ eqToHom hb.symm := by
          rintro _ rfl f g h; simpa using h
        exact hstep hx ((jPoFiber (deltaObj 1)).map u) du hdu
    rw [hpt]))
    (stdSimplex.isTerminalObj₀.from R) (by
      rw [← Category.assoc, pullback.lift_fst]
      dsimp only [edgeM]
      rw [Category.assoc, arrowEndpoint_eq_evalAtVertex]
      obtain ⟨t, ht⟩ := hu0
      have hptEq : (nerveEdge u).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (⦋0⦌.const ⦋1⦌ 1)) =
          (nerveMap (inclPo0Fiber (deltaObj 1))).app (op ⦋0⦌) (nerveVertex t) := by
        apply ComposableArrows.ext₀
        change ((nerveEdge u).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).obj 0 =
          (inclPo0Fiber (deltaObj 1)).obj t
        rw [ht]; rfl
      have hpre : (pre (nerveEdge u)).app A.M0 ≫
          HigherToposTheory.evalAtVertex (stdSimplex.objEquiv.symm (⦋0⦌.const ⦋1⦌ 1)) A.M0 =
          (pre (nerveMap (inclPo0Fiber (deltaObj 1)))).app A.M0 ≫
            HigherToposTheory.evalAtVertex (nerveVertex t) A.M0 := by
        rw [pre_comp_evalAtVertex_eq, pre_comp_evalAtVertex_eq, hptEq]
      rw [hpre, ← Category.assoc baseM]
      have hcond : baseM ≫ (pre (nerveMap (inclPo0Fiber (deltaObj 1)))).app A.M0 =
          pullback.snd _ _ ≫ functionSpaceDiagramPoint (A.constFiber0Map G₀ (deltaObj 1)) := by
        dsimp only [baseM, baseF]
        rw [Category.assoc]
        exact pullback.condition
      rw [hcond, Category.assoc]
      have hev : functionSpaceDiagramPoint (A.constFiber0Map G₀ (deltaObj 1)) ≫
          HigherToposTheory.evalAtVertex (nerveVertex t) A.M0 =
          SSet.const G₀ := by
        rw [diagramPoint_comp_evalAtVertex_eq]; simp [constFiber0Map]
      rw [hev, SSet.comp_const, SSet.comp_const, A.relativeNerveFiberInclusion_m0ZeroFib G₀ hG₀])

private theorem fiberOneRawToLeg_comp_edgeMap (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    {x : PoFiber (deltaObj.{u} 1)} (hx : (jPoFiber (deltaObj 1)).obj x = deltaObj 0)
    (u : po1_01.{u} ⟶ x) (du : deltaObj.{u} 1 ⟶ deltaObj.{u} 0)
    (hdu : (jPoFiber (deltaObj 1)).map u ≫ eqToHom hx = du)
    (hu0 : ∃ t : Po0Fiber (deltaObj 1), (inclPo0Fiber (deltaObj 1)).obj t = x) :
    A.fiberOneRawToLeg G₀ hG₀ hx u du hdu hu0 ≫ relNerveArrowToEdgeMap A.F0 du (A.m0ZeroFib G₀ hG₀) =
      pullback.fst _ _ ≫
        pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
          (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) ≫
        (pre (nerveEdge u)).app A.M0 := by
  dsimp only [fiberOneRawToLeg, relNerveArrowToEdgeMap]
  rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.assoc]

/-- Strict isomorphism from the unenriched `[1]`-fiber (diagrams on `PoFiber (deltaObj 1)` over
`jPoFiber (deltaObj 1)` constant at `G₀` on `Po0Fiber (deltaObj 1)`) to
`pullback (A.actMapWithArrow G) (fixedTargetSource (SSet.const G))`. -/
def fiberOneRawIso (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) :
    let g0Fib := A.m0ZeroFib G₀ hG₀
    let G := A.m0ZeroVertex G₀ hG₀
    pullback
      (pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
        (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) ≫
        (pre (nerveMap (inclPo0Fiber (deltaObj 1)))).app A.M0)
      (functionSpaceDiagramPoint (A.constFiber0Map G₀ (deltaObj 1))) ≅
    pullback (A.actMapWithArrow G) (fixedTargetSource (SSet.const G)) := by
  intro g0Fib G
  let R := pullback
    (pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
      (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) ≫
      (pre (nerveMap (inclPo0Fiber (deltaObj 1)))).app A.M0)
    (functionSpaceDiagramPoint (A.constFiber0Map G₀ (deltaObj 1)))
  let P1 := RelNerveArrowTo A.F0 deltaFace1 g0Fib
  let P0 := RelNerveArrowTo A.F0 deltaFace0 g0Fib
  let e1 : P1 ≅ pullback (A.F0.map deltaFace1) (fixedTargetSource (SSet.const g0Fib)) :=
    relNerveArrowToIso A.F0 deltaFace1 g0Fib
  let e0 : P0 ≅ pullback (A.F0.map deltaFace0) (fixedTargetSource (SSet.const g0Fib)) :=
    relNerveArrowToIso A.F0 deltaFace0 g0Fib
  let rToP1 : R ⟶ P1 := A.fiberOneRawToLeg G₀ hG₀ rfl po1_u1 deltaFace1
    (by change (jPoFiber (deltaObj 1)).map po1_u1 ≫ 𝟙 _ = deltaFace1
        rw [Category.comp_id]; exact jPoFiber_po1_u1)
    ⟨Discrete.mk ⟨⟨0, by decide⟩⟩, rfl⟩
  let rToP0 : R ⟶ P0 := A.fiberOneRawToLeg G₀ hG₀ rfl po1_u0 deltaFace0
    (by change (jPoFiber (deltaObj 1)).map po1_u0 ≫ 𝟙 _ = deltaFace0
        rw [Category.comp_id]; exact jPoFiber_po1_u0)
    ⟨Discrete.mk ⟨⟨1, by decide⟩⟩, rfl⟩
  -- Compare with `A.E ⊗ fixedTargetArrowFiber (const G)` via `e1`, `e0`, `f0OneIso`, `f0ZeroIso`.
  let cIso : fixedTargetArrowFiber (SSet.const g0Fib : (Δ[0] : SSet.{u}) ⟶ A.F0.obj (deltaObj 0)) ≅
      fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ A.M) :=
    fixedTargetArrowFiberIso A.f0ZeroIso g0Fib
  have hcIso_src : cIso.hom ≫ fixedTargetSource (SSet.const G) =
      fixedTargetSource (SSet.const g0Fib) ≫ A.f0ZeroIso.hom :=
    fixedTargetArrowFiberIso_source A.f0ZeroIso g0Fib
  have hsrc : rToP1 ≫ relNerveArrowToSrcMap A.F0 deltaFace1 g0Fib =
      rToP0 ≫ relNerveArrowToSrcMap A.F0 deltaFace0 g0Fib := by
    apply (HigherToposTheory.isPullback_relativeNerveFiber A.F0 (deltaObj 1)).hom_ext
    · rw [Category.assoc, Category.assoc]
      dsimp only [relNerveArrowToSrcMap]
      rw [IsPullback.lift_fst, IsPullback.lift_fst]
      have h1 : rToP1 ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫
            pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
              (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) ≫
            (pre (nerveEdge po1_u1.{u})).app A.M0 :=
        A.fiberOneRawToLeg_comp_edgeMap G₀ hG₀ _ _ _ _ _
      have h0 : rToP0 ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫
            pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
              (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) ≫
            (pre (nerveEdge po1_u0.{u})).app A.M0 :=
        A.fiberOneRawToLeg_comp_edgeMap G₀ hG₀ _ _ _ _ _
      rw [← Category.assoc rToP1, ← Category.assoc (rToP1 ≫ _), Category.assoc rToP1, h1,
        ← Category.assoc rToP0, ← Category.assoc (rToP0 ≫ _), Category.assoc rToP0, h0]
      rw [Category.assoc, Category.assoc, arrowEndpoint_eq_evalAtVertex,
        pre_comp_evalAtVertex_eq, Category.assoc, Category.assoc, pre_comp_evalAtVertex_eq]
      have h0eq : (nerveEdge po1_u1.{u}).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (⦋0⦌.const ⦋1⦌ 0)) =
          (nerveEdge po1_u0.{u}).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (⦋0⦌.const ⦋1⦌ 0)) :=
        ComposableArrows.ext₀ rfl
      rw [h0eq]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let rE : R ⟶ A.E := rToP1 ≫ e1.hom ≫ pullback.fst _ _ ≫ A.f0OneIso.hom ≫ fst A.E A.M
  let rArr0 : R ⟶ fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ A.M) :=
    rToP0 ≫ e0.hom ≫ pullback.snd _ _ ≫ cIso.hom
  let rArr1 : R ⟶ fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ A.M) :=
    rToP1 ≫ e1.hom ≫ pullback.snd _ _ ≫ cIso.hom
  have he0_fst : e0.hom ≫ pullback.fst (A.F0.map deltaFace0) (fixedTargetSource (SSet.const g0Fib)) =
      relNerveArrowToSrcMap A.F0 deltaFace0 g0Fib :=
    relNerveArrowToIso_hom_fst A.F0 deltaFace0 g0Fib
  have he1_fst : e1.hom ≫ pullback.fst (A.F0.map deltaFace1) (fixedTargetSource (SSet.const g0Fib)) =
      relNerveArrowToSrcMap A.F0 deltaFace1 g0Fib :=
    relNerveArrowToIso_hom_fst A.F0 deltaFace1 g0Fib
  have hr0_src : rArr0 ≫ fixedTargetSource (SSet.const G) =
      rToP1 ≫ e1.hom ≫ pullback.fst _ _ ≫ A.f0OneIso.hom ≫ snd A.E A.M := by
    calc rArr0 ≫ fixedTargetSource (SSet.const G)
        = rToP0 ≫ e0.hom ≫ pullback.snd _ _ ≫ cIso.hom ≫ fixedTargetSource (SSet.const G) := by
          simp only [rArr0, Category.assoc]
      _ = rToP0 ≫ e0.hom ≫ (pullback.snd _ _ ≫ fixedTargetSource (SSet.const g0Fib)) ≫ A.f0ZeroIso.hom := by
          rw [hcIso_src]; simp only [Category.assoc]
      _ = rToP0 ≫ (e0.hom ≫ pullback.fst _ _) ≫ A.F0.map deltaFace0 ≫ A.f0ZeroIso.hom := by
          rw [← pullback.condition]; simp only [Category.assoc]
      _ = (rToP0 ≫ relNerveArrowToSrcMap A.F0 deltaFace0 g0Fib) ≫ A.F0.map deltaFace0 ≫ A.f0ZeroIso.hom := by
          rw [he0_fst]; simp only [Category.assoc]
      _ = (rToP1 ≫ e1.hom ≫ pullback.fst _ _) ≫ (A.f0OneIso.hom ≫ A.f0OneIso.inv) ≫ A.F0.map deltaFace0 ≫ A.f0ZeroIso.hom := by
          rw [← hsrc, ← he1_fst, Iso.hom_inv_id, Category.id_comp]
      _ = rToP1 ≫ e1.hom ≫ pullback.fst _ _ ≫ A.f0OneIso.hom ≫ snd A.E A.M := by
          simp only [Category.assoc, A.f0OneIso_inv_comp_d0]
  let homMap : R ⟶ pullback (A.actMapWithArrow G) (fixedTargetSource (SSet.const G)) :=
    pullback.lift (lift rE rArr0) rArr1 (by
      dsimp only [actMapWithArrow]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, hr0_src]
      have hpair : lift rE (rToP1 ≫ e1.hom ≫ pullback.fst _ _ ≫ A.f0OneIso.hom ≫ snd A.E A.M) =
          rToP1 ≫ e1.hom ≫ pullback.fst _ _ ≫ A.f0OneIso.hom := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [rE]
      rw [hpair, Category.assoc, Category.assoc, Category.assoc, ← A.f0OneIso_inv_comp_d1,
        Iso.hom_inv_id_assoc, ← Category.assoc (pullback.fst _ _), pullback.condition]
      dsimp only [rArr1]
      simp only [Category.assoc, hcIso_src])
  -- Inverse map: given `Q := pullback (A.actMapWithArrow G) (fixedTargetSource (const G))`,
  -- reconstruct `Q ⟶ P1` and `Q ⟶ P0`, hence `nerve (PoFiber [1]) ⊗ Q ⟶ A.M0` via the pushout!
  let Q := pullback (A.actMapWithArrow G) (fixedTargetSource (SSet.const G))
  let qE : Q ⟶ A.E := pullback.fst _ _ ≫ fst _ _
  let qArr0 : Q ⟶ fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ A.M) :=
    pullback.fst _ _ ≫ snd _ _
  let qArr1 : Q ⟶ fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ A.M) :=
    pullback.snd _ _
  let qX : Q ⟶ A.F0.obj (deltaObj 1) :=
    lift qE (qArr0 ≫ fixedTargetSource (SSet.const G)) ≫ A.f0OneIso.inv
  let qP1 : Q ⟶ P1 :=
    pullback.lift qX (qArr1 ≫ cIso.inv) (by
      rw [← cancel_mono A.f0ZeroIso.hom, Category.assoc, Category.assoc, A.f0OneIso_inv_comp_d1]
      have hL : lift qE (qArr0 ≫ fixedTargetSource (SSet.const G)) ≫ A.actMap =
          pullback.fst _ _ ≫ A.actMapWithArrow G := by
        rw [show pullback.fst _ _ ≫ A.actMapWithArrow G =
          (pullback.fst _ _ ≫ (A.E ◁ fixedTargetSource (SSet.const G))) ≫ A.actMap from
          (Category.assoc _ _ _).symm]
        refine congrArg (· ≫ A.actMap) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp [qE, qArr0]
      rw [hL, pullback.condition]
      simp only [qArr1, Category.assoc, ← hcIso_src, Iso.inv_hom_id_assoc]) ≫ e1.inv
  let qP0 : Q ⟶ P0 :=
    pullback.lift qX (qArr0 ≫ cIso.inv) (by
      rw [← cancel_mono A.f0ZeroIso.hom, Category.assoc, Category.assoc,
        A.f0OneIso_inv_comp_d0, CartesianMonoidalCategory.lift_snd]
      simp only [Category.assoc, ← hcIso_src, Iso.inv_hom_id_assoc]) ≫ e0.inv
  let qEdge1 : (Δ[1] : SSet.{u}) ⊗ Q ⟶ A.M0 :=
    uncurry (qP1 ≫ pullback.fst _ _ ≫ pullback.fst _ _)
  let qEdge0 : (Δ[1] : SSet.{u}) ⊗ Q ⟶ A.M0 :=
    uncurry (qP0 ≫ pullback.fst _ _ ≫ pullback.fst _ _)
  have hqEdge_glue : (stdSimplex.δ (1 : Fin 2) ▷ Q) ≫ qEdge1 =
      (stdSimplex.δ (1 : Fin 2) ▷ Q) ≫ qEdge0 := by
    have hδ : ∀ (K : SSet.{u}), leftCylinderEndpoint (0 : Fin 2) K =
        (λ_ K).inv ≫ (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).inv ▷ K ≫
          (stdSimplex.δ (1 : Fin 2) ▷ K) := fun K ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint]
        apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro _
        apply stdSimplex.objEquiv.injective; ext k : 3; rfl
      · simp [leftCylinderEndpoint]
    have hl1 : leftCylinderEndpoint (0 : Fin 2) Q ≫ qEdge1 =
        qX ≫ relativeNerveFiberInclusion A.F0 (deltaObj 1) := by
      dsimp only [qEdge1]
      have h1 := curry_arrowEndpoint 0 qEdge1
      rw [curry_uncurry] at h1
      rw [← h1]
      have h2 := (HigherToposTheory.isPullback_relativeNerveFiber A.F0 (deltaObj 1)).lift_fst
        (pullback.fst _ _ ≫ pullback.fst _ _ ≫ arrowEndpoint A.M0 0)
        (stdSimplex.isTerminalObj₀.from P1) _
      change qP1 ≫ (pullback.fst _ _ ≫ pullback.fst _ _ ≫ arrowEndpoint A.M0 0) = _
      rw [← h2, ← Category.assoc]
      have h3 : qP1 ≫ relNerveArrowToSrcMap A.F0 deltaFace1 g0Fib = qX := by
        dsimp only [qP1]
        rw [Category.assoc, show e1.inv ≫ relNerveArrowToSrcMap A.F0 deltaFace1 g0Fib =
          pullback.fst _ _ from by
            rw [← Iso.eq_comp_inv]
            exact (relNerveArrowToIso_hom_fst A.F0 deltaFace1 g0Fib).symm]
        exact pullback.lift_fst _ _ _
      exact congrArg (· ≫ _) h3
    have hl0 : leftCylinderEndpoint (0 : Fin 2) Q ≫ qEdge0 =
        qX ≫ relativeNerveFiberInclusion A.F0 (deltaObj 1) := by
      dsimp only [qEdge0]
      have h1 := curry_arrowEndpoint 0 qEdge0
      rw [curry_uncurry] at h1
      rw [← h1]
      have h2 := (HigherToposTheory.isPullback_relativeNerveFiber A.F0 (deltaObj 1)).lift_fst
        (pullback.fst _ _ ≫ pullback.fst _ _ ≫ arrowEndpoint A.M0 0)
        (stdSimplex.isTerminalObj₀.from P0) _
      change qP0 ≫ (pullback.fst _ _ ≫ pullback.fst _ _ ≫ arrowEndpoint A.M0 0) = _
      rw [← h2, ← Category.assoc]
      have h3 : qP0 ≫ relNerveArrowToSrcMap A.F0 deltaFace0 g0Fib = qX := by
        dsimp only [qP0]
        rw [Category.assoc, show e0.inv ≫ relNerveArrowToSrcMap A.F0 deltaFace0 g0Fib =
          pullback.fst _ _ from by
            rw [← Iso.eq_comp_inv]
            exact (relNerveArrowToIso_hom_fst A.F0 deltaFace0 g0Fib).symm]
        exact pullback.lift_fst _ _ _
      exact congrArg (· ≫ _) h3
    have hIso : IsIso ((λ_ Q).inv ≫
        (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).inv ▷ Q) := inferInstance
    rw [← cancel_epi ((λ_ Q).inv ≫
        (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).inv ▷ Q)]
    have hL' : ((λ_ Q).inv ≫
        (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).inv ▷ Q) ≫
        (stdSimplex.δ (1 : Fin 2) ▷ Q) ≫ qEdge1 =
        leftCylinderEndpoint (0 : Fin 2) Q ≫ qEdge1 := by
      rw [hδ Q]; simp only [Category.assoc]
    have hR' : ((λ_ Q).inv ≫
        (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).inv ▷ Q) ≫
        (stdSimplex.δ (1 : Fin 2) ▷ Q) ≫ qEdge0 =
        leftCylinderEndpoint (0 : Fin 2) Q ≫ qEdge0 := by
      rw [hδ Q]; simp only [Category.assoc]
    rw [hL', hR', hl1, hl0]
  have hpushQ := isPushout_nerve_poFiber_one.{u}.map (MonoidalCategory.tensorRight Q)
  let qDiag : nerve (PoFiber (deltaObj 1)) ⊗ Q ⟶ A.M0 :=
    hpushQ.desc qEdge1 qEdge0 hqEdge_glue
  have hqDiag_over : qDiag ≫ A.p0 = fst (nerve (PoFiber (deltaObj 1))) Q ≫
      nerveMap (jPoFiber (deltaObj 1)) := by
    apply hpushQ.hom_ext
    · rw [← Category.assoc, hpushQ.inl_desc]
      dsimp only [qEdge1]
      have h1 : uncurry (qP1 ≫ pullback.fst _ _ ≫ pullback.fst _ _) ≫ A.p0 =
          uncurry (qP1 ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ (ihom Δ[1]).map A.p0) := by
        rw [Category.assoc, Category.assoc, uncurry_natural_right]; rfl
      rw [h1, pullback.condition, Category.assoc, ← Category.assoc (qP1 ≫ _),
        uncurry_natural_left]
      have hfv := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
        (nerveEdge deltaFace1.{u}) Q
      have h2 : uncurry (stdSimplex.isTerminalObj₀.from Q ≫
          functionSpaceDiagramPoint (nerveEdge deltaFace1.{u})) =
          fst Δ[1] Q ≫ nerveEdge deltaFace1.{u} := by
        simpa [Category.assoc, SSet.comp_const] using hfv
      have h3 : (qP1 ≫ pullback.fst _ _ ≫ pullback.snd _ _) = stdSimplex.isTerminalObj₀.from Q :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← uncurry_natural_left, ← Category.assoc, h3, h2, ← Category.assoc,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
      congr 1; apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, nerveEdge, nerveEdge, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, ← jPoFiber_po1_u1]; rfl
    · rw [← Category.assoc, hpushQ.inr_desc]
      dsimp only [qEdge0]
      have h1 : uncurry (qP0 ≫ pullback.fst _ _ ≫ pullback.fst _ _) ≫ A.p0 =
          uncurry (qP0 ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ (ihom Δ[1]).map A.p0) :=
        (uncurry_natural_right _ A.p0).symm.trans (congrArg uncurry (by simp only [Category.assoc]))
      rw [h1, pullback.condition, Category.assoc, ← Category.assoc (qP0 ≫ _),
        uncurry_natural_left]
      have hfv := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
        (nerveEdge deltaFace0.{u}) Q
      have h2 : uncurry (stdSimplex.isTerminalObj₀.from Q ≫
          functionSpaceDiagramPoint (nerveEdge deltaFace0.{u})) =
          fst Δ[1] Q ≫ nerveEdge deltaFace0.{u} := by
        simpa [Category.assoc, SSet.comp_const] using hfv
      have h3 : (qP0 ≫ pullback.fst _ _ ≫ pullback.snd _ _) = stdSimplex.isTerminalObj₀.from Q :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← uncurry_natural_left, ← Category.assoc, h3, h2, ← Category.assoc,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
      congr 1; apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, nerveEdge, nerveEdge, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, ← jPoFiber_po1_u0]; rfl
  let qOver : Q ⟶ overMappingSpace (Over.mk (nerveMap (jPoFiber (deltaObj 1)))) (Over.mk A.p0) :=
    (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber (deltaObj 1)))) (Over.mk A.p0) Q).symm
      ⟨qDiag, hqDiag_over⟩
  let invMap : Q ⟶ R :=
    pullback.lift qOver (stdSimplex.isTerminalObj₀.from Q) (by
      apply uncurry_injective
      rw [← Category.assoc qOver, uncurry_pre_app]
      have hqOver_val : uncurry (qOver ≫ pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
          (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1))))) = qDiag := by
        change (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber (deltaObj 1))))
          (Over.mk A.p0) Q qOver).val = qDiag
        dsimp only [qOver]; rw [Equiv.apply_symm_apply]
      rw [hqOver_val]
      have hfv := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
        (A.constFiber0Map G₀ (deltaObj 1)) Q
      have hR' : uncurry (stdSimplex.isTerminalObj₀.from Q ≫
          functionSpaceDiagramPoint (A.constFiber0Map G₀ (deltaObj 1))) =
          fst _ Q ≫ A.constFiber0Map G₀ (deltaObj 1) := by simpa using hfv
      rw [hR']
      apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, q⟩
      -- Every simplex of `nerve (Po0Fiber (deltaObj 1))` is constant at `0` or constant at `1`!
      have hdisc_eq : ∀ {a b : Po0Fiber (deltaObj.{u} 1)}, (a ⟶ b) → a = b := by
        rintro ⟨a⟩ ⟨b⟩ f; exact congrArg Discrete.mk (Discrete.eq_of_hom f)
      have hconst : (∀ k, x.obj k = Discrete.mk ⟨(0 : Fin 2)⟩) ∨
          (∀ k, x.obj k = Discrete.mk ⟨(1 : Fin 2)⟩) := by
        rcases h0 : (x.obj 0).as.down with ⟨v, hv⟩
        rcases v with _ | _ | v
        · left; intro k
          have heq : x.obj 0 = x.obj k := hdisc_eq (x.map (homOfLE (Fin.zero_le k)))
          exact heq.symm.trans (by
            rcases hxk : x.obj 0 with ⟨⟨a⟩⟩
            have ha : a = 0 := by simpa [hxk] using h0
            subst ha; rfl)
        · right; intro k
          have heq : x.obj 0 = x.obj k := hdisc_eq (x.map (homOfLE (Fin.zero_le k)))
          exact heq.symm.trans (by
            rcases hxk : x.obj 0 with ⟨⟨a⟩⟩
            have ha : a = 1 := by simpa [hxk] using h0
            subst ha; rfl)
        · change v + 2 < 2 at hv; omega
      rcases hconst with h0 | h1
      · have hfac : (nerveMap (inclPo0Fiber (deltaObj 1))).app (op d) x =
            (nerveEdge po1_u1.{u}).app (op d)
              (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0 ≫ SimplexCategory.δ 0)) := by
          refine ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
          have hk := h0 k
          change (inclPo0Fiber (deltaObj 1)).obj (x.obj k) = _
          rw [hk, nerveEdge_app_symm]; rfl
        have hstep : ((nerveMap (inclPo0Fiber (deltaObj 1)) ▷ Q) ≫ qDiag).app (op d) (x, q) =
            (leftCylinderEndpoint (1 : Fin 2) Q ≫ qEdge1).app (op d) q := by
          have h1' := congrArg
            (fun f : ((Δ[1] : SSet.{u}) ⊗ Q).obj (op d) ⟶ A.M0.obj (op d) ↦
              f (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0 ≫ SimplexCategory.δ 0), q))
            (congr_app (hpushQ.inl_desc qEdge1 qEdge0 hqEdge_glue) (op d))
          change qDiag.app (op d) ((nerveMap (inclPo0Fiber (deltaObj 1))).app (op d) x, q) = _
          rw [hfac]; exact h1'
        rw [hstep]
        have hcur := curry_arrowEndpoint 1 qEdge1
        rw [curry_uncurry] at hcur
        have heq1 : leftCylinderEndpoint (1 : Fin 2) Q ≫ qEdge1 = SSet.const G₀ := by
          rw [← hcur, Category.assoc, Category.assoc]
          have hcond := pullback.condition
            (f := pullback.fst ((ihom (Δ[1] : SSet.{u})).map (relativeNerveProjection A.F0))
              (functionSpaceDiagramPoint (nerveEdge deltaFace1.{u})) ≫
                arrowEndpoint (relativeNerve A.F0) 1)
            (g := SSet.const ((relativeNerveFiberInclusion A.F0 (deltaObj 0)).app (op ⦋0⦌) g0Fib))
          rw [← Category.assoc (pullback.fst _ _), hcond, Category.assoc, SSet.comp_const,
            A.relativeNerveFiberInclusion_m0ZeroFib G₀ hG₀]
        rw [heq1]; rfl
      · have hfac : (nerveMap (inclPo0Fiber (deltaObj 1))).app (op d) x =
            (nerveEdge po1_u0.{u}).app (op d)
              (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0 ≫ SimplexCategory.δ 0)) := by
          refine ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
          have hk := h1 k
          change (inclPo0Fiber (deltaObj 1)).obj (x.obj k) = _
          rw [hk, nerveEdge_app_symm]; rfl
        have hstep : ((nerveMap (inclPo0Fiber (deltaObj 1)) ▷ Q) ≫ qDiag).app (op d) (x, q) =
            (leftCylinderEndpoint (1 : Fin 2) Q ≫ qEdge0).app (op d) q := by
          have h1' := congrArg
            (fun f : ((Δ[1] : SSet.{u}) ⊗ Q).obj (op d) ⟶ A.M0.obj (op d) ↦
              f (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0 ≫ SimplexCategory.δ 0), q))
            (congr_app (hpushQ.inr_desc qEdge1 qEdge0 hqEdge_glue) (op d))
          change qDiag.app (op d) ((nerveMap (inclPo0Fiber (deltaObj 1))).app (op d) x, q) = _
          rw [hfac]; exact h1'
        rw [hstep]
        have hcur := curry_arrowEndpoint 1 qEdge0
        rw [curry_uncurry] at hcur
        have heq0 : leftCylinderEndpoint (1 : Fin 2) Q ≫ qEdge0 = SSet.const G₀ := by
          rw [← hcur, Category.assoc, Category.assoc]
          have hcond := pullback.condition
            (f := pullback.fst ((ihom (Δ[1] : SSet.{u})).map (relativeNerveProjection A.F0))
              (functionSpaceDiagramPoint (nerveEdge deltaFace0.{u})) ≫
                arrowEndpoint (relativeNerve A.F0) 1)
            (g := SSet.const ((relativeNerveFiberInclusion A.F0 (deltaObj 0)).app (op ⦋0⦌) g0Fib))
          rw [← Category.assoc (pullback.fst _ _), hcond, Category.assoc, SSet.comp_const,
            A.relativeNerveFiberInclusion_m0ZeroFib G₀ hG₀]
        rw [heq0]; rfl)
  exact
    { hom := homMap
      inv := invMap
      hom_inv_id := by
        apply pullback.hom_ext
        · apply (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber (deltaObj 1))))
            (Over.mk A.p0) R).injective
          apply Subtype.ext
          rw [Category.assoc, pullback.lift_fst, Category.id_comp, overMappingSpaceHomEquiv_nat]
          dsimp only [qOver]; rw [Equiv.apply_symm_apply]
          have hpushR := isPushout_nerve_poFiber_one.{u}.map (MonoidalCategory.tensorRight R)
          apply hpushR.hom_ext
          · change (nerveEdge po1_u1.{u} ▷ R) ≫ (nerve (PoFiber (deltaObj 1)) ◁ homMap) ≫ qDiag = _
            rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, hpushQ.inl_desc]
            dsimp only [qEdge1]
            rw [← uncurry_natural_left, ← Category.assoc homMap]
            have hhomP1 : homMap ≫ qP1 = rToP1 := by
              dsimp only [qP1]; rw [← Category.assoc, Iso.comp_inv_eq]
              apply pullback.hom_ext
              · simp only [Category.assoc, pullback.lift_fst, qX, homMap, qE, qArr0, rE, rArr0]
                rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
                simp only [Category.assoc, pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
                  CartesianMonoidalCategory.lift_snd]
                rw [hr0_src]
                have hpair : lift (rToP1 ≫ e1.hom ≫ pullback.fst _ _ ≫ A.f0OneIso.hom ≫ fst A.E A.M)
                    (rToP1 ≫ e1.hom ≫ pullback.fst _ _ ≫ A.f0OneIso.hom ≫ snd A.E A.M) =
                    rToP1 ≫ e1.hom ≫ pullback.fst _ _ ≫ A.f0OneIso.hom := by
                  apply CartesianMonoidalCategory.hom_ext <;> simp
                rw [hpair, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
              · simp only [Category.assoc, pullback.lift_snd, qArr1, homMap, rArr1, Iso.hom_inv_id,
                  Category.comp_id]
            rw [hhomP1]
            have hun : uncurry (rToP1 ≫ pullback.fst _ _ ≫ pullback.fst _ _) =
                (nerveEdge po1_u1.{u} ▷ R) ≫
                  (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber (deltaObj 1))))
                    (Over.mk A.p0) R (pullback.fst _ _)).val := by
              have h1 : rToP1 ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
                  pullback.fst _ _ ≫
                    pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
                      (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) ≫
                    (pre (nerveEdge po1_u1.{u})).app A.M0 :=
                A.fiberOneRawToLeg_comp_edgeMap G₀ hG₀ rfl po1_u1 deltaFace1 _ _
              rw [h1, ← Category.assoc, uncurry_pre_app]
              rfl
            exact hun
          · change (nerveEdge po1_u0.{u} ▷ R) ≫ (nerve (PoFiber (deltaObj 1)) ◁ homMap) ≫ qDiag = _
            rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, hpushQ.inr_desc]
            dsimp only [qEdge0]
            rw [← uncurry_natural_left, ← Category.assoc homMap]
            have hhomP0 : homMap ≫ qP0 = rToP0 := by
              dsimp only [qP0]; rw [← Category.assoc, Iso.comp_inv_eq]
              apply pullback.hom_ext
              · simp only [Category.assoc, pullback.lift_fst, qX, homMap, qE, qArr0, rE, rArr0]
                rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
                simp only [Category.assoc, pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
                  CartesianMonoidalCategory.lift_snd]
                rw [hr0_src]
                have hpair : lift (rToP1 ≫ e1.hom ≫ pullback.fst _ _ ≫ A.f0OneIso.hom ≫ fst A.E A.M)
                    (rToP1 ≫ e1.hom ≫ pullback.fst _ _ ≫ A.f0OneIso.hom ≫ snd A.E A.M) =
                    rToP1 ≫ e1.hom ≫ pullback.fst _ _ ≫ A.f0OneIso.hom := by
                  apply CartesianMonoidalCategory.hom_ext <;> simp
                rw [hpair, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
                rw [← Category.assoc e1.hom, he1_fst, ← Category.assoc e0.hom, he0_fst]
                exact hsrc
              · simp only [Category.assoc, pullback.lift_snd, qArr0, homMap, rArr0,
                  pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_snd, Iso.hom_inv_id,
                  Category.comp_id]
            rw [hhomP0]
            have hun : uncurry (rToP0 ≫ pullback.fst _ _ ≫ pullback.fst _ _) =
                (nerveEdge po1_u0.{u} ▷ R) ≫
                  (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber (deltaObj 1))))
                    (Over.mk A.p0) R (pullback.fst _ _)).val := by
              have h0 : rToP0 ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
                  pullback.fst _ _ ≫
                    pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
                      (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) ≫
                    (pre (nerveEdge po1_u0.{u})).app A.M0 :=
                A.fiberOneRawToLeg_comp_edgeMap G₀ hG₀ rfl po1_u0 deltaFace0 _ _
              rw [h0, ← Category.assoc, uncurry_pre_app]
              rfl
            exact hun
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        have hinvP1 : invMap ≫ rToP1 = qP1 := by
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · apply uncurry_injective
              have h1 : rToP1 ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
                  pullback.fst _ _ ≫
                    pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
                      (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) ≫
                    (pre (nerveEdge po1_u1.{u})).app A.M0 :=
                A.fiberOneRawToLeg_comp_edgeMap G₀ hG₀ rfl po1_u1 deltaFace1 _ _
              rw [Category.assoc, h1, ← Category.assoc invMap, pullback.lift_fst_assoc,
                ← Category.assoc qOver, uncurry_pre_app]
              change (nerveEdge po1_u1.{u} ▷ Q) ≫
                (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber (deltaObj 1))))
                  (Over.mk A.p0) Q qOver).val = qEdge1
              dsimp only [qOver]; rw [Equiv.apply_symm_apply]; exact hpushQ.inl_desc _ _ _
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        have hinvP0 : invMap ≫ rToP0 = qP0 := by
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · apply uncurry_injective
              have h0 : rToP0 ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
                  pullback.fst _ _ ≫
                    pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
                      (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) ≫
                    (pre (nerveEdge po1_u0.{u})).app A.M0 :=
                A.fiberOneRawToLeg_comp_edgeMap G₀ hG₀ rfl po1_u0 deltaFace0 _ _
              rw [Category.assoc, h0, ← Category.assoc invMap, pullback.lift_fst_assoc,
                ← Category.assoc qOver, uncurry_pre_app]
              change (nerveEdge po1_u0.{u} ▷ Q) ≫
                (overMappingSpaceHomEquiv (Over.mk (nerveMap (jPoFiber (deltaObj 1))))
                  (Over.mk A.p0) Q qOver).val = qEdge0
              dsimp only [qOver]; rw [Equiv.apply_symm_apply]; exact hpushQ.inr_desc _ _ _
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
            dsimp only [rE]
            rw [← Category.assoc invMap, hinvP1]
            dsimp only [qP1, qX]
            rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst_assoc, Category.assoc,
              Iso.inv_hom_id_assoc, CartesianMonoidalCategory.lift_fst]
          · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
            dsimp only [rArr0]
            rw [← Category.assoc invMap, hinvP0]
            dsimp only [qP0]
            rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd_assoc, Iso.inv_hom_id,
              Category.comp_id]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
          dsimp only [rArr1]
          rw [← Category.assoc invMap, hinvP1]
          dsimp only [qP1]
          rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd_assoc, Iso.inv_hom_id,
            Category.comp_id] }

private theorem fiberOneRawIso_hom_arr0 (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) :
    (A.fiberOneRawIso G₀ hG₀).hom ≫
      pullback.fst (A.actMapWithArrow (A.m0ZeroVertex G₀ hG₀))
        (fixedTargetSource (SSet.const (A.m0ZeroVertex G₀ hG₀))) ≫
      snd A.E (fixedTargetArrowFiber (SSet.const (A.m0ZeroVertex G₀ hG₀))) =
    A.fiberOneRawToLeg G₀ hG₀ rfl po1_u0 deltaFace0
      (by change (jPoFiber (deltaObj 1)).map po1_u0 ≫ 𝟙 _ = deltaFace0
          rw [Category.comp_id]; exact jPoFiber_po1_u0)
      ⟨Discrete.mk ⟨⟨1, by decide⟩⟩, rfl⟩ ≫
      (relNerveArrowToIso A.F0 deltaFace0 (A.m0ZeroFib G₀ hG₀)).hom ≫
      pullback.snd (A.F0.map deltaFace0) (fixedTargetSource (SSet.const (A.m0ZeroFib G₀ hG₀))) ≫
      (fixedTargetArrowFiberIso A.f0ZeroIso (A.m0ZeroFib G₀ hG₀)).hom := by
  dsimp only [fiberOneRawIso]
  rw [← Category.assoc, pullback.lift_fst, CartesianMonoidalCategory.lift_snd]

private theorem fiberOneRawIso_hom_arr1 (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) :
    (A.fiberOneRawIso G₀ hG₀).hom ≫
      pullback.snd (A.actMapWithArrow (A.m0ZeroVertex G₀ hG₀))
        (fixedTargetSource (SSet.const (A.m0ZeroVertex G₀ hG₀))) =
    A.fiberOneRawToLeg G₀ hG₀ rfl po1_u1 deltaFace1
      (by change (jPoFiber (deltaObj 1)).map po1_u1 ≫ 𝟙 _ = deltaFace1
          rw [Category.comp_id]; exact jPoFiber_po1_u1)
      ⟨Discrete.mk ⟨⟨0, by decide⟩⟩, rfl⟩ ≫
      (relNerveArrowToIso A.F0 deltaFace1 (A.m0ZeroFib G₀ hG₀)).hom ≫
      pullback.snd (A.F0.map deltaFace1) (fixedTargetSource (SSet.const (A.m0ZeroFib G₀ hG₀))) ≫
      (fixedTargetArrowFiberIso A.f0ZeroIso (A.m0ZeroFib G₀ hG₀)).hom := by
  dsimp only [fiberOneRawIso]
  exact pullback.lift_snd
    (f := A.actMapWithArrow (A.m0ZeroVertex G₀ hG₀))
    (g := fixedTargetSource (SSet.const (A.m0ZeroVertex G₀ hG₀))) _ _ _

/-- Strict isomorphism between `A.EnrichedStringFiber G₀ (deltaObj 1)` and
`pullback (A.actMapWithEquiv G) (fixedTargetSource (SSet.const G))`. -/
def enrichedStringFiberOneIso [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) :
    let G := A.m0ZeroVertex G₀ hG₀
    A.EnrichedStringFiber G₀ (deltaObj 1) ≅
      pullback (A.actMapWithEquiv G) (fixedTargetSource (SSet.const G)) := by
  intro G
  let g0Fib := A.m0ZeroFib G₀ hG₀
  let rawIso := A.fiberOneRawIso G₀ hG₀
  let R := pullback
    (pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
      (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) ≫
      (pre (nerveMap (inclPo0Fiber (deltaObj 1)))).app A.M0)
    (functionSpaceDiagramPoint (A.constFiber0Map G₀ (deltaObj 1)))
  let Q := pullback (A.actMapWithArrow G) (fixedTargetSource (SSet.const G))
  let Qeq := pullback (A.actMapWithEquiv G) (fixedTargetSource (SSet.const G))
  let inclL : A.EnrichedStringFiber G₀ (deltaObj 1) ⟶ R :=
    pullback.map _ _ _ _ (A.EnrichedFiberMaps (deltaObj 1)).ι (𝟙 Δ[0]) (𝟙 _)
      (by rfl) (by simp)
  let inclR : Qeq ⟶ Q :=
    pullback.map _ _ _ _ (A.E ◁ (fixedTargetArrowEq G).ι) (𝟙 _) (𝟙 _)
      (by
        dsimp only [actMapWithEquiv, actMapWithArrow]
        rw [Category.comp_id, MonoidalCategory.whiskerLeft_comp, Category.assoc])
      (by simp)
  have hMonoL : Mono inclL := ⟨fun f g h ↦ pullback.hom_ext
    ((cancel_mono (A.EnrichedFiberMaps (deltaObj 1)).ι).1 (by
      simpa [inclL] using congrArg (· ≫ pullback.fst _ _) h))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have hMonoR : Mono inclR := ⟨fun f g h ↦ by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simpa [inclR, Category.assoc] using
          congrArg (· ≫ pullback.fst _ _ ≫ fst _ _) h
      · exact (cancel_mono (fixedTargetArrowEq G).ι).1 (by
          simpa [inclR, Category.assoc] using
            congrArg (· ≫ pullback.fst _ _ ≫ snd _ _) h)
    · simpa [inclR, Category.assoc] using congrArg (· ≫ pullback.snd _ _) h⟩
  let rFst : R ⟶ overMappingSpace (Over.mk (nerveMap (jPoFiber (deltaObj 1)))) (Over.mk A.p0) :=
    pullback.fst _ _
  let eFst : A.EnrichedStringFiber G₀ (deltaObj 1) ⟶ (A.EnrichedFiberMaps (deltaObj 1) : SSet.{u}) :=
    pullback.fst _ _
  let qFst : Q ⟶ A.E ⊗ fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ A.M) :=
    pullback.fst _ _
  let qSnd : Q ⟶ fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ A.M) :=
    pullback.snd _ _
  let qeqFst : Qeq ⟶ A.E ⊗ (fixedTargetArrowEq G : SSet.{u}) := pullback.fst _ _
  -- Key vertex correspondence: a vertex `r : R _⦋0⦌` has enriched fiber diagram iff
  -- `rawIso.hom r` has equivalence edge in its `fixedTargetArrowFiber` component!
  have hvertex_iff : ∀ r : R _⦋0⦌,
      A.IsEnrichedFiberDiagram (deltaObj 1)
        ((overMappingSpaceVertexEquiv (Over.mk (nerveMap (jPoFiber (deltaObj 1)))) (Over.mk A.p0)
          (rFst.app (op ⦋0⦌) r)).left) ↔
      IsEquivalenceEdge (fixedTargetArrowEdge G
        ((qFst ≫ snd A.E (fixedTargetArrowFiber (SSet.const G))).app (op ⦋0⦌)
          (rawIso.hom.app (op ⦋0⦌) r))) := by
    intro r
    let F := (overMappingSpaceVertexEquiv (Over.mk (nerveMap (jPoFiber (deltaObj 1))))
      (Over.mk A.p0) (rFst.app (op ⦋0⦌) r)).left
    have hF_over : F ≫ A.p0 = nerveMap (jPoFiber (deltaObj 1)) :=
      (overMappingSpaceVertexEquiv (Over.mk (nerveMap (jPoFiber (deltaObj 1))))
        (Over.mk A.p0) (rFst.app (op ⦋0⦌) r)).w
    rw [A.isEnrichedFiberDiagram_one_iff F hF_over]
    rw [HigherToposTheory.RelativeNerve.isCocartesianEdge_iff_isEquivalenceInTarget A.quasicategory_F0]
    have hbase : (SSet.yonedaEquiv (nerveEdge po1_u0.{u} ≫ F)).base =
        ComposableArrows.mk₁ deltaFace0 := by
      have h1 : (SSet.yonedaEquiv (nerveEdge po1_u0.{u} ≫ F)).base =
          SSet.yonedaEquiv ((nerveEdge po1_u0.{u} ≫ F) ≫ A.p0) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      rw [h1, Category.assoc, hF_over, nerveEdge_comp_nerveMap, jPoFiber_po1_u0]; rfl
    have hobj1 : (SSet.yonedaEquiv (nerveEdge po1_u0.{u} ≫ F)).base.obj 1 = deltaObj 0 :=
      congrArg (fun c : ComposableArrows DeltaOp.{u} 1 ↦ c.obj 1) hbase
    have hedge_eq : fixedTargetArrowEdge G
        ((qFst ≫ snd A.E (fixedTargetArrowFiber (SSet.const G))).app (op ⦋0⦌)
          (rawIso.hom.app (op ⦋0⦌) r)) =
        HigherToposTheory.RelativeNerve.edgeTargetValue (nerveEdge po1_u0.{u} ≫ F) ≫
          A.F0.map (eqToHom hobj1) ≫ A.f0ZeroIso.hom := by
      let rToP0 : R ⟶ RelNerveArrowTo A.F0 deltaFace0 g0Fib :=
        A.fiberOneRawToLeg G₀ hG₀ rfl po1_u0 deltaFace0
          (by change (jPoFiber (deltaObj 1)).map po1_u0 ≫ 𝟙 _ = deltaFace0
              rw [Category.comp_id]; exact jPoFiber_po1_u0)
          ⟨Discrete.mk ⟨⟨1, by decide⟩⟩, rfl⟩
      have hraw_arr0 : rawIso.hom ≫ qFst ≫ snd A.E (fixedTargetArrowFiber (SSet.const G)) =
          rToP0 ≫ (relNerveArrowToIso A.F0 deltaFace0 g0Fib).hom ≫
            pullback.snd _ _ ≫ (fixedTargetArrowFiberIso A.f0ZeroIso g0Fib).hom :=
        A.fiberOneRawIso_hom_arr0 G₀ hG₀
      rw [show (qFst ≫ snd A.E (fixedTargetArrowFiber (SSet.const G))).app (op ⦋0⦌)
          (rawIso.hom.app (op ⦋0⦌) r) =
          (fixedTargetArrowFiberIso A.f0ZeroIso g0Fib).hom.app (op ⦋0⦌)
            (((relNerveArrowToIso A.F0 deltaFace0 g0Fib).hom ≫ pullback.snd _ _).app (op ⦋0⦌)
              (rToP0.app (op ⦋0⦌) r)) from
        congrArg (fun f : R.obj (op ⦋0⦌) ⟶
          (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ A.M)).obj (op ⦋0⦌) ↦ f r)
          (congr_app hraw_arr0 (op ⦋0⦌))]
      have hfIsoEdge := fixedTargetArrowEdge_fixedTargetArrowFiberIso A.f0ZeroIso g0Fib
        (((relNerveArrowToIso A.F0 deltaFace0 g0Fib).hom ≫ pullback.snd _ _).app (op ⦋0⦌)
          (rToP0.app (op ⦋0⦌) r))
      rw [← Category.assoc]
      exact hfIsoEdge.trans (congrArg (· ≫ A.f0ZeroIso.hom) (by
        have hEdge_eq : (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) A.M0).symm
            ((relNerveArrowToEdgeMap A.F0 deltaFace0 g0Fib).app (op ⦋0⦌) (rToP0.app (op ⦋0⦌) r)) =
            nerveEdge po1_u0.{u} ≫ F := by
          apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) A.M0).injective
          rw [Equiv.apply_symm_apply]
          have hcomp := A.fiberOneRawToLeg_comp_edgeMap G₀ hG₀ rfl po1_u0 deltaFace0
            (by change (jPoFiber (deltaObj 1)).map po1_u0 ≫ 𝟙 _ = deltaFace0
                rw [Category.comp_id]; exact jPoFiber_po1_u0)
            ⟨Discrete.mk ⟨⟨1, by decide⟩⟩, rfl⟩
          have h1 := congrArg (fun f : R.obj (op ⦋0⦌) ⟶
            ((ihom (Δ[1] : SSet.{u})).obj A.M0).obj (op ⦋0⦌) ↦ f r) (congr_app hcomp (op ⦋0⦌))
          have hF1 : (pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
              (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1))))).app (op ⦋0⦌)
              (rFst.app (op ⦋0⦌) r) =
              functionSpaceVertexEquiv (nerve (PoFiber (deltaObj 1))) A.M0 F := by
            dsimp only [F]
            exact (HigherAlgebra.Quasicategory.functionSpaceVertexEquiv_symm_mapsOverInclusion
              ⟨rFst.app (op ⦋0⦌) r,
                (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 trivial⟩).symm |> fun h ↦
              (Equiv.symm_apply_eq _).1 h.symm
          exact h1.trans (by
            change ((pre (nerveEdge po1_u0.{u})).app A.M0).app (op ⦋0⦌) _ = _
            rw [hF1, functionSpaceVertexEquiv_pre])
        have hkey := fixedTargetArrowEdge_relNerveArrowToIso_hom A.F0 deltaFace0 g0Fib
          (rToP0.app (op ⦋0⦌) r)
        have hobj1' : (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) A.M0).symm
            ((relNerveArrowToEdgeMap A.F0 deltaFace0 g0Fib).app (op ⦋0⦌)
              (rToP0.app (op ⦋0⦌) r)))).base.obj 1 = deltaObj 0 := by
          rw [hEdge_eq]; exact hobj1
        refine (hkey hobj1').trans ?_
        have htrans : ∀ {e₁ e₂ : (Δ[1] : SSet.{u}) ⟶ A.M0} (heq : e₁ = e₂)
            (h₁ : (SSet.yonedaEquiv e₁).base.obj 1 = deltaObj 0)
            (h₂ : (SSet.yonedaEquiv e₂).base.obj 1 = deltaObj 0),
            HigherToposTheory.RelativeNerve.edgeTargetValue e₁ ≫ A.F0.map (eqToHom h₁) =
              HigherToposTheory.RelativeNerve.edgeTargetValue e₂ ≫ A.F0.map (eqToHom h₂) := by
          rintro _ _ rfl _ _; rfl
        exact htrans hEdge_eq hobj1' hobj1))
    rw [hedge_eq]
    have : (A.F0.obj ((SSet.yonedaEquiv (nerveEdge po1_u0.{u} ≫ F)).base.obj 1)).Quasicategory :=
      A.quasicategory_F0 _
    have : (A.F0.obj (deltaObj 0)).Quasicategory := A.quasicategory_F0 (deltaObj 0)
    let heIso : A.F0.obj ((SSet.yonedaEquiv (nerveEdge po1_u0.{u} ≫ F)).base.obj 1) ≅ A.M :=
      (A.F0.mapIso (eqToIso hobj1)).trans A.f0ZeroIso
    have hEq2 : HigherToposTheory.RelativeNerve.edgeTargetValue (nerveEdge po1_u0.{u} ≫ F) ≫
        A.F0.map (eqToHom hobj1) ≫ A.f0ZeroIso.hom =
        HigherToposTheory.RelativeNerve.edgeTargetValue (nerveEdge po1_u0.{u} ≫ F) ≫ heIso.hom := by
      simp [heIso]
    rw [hEq2, isEquivalenceEdge_comp_iso_iff]
    exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).symm
  -- Now restrict `rawIso` to the subcomplexes `A.EnrichedStringFiber G₀ (deltaObj 1)` and `Qeq`!
  let toQ : A.EnrichedStringFiber G₀ (deltaObj 1) ⟶ Q := inclL ≫ rawIso.hom
  have htoQ_mem : Subcomplex.range (toQ ≫ qFst ≫ snd _ _) ≤ fixedTargetArrowEq G := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun z ↦ ?_
    have hz := prop_of_mapsOverSubcomplex (eFst.app (op ⦋0⦌) z)
    rw [functionSpaceVertexEquiv_symm_mapsOverInclusion] at hz
    have hincl_fst : inclL ≫ rFst = eFst ≫ (A.EnrichedFiberMaps (deltaObj 1)).ι :=
      pullback.lift_fst _ _ _
    have hrz : rFst.app (op ⦋0⦌) (inclL.app (op ⦋0⦌) z) =
        (A.EnrichedFiberMaps (deltaObj 1)).ι.app (op ⦋0⦌) (eFst.app (op ⦋0⦌) z) :=
      ConcreteCategory.congr_hom (congr_app hincl_fst (op ⦋0⦌)) z
    exact (hvertex_iff (inclL.app (op ⦋0⦌) z)).1 (by rw [hrz]; exact hz)
  let homMap : A.EnrichedStringFiber G₀ (deltaObj 1) ⟶ Qeq :=
    pullback.lift (lift (toQ ≫ qFst ≫ fst _ _)
        (Subcomplex.lift (toQ ≫ qFst ≫ snd _ _) htoQ_mem))
      (toQ ≫ qSnd) (by
        dsimp only [actMapWithEquiv]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
          ← Category.assoc (Subcomplex.lift _ _), Subcomplex.lift_ι]
        have h1 : lift (toQ ≫ qFst ≫ fst _ _)
            ((toQ ≫ qFst ≫ snd _ _) ≫ fixedTargetSource (SSet.const G)) =
            toQ ≫ qFst ≫ (A.E ◁ fixedTargetSource (SSet.const G)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [h1, Category.assoc, Category.assoc]
        exact congrArg (toQ ≫ ·) (pullback.condition (f := A.actMapWithArrow G)
          (g := fixedTargetSource (SSet.const G))))
  let toR : Qeq ⟶ R := inclR ≫ rawIso.inv
  have htoR_mem : Subcomplex.range (toR ≫ rFst) ≤ A.EnrichedFiberMaps (deltaObj 1) := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun z ↦ ?_
    have hqeq : rawIso.hom.app (op ⦋0⦌) (toR.app (op ⦋0⦌) z) = inclR.app (op ⦋0⦌) z :=
      ConcreteCategory.congr_hom (congr_app
        (show toR ≫ rawIso.hom = inclR by
          dsimp only [toR]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]) (op ⦋0⦌)) z
    apply (hvertex_iff (toR.app (op ⦋0⦌) z)).2
    rw [hqeq]
    have h3 : inclR ≫ qFst ≫ snd A.E (fixedTargetArrowFiber (SSet.const G)) =
        qeqFst ≫ snd A.E (fixedTargetArrowEq G : SSet.{u}) ≫ (fixedTargetArrowEq G).ι := by
      dsimp only [inclR, qFst, qeqFst]
      rw [← Category.assoc, pullback.lift_fst, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_snd]
    have h2 : (qFst ≫ snd A.E (fixedTargetArrowFiber (SSet.const G))).app (op ⦋0⦌)
          (inclR.app (op ⦋0⦌) z) =
        (fixedTargetArrowEq G).ι.app (op ⦋0⦌)
          ((qeqFst ≫ snd A.E (fixedTargetArrowEq G : SSet.{u})).app (op ⦋0⦌) z) :=
      ConcreteCategory.congr_hom (congr_app h3 (op ⦋0⦌)) z
    rw [h2]
    exact (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1
      ((qeqFst ≫ snd A.E (fixedTargetArrowEq G : SSet.{u})).app (op ⦋0⦌) z).2
  let invMap : Qeq ⟶ A.EnrichedStringFiber G₀ (deltaObj 1) :=
    pullback.lift (Subcomplex.lift (toR ≫ rFst) htoR_mem)
      (stdSimplex.isTerminalObj₀.from Qeq) (by
        have hmi : mapsOverInclusion (nerveMap (jPoFiber (deltaObj 1))) A.p0
            (A.IsEnrichedFiberDiagram (deltaObj 1)) =
            (A.EnrichedFiberMaps (deltaObj 1)).ι ≫
              pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
                (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) := rfl
        rw [hmi, ← Category.assoc, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
          Category.assoc, pullback.condition]
        exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hL : invMap ≫ inclL = toR := by
    apply pullback.hom_ext
    · change invMap ≫ inclL ≫ rFst = toR ≫ rFst
      rw [show inclL ≫ rFst = eFst ≫ (A.EnrichedFiberMaps (deltaObj 1)).ι from
        pullback.lift_fst _ _ _, ← Category.assoc,
        show invMap ≫ eFst = Subcomplex.lift (toR ≫ rFst) htoR_mem from pullback.lift_fst _ _ _,
        Subcomplex.lift_ι]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hR : homMap ≫ inclR = toQ := by
    apply pullback.hom_ext
    · change homMap ≫ inclR ≫ qFst = toQ ≫ qFst
      rw [show inclR ≫ qFst = qeqFst ≫ (A.E ◁ (fixedTargetArrowEq G).ι) from
        pullback.lift_fst _ _ _, ← Category.assoc,
        show homMap ≫ qeqFst = lift (toQ ≫ qFst ≫ fst _ _)
          (Subcomplex.lift (toQ ≫ qFst ≫ snd _ _) htoQ_mem) from pullback.lift_fst _ _ _]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          ← Category.assoc, CartesianMonoidalCategory.lift_snd, Subcomplex.lift_ι]
    · change homMap ≫ inclR ≫ qSnd = toQ ≫ qSnd
      rw [show inclR ≫ qSnd = pullback.snd _ _ ≫ 𝟙 _ from pullback.lift_snd _ _ _,
        Category.comp_id, pullback.lift_snd]
  refine { hom := homMap, inv := invMap, hom_inv_id := ?_, inv_hom_id := ?_ }
  · rw [← cancel_mono inclL, Category.id_comp, Category.assoc, hL,
      show homMap ≫ toR = (homMap ≫ inclR) ≫ rawIso.inv from (Category.assoc _ _ _).symm,
      hR, show toQ ≫ rawIso.inv = inclL by dsimp only [toQ]; rw [Category.assoc, Iso.hom_inv_id,
        Category.comp_id]]
  · rw [← cancel_mono inclR, Category.id_comp, Category.assoc, hR,
      show invMap ≫ toQ = (invMap ≫ inclL) ≫ rawIso.hom from (Category.assoc _ _ _).symm,
      hL, show toR ≫ rawIso.hom = inclR by dsimp only [toR]; rw [Category.assoc, Iso.inv_hom_id,
        Category.comp_id]]

end SimplicialMonoidAction

end

end HigherAlgebra.BarrBeck
