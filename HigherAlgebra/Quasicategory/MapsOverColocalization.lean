module

public import HigherAlgebra.Quasicategory.ColocalizingEdge
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherAlgebra.Quasicategory.FiberEquivalences
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.SectionsOverFinitePosets

/-!
# Colocalizations of ∞-categories of maps over a base

Let `p : X ⟶ S` be an inner fibration of ∞-categories, let `ι : D ⟶ X` be the inclusion of a full
subcategory, and let `L : X ⟶ D` be a functor over `S` with a natural transformation
`α : L ≫ ι ⟶ 𝟙` over `S` whose components are colocalizing for `D`. Let `a : K ⟶ S` be a map. We
show that composition with `L` is a right adjoint of the inclusion of the maps `K ⟶ D` over `S` into
the maps `K ⟶ X` over `S`. More generally, this holds for the full subcategories of maps with
properties `Q'` and `Q` that are compatible with `ι` and `L`.

An edge of the ∞-category of maps over `S` is invertible if and only if its components at the
vertices of `K` are (`isIso_homMk_mapsOverSubcomplex`). The components of the transformation `ε`
induced by `α` are components of `α`. So the conditions on `ε` that characterize a colocalization
hold because they hold for `α`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory (IsQuasicategoryLeftAdjoint comp_evalAtVertex evalAtVertex fullSubcategory
  ihom_map_comp_evalAtVertex mem_fullSubcategory_obj_zero)
open HigherToposTheory.SimplicialMap (IsFullyFaithful
  isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse functionSpaceDiagramPoint
  isIso_toKanHomotopyCategory_map_iff_of_kan rightMappingSpace rightMappingSpaceMap
  rightMappingSpacePostcompose toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {K X S : SSet.{u}} {a : K ⟶ S} {p : X ⟶ S} {Q : (K ⟶ X) → Prop}

/-! ### Values at a vertex -/

/-- The value at a vertex `v` of `K` of the maps `K ⟶ X` over `S`. -/
noncomputable abbrev mapsOverEvaluation (a : K ⟶ S) (p : X ⟶ S) (Q : (K ⟶ X) → Prop) (v : K _⦋0⦌) :
    (mapsOverSubcomplex a p Q : SSet.{u}) ⟶ X :=
  mapsOverInclusion a p Q ≫ evalAtVertex v X

/-- The value at a vertex `v` of `K` of a map over `S` lies in the fiber over the image of `v`. -/
theorem exists_comp_fst_eq_mapsOverEvaluation {v : K _⦋0⦌} {T : S _⦋0⦌}
    (hv : a.app (op ⦋0⦌) v = T) :
    ∃ θ : (mapsOverSubcomplex a p Q : SSet.{u}) ⟶
        pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S),
      θ ≫ pullback.fst p (SSet.const T) = mapsOverEvaluation a p Q v := by
  refine ⟨pullback.lift (mapsOverEvaluation a p Q v) (stdSimplex.isTerminalObj₀.from _) ?_,
    pullback.lift_fst _ _ _⟩
  rw [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc, mapsOverInclusion_comp_map,
    Category.assoc, HigherToposTheory.functionSpaceDiagramPoint_comp_evalAtVertex, SSet.const_comp,
    hv]

private theorem const_app_zero {T Y : SSet.{u}} (y : Y _⦋0⦌) (t : T _⦋0⦌) :
    (SSet.const y : T ⟶ Y).app (op ⦋0⦌) t = y := by simp [SSet.const]

/-- The values of a family of maps `K ⟶ Y`. -/
private theorem uncurry_app_zero {T Y : SSet.{u}} (G : T ⟶ (ihom K).obj Y) (v : K _⦋0⦌)
    (t : T _⦋0⦌) : (uncurry G).app (op ⦋0⦌) (v, t) = (G ≫ evalAtVertex v Y).app (op ⦋0⦌) t := by
  rw [comp_evalAtVertex]
  exact congrArg ((uncurry G).app (op ⦋0⦌)) (Prod.ext (const_app_zero v t).symm rfl)

/-- An edge between maps over `S` is invertible if its components are. -/
theorem isIso_homMk_mapsOverSubcomplex [X.Quasicategory] [S.Quasicategory] [InnerFibration p]
    [(mapsOverSubcomplex a p Q : SSet.{u}).Quasicategory]
    {x y : (mapsOverSubcomplex a p Q : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (h : ∀ v, IsIso (homMk (e.map (mapsOverEvaluation a p Q v)))) : IsIso (homMk e) := by
  have : ((ihom K).obj X).Quasicategory := HigherToposTheory.functorSimplicialSet_quasicategory K X
  have : ((ihom K).obj S).Quasicategory := HigherToposTheory.functorSimplicialSet_quasicategory K S
  have : InnerFibration (Over.mk p).hom := ‹InnerFibration p›
  have qF : (HigherToposTheory.overMappingSpace (Over.mk a) (Over.mk p)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have : (pullback ((ihom K).map p) (functionSpaceDiagramPoint a)).Quasicategory := qF
  have : IsIso (homMk ((e.map (mapsOverSubcomplex a p Q).ι).map
      (pullback.fst ((ihom K).map p) (functionSpaceDiagramPoint a)))) :=
    (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 h
  have h₁ : IsIso (homMk (e.map (mapsOverSubcomplex a p Q).ι)) :=
    isIso_homMk_of_isPullback_point (IsPullback.of_hasPullback ((ihom K).map p)
      (functionSpaceDiagramPoint a)) _
  let R : ObjectProperty
      (HigherToposTheory.overMappingSpace (Over.mk a) (Over.mk p)).HomotopyCategory := fun F ↦
    Q (HigherToposTheory.overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p)
      (HomotopyCategory.objEquiv F)).left
  obtain ⟨hι⟩ := (HigherToposTheory.isFullyFaithful_fullSubcategory_ι R).ordinary
  have : IsIso ((mapHomotopyCategory (fullSubcategory _ R).ι).map (homMk e)) := h₁
  exact hι.isIso_of_isIso_map (homMk e)

/-! ### The inclusion of the maps to a full subcategory -/

section Inclusion

variable {D : ObjectProperty X.HomotopyCategory}
  {Q' : (K ⟶ (fullSubcategory X D : SSet.{u})) → Prop}
  {i : (mapsOverSubcomplex a ((fullSubcategory X D).ι ≫ p) Q' : SSet.{u}) ⟶
    (mapsOverSubcomplex a p Q : SSet.{u})}

/-- The values of a map in the image of `i` are in the full subcategory. -/
theorem prop_mapsOverEvaluation_app
    (hi : i ≫ mapsOverInclusion a p Q =
      mapsOverInclusion _ _ _ ≫ (ihom K).map (fullSubcategory X D).ι)
    (v : K _⦋0⦌) (B : (mapsOverSubcomplex a ((fullSubcategory X D).ι ≫ p) Q' : SSet.{u}) _⦋0⦌) :
    D (HomotopyCategory.mk ((mapsOverEvaluation a p Q v).app (op ⦋0⦌) (i.app (op ⦋0⦌) B))) := by
  have h : i ≫ mapsOverEvaluation a p Q v =
      mapsOverEvaluation a _ Q' v ≫ (fullSubcategory X D).ι := by
    rw [← Category.assoc, hi, Category.assoc, Category.assoc, ihom_map_comp_evalAtVertex]
  exact (congrArg (fun x ↦ D (HomotopyCategory.mk x))
    (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) B)).mpr (prop_fullSubcategory _)

/-- The inclusion of the maps to a full subcategory is a monomorphism. -/
theorem mono_of_comp_mapsOverInclusion
    (hi : i ≫ mapsOverInclusion a p Q =
      mapsOverInclusion _ _ _ ≫ (ihom K).map (fullSubcategory X D).ι) : Mono i := by
  have : Mono (i ≫ mapsOverInclusion a p Q) := by rw [hi]; infer_instance
  exact mono_of_mono i (mapsOverInclusion a p Q)

/-- A family of maps `K ⟶ X` over `S` with values in the full subcategory factors through `i`. -/
private theorem exists_comp_eq
    (hQ : ∀ F : K ⟶ (fullSubcategory X D : SSet.{u}), Q (F ≫ (fullSubcategory X D).ι) → Q' F)
    (hi : i ≫ mapsOverInclusion a p Q =
      mapsOverInclusion _ _ _ ≫ (ihom K).map (fullSubcategory X D).ι)
    {T : SSet.{u}} (g : T ⟶ (mapsOverSubcomplex a p Q : SSet.{u}))
    (hg : ∀ (t : T _⦋0⦌) (v : K _⦋0⦌), D (HomotopyCategory.mk
      ((mapsOverEvaluation a p Q v).app (op ⦋0⦌) (g.app (op ⦋0⦌) t)))) : ∃ g', g' ≫ i = g := by
  let u := uncurry (g ≫ mapsOverInclusion a p Q)
  let u' : K ⊗ T ⟶ (fullSubcategory X D : SSet.{u}) :=
    Subcomplex.lift u (HigherToposTheory.range_le_fullSubcategory_of_vertices _ u fun ⟨v, t⟩ ↦
      (congrArg (fun x ↦ D (HomotopyCategory.mk x))
        (uncurry_app_zero (g ≫ mapsOverInclusion a p Q) v t)).mpr (hg t v))
  have hu : u' ≫ (fullSubcategory X D).ι = u := Subcomplex.lift_ι _ _
  have hG : curry u' ≫ (ihom K).map (fullSubcategory X D).ι = g ≫ mapsOverInclusion a p Q := by
    rw [← curry_natural_right, hu, curry_uncurry]
  obtain ⟨g', hg'⟩ := exists_comp_mapsOverInclusion (a := a) (p := (fullSubcategory X D).ι ≫ p)
    (Q := Q') (curry u') (by
      rw [Functor.map_comp, ← Category.assoc, hG, Category.assoc, mapsOverInclusion_comp_map,
        ← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)) fun t ↦ hQ _ (by
      obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv K _).surjective ((curry u').app (op ⦋0⦌) t)
      rw [← hF, Equiv.symm_apply_apply]
      refine (congrArg Q ((Equiv.symm_apply_eq _).2 ?_)).mp
        (prop_of_mapsOverSubcomplex (g.app (op ⦋0⦌) t))
      refine (ConcreteCategory.congr_hom (congr_app hG (op ⦋0⦌)) t).symm.trans ?_
      exact (congrArg (((ihom K).map (fullSubcategory X D).ι).app (op ⦋0⦌)) hF.symm).trans
        (functionSpaceVertexEquiv_post F (fullSubcategory X D).ι))
  refine ⟨g', ?_⟩
  rw [← cancel_mono (mapsOverInclusion a p Q), Category.assoc, hi, ← Category.assoc, hg', hG]

local instance {Y : SSet.{u}} [Y.Quasicategory] (x y : Y _⦋0⦌) :
    (rightMappingSpace x y).KanComplex :=
  LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y

/-- The inclusion of the maps to a full subcategory is fully faithful. -/
theorem isFullyFaithful_of_comp_mapsOverInclusion [InnerFibration p]
    (hQ : ∀ F : K ⟶ (fullSubcategory X D : SSet.{u}), Q (F ≫ (fullSubcategory X D).ι) → Q' F)
    (hi : i ≫ mapsOverInclusion a p Q =
      mapsOverInclusion _ _ _ ≫ (ihom K).map (fullSubcategory X D).ι) : IsFullyFaithful i := by
  have := quasicategory_mapsOverSubcomplex a p Q
  have : InnerFibration ((fullSubcategory X D).ι ≫ p) := innerFibration_fullSubcategory_ι_comp
  have := quasicategory_mapsOverSubcomplex a ((fullSubcategory X D).ι ≫ p) Q'
  -- The map `i` is an isomorphism to the full subcategory of the maps with values in `D`.
  let R : ObjectProperty (mapsOverSubcomplex a p Q : SSet.{u}).HomotopyCategory := fun c ↦
    ∀ v : K _⦋0⦌, D (HomotopyCategory.mk
      ((mapsOverEvaluation a p Q v).app (op ⦋0⦌) (HomotopyCategory.objEquiv c)))
  let e : (mapsOverSubcomplex a ((fullSubcategory X D).ι ≫ p) Q' : SSet.{u}) ⟶
      (fullSubcategory _ R : SSet.{u}) :=
    Subcomplex.lift i (HigherToposTheory.range_le_fullSubcategory_of_vertices _ i fun B v ↦
      prop_mapsOverEvaluation_app hi v B)
  have he : e ≫ (fullSubcategory _ R).ι = i := Subcomplex.lift_ι _ _
  obtain ⟨g, hg⟩ := exists_comp_eq hQ hi (fullSubcategory _ R).ι fun t v ↦ prop_fullSubcategory t v
  have := mono_of_comp_mapsOverInclusion hi
  have : IsIso e := ⟨g, by rw [← cancel_mono i, Category.assoc, hg, he, Category.id_comp], by
    rw [← cancel_mono (fullSubcategory _ R).ι, Category.assoc, he, hg, Category.id_comp]⟩
  have hι := HigherToposTheory.isFullyFaithful_fullSubcategory_ι R
  rw [← he, isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
  have h₁ := (isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap e).1
    (isFullyFaithful_of_isIso e)
  have h₂ := (isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1 hι
  intro x y
  have k₁ := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (h₁ x y)
  have k₂ := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (h₂ (e.app (op ⦋0⦌) x) (e.app (op ⦋0⦌) y))
  refine (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 ?_
  have h := LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp e
    (fullSubcategory _ R).ι x y
  exact (congrArg (fun k ↦ IsIso (toKanHomotopyCategory.map k)) h).mpr
    ((congrArg IsIso (toKanHomotopyCategory.map_comp _ _)).mpr inferInstance)

end Inclusion

/-! ### The induced transformation -/

section Transformation

variable {l : X ⟶ X} {m : (mapsOverSubcomplex a p Q : SSet.{u}) ⟶ mapsOverSubcomplex a p Q}

private theorem ι_comp_curry {Z Y : SSet.{u}} (j : Fin 2) (g : Z ⟶ (ihom K).obj X)
    (h : X ⊗ Δ[1] ⟶ Y) :
    lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      curry ((α_ K Z Δ[1]).inv ≫ uncurry g ▷ Δ[1] ≫ h) =
        g ≫ (ihom K).map (lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ h) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right, ← Category.assoc,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ h) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.lift_fst, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc]
    refine (congrArg (· ≫ uncurry g) ?_).trans (Category.id_comp _)
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp [SSet.comp_const]

private theorem curry_comp_map {Z Y : SSet.{u}} (g : Z ⟶ (ihom K).obj X) (h : X ⊗ Δ[1] ⟶ X)
    (p : X ⟶ Y) (w : h ≫ p = fst _ _ ≫ p) :
    curry ((α_ K Z Δ[1]).inv ≫ uncurry g ▷ Δ[1] ≫ h) ≫ (ihom K).map p =
      fst _ _ ≫ g ≫ (ihom K).map p := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, Category.assoc, Category.assoc, w,
    uncurry_natural_left, uncurry_natural_right, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  have : (α_ K Z Δ[1]).inv ≫ fst _ _ = K ◁ fst Z Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← this, Category.assoc]

private theorem eq_ι_app {Z : SSet.{u}} (t : (Z ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    t = (ι₀ : Z ⟶ Z ⊗ Δ[1]).app (op ⦋0⦌) t.1 ∨ t = (ι₁ : Z ⟶ Z ⊗ Δ[1]).app (op ⦋0⦌) t.1 := by
  obtain ⟨A, k⟩ := t
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  fin_cases k
  · exact .inl (Prod.ext rfl (stdSimplex.obj₀Equiv.injective rfl))
  · exact .inr (Prod.ext rfl (stdSimplex.obj₀Equiv.injective rfl))

private theorem exists_cylinder
    (hm : m ≫ mapsOverInclusion a p Q = mapsOverInclusion a p Q ≫ (ihom K).map l)
    (α : SSet.Homotopy l (𝟙 X)) (hα : α.h ≫ p = fst _ _ ≫ p) :
    ∃ E : (mapsOverSubcomplex a p Q : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj X,
      ι₀ ≫ E = m ≫ mapsOverInclusion a p Q ∧ ι₁ ≫ E = mapsOverInclusion a p Q ∧
        E ≫ (ihom K).map p =
          stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a ∧
        uncurry E = (α_ K _ Δ[1]).inv ≫ uncurry (mapsOverInclusion a p Q) ▷ Δ[1] ≫ α.h := by
  refine ⟨curry ((α_ K _ Δ[1]).inv ≫ uncurry (mapsOverInclusion a p Q) ▷ Δ[1] ≫ α.h),
    ?_, ?_, ?_, uncurry_curry _⟩
  · exact (ι_comp_curry 0 _ α.h).trans ((congrArg (_ ≫ (ihom K).map ·) α.h₀).trans hm.symm)
  · refine (ι_comp_curry 1 _ α.h).trans ((congrArg (_ ≫ (ihom K).map ·) α.h₁).trans ?_)
    exact (congrArg (mapsOverInclusion a p Q ≫ ·) ((ihom K).map_id X)).trans (Category.comp_id _)
  · refine (curry_comp_map _ α.h p hα).trans ?_
    rw [mapsOverInclusion_comp_map, ← Category.assoc]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem prop_app {Z T : SSet.{u}} {E : T ⟶ (ihom K).obj X} {j : Z ⟶ T}
    {k : Z ⟶ (mapsOverSubcomplex a p Q : SSet.{u})} (h : j ≫ E = k ≫ mapsOverInclusion a p Q)
    {A : Z _⦋0⦌} {t : T _⦋0⦌} (ht : t = j.app (op ⦋0⦌) A) :
    Q ((functionSpaceVertexEquiv K X).symm (E.app (op ⦋0⦌) t)) := by
  have hA : E.app (op ⦋0⦌) t = (mapsOverInclusion a p Q).app (op ⦋0⦌) (k.app (op ⦋0⦌) A) :=
    (congrArg (E.app (op ⦋0⦌)) ht).trans (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) A)
  rw [hA]
  exact prop_of_mapsOverSubcomplex (k.app (op ⦋0⦌) A)

/-- Let `α` be a natural transformation over `S` from a functor `l : X ⟶ X` to the identity, and let
`m` be the functor on maps over `S` given by composition with `l`. Then `α` induces a natural
transformation from `m` to the identity. -/
theorem exists_homotopy_mapsOverSubcomplex
    (hm : m ≫ mapsOverInclusion a p Q = mapsOverInclusion a p Q ≫ (ihom K).map l)
    (α : SSet.Homotopy l (𝟙 X)) (hα : α.h ≫ p = fst _ _ ≫ p) :
    ∃ ε : SSet.Homotopy m (𝟙 (mapsOverSubcomplex a p Q : SSet.{u})),
      uncurry (ε.h ≫ mapsOverInclusion a p Q) =
        (α_ K _ Δ[1]).inv ≫ uncurry (mapsOverInclusion a p Q) ▷ Δ[1] ≫ α.h := by
  obtain ⟨E, h₀, h₁, hE, hEu⟩ := exists_cylinder hm α hα
  obtain ⟨H, hH⟩ := exists_comp_mapsOverInclusion (Q := Q) E hE fun t ↦
    (eq_ι_app t).elim (prop_app h₀) (prop_app (h₁.trans (Category.id_comp _).symm))
  refine ⟨homotopyOfCylinder H ?_ ?_, ?_⟩
  · rw [← cancel_mono (mapsOverInclusion a p Q), Category.assoc, hH, h₀]
  · rw [← cancel_mono (mapsOverInclusion a p Q), Category.assoc, hH, h₁, Category.id_comp]
  · exact (congrArg uncurry hH).trans hEu

end Transformation

/-! ### The colocalization -/

section Colocalization

private theorem isIso_homMk_of_edge_eq {Y : SSet.{u}} {x y x' y' : Y _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y'} (h : e.edge = e'.edge) (he : IsIso (homMk e)) : IsIso (homMk e') := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg (Y.δ 1) h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg (Y.δ 0) h).trans e'.tgt_eq)
  rwa [← Edge.ext h]

/-- The component at `A` of the transformation induced by `α` has at a vertex `v` of `K` the value
`α (A v)`. -/
theorem homEdge_map_mapsOverEvaluation {l : X ⟶ X}
    {m : (mapsOverSubcomplex a p Q : SSet.{u}) ⟶ mapsOverSubcomplex a p Q}
    {α : SSet.Homotopy l (𝟙 X)} {ε : SSet.Homotopy m (𝟙 (mapsOverSubcomplex a p Q : SSet.{u}))}
    (hε : uncurry (ε.h ≫ mapsOverInclusion a p Q) =
      (α_ K _ Δ[1]).inv ≫ uncurry (mapsOverInclusion a p Q) ▷ Δ[1] ≫ α.h)
    (A : (mapsOverSubcomplex a p Q : SSet.{u}) _⦋0⦌) (v : K _⦋0⦌) :
    ((homEdge ε A).map (mapsOverEvaluation a p Q v)).edge =
      (homEdge α ((mapsOverEvaluation a p Q v).app (op ⦋0⦌) A)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, homEdge_yoneda, Category.assoc,
    ← Category.assoc ε.h, comp_evalAtVertex, hε]
  simp only [← Category.assoc]
  refine congrArg (· ≫ α.h) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.lift_fst]
    let z : (K ⊗ (mapsOverSubcomplex a p Q : SSet.{u}) : SSet.{u}) _⦋0⦌ := (v, A)
    have h : lift (SSet.const A) (𝟙 (Δ[1] : SSet.{u})) ≫ lift (SSet.const v) (𝟙 _) ≫
        (α_ K _ Δ[1]).inv ≫ fst _ _ = SSet.const z := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_fst,
          CartesianMonoidalCategory.lift_fst, SSet.comp_const]
        exact (SSet.const_comp z (fst _ _)).symm
      · simp only [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_snd,
          CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
          CartesianMonoidalCategory.lift_fst]
        exact (SSet.const_comp z (snd _ _)).symm
    simp only [← Category.assoc] at h ⊢
    rw [h]
    exact (SSet.const_comp z _).trans (congrArg SSet.const (uncurry_app_zero _ v A))
  · simp

variable [X.Quasicategory] [S.Quasicategory] [InnerFibration p]
  [(mapsOverSubcomplex a p Q : SSet.{u}).Quasicategory] {D : ObjectProperty X.HomotopyCategory}
  {Q' : (K ⟶ (fullSubcategory X D : SSet.{u})) → Prop} {L : X ⟶ (fullSubcategory X D : SSet.{u})}
  {α : SSet.Homotopy (L ≫ (fullSubcategory X D).ι) (𝟙 X)}
  {i : (mapsOverSubcomplex a ((fullSubcategory X D).ι ≫ p) Q' : SSet.{u}) ⟶
    (mapsOverSubcomplex a p Q : SSet.{u})}
  {f : (mapsOverSubcomplex a p Q : SSet.{u}) ⟶
    (mapsOverSubcomplex a ((fullSubcategory X D).ι ≫ p) Q' : SSet.{u})}
  {ε : SSet.Homotopy (f ≫ i) (𝟙 (mapsOverSubcomplex a p Q : SSet.{u}))}

/-- If the components of `α` are colocalizing, then composition with a component of the induced
transformation `ε` is a homotopy equivalence on mapping spaces from maps to the full
subcategory. -/
theorem hasSimplicialHomotopyInverse_postcompose_mapsOver
    (hi : i ≫ mapsOverInclusion a p Q =
      mapsOverInclusion _ _ _ ≫ (ihom K).map (fullSubcategory X D).ι)
    (hf : f ≫ mapsOverInclusion _ _ _ = mapsOverInclusion a p Q ≫ (ihom K).map L)
    (hα : ∀ x, IsColocalizing D (homEdge α x))
    (hε : uncurry (ε.h ≫ mapsOverInclusion a p Q) =
      (α_ K _ Δ[1]).inv ≫ uncurry (mapsOverInclusion a p Q) ▷ Δ[1] ≫ α.h)
    (B : (mapsOverSubcomplex a ((fullSubcategory X D).ι ≫ p) Q' : SSet.{u}) _⦋0⦌)
    (A : (mapsOverSubcomplex a p Q : SSet.{u}) _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (rightMappingSpacePostcompose (i.app (op ⦋0⦌) B) (homEdge ε A)) := by
  have hαD (x : X _⦋0⦌) (hx : D (HomotopyCategory.mk x)) : IsIso (homMk (homEdge α x)) := by
    have : IsIso (homMk (Edge.id x)) := by rw [HomotopyCategory.homMk_id]; infer_instance
    obtain ⟨g, hg, hg'⟩ := (hα x).exists_isIso
      (isColocalizing_of_isIso_homMk (P := D) (Edge.id x)) (prop_fullSubcategory (L.app _ x)) hx
    exact hg' ▸ IsIso.comp_isIso
  -- The components at the maps to the full subcategory are invertible.
  have key (B) : IsIso (homMk (homEdge ε (i.app (op ⦋0⦌) B))) :=
    isIso_homMk_mapsOverSubcomplex _ fun v ↦
      isIso_homMk_of_edge_eq (homEdge_map_mapsOverEvaluation hε (i.app (op ⦋0⦌) B) v).symm
        (hαD _ (prop_mapsOverEvaluation_app hi v B))
  refine isColocalizing_homEdge_of_isIso ε (fun A ↦ ?_) (fun A ↦ key (f.app (op ⦋0⦌) A)) A _ ?_
  · refine isIso_homMk_mapsOverSubcomplex _ fun v ↦ ?_
    have w : (f ≫ i) ≫ mapsOverEvaluation a p Q v =
        mapsOverEvaluation a p Q v ≫ L ≫ (fullSubcategory X D).ι := by
      have h : (f ≫ i) ≫ mapsOverInclusion a p Q =
          mapsOverInclusion a p Q ≫ (ihom K).map (L ≫ (fullSubcategory X D).ι) := by
        rw [Category.assoc, hi, ← Category.assoc, hf, Category.assoc, ← Functor.map_comp]
      rw [← Category.assoc, h, Category.assoc, ihom_map_comp_evalAtVertex, Category.assoc]
    refine isIso_homMk_of_edge_eq ?_ (isIso_homMk_homEdge_of_isColocalizing α hα
      ((mapsOverEvaluation a p Q v).app (op ⦋0⦌) A)).1
    refine (congrArg ((L ≫ (fullSubcategory X D).ι).app (op ⦋1⦌))
      (homEdge_map_mapsOverEvaluation hε A v)).symm.trans ?_
    exact (ConcreteCategory.congr_hom (congr_app w (op ⦋1⦌)) (homEdge ε A).edge).symm
  · have := key B
    let e : HomotopyCategory.mk ((f ≫ i).app (op ⦋0⦌) (i.app (op ⦋0⦌) B)) ≅
      HomotopyCategory.mk (i.app (op ⦋0⦌) B) := asIso (homMk (homEdge ε (i.app (op ⦋0⦌) B)))
    exact ⟨HomotopyCategory.mk (i.app (op ⦋0⦌) B), ⟨e⟩⟩

end Colocalization

end HigherAlgebra.Quasicategory
