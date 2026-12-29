module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Limits.ColimitCones
import HigherAlgebra.Limits.SpanExtensions
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter6.Hypercoverings
import HigherToposTheory.Chapter6.RightKanExtensionLocality
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.InnerFibrationEdgeRepresentative
import LeanFormalizations.Quasicategories.InternalHomPushout
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PresheafProductTopoi
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Maps out of a pushout square

Let `σ` and `τ` be two squares in a quasicategory. Suppose that `σ` is a pushout square and that the
values of `τ` at 10 and 01 are final. Then a map of squares from `σ` to `τ` is determined in the
homotopy category by its value at 00, and every value at 00 occurs. The square `σ` is a left Kan
extension of its span, and the span of `τ` is a right Kan extension of its vertex 00.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open HigherToposTheory hiding rightMappingSpaceMap
open CartesianMonoidalCategory (lift lift_snd)
open HigherToposTheory.PointwiseKanExtension
open HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsFinal HasSimplicialHomotopyInverse
  rightMappingSpaceMap exists_edge_of_homotopyCategory_hom
  quasicategory_simplicialJoin arrowEndpoint arrowEndpoints quasicategoryIsofibrations_pre_of_mono
  innerFibration_arrowEndpoints exists_edge_representative_of_innerFibration)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open HigherToposTheory.CompactGlobalSectionsMate
open HigherToposTheory.LocalMorphismClasses (horn20_base_edges)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {A B C D : SSet.{u}}

/-- `F` is an equivalence on the mapping space from `x` to `y`. -/
private abbrev EquivalenceOnMaps (F : C ⟶ D) (x y : C _⦋0⦌) : Prop :=
  HasSimplicialHomotopyInverse (rightMappingSpaceMap F x y)

/-- The initial vertex of the span. -/
private def spanPoint : (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
  SSet.horn₂₀.ι₀₁.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)

private def pointProperty : ObjectProperty (Λ[2, 0] : SSet.{u}).HomotopyCategory := fun x =>
  SSet.HomotopyCategory.objEquiv x = spanPoint

private noncomputable def pointInclusion :
    (Δ[0] : SSet.{u}) ⟶ (HigherToposTheory.fullSubcategory _ pointProperty : SSet.{u}) :=
  SSet.Subcomplex.lift (SSet.const spanPoint)
    (range_le_fullSubcategory_of_vertices _ _ fun _ => rfl)

private instance : IsIso pointInclusion.{u} := by
  refine ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
  rw [← cancel_mono (HigherToposTheory.fullSubcategory _ _).ι]
  ext n x
  refine Subtype.ext (SSet.stdSimplex.ext _ _ fun j => ?_)
  have h := (mem_fullSubcategory_obj _ _).1 x.2 (SimplexCategory.const ⦋0⦌ n.unop j)
  exact (congrArg (fun z : (Λ[2, 0] : SSet.{u}) _⦋0⦌ => SSet.stdSimplex.obj₀Equiv z.1) h).symm

/-- The inclusion of the span into the square. -/
private noncomputable def spanInclusion : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ horn20RightConeIsoSquare.hom

private theorem ι₀₁_spanInclusion (i : Fin 2) :
    spanInclusion.app _ (SSet.horn₂₀.ι₀₁.{u}.app _ (SSet.stdSimplex.obj₀Equiv.symm i)) =
      squareShapeVertex i 0 := by
  have h : SSet.horn₂₀.ι₀₁ ≫ spanInclusion = LocalMorphismClasses.squareHorizontal 0 :=
    horn20_base_edges.{u}.1
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, h]
  rfl

private theorem ι₀₂_spanInclusion (i : Fin 2) :
    spanInclusion.app _ (SSet.horn₂₀.ι₀₂.{u}.app _ (SSet.stdSimplex.obj₀Equiv.symm i)) =
      squareShapeVertex 0 i := by
  have h : SSet.horn₂₀.ι₀₂ ≫ spanInclusion = LocalMorphismClasses.squareVertical 0 :=
    horn20_base_edges.{u}.2
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, h]
  rfl

private theorem spanInclusion_cases (x : (Λ[2, 0] : SSet.{u}) _⦋0⦌) :
    (x = spanPoint ∧ spanInclusion.app _ x = squareShapeVertex 0 0) ∨
      spanInclusion.app _ x = squareShapeVertex 1 0 ∨
        spanInclusion.app _ x = squareShapeVertex 0 1 := by
  have hx (y : (Λ[2, 0] : SSet.{u}) _⦋0⦌)
      (h : SSet.stdSimplex.obj₀Equiv x.val = SSet.stdSimplex.obj₀Equiv y.val) : x = y :=
    Subtype.ext (SSet.stdSimplex.obj₀Equiv.injective h)
  generalize hi : SSet.stdSimplex.obj₀Equiv x.val = i at hx
  fin_cases i
  · obtain rfl := hx spanPoint rfl
    exact .inl ⟨rfl, ι₀₁_spanInclusion 0⟩
  · obtain rfl := hx (SSet.horn₂₀.ι₀₁.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) rfl
    exact .inr (.inl (ι₀₁_spanInclusion 1))
  · obtain rfl := hx (SSet.horn₂₀.ι₀₂.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) rfl
    exact .inr (.inr (ι₀₂_spanInclusion 1))

variable [C.Quasicategory]

private theorem equivalence_span (F G : (Λ[2, 0] : SSet.{u}) ⟶ C)
    (hG : ∀ x, x ≠ spanPoint → IsFinal C (G.app (op ⦋0⦌) x)) :
    EquivalenceOnMaps (evalAtVertex spanPoint C) (SSet.functionSpaceVertexEquiv _ C F)
      (SSet.functionSpaceVertexEquiv _ C G) := by
  let := Span.quasicategory_span.{u}
  have (K : SSet.{u}) := quasicategory_ihom K C
  have h := hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_geometric
    (GroupoidResolution.geometric_rightMappingSpace_pre_of_pointwiseRightKan pointProperty F G
      (isPointwiseRightKan_of_isFinal _ G (fun {x y} e hy => ?_) hG))
  · let v : (HigherToposTheory.fullSubcategory _ pointProperty.{u} : SSet.{u}) _⦋0⦌ :=
      pointInclusion.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)
    have hv : IsIso (evalAtVertex v C) := by
      have := PresheafProductTopoi.isIso_evalAtVertex_of_hom_ext (C := C)
        (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)
        fun f g => SSet.stdSimplex.isTerminalObj₀.hom_ext f g
      have hv := pre_app_comp_evalAtVertex pointInclusion (SSet.stdSimplex.obj₀Equiv.symm 0) C
      change IsIso (evalAtVertex (pointInclusion.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) C)
      rw [← hv]
      have : IsIso ((pre pointInclusion.{u}).app C) :=
        inferInstanceAs (IsIso ((internalHom.map pointInclusion.op).app C))
      infer_instance
    have := hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp h
      (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso (evalAtVertex v C) _ _)
    rw [pre_app_comp_evalAtVertex] at this
    exact this
  · have hle : SSet.stdSimplex.obj₀Equiv x.val ≤ SSet.stdSimplex.obj₀Equiv y.val := by
      have h := (SSet.stdSimplex.asOrderHom e.edge.val).monotone (Fin.zero_le 1)
      have h₁ := congrArg
        (fun z : (Λ[2, 0] : SSet.{u}) _⦋0⦌ => SSet.stdSimplex.obj₀Equiv z.val) e.src_eq
      have h₀ := congrArg
        (fun z : (Λ[2, 0] : SSet.{u}) _⦋0⦌ => SSet.stdSimplex.obj₀Equiv z.val) e.tgt_eq
      dsimp only at h₁ h₀
      rw [← h₁, ← h₀]
      exact h
    obtain rfl : y = spanPoint := hy
    exact Subtype.ext (SSet.stdSimplex.obj₀Equiv.injective (le_antisymm hle (Fin.zero_le _)))

/-- Let `σ` be a pushout square and let `τ` be a square with final vertices at 10 and 01. Evaluation
at 00 is an equivalence from the mapping space of `σ` and `τ` in the quasicategory of squares to the
mapping space of the vertices 00. -/
theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_evalAtVertex_zero_zero
    {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPushoutSquare σ)
    (h₁₀ : IsFinal C (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h₀₁ : IsFinal C (τ.app (op ⦋0⦌) (squareShapeVertex 0 1))) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap (evalAtVertex (squareShapeVertex 0 0) C)
      (SSet.functionSpaceVertexEquiv _ C σ) (SSet.functionSpaceVertexEquiv _ C τ)) := by
  let := Span.quasicategory_span.{u}
  have : (simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).Quasicategory :=
    quasicategory_simplicialJoin _ _
  have (K : SSet.{u}) := quasicategory_ihom K C
  let e := horn20RightConeIsoSquare.{u}
  let b := rightConeBaseIso (Λ[2, 0] : SSet.{u})
  let P := rightConeBaseObjects (Λ[2, 0] : SSet.{u})
  have hj : b.hom ≫ (HigherToposTheory.fullSubcategory _ P).ι ≫ e.hom = spanInclusion := by
    rw [← Category.assoc, rightConeBaseIso_hom_ι, spanInclusion]
  have hF : (pre e.hom).app C ≫ (pre (HigherToposTheory.fullSubcategory _ P).ι).app C ≫
      (pre b.hom).app C ≫ evalAtVertex spanPoint C = evalAtVertex (squareShapeVertex 0 0) C := by
    rw [pre_app_comp_evalAtVertex, pre_app_comp_evalAtVertex, pre_app_comp_evalAtVertex]
    refine congrArg (evalAtVertex · C) ?_
    change (b.hom ≫ (HigherToposTheory.fullSubcategory _ P).ι ≫ e.hom).app _ spanPoint = _
    rw [hj]
    exact ι₀₁_spanInclusion 0
  have h (K L : SSet.{u}) (f : K ⟶ L) [IsIso f] : IsIso ((pre f).app C) :=
    inferInstanceAs (IsIso ((internalHom.map f.op).app C))
  have hL := hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_geometric
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibrations_rightMappingSpace_pre_of_isPointwiseLeftKan P (e.hom ≫ σ) (e.hom ≫ τ)
        ((isPointwiseLeftKan_iff_isColimitDiagram _).2 hσ)))
  rw [← hF]
  have hi {K L : SSet.{u}} (f : K ⟶ L) [IsIso f] (x y : ((ihom L).obj C) _⦋0⦌) :=
    hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso ((pre f).app C) x y
  refine hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp (hi _ _ _)
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp ?_
      (hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp (hi _ _ _) ?_))
  · rw [SSet.functionSpaceVertexEquiv_pre, SSet.functionSpaceVertexEquiv_pre]
    exact hL
  · iterate 6 rw [SSet.functionSpaceVertexEquiv_pre]
    refine equivalence_span _ _ fun x hx => ?_
    change IsFinal C (((b.hom ≫ (HigherToposTheory.fullSubcategory _ P).ι ≫ e.hom) ≫ τ).app _ x)
    rw [hj]
    change IsFinal C (τ.app _ (spanInclusion.app _ x))
    obtain ⟨h, -⟩ | h | h := spanInclusion_cases x
    exacts [absurd h hx, h ▸ h₁₀, h ▸ h₀₁]

/-- Let `σ` be a pushout square and let `τ` be a square with final vertices at 10 and 01. Evaluation
at 00 is a bijection from the maps `σ ⟶ τ` in the homotopy category of squares to the maps between
the vertices 00 in the homotopy category. -/
theorem bijective_evalAtVertex_zero_zero {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsPushoutSquare σ) (h₁₀ : IsFinal C (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h₀₁ : IsFinal C (τ.app (op ⦋0⦌) (squareShapeVertex 0 1))) :
    Function.Bijective
      ((SSet.mapHomotopyCategory (evalAtVertex (squareShapeVertex 0 0) C)).map
        (X := SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ C σ))
        (Y := SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ C τ))) := by
  have := quasicategory_ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C
  exact bijective_mapHomotopyCategory_of_hasSimplicialHomotopyInverse
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_evalAtVertex_zero_zero hσ h₁₀ h₀₁)

/-! ### Values of a map of squares -/

/-- There is a map from the square `q` to the square `q'` whose values at 00 and 11 represent the
morphisms `φ` and `ψ` of the homotopy category. -/
@[expose] def HasSquareMap {C : SSet.{u}} (q q' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌)
    {X X' S S' : C _⦋0⦌} (φ : SSet.HomotopyCategory.mk X ⟶ SSet.HomotopyCategory.mk X')
    (ψ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk S') : Prop :=
  ∃ (e : SSet.Edge q q') (a : SSet.Edge X X') (b : SSet.Edge S S'),
    (e.map (evalAtVertex (squareShapeVertex 0 0) C)).edge = a.edge ∧
      (e.map (evalAtVertex (squareShapeVertex 1 1) C)).edge = b.edge ∧
        SSet.HomotopyCategory.homMk a = φ ∧ SSet.HomotopyCategory.homMk b = ψ

namespace HasSquareMap

variable {C : SSet.{u}} {q q' q'' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
  {X X' X'' S S' S'' : C _⦋0⦌}

private theorem ends_eq {φ : SSet.HomotopyCategory.mk X ⟶ SSet.HomotopyCategory.mk X'}
    {ψ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk S'} (h : HasSquareMap q q' φ ψ) :
    (evalAtVertex (squareShapeVertex 0 0) C).app _ q = X ∧
      (evalAtVertex (squareShapeVertex 0 0) C).app _ q' = X' ∧
      (evalAtVertex (squareShapeVertex 1 1) C).app _ q = S ∧
      (evalAtVertex (squareShapeVertex 1 1) C).app _ q' = S' := by
  obtain ⟨e, a, b, ha, hb, -, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← a.src_eq, ← ha, SSet.Edge.src_eq]
  · rw [← a.tgt_eq, ← ha, SSet.Edge.tgt_eq]
  · rw [← b.src_eq, ← hb, SSet.Edge.src_eq]
  · rw [← b.tgt_eq, ← hb, SSet.Edge.tgt_eq]

private theorem iff_exists_hom [C.Quasicategory]
    {φ : SSet.HomotopyCategory.mk ((evalAtVertex (squareShapeVertex 0 0) C).app _ q) ⟶
      SSet.HomotopyCategory.mk ((evalAtVertex (squareShapeVertex 0 0) C).app _ q')}
    {ψ : SSet.HomotopyCategory.mk ((evalAtVertex (squareShapeVertex 1 1) C).app _ q) ⟶
      SSet.HomotopyCategory.mk ((evalAtVertex (squareShapeVertex 1 1) C).app _ q')} :
    HasSquareMap q q' φ ψ ↔ ∃ m : SSet.HomotopyCategory.mk q ⟶ SSet.HomotopyCategory.mk q',
      (SSet.mapHomotopyCategory (evalAtVertex (squareShapeVertex 0 0) C)).map m = φ ∧
        (SSet.mapHomotopyCategory (evalAtVertex (squareShapeVertex 1 1) C)).map m = ψ := by
  have := quasicategory_ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C
  constructor
  · rintro ⟨e, a, b, ha, hb, rfl, rfl⟩
    obtain rfl : e.map _ = a := SSet.Edge.ext ha
    obtain rfl : e.map _ = b := SSet.Edge.ext hb
    exact ⟨SSet.HomotopyCategory.homMk e, rfl, rfl⟩
  · rintro ⟨m, rfl, rfl⟩
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom m
    exact ⟨e, _, _, rfl, rfl, rfl, rfl⟩

/-- The identity map of a square. -/
protected theorem id (h₀ : (evalAtVertex (squareShapeVertex 0 0) C).app _ q = X)
    (h₁ : (evalAtVertex (squareShapeVertex 1 1) C).app _ q = S) :
    HasSquareMap q q (𝟙 (SSet.HomotopyCategory.mk X)) (𝟙 (SSet.HomotopyCategory.mk S)) := by
  subst h₀ h₁
  exact ⟨.id q, .id _, .id _, congrArg SSet.Edge.edge (SSet.Edge.map_id _ _),
    congrArg SSet.Edge.edge (SSet.Edge.map_id _ _), SSet.HomotopyCategory.homMk_id _,
    SSet.HomotopyCategory.homMk_id _⟩

variable {φ : SSet.HomotopyCategory.mk X ⟶ SSet.HomotopyCategory.mk X'}
  {ψ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk S'}

/-- The image of a map of squares under a functor. -/
protected theorem map {D : SSet.{u}} (F : C ⟶ D) (h : HasSquareMap q q' φ ψ) :
    HasSquareMap (((ihom _).map F).app _ q) (((ihom _).map F).app _ q')
      ((SSet.mapHomotopyCategory F).map φ) ((SSet.mapHomotopyCategory F).map ψ) := by
  obtain ⟨e, a, b, ha, hb, rfl, rfl⟩ := h
  have w (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
      ((e.map ((ihom _).map F)).map (evalAtVertex v D)).edge =
        F.app _ (e.map (evalAtVertex v C)).edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ihom_map_comp_evalAtVertex v F) _) e.edge
  exact ⟨e.map _, a.map F, b.map F, (w _).trans (congrArg _ ha), (w _).trans (congrArg _ hb),
    rfl, rfl⟩

variable [C.Quasicategory]

/-- The composition of two maps of squares. -/
protected theorem comp {φ' : SSet.HomotopyCategory.mk X' ⟶ SSet.HomotopyCategory.mk X''}
    {ψ' : SSet.HomotopyCategory.mk S' ⟶ SSet.HomotopyCategory.mk S''}
    (h : HasSquareMap q q' φ ψ) (h' : HasSquareMap q' q'' φ' ψ') :
    HasSquareMap q q'' (φ ≫ φ') (ψ ≫ ψ') := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h.ends_eq
  obtain ⟨-, rfl, -, rfl⟩ := h'.ends_eq
  obtain ⟨m, rfl, rfl⟩ := iff_exists_hom.1 h
  obtain ⟨m', rfl, rfl⟩ := iff_exists_hom.1 h'
  exact iff_exists_hom.2 ⟨m ≫ m', (SSet.mapHomotopyCategory _).map_comp _ _,
    (SSet.mapHomotopyCategory _).map_comp _ _⟩

private theorem innerFibration_corners :
    SSet.InnerFibration (lift (evalAtVertex (squareShapeVertex 0 0) C)
      (evalAtVertex (squareShapeVertex 1 1) C)) := by
  have hv (i : Fin 2) : (pre (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 _))).app C ≫ arrowEndpoint C i =
      evalAtVertex (squareShapeVertex i i) C := by
    rw [show arrowEndpoint C i = evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm i) C from
      arrowEndpoint_eq_evalAtVertex C i, pre_app_comp_evalAtVertex]
    exact congrArg (evalAtVertex · C) (Prod.ext rfl rfl)
  have h : lift (evalAtVertex (squareShapeVertex 0 0) C) (evalAtVertex (squareShapeVertex 1 1) C) =
      (pre (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 _))).app C ≫ arrowEndpoints C := by
    rw [← hv, ← hv, arrowEndpoints, CartesianMonoidalCategory.comp_lift]
  have : Mono (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 _)) :=
    mono_of_mono_fac (CartesianMonoidalCategory.lift_fst _ _)
  have h₁ := ((SSet.quasicategoryIsofibrations_iff _).1
    (quasicategoryIsofibrations_pre_of_mono (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 _)) C)).1
  have h₂ := innerFibration_arrowEndpoints C
  rw [SSet.innerFibration_iff] at h₁ h₂ ⊢
  rw [h]
  exact MorphismProperty.comp_mem _ _ _ h₁ h₂

/-- The values of a map of squares at 00 and 11 can be prescribed on the nose. -/
theorem exists_edge (h : HasSquareMap q q' φ ψ) (a : SSet.Edge X X')
    (ha : SSet.HomotopyCategory.homMk a = φ) (b : SSet.Edge S S')
    (hb : SSet.HomotopyCategory.homMk b = ψ) :
    ∃ e : SSet.Edge q q', (e.map (evalAtVertex (squareShapeVertex 0 0) C)).edge = a.edge ∧
      (e.map (evalAtVertex (squareShapeVertex 1 1) C)).edge = b.edge := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h.ends_eq
  obtain ⟨e, a', b', ha', hb', rfl, rfl⟩ := h
  obtain rfl : e.map _ = a' := SSet.Edge.ext ha'
  obtain rfl : e.map _ = b' := SSet.Edge.ext hb'
  let p := lift (evalAtVertex (squareShapeVertex 0 0) C) (evalAtVertex (squareShapeVertex 1 1) C)
  let d : SSet.Edge (p.app (op ⦋0⦌) q) (p.app (op ⦋0⦌) q') :=
    SSet.Edge.mk (a.edge, b.edge) (Prod.ext a.src_eq b.src_eq) (Prod.ext a.tgt_eq b.tgt_eq)
  obtain ⟨s⟩ := compStruct_of_homMk_comp_eq (e := a) (f := .id _)
    (g := e.map (evalAtVertex (squareShapeVertex 0 0) C))
    (by rw [SSet.HomotopyCategory.homMk_id, Category.comp_id, ha])
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq (e := b) (f := .id _)
    (g := e.map (evalAtVertex (squareShapeVertex 1 1) C))
    (by rw [SSet.HomotopyCategory.homMk_id, Category.comp_id, hb])
  have hd : SSet.HomotopyCategory.homMk (e.map p) = SSet.HomotopyCategory.homMk d := by
    have := SSet.HomotopyCategory.homMk_comp_homMk (e₀₁ := d) (e₁₂ := .id _) (e₀₂ := e.map p)
      (SSet.Edge.CompStruct.mk (s.simplex, t.simplex) (Prod.ext s.d₂ t.d₂) (Prod.ext s.d₀ t.d₀)
        (Prod.ext s.d₁ t.d₁))
    rw [← this, SSet.HomotopyCategory.homMk_id, Category.comp_id]
  have := innerFibration_corners (C := C)
  have : (C ⊗ C).Quasicategory :=
    SSet.quasicategory_of_innerFibration (CartesianMonoidalCategory.snd C C)
  obtain ⟨e', he', -⟩ := exists_edge_representative_of_innerFibration p e d hd
  have h := congrArg SSet.Edge.edge he'
  exact ⟨e', congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Let `q` be a pushout square and let `q'` be a square with final vertices at 10 and 01. Every
morphism between the vertices 00 is the value of a map of squares. This map has exactly one value
at 11. -/
theorem existsUnique {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPushoutSquare σ)
    (hq : SSet.functionSpaceVertexEquiv _ C σ = q)
    (h₁₀ : IsFinal C ((evalAtVertex (squareShapeVertex 1 0) C).app _ q'))
    (h₀₁ : IsFinal C ((evalAtVertex (squareShapeVertex 0 1) C).app _ q'))
    (hX : (evalAtVertex (squareShapeVertex 0 0) C).app _ q = X)
    (hX' : (evalAtVertex (squareShapeVertex 0 0) C).app _ q' = X')
    (hS : (evalAtVertex (squareShapeVertex 1 1) C).app _ q = S)
    (hS' : (evalAtVertex (squareShapeVertex 1 1) C).app _ q' = S')
    (φ : SSet.HomotopyCategory.mk X ⟶ SSet.HomotopyCategory.mk X') :
    ∃! ψ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk S', HasSquareMap q q' φ ψ := by
  subst hX hX' hS hS' hq
  obtain ⟨τ, rfl⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective q'
  rw [evalAtVertex_app_functionSpaceVertexEquiv] at h₁₀ h₀₁
  have h := bijective_evalAtVertex_zero_zero hσ h₁₀ h₀₁
  obtain ⟨m, rfl⟩ := h.2 φ
  refine ⟨_, iff_exists_hom.2 ⟨m, rfl, rfl⟩, fun ψ hψ => ?_⟩
  obtain ⟨m', hm, rfl⟩ := iff_exists_hom.1 hψ
  rw [h.1 hm]

end HasSquareMap

end HigherAlgebra.Limits
