module

public import HigherAlgebra.SimplicialCategory.NerveMappingSpaces
public import HigherAlgebra.SimplicialCategory.TopologicalNerve
public import HigherAlgebra.Topology.LittleCubesWreathOvercategory.RightFibrationGluing
public import HigherAlgebra.Topology.LittleCubesWreathOvercategory.SmallSimplicesEquiv
public import HigherToposTheory.Chapter1.CompactlyGeneratedProducts
public import HigherToposTheory.Chapter1.DiscreteTopologicalCategory
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter1.TopologicalEquivalenceCore
public import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
public import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.RelativeOvercategories
public import HigherToposTheory.Chapter2.RightMappingComparison
import HigherAlgebra.Quasicategory.OvercategoryBaseChange
import HigherAlgebra.SimplicialSet.FibrationBaseChange
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBisimplicialDiagonal
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonInduction

/-!
# Topological presheaves, cone categories, and right fibrations over topological nerves

Given a topological category `C` and a topological presheaf `F : TopPresheaf C`, we form the
topological cone category `ConeCat C F` on `Option C` and the right fibration
`overOfPresheaf C F : Over (topologicalNerve C)`.

We establish:
1. `rightFibrations_overOfPresheaf`: `(overOfPresheaf C F).hom` is a right fibration.
2. `presheafFiberComparison`: natural weak homotopy equivalences from `cgSingular.obj (F.obj A)` to
   the vertex fiber of `overOfPresheaf C F` over `A : C`.
3. `simplicialGeometricWeakEquivalences_overOfPresheafHom`: fiberwise weak equivalences of
   presheaves induce weak homotopy equivalences on `overOfPresheaf`.
4. `simplicialGeometricWeakEquivalences_presheafCoverBorelToOver`: Borel gluing for a poset-indexed
   monotone family of open subpresheaves with weakly contractible simplex-cover nerves.
5. `simplicialGeometricWeakEquivalences_presheafCoverBorelMap`: Dugger diagonal comparison between
   Borel open covers of two topological presheaves.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory.BisimplicialDiagonal
open HigherToposTheory.TopologicalCategory (discreteSpace)
open HigherAlgebra.CoherentNerve HigherAlgebra.Localization HigherAlgebra.SimplicialCategory
  HigherAlgebra.SimplicialSet
open LeanFormalizations.Quasicategories (rightFibrations vertexFiberMap
  isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial

universe u

namespace HigherAlgebra.Topology

noncomputable section

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.ContainsIdentities := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.RespectsIso := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-! ### CGWH subspaces and empty space -/

/-- The empty CGWH space. -/
def emptyCG : CompactlyGeneratedWeakHausdorff.{u} := discreteSpace PEmpty.{u + 1}

/-- A finer topology than a `T2Space` topology is `T2Space`. -/
theorem t2Space_of_le {Z : Type u} {t₁ t₂ : TopologicalSpace Z} (hle : t₁ ≤ t₂)
    [@T2Space Z t₂] : @T2Space Z t₁ :=
  @T2Space.mk Z t₁ fun x y hxy ↦ by
    obtain ⟨u, v, hu, hv, hx, hy, hdisj⟩ := @t2_separation Z t₂ _ x y hxy
    exact ⟨u, v, hle u hu, hle v hv, hx, hy, hdisj⟩

/-- The CGWH subspace associated to a subset of a T2 CGWH space (equipped with its compactly
generated refinement topology). -/
def cgSubspace (X : CompactlyGeneratedWeakHausdorff.{u}) [T2Space X.obj] (U : Set X.obj) :
    CompactlyGeneratedWeakHausdorff.{u} :=
  ⟨@CompactlyGenerated.of (↥U) (TopologicalSpace.compactlyGenerated (↥U))
      (compactGeneration_isCompactlyGenerated (↥U)),
    @isWeakHausdorff_of_t2 (↥U) (TopologicalSpace.compactlyGenerated (↥U))
      (t2Space_of_le (compactGeneration_refines (↥U)))⟩

/-- View a point of `cgSubspace X U` as a point of `↥U`. -/
abbrev cgSubspaceVal {X : CompactlyGeneratedWeakHausdorff.{u}} [T2Space X.obj] {U : Set X.obj}
    (x : (cgSubspace X U).obj) : ↥U := x

/-- A `cgSubspace` of a T2 CGWH space is T2. -/
theorem t2Space_cgSubspace (X : CompactlyGeneratedWeakHausdorff.{u}) [T2Space X.obj]
    (U : Set X.obj) : T2Space (cgSubspace X U).obj :=
  @t2Space_of_le (↥U) (TopologicalSpace.compactlyGenerated (↥U)) inferInstance
    (compactGeneration_refines (↥U)) inferInstance

/-- The canonical inclusion from a CGWH subspace to its ambient space. -/
def cgSubspaceIncl (X : CompactlyGeneratedWeakHausdorff.{u}) [T2Space X.obj] (U : Set X.obj) :
    cgSubspace X U ⟶ X :=
  cgHom (X := cgSubspace X U) (Y := X)
    ⟨Subtype.val,
      continuous_le_dom (compactGeneration_refines (↥U))
        (continuous_subtype_val : @Continuous (↥U) X.obj instTopologicalSpaceSubtype _ Subtype.val)⟩

/-- Factor a CGWH morphism whose image lies in `U` through `cgSubspace X U`. -/
def cgSubspaceLift {Y X : CompactlyGeneratedWeakHausdorff.{u}} [T2Space X.obj] {U : Set X.obj}
    (f : Y ⟶ X) (hf : ∀ y : Y.obj, cgUnderlyingMap f y ∈ U) :
    Y ⟶ cgSubspace X U :=
  let g : C(Y.obj, ↥U) := ⟨fun y ↦ ⟨cgUnderlyingMap f y, hf y⟩,
    (cgUnderlyingMap f).continuous.subtype_mk hf⟩
  cgHom (X := Y) (Y := cgSubspace X U)
    ⟨g, continuous_into_compactGeneration g⟩

@[simp]
theorem cgSubspaceLift_comp_incl {Y X : CompactlyGeneratedWeakHausdorff.{u}} [T2Space X.obj]
    {U : Set X.obj} (f : Y ⟶ X) (hf : ∀ y : Y.obj, cgUnderlyingMap f y ∈ U) :
    cgSubspaceLift f hf ≫ cgSubspaceIncl X U = f := by
  apply cgHom_ext
  intro y
  rfl

/-- Extensionality for morphisms into `cgSubspace X U`. -/
theorem cgSubspace_hom_ext {Y X : CompactlyGeneratedWeakHausdorff.{u}} [T2Space X.obj]
    {U : Set X.obj} {f g : Y ⟶ cgSubspace X U}
    (h : f ≫ cgSubspaceIncl X U = g ≫ cgSubspaceIncl X U) : f = g := by
  apply cgHom_ext
  intro y
  apply Subtype.ext
  exact congrArg (fun k ↦ cgUnderlyingMap k y) h

/-- Strict isomorphism `TopCat.toSSet.obj (TopCat.of U) ≅ cgSingular.obj (cgSubspace X U)`
commuting with the inclusions into `TopCat.toSSet.obj (TopCat.of X.obj)` and `cgSingular.obj X`. -/
def toSSetSubspaceIsoCgSingular (X : CompactlyGeneratedWeakHausdorff.{u}) [T2Space X.obj]
    (U : Set X.obj) :
    TopCat.toSSet.obj (TopCat.of (↥U)) ≅ cgSingular.obj (cgSubspace X U) :=
  let hom : TopCat.toSSet.obj (TopCat.of (↥U)) ⟶ cgSingular.obj (cgSubspace X U) :=
    { app := fun n ↦ TypeCat.ofHom fun s ↦
        let f₀ : C(Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), ↥U) :=
          s.down.hom.comp ⟨ULift.up, continuous_uliftUp⟩
        have hf₀ : @Continuous (Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)))
            (cgSubspace X U).obj inferInstance (cgSubspace X U).obj.toTop.str f₀ :=
          continuous_into_compactGeneration f₀
        singMk (X := cgSubspace X U) ⟨s.down.hom, hf₀.comp continuous_uliftDown⟩
      naturality := fun n m α ↦ by
        ext s
        apply singEval_ext
        intro t
        change singEval (singMk _) t = singEval ((cgSingular.obj (cgSubspace X U)).map α (singMk _)) t
        rw [singEval_simplicialMap, singEval_singMk, singEval_singMk]
        rfl }
  let inv : cgSingular.obj (cgSubspace X U) ⟶ TopCat.toSSet.obj (TopCat.of (↥U)) :=
    { app := fun n ↦ TypeCat.ofHom fun s ↦
        let inclTop : C((cgSubspace X U).obj, ↥U) :=
          ⟨cgSubspaceVal, continuous_def.2 fun V hV ↦ compactGeneration_refines (↥U) V hV⟩
        let f : C(SimplexCategory.toTop.{u}.obj n.unop, ↥U) :=
          inclTop.comp ⟨singEval s, singEval_continuous s⟩
        ULift.up (TopCat.ofHom f)
      naturality := fun n m α ↦ by
        ext s
        apply ULift.ext
        apply ConcreteCategory.hom_ext
        intro t
        exact singEval_simplicialMap α s t }
  { hom := hom
    inv := inv
    hom_inv_id := by
      ext n s
      apply ULift.ext
      apply ConcreteCategory.hom_ext
      intro t
      exact singEval_singMk _ t
    inv_hom_id := by
      ext n s
      apply singEval_ext
      intro t
      exact singEval_singMk _ t }

theorem toSSetSubspaceIsoCgSingular_incl (X : CompactlyGeneratedWeakHausdorff.{u}) [T2Space X.obj]
    (U : Set X.obj) :
    (toSSetSubspaceIsoCgSingular X U).hom ≫ cgSingular.map (cgSubspaceIncl X U) ≫
        (cgSingularIso.app X).hom =
      TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of (↥U) ⟶ TopCat.of X.obj) := by
  ext n s
  apply ULift.ext
  apply ConcreteCategory.hom_ext
  intro t
  change singEval ((cgSingular.map (cgSubspaceIncl X U)).app n
      ((toSSetSubspaceIsoCgSingular X U).hom.app n s)) t = (s.down.hom t).1
  rw [singEval_map]
  change (singEval ((toSSetSubspaceIsoCgSingular X U).hom.app n s) t).1 = (s.down.hom t).1
  dsimp only [toSSetSubspaceIsoCgSingular]
  exact congrArg Subtype.val (singEval_singMk _ t)

theorem toSSetSubspaceIsoCgSingular_naturality {X : CompactlyGeneratedWeakHausdorff.{u}}
    [T2Space X.obj] {U V : Set X.obj} (h : U ⊆ V) :
    TopCat.toSSet.map (TopCat.ofHom ⟨fun x : ↥U ↦ ⟨x.1, h x.2⟩,
        continuous_subtype_val.subtype_mk _⟩ : TopCat.of (↥U) ⟶ TopCat.of (↥V)) ≫
      (toSSetSubspaceIsoCgSingular X V).hom =
    (toSSetSubspaceIsoCgSingular X U).hom ≫
      cgSingular.map (cgSubspaceLift (cgSubspaceIncl X U) (fun x ↦ h x.2)) := by
  ext n s
  apply singEval_ext
  intro t
  rw [NatTrans.comp_app, NatTrans.comp_app]
  change singEval ((toSSetSubspaceIsoCgSingular X V).hom.app n _) t =
    singEval ((cgSingular.map (cgSubspaceLift (cgSubspaceIncl X U) (fun x ↦ h x.2))).app n
      ((toSSetSubspaceIsoCgSingular X U).hom.app n s)) t
  rw [singEval_map]
  dsimp only [toSSetSubspaceIsoCgSingular]
  apply Subtype.ext
  exact (congrArg Subtype.val (singEval_singMk _ t)).trans
    (congrArg Subtype.val (singEval_singMk _ t)).symm

/-! ### Topological presheaves and cone categories -/

/-- A contravariant CGWH-valued presheaf on a topological category `C`. -/
structure TopPresheaf (C : TopologicalCategory.{u, u}) where
  obj : C → CompactlyGeneratedWeakHausdorff.{u}
  act : ∀ A B : C, ((A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B) ⊗ obj B) ⟶ obj A
  id_act : ∀ A : C,
    (λ_ (obj A)).inv ≫ (eId CompactlyGeneratedWeakHausdorff.{u} A ▷ obj A) ≫ act A A = 𝟙 (obj A)
  comp_act : ∀ A B D : C,
    (α_ (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B)
        (B ⟶[CompactlyGeneratedWeakHausdorff.{u}] D) (obj D)).inv ≫
      (eComp CompactlyGeneratedWeakHausdorff.{u} A B D ▷ obj D) ≫ act A D =
      ((A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B) ◁ act B D) ≫ act A B

/-- A morphism of topological presheaves lying over a topological functor `Φ : C ⟶ D`. -/
structure TopPresheafMap {C D : TopologicalCategory.{u, u}} (Φ : C ⟶ D)
    (F : TopPresheaf C) (G : TopPresheaf D) where
  app : ∀ A : C, F.obj A ⟶ G.obj (Φ.obj A)
  naturality : ∀ A B : C,
    F.act A B ≫ app A = (Φ.map A B ⊗ₘ app B) ≫ G.act (Φ.obj A) (Φ.obj B)

/-- Identity map of a topological presheaf. -/
def TopPresheafMap.id {C : TopologicalCategory.{u, u}} (F : TopPresheaf C) :
    TopPresheafMap (𝟙 C) F F where
  app A := 𝟙 (F.obj A)
  naturality A B := by
    change F.act A B ≫ 𝟙 (F.obj A) =
      (𝟙 (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B) ⊗ₘ 𝟙 (F.obj B)) ≫ F.act A B
    rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- Composition of topological presheaf maps. -/
def TopPresheafMap.comp {C D E : TopologicalCategory.{u, u}}
    {Φ : C ⟶ D} {Ψ : D ⟶ E} {F : TopPresheaf C} {G : TopPresheaf D} {H : TopPresheaf E}
    (τ : TopPresheafMap Φ F G) (υ : TopPresheafMap Ψ G H) :
    TopPresheafMap (Φ ≫ Ψ) F H where
  app A := τ.app A ≫ υ.app (Φ.obj A)
  naturality A B := by
    change F.act A B ≫ (τ.app A ≫ υ.app (Φ.obj A)) =
      ((Φ.map A B ≫ Ψ.map (Φ.obj A) (Φ.obj B)) ⊗ₘ (τ.app B ≫ υ.app (Φ.obj B))) ≫
        H.act (Ψ.obj (Φ.obj A)) (Ψ.obj (Φ.obj B))
    rw [← Category.assoc, τ.naturality A B, Category.assoc, υ.naturality (Φ.obj A) (Φ.obj B),
      ← Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]

/-- Elimination morphism out of `emptyCG ⊗ X`. -/
def emptyTensorElimLeft {X Y : CompactlyGeneratedWeakHausdorff.{u}} :
    emptyCG.{u} ⊗ X ⟶ Y :=
  cgHom (X := emptyCG.{u} ⊗ X) (Y := Y)
    ⟨fun p ↦ PEmpty.elim p.1,
      continuous_def.2 fun _ _ ↦ by
        convert isOpen_univ
        ext p
        exact PEmpty.elim p.1⟩

/-- Elimination morphism out of `X ⊗ emptyCG`. -/
def emptyTensorElimRight {X Y : CompactlyGeneratedWeakHausdorff.{u}} :
    X ⊗ emptyCG.{u} ⟶ Y :=
  cgHom (X := X ⊗ emptyCG.{u}) (Y := Y)
    ⟨fun p ↦ PEmpty.elim p.2,
      continuous_def.2 fun _ _ ↦ by
        convert isOpen_univ
        ext p
        exact PEmpty.elim p.2⟩

/-- The topological cone category `ConeCat C F` obtained by adjoining a terminal-like cone vertex
`none` with `Hom(some A, none) = F.obj A`, `Hom(none, none) = 𝟙_ CG`, and `Hom(none, some B) = ∅`. -/
def ConeCat (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) : TopologicalCategory.{u, u} where
  Obj := Option C
  enrichment :=
    { Hom := fun x y ↦ match x, y with
        | some A, some B => A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B
        | some A, none => F.obj A
        | none, none => 𝟙_ CompactlyGeneratedWeakHausdorff.{u}
        | none, some _ => emptyCG.{u}
      id := fun x ↦ match x with
        | some A => eId CompactlyGeneratedWeakHausdorff.{u} A
        | none => 𝟙 (𝟙_ CompactlyGeneratedWeakHausdorff.{u})
      comp := fun x y z ↦ match x, y, z with
        | some A, some B, some D => eComp CompactlyGeneratedWeakHausdorff.{u} A B D
        | some A, some B, none => F.act A B
        | some A, none, none => (ρ_ (F.obj A)).hom
        | none, none, none => (λ_ (𝟙_ CompactlyGeneratedWeakHausdorff.{u})).hom
        | some _, none, some _ => emptyTensorElimRight
        | none, some _, some _ => emptyTensorElimLeft
        | none, some _, none => emptyTensorElimLeft
        | none, none, some _ => emptyTensorElimRight
      id_comp := fun x y ↦ match x, y with
        | some A, some B => e_id_comp CompactlyGeneratedWeakHausdorff.{u} A B
        | some A, none => by
            simpa only [Category.assoc] using F.id_act A
        | none, none =>
            Limits.IsTerminal.hom_ext CartesianMonoidalCategory.isTerminalTensorUnit _ _
        | none, some B => by
            apply cgHom_ext; intro p; exact PEmpty.elim p
      comp_id := fun x y ↦ match x, y with
        | some A, some B => e_comp_id CompactlyGeneratedWeakHausdorff.{u} A B
        | some A, none => by
            dsimp only
            simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
        | none, none =>
            Limits.IsTerminal.hom_ext CartesianMonoidalCategory.isTerminalTensorUnit _ _
        | none, some B => by
            apply cgHom_ext; intro p; exact PEmpty.elim p
      assoc := fun w x y z ↦ match w, x, y, z with
        | some A, some B, some D, some E => e_assoc CompactlyGeneratedWeakHausdorff.{u} A B D E
        | some A, some B, some D, none => by
            simpa only [Category.assoc] using F.comp_act A B D
        | some A, some B, none, none => by
            dsimp only
            rw [MonoidalCategory.rightUnitor_naturality, ← Category.assoc]
            congr 1
            apply CartesianMonoidalCategory.hom_ext <;> simp
        | some A, none, none, none => by
            dsimp only
            rw [← Category.assoc]
            congr 1
            rw [Iso.inv_comp_eq]
            exact (MonoidalCategory.triangle (F.obj A) (𝟙_ CompactlyGeneratedWeakHausdorff.{u})).symm
        | none, none, none, none =>
            Limits.IsTerminal.hom_ext CartesianMonoidalCategory.isTerminalTensorUnit _ _
        | some _, some _, none, some _ => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.2.2
        | some _, none, some _, some _ => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.2.1
        | some _, none, some _, none => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.2.1
        | some _, none, none, some _ => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.2.2
        | none, some _, some _, some _ => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.1
        | none, some _, some _, none => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.1
        | none, some _, none, some _ => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.1
        | none, some _, none, none => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.1
        | none, none, some _, some _ => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.2.1
        | none, none, some _, none => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.2.1
        | none, none, none, some _ => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.2.2 }

/-- The cone apex object `none` of `ConeCat C F`. -/
def coneNone (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) : (ConeCat C F).Obj :=
  Option.none

/-- The embedded object `some A` of `ConeCat C F`. -/
def coneSome (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) (A : C) : (ConeCat C F).Obj :=
  Option.some A

/-- The canonical inclusion `C ⟶ ConeCat C F`. -/
def coneIncl (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) : C ⟶ ConeCat C F where
  obj A := coneSome C F A
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp A B D := by
    change eComp CompactlyGeneratedWeakHausdorff.{u} A B D ≫ 𝟙 _ =
      (𝟙 (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B) ⊗ₘ
        𝟙 (B ⟶[CompactlyGeneratedWeakHausdorff.{u}] D)) ≫
        eComp CompactlyGeneratedWeakHausdorff.{u} A B D
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- Functoriality of `ConeCat` for a presheaf morphism `τ : TopPresheafMap Φ F G`. -/
def coneMap {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D} {F : TopPresheaf C} {G : TopPresheaf D}
    (τ : TopPresheafMap Φ F G) : ConeCat C F ⟶ ConeCat D G where
  obj x := match x with
    | Option.some A => coneSome D G (Φ.obj A)
    | Option.none => coneNone D G
  map x y := match x, y with
    | some A, some B => Φ.map A B
    | some A, none => τ.app A
    | none, none => 𝟙 (𝟙_ CompactlyGeneratedWeakHausdorff.{u})
    | none, some _ => 𝟙 emptyCG.{u}
  map_id x := match x with
    | some A => Φ.map_id A
    | none => Category.comp_id _
  map_comp x y z := match x, y, z with
    | some A, some B, some E => Φ.map_comp A B E
    | some A, some B, none => τ.naturality A B
    | some A, none, none => by
        change (ρ_ (F.obj A)).hom ≫ τ.app A =
          (τ.app A ⊗ₘ 𝟙 (𝟙_ CompactlyGeneratedWeakHausdorff.{u})) ≫ (ρ_ (G.obj (Φ.obj A))).hom
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id,
          MonoidalCategory.rightUnitor_naturality]
    | none, none, none =>
        Limits.IsTerminal.hom_ext CartesianMonoidalCategory.isTerminalTensorUnit _ _
    | some _, none, some _ => by apply cgHom_ext; intro p; exact PEmpty.elim p.2
    | none, some _, some _ => by apply cgHom_ext; intro p; exact PEmpty.elim p.1
    | none, some _, none => by apply cgHom_ext; intro p; exact PEmpty.elim p.1
    | none, none, some _ => by apply cgHom_ext; intro p; exact PEmpty.elim p.2

theorem coneIncl_comp_coneMap {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) :
    coneIncl C F ≫ coneMap τ = Φ ≫ coneIncl D G := by
  refine EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u} (fun _ ↦ rfl) fun A B ↦ ?_
  change (𝟙 _ ≫ Φ.map A B) ≫ eqToHom rfl = Φ.map A B ≫ 𝟙 _
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

theorem coneMap_id {C : TopologicalCategory.{u, u}} (F : TopPresheaf C) :
    coneMap (TopPresheafMap.id F) = 𝟙 (ConeCat C F) := by
  refine EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u}
    (fun x ↦ by cases x <;> rfl) fun x y ↦ ?_
  cases x <;> cases y
  · change 𝟙 (𝟙_ CompactlyGeneratedWeakHausdorff.{u}) ≫ eqToHom rfl = 𝟙 _
    simp only [eqToHom_refl, Category.comp_id]
  · change 𝟙 emptyCG.{u} ≫ eqToHom rfl = 𝟙 _
    simp only [eqToHom_refl, Category.comp_id]
  · change 𝟙 (F.obj _) ≫ eqToHom rfl = 𝟙 _
    simp only [eqToHom_refl, Category.comp_id]
  · change 𝟙 _ ≫ eqToHom rfl = 𝟙 _
    simp only [eqToHom_refl, Category.comp_id]

theorem coneMap_comp {C D E : TopologicalCategory.{u, u}} {Φ : C ⟶ D} {Ψ : D ⟶ E}
    {F : TopPresheaf C} {G : TopPresheaf D} {H : TopPresheaf E}
    (τ : TopPresheafMap Φ F G) (υ : TopPresheafMap Ψ G H) :
    coneMap (τ.comp υ) = coneMap τ ≫ coneMap υ := by
  refine EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u}
    (fun x ↦ by cases x <;> rfl) fun x y ↦ ?_
  cases x <;> cases y
  · change 𝟙 (𝟙_ CompactlyGeneratedWeakHausdorff.{u}) ≫ eqToHom rfl = 𝟙 _ ≫ 𝟙 _
    simp only [eqToHom_refl, Category.comp_id]
  · change 𝟙 emptyCG.{u} ≫ eqToHom rfl = 𝟙 _ ≫ 𝟙 _
    simp only [eqToHom_refl, Category.comp_id]
  · change (τ.app _ ≫ υ.app _) ≫ eqToHom rfl = τ.app _ ≫ υ.app _
    simp only [eqToHom_refl, Category.comp_id]
  · change (Φ.map _ _ ≫ Ψ.map _ _) ≫ eqToHom rfl = Φ.map _ _ ≫ Ψ.map _ _
    simp only [eqToHom_refl, Category.comp_id]

/-! ### The right fibration `overOfPresheaf C F` -/

/-- The vertex of `topologicalNerve C` corresponding to an object `A : C`. -/
def topNerveVertex (C : TopologicalCategory.{u, u}) (A : C) : (topologicalNerve C) _⦋0⦌ :=
  (coherentNerveVertexEquiv (EnrichedCat.of SSet.{u} (singularEnrichment C))).symm A

theorem topNerveMap_vertex {C D : TopologicalCategory.{u, u}} (Φ : C ⟶ D) (A : C) :
    (topologicalNerveMap Φ).app (op ⦋0⦌) (topNerveVertex C A) = topNerveVertex D (Φ.obj A) := by
  let SC := EnrichedCat.of SSet.{u} (singularEnrichment C)
  let SD := EnrichedCat.of SSet.{u} (singularEnrichment D)
  let SΦ : SC ⟶ SD := cgSingularEnrichmentFunctor.{u}.map Φ
  apply (coherentNerveVertexEquiv SD).injective
  refine (coherentNerveVertexEquiv_naturality SΦ (topNerveVertex C A)).trans ?_
  exact (congrArg SΦ.obj (Equiv.apply_symm_apply (coherentNerveVertexEquiv SC) A)).trans
    (Equiv.apply_symm_apply (coherentNerveVertexEquiv SD) (Φ.obj A)).symm

/-- The apex vertex `none` of `topologicalNerve (ConeCat C F)`. -/
def coneApex (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) :
    (topologicalNerve (ConeCat C F)) _⦋0⦌ :=
  topNerveVertex (ConeCat C F) (coneNone C F)

/-- The overcategory of `topologicalNerve (ConeCat C F)` over the cone apex `none`. -/
abbrev overConeApex (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) : SSet.{u} :=
  simplicialOvercategory (SSet.const (coneApex C F) :
    (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))

/-- The right fibration over `topologicalNerve C` classified by a topological presheaf `F`. -/
abbrev overOfPresheaf (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) :
    Over (topologicalNerve C) :=
  Over.mk (pullback.snd
    (simplicialOvercategoryProjection (SSet.const (coneApex C F) :
      (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)))
    (topologicalNerveMap (coneIncl C F)))

/-- `overOfPresheaf C F` is a right fibration over `topologicalNerve C`. -/
theorem rightFibrations_overOfPresheaf (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) :
    rightFibrations (overOfPresheaf C F).hom := by
  have : (topologicalNerve (ConeCat C F)).Quasicategory :=
    topologicalNerve_quasicategory (ConeCat C F)
  have hproj : rightFibrations (simplicialOvercategoryProjection
      (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))) :=
    (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryProjection _)
  exact rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hproj

/-- The map on `overConeApex` induced by a presheaf map `τ : TopPresheafMap Φ F G`. -/
def overConeApexMap {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) :
    overConeApex C F ⟶ overConeApex D G :=
  simplicialOvercategoryPostcomp
      (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))
      (topologicalNerveMap (coneMap τ)) ≫
    (eqToIso (congrArg simplicialOvercategory
      (show (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)) ≫
          topologicalNerveMap (coneMap τ) =
          SSet.const (coneApex D G) from
        (SSet.const_comp (coneApex C F) (topologicalNerveMap (coneMap τ))).trans
          (congrArg SSet.const (topNerveMap_vertex (coneMap τ) (coneNone C F)))))).hom

theorem overConeApexMap_proj {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) :
    overConeApexMap τ ≫ simplicialOvercategoryProjection
        (SSet.const (coneApex D G) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G)) =
      simplicialOvercategoryProjection
        (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)) ≫
        topologicalNerveMap (coneMap τ) := by
  unfold overConeApexMap
  let p := (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))
  let q := topologicalNerveMap (coneMap τ)
  let r := (SSet.const (coneApex D G) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))
  have hpr : p ≫ q = r :=
    (SSet.const_comp (coneApex C F) q).trans
      (congrArg SSet.const (topNerveMap_vertex (coneMap τ) (coneNone C F)))
  have haux : ∀ (r' : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G)) (h : p ≫ q = r'),
      (eqToIso (congrArg simplicialOvercategory h)).hom ≫ simplicialOvercategoryProjection r' =
        simplicialOvercategoryProjection (p ≫ q) := by
    rintro _ rfl
    exact Category.id_comp _
  rw [Category.assoc, haux r hpr]
  exact simplicialOvercategoryPostcomp_projection p q

/-- The map on total spaces of `overOfPresheaf` induced by a presheaf map `τ : TopPresheafMap Φ F G`. -/
def overOfPresheafMap {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) :
    (overOfPresheaf C F).left ⟶ (overOfPresheaf D G).left :=
  pullback.lift
    (pullback.fst _ _ ≫ overConeApexMap τ)
    (pullback.snd _ _ ≫ topologicalNerveMap Φ)
    (by
      have hnat : topologicalNerveMap (coneIncl C F) ≫ topologicalNerveMap (coneMap τ) =
          topologicalNerveMap Φ ≫ topologicalNerveMap (coneIncl D G) := by
        change topologicalNerveFunctor.map (coneIncl C F) ≫ topologicalNerveFunctor.map (coneMap τ) =
          topologicalNerveFunctor.map Φ ≫ topologicalNerveFunctor.map (coneIncl D G)
        rw [← topologicalNerveFunctor.map_comp, ← topologicalNerveFunctor.map_comp,
          coneIncl_comp_coneMap τ]
      rw [Category.assoc, overConeApexMap_proj, ← Category.assoc, pullback.condition,
        Category.assoc, hnat, Category.assoc])

@[simp]
theorem overOfPresheafMap_w {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) :
    overOfPresheafMap τ ≫ (overOfPresheaf D G).hom =
      (overOfPresheaf C F).hom ≫ topologicalNerveMap Φ :=
  pullback.lift_snd _ _ _

private theorem simplicialOvercategoryPostcomp_comp_eqToIso {K A B : SSet.{u}}
    (pA : K ⟶ A) (pB : K ⟶ B) (q : A ⟶ B) (hp : pA ≫ q = pB) :
    simplicialOvercategoryPostcomp pA q ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom =
      HigherAlgebra.Quasicategory.overcategoryMap hp := by
  subst hp
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
  exact (HigherAlgebra.Quasicategory.overcategoryMap_eq_postcomp pA q).symm

private theorem overConeApexMap_eq {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) :
    overConeApexMap τ =
      HigherAlgebra.Quasicategory.overcategoryMap
        (show (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)) ≫
            topologicalNerveMap (coneMap τ) =
            SSet.const (coneApex D G) from
          (SSet.const_comp (coneApex C F) (topologicalNerveMap (coneMap τ))).trans
            (congrArg SSet.const (topNerveMap_vertex (coneMap τ) (coneNone C F)))) :=
  simplicialOvercategoryPostcomp_comp_eqToIso _ _ _ _

theorem overOfPresheafMap_id {C : TopologicalCategory.{u, u}} (F : TopPresheaf C) :
    overOfPresheafMap (TopPresheafMap.id F) = 𝟙 (overOfPresheaf C F).left := by
  apply pullback.hom_ext
  · rw [overOfPresheafMap, pullback.lift_fst, Category.id_comp]
    have hcone : overConeApexMap (TopPresheafMap.id F) = 𝟙 (overConeApex C F) := by
      rw [overConeApexMap_eq]
      unfold HigherAlgebra.Quasicategory.overcategoryMap
      have h1 : topologicalNerveMap (coneMap (TopPresheafMap.id F)) = 𝟙 _ := by
        rw [coneMap_id]
        exact topologicalNerveFunctor.map_id _
      have hu : Under.homMk
          (U := Under.mk (SSet.const (coneApex C F) :
            (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)))
          (V := Under.mk (SSet.const (coneApex C F) :
            (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)))
          (topologicalNerveMap (coneMap (TopPresheafMap.id F)))
          ((SSet.const_comp (coneApex C F) (topologicalNerveMap (coneMap (TopPresheafMap.id F)))).trans
            (congrArg SSet.const (topNerveMap_vertex (coneMap (TopPresheafMap.id F)) (coneNone C F)))) =
          𝟙 _ := by
        ext1
        exact h1
      rw [hu, CategoryTheory.Functor.map_id]
      exact CategoryTheory.Functor.whiskerLeft_id _
    rw [hcone, Category.comp_id]
  · rw [overOfPresheafMap, pullback.lift_snd, Category.id_comp]
    have h1 : topologicalNerveMap (𝟙 C) = 𝟙 _ := topologicalNerveFunctor.map_id C
    rw [h1, Category.comp_id]

theorem overOfPresheafMap_comp {C D E : TopologicalCategory.{u, u}} {Φ : C ⟶ D} {Ψ : D ⟶ E}
    {F : TopPresheaf C} {G : TopPresheaf D} {H : TopPresheaf E}
    (τ : TopPresheafMap Φ F G) (υ : TopPresheafMap Ψ G H) :
    overOfPresheafMap (τ.comp υ) = overOfPresheafMap τ ≫ overOfPresheafMap υ := by
  apply pullback.hom_ext
  · simp only [overOfPresheafMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    congr 1
    rw [overConeApexMap_eq, overConeApexMap_eq, overConeApexMap_eq,
      HigherAlgebra.Quasicategory.overcategoryMap_comp]
    unfold HigherAlgebra.Quasicategory.overcategoryMap
    congr 2
    ext1
    change topologicalNerveFunctor.map (coneMap (τ.comp υ)) =
      topologicalNerveFunctor.map (coneMap τ) ≫ topologicalNerveFunctor.map (coneMap υ)
    rw [coneMap_comp, topologicalNerveFunctor.map_comp]
  · simp only [overOfPresheafMap, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    congr 1
    change topologicalNerveFunctor.map (Φ ≫ Ψ) =
      topologicalNerveFunctor.map Φ ≫ topologicalNerveFunctor.map Ψ
    exact topologicalNerveFunctor.map_comp Φ Ψ

theorem overOfPresheafMap_congr {C D : TopologicalCategory.{u, u}} {Φ₁ Φ₂ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D}
    (τ₁ : TopPresheafMap Φ₁ F G) (τ₂ : TopPresheafMap Φ₂ F G)
    (hΦ : Φ₁ = Φ₂)
    (happ : ∀ A : C, τ₁.app A = τ₂.app A ≫ eqToHom (by rw [hΦ])) :
    overOfPresheafMap τ₁ = overOfPresheafMap τ₂ := by
  subst hΦ
  have hτ : τ₁ = τ₂ := by
    cases τ₁; cases τ₂
    congr 1
    funext A
    simpa using happ A
  subst hτ
  rfl

/-- A morphism in `Over (topologicalNerve C)` induced by a presheaf map over `𝟙 C`. -/
def overOfPresheafHom {C : TopologicalCategory.{u, u}} {F G : TopPresheaf C}
    (τ : TopPresheafMap (𝟙 C) F G) : overOfPresheaf C F ⟶ overOfPresheaf C G :=
  Over.homMk (overOfPresheafMap τ) (by
    rw [overOfPresheafMap_w]
    have h1 : topologicalNerveMap (𝟙 C) = 𝟙 _ := topologicalNerveFunctor.map_id C
    rw [h1, Category.comp_id])

/-! ### Vertex fiber comparison `cgSingular.obj (F.obj A) ⟶ vertexFiber` -/

/-- Pullback pasting isomorphism identifying the vertex fiber of `overOfPresheaf C F` over `A` with
the vertex fiber of `overConeApex C F` over `some A`. -/
def presheafFiberIsoApexFiber (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) (A : C) :
    pullback (overOfPresheaf C F).hom
        (SSet.const (topNerveVertex C A) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C) ≅
      pullback
        (simplicialOvercategoryProjection
          (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)))
        (SSet.const (topNerveVertex (ConeCat C F) (coneSome C F A)) :
          (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)) :=
  let proj := simplicialOvercategoryProjection
    (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))
  let incl := topologicalNerveMap (coneIncl C F)
  let vA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C := SSet.const (topNerveVertex C A)
  let vSomeA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F) :=
    SSet.const (topNerveVertex (ConeCat C F) (coneSome C F A))
  have hcomp : vA ≫ incl = vSomeA :=
    (SSet.const_comp (topNerveVertex C A) incl).trans
      (congrArg SSet.const (topNerveMap_vertex (coneIncl C F) A))
  { hom := pullback.lift
      (pullback.fst (overOfPresheaf C F).hom vA ≫ pullback.fst proj incl)
      (pullback.snd (overOfPresheaf C F).hom vA)
      (by
        dsimp only [overOfPresheaf, Over.mk_hom]
        rw [Category.assoc, pullback.condition, ← Category.assoc,
          pullback.condition (f := pullback.snd proj incl) (g := vA),
          Category.assoc, hcomp])
    inv := pullback.lift
      (pullback.lift (pullback.fst proj vSomeA) (pullback.snd proj vSomeA ≫ vA)
        (by rw [Category.assoc, hcomp]; exact pullback.condition))
      (pullback.snd proj vSomeA)
      (pullback.lift_snd _ _ _)
    hom_inv_id := by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · dsimp only [proj, incl, vA, vSomeA]
          simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
        · dsimp only [proj, incl, vA, vSomeA]
          simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, Category.id_comp]
          exact (pullback.condition (f := (overOfPresheaf C F).hom)
            (g := SSet.const (topNerveVertex C A))).symm
      · dsimp only [proj, incl, vA, vSomeA]
        simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
    inv_hom_id := by
      apply pullback.hom_ext
      · dsimp only [proj, incl, vA, vSomeA]
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
      · dsimp only [proj, incl, vA, vSomeA]
        simp only [Category.assoc, pullback.lift_snd, Category.id_comp] }

/-- The canonical comparison map from `cgSingular.obj (F.obj A)` to the vertex fiber of
`overOfPresheaf C F` over `A : C`. -/
def presheafFiberComparison (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) (A : C) :
    cgSingular.obj (F.obj A) ⟶
      pullback (overOfPresheaf C F).hom
        (SSet.const (topNerveVertex C A) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C) :=
  let SC := EnrichedCat.of SSet.{u} (singularEnrichment (ConeCat C F))
  let vSomeA : (simplicialNerveFunctor.obj SC) _⦋0⦌ := topNerveVertex (ConeCat C F) (coneSome C F A)
  let vNone : (simplicialNerveFunctor.obj SC) _⦋0⦌ := coneApex C F
  let h1 : coherentNerveVertexEquiv SC vSomeA = coneSome C F A := Equiv.apply_symm_apply _ _
  let h2 : coherentNerveVertexEquiv SC vNone = coneNone C F := Equiv.apply_symm_apply _ _
  let eqHom : cgSingular.obj (F.obj A) ≅
      (coherentNerveVertexEquiv SC vSomeA ⟶[SSet.{u}] coherentNerveVertexEquiv SC vNone) :=
    eqToIso (by rw [h1, h2]; rfl)
  eqHom.hom ≫
    homToRightMappingSpace (C := SC) vSomeA vNone ≫
    (rightMappingSpaceIso vSomeA vNone).hom ≫
    (simplicialOvercategoryPullbackIsoShared
      (SSet.const vNone : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))
      (SSet.const vSomeA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))).inv ≫
    (presheafFiberIsoApexFiber C F A).inv

/-- `presheafFiberComparison C F A` is a weak homotopy equivalence of simplicial sets. -/
theorem simplicialGeometricWeakEquivalences_presheafFiberComparison
    (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) (A : C) :
    simplicialGeometricWeakEquivalences (presheafFiberComparison C F A) := by
  let SC := EnrichedCat.of SSet.{u} (singularEnrichment (ConeCat C F))
  let vSomeA : (simplicialNerveFunctor.obj SC) _⦋0⦌ := topNerveVertex (ConeCat C F) (coneSome C F A)
  let vNone : (simplicialNerveFunctor.obj SC) _⦋0⦌ := coneApex C F
  have : (simplicialNerveFunctor.obj SC).Quasicategory :=
    topologicalNerve_quasicategory (ConeCat C F)
  have : (coherentNerveVertexEquiv SC vSomeA ⟶[SSet.{u}] coherentNerveVertexEquiv SC vNone).KanComplex :=
    singularEnrichmentHom_kanComplex (ConeCat C F) _ _
  have : (HigherToposTheory.rightMappingSpace vSomeA vNone).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex vSomeA vNone
  have hhtpy := hasSimplicialHomotopyInverse_homToRightMappingSpace (C := SC) vSomeA vNone
  have hwe_hom : simplicialGeometricWeakEquivalences (homToRightMappingSpace (C := SC) vSomeA vNone) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hhtpy)
  unfold presheafFiberComparison
  refine simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) ?_
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ hwe_hom ?_
  refine simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) ?_
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso
      (simplicialOvercategoryPullbackIsoShared
        (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))
        (SSet.const (topNerveVertex (ConeCat C F) (coneSome C F A)) :
          (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))).inv)
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- Naturality of `presheafFiberComparison` with respect to any presheaf morphism
`τ : TopPresheafMap Φ F G`. -/
theorem presheafFiberComparison_naturality {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) (A : C) :
    presheafFiberComparison C F A ≫
        fiberMapOfSquare (overOfPresheafMap τ) (topologicalNerveMap Φ) (overOfPresheafMap_w τ)
          (topNerveVertex C A) ≫
        (eqToIso (congrArg (fun v ↦
          pullback (overOfPresheaf D G).hom (SSet.const (X := (Δ[0] : SSet.{u})) v))
          (topNerveMap_vertex Φ A))).hom =
      cgSingular.map (τ.app A) ≫ presheafFiberComparison D G (Φ.obj A) := by
  let SC := EnrichedCat.of SSet.{u} (singularEnrichment (ConeCat C F))
  let SD := EnrichedCat.of SSet.{u} (singularEnrichment (ConeCat D G))
  let SΦ : SC ⟶ SD := cgSingularEnrichmentFunctor.{u}.map (coneMap τ)
  let fN : topologicalNerve (ConeCat C F) ⟶ topologicalNerve (ConeCat D G) :=
    topologicalNerveMap (coneMap τ)
  let vSomeA : (topologicalNerve (ConeCat C F)) _⦋0⦌ := topNerveVertex (ConeCat C F) (coneSome C F A)
  let vNone : (topologicalNerve (ConeCat C F)) _⦋0⦌ := coneApex C F
  let vSomeFA : (topologicalNerve (ConeCat D G)) _⦋0⦌ :=
    topNerveVertex (ConeCat D G) (coneSome D G (Φ.obj A))
  let vNoneD : (topologicalNerve (ConeCat D G)) _⦋0⦌ := coneApex D G
  have hmap_some : fN.app (op ⦋0⦌) vSomeA = vSomeFA := topNerveMap_vertex (coneMap τ) (coneSome C F A)
  have hmap_none : fN.app (op ⦋0⦌) vNone = vNoneD := topNerveMap_vertex (coneMap τ) (coneNone C F)
  rw [← cancel_mono (presheafFiberIsoApexFiber D G (Φ.obj A)).hom,
    ← cancel_mono (simplicialOvercategoryPullbackIsoShared
      (SSet.const vNoneD : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))
      (SSet.const vSomeFA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))).hom]
  have hfib_comm :
      (presheafFiberIsoApexFiber C F A).inv ≫
        fiberMapOfSquare (overOfPresheafMap τ) (topologicalNerveMap Φ) (overOfPresheafMap_w τ)
          (topNerveVertex C A) ≫
        (eqToIso (congrArg (fun v ↦
          pullback (overOfPresheaf D G).hom (SSet.const (X := (Δ[0] : SSet.{u})) v))
          (topNerveMap_vertex Φ A))).hom ≫
        (presheafFiberIsoApexFiber D G (Φ.obj A)).hom =
      pullback.lift
        (pullback.fst _ _ ≫ overConeApexMap τ)
        (pullback.snd _ _)
        (by
          rw [Category.assoc, overConeApexMap_proj, ← Category.assoc, pullback.condition,
            Category.assoc, SSet.const_comp, hmap_some]) := by
    have hfst_eq : (eqToIso (congrArg (fun v ↦
        pullback (overOfPresheaf D G).hom (SSet.const (X := (Δ[0] : SSet.{u})) v))
        (topNerveMap_vertex Φ A))).hom ≫
        pullback.fst (overOfPresheaf D G).hom (SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex D (Φ.obj A))) =
      pullback.fst (overOfPresheaf D G).hom (SSet.const (X := (Δ[0] : SSet.{u}))
        ((topologicalNerveMap Φ).app (op ⦋0⦌) (topNerveVertex C A))) := by
      have hgen : ∀ (w₁ w₂ : (topologicalNerve D) _⦋0⦌) (h : w₁ = w₂),
          (eqToIso (congrArg (fun v ↦
            pullback (overOfPresheaf D G).hom (SSet.const (X := (Δ[0] : SSet.{u})) v)) h)).hom ≫
            pullback.fst (overOfPresheaf D G).hom (SSet.const (X := (Δ[0] : SSet.{u})) w₂) =
          pullback.fst (overOfPresheaf D G).hom (SSet.const (X := (Δ[0] : SSet.{u})) w₁) := by
        rintro w₁ _ rfl; exact Category.id_comp _
      exact hgen _ _ (topNerveMap_vertex Φ A)
    apply pullback.hom_ext
    · dsimp only [presheafFiberIsoApexFiber]
      simp only [Category.assoc, pullback.lift_fst]
      rw [reassoc_of% hfst_eq, fiberMapOfSquare, pullback.lift_fst_assoc, Category.assoc,
        pullback.lift_fst_assoc, overOfPresheafMap, pullback.lift_fst, pullback.lift_fst_assoc]
    · ext
  have hnat_rm := homToRightMappingSpace_naturality (C := SC) (D := SD) SΦ vSomeA vNone
  have hnat_iso := rightMappingSpaceIso_naturality fN vSomeA vNone
  have hpost := simplicialOvercategoryIsoShared_postcomp
    (SSet.const vNone : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)) fN
  have hcomm_general : ∀ (y₁ y₂ : (topologicalNerve (ConeCat D G)) _⦋0⦌)
      (hy₁ : fN.app (op ⦋0⦌) vSomeA = y₁) (hy₂ : fN.app (op ⦋0⦌) vNone = y₂)
      (mOver : overConeApex C F ⟶ simplicialOvercategory
        (SSet.const y₂ : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G)))
      (hmOver : mOver = simplicialOvercategoryPostcomp
        (SSet.const vNone : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)) fN ≫
        (eqToIso (congrArg simplicialOvercategory
          ((SSet.const_comp vNone fN).trans (congrArg SSet.const hy₂)))).hom)
      (hmProj : mOver ≫ simplicialOvercategoryProjection
        (SSet.const y₂ : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G)) =
        simplicialOvercategoryProjection
          (SSet.const vNone : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)) ≫ fN),
      (rightMappingSpaceIso vSomeA vNone).hom ≫
        (simplicialOvercategoryPullbackIsoShared
          (SSet.const vNone : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))
          (SSet.const vSomeA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))).inv ≫
        pullback.lift (pullback.fst _ _ ≫ mOver) (pullback.snd _ _)
          (by rw [Category.assoc, hmProj, ← Category.assoc, pullback.condition,
                Category.assoc, SSet.const_comp, hy₁]) ≫
        (simplicialOvercategoryPullbackIsoShared
          (SSet.const y₂ : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))
          (SSet.const y₁ : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))).hom =
      rightMappingSpaceMap fN vSomeA vNone ≫
        (eqToIso (by rw [hy₁, hy₂]) :
          HigherToposTheory.rightMappingSpace (fN.app (op ⦋0⦌) vSomeA) (fN.app (op ⦋0⦌) vNone) ≅
          HigherToposTheory.rightMappingSpace y₁ y₂).hom ≫
        (rightMappingSpaceIso y₁ y₂).hom := by
    rintro y₁ y₂ rfl rfl mOver rfl hmProj
    refine Eq.trans ?_
      ((Category.id_comp _ |> congrArg (rightMappingSpaceMap fN vSomeA vNone ≫ ·)).symm)
    refine Eq.trans ?_ hnat_iso.symm
    congr 1
    apply pullback.hom_ext
    · apply (cancel_epi (simplicialOvercategoryPullbackIsoShared
        (SSet.const vNone : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))
        (SSet.const vSomeA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))).hom).1
      have hcancel : ∀ {W X Y Z : SSet.{u}} (e : W ≅ X) (f : W ⟶ Y) (g : Y ⟶ Z),
          e.hom ≫ (e.inv ≫ f) ≫ g = f ≫ g := by
        intro W X Y Z e f g; rw [Category.assoc, Iso.hom_inv_id_assoc]
      rw [hcancel, Category.assoc,
        simplicialOvercategoryPullbackIsoShared_hom_fst, pullback.lift_fst_assoc, Category.assoc]
      have htransport :
          (eqToIso (congrArg simplicialOvercategory (SSet.const_comp vNone fN))).hom ≫
            (simplicialOvercategoryIsoShared
              (SSet.const (fN.app (op ⦋0⦌) vNone) : (Δ[0] : SSet.{u}) ⟶ _)).hom =
          (simplicialOvercategoryIsoShared
            ((SSet.const vNone : (Δ[0] : SSet.{u}) ⟶ _) ≫ fN)).hom ≫
            (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
              (SSet.const_comp vNone fN))).hom := by
        have haux : ∀ (r₁ r₂ : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G)) (h : r₁ = r₂),
            (eqToIso (congrArg simplicialOvercategory h)).hom ≫
              (simplicialOvercategoryIsoShared r₂).hom =
            (simplicialOvercategoryIsoShared r₁).hom ≫
              (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions h)).hom := by
          rintro r₁ _ rfl; simp
        exact haux _ _ (SSet.const_comp vNone fN)
      rw [htransport, ← Category.assoc, hpost, ← Category.assoc,
        ← simplicialOvercategoryPullbackIsoShared_hom_fst_assoc, Category.assoc,
        ← HigherToposTheory.WeakExponentialLimit.rightMappingSpaceMap_fst' fN vSomeA vNone]
    · ext
  have hshared := hcomm_general vSomeFA vNoneD hmap_some hmap_none (overConeApexMap τ) rfl
    (overConeApexMap_proj τ)
  have hstep1 :
      (presheafFiberIsoApexFiber C F A).inv ≫
        fiberMapOfSquare (overOfPresheafMap τ) (topologicalNerveMap Φ) (overOfPresheafMap_w τ)
          (topNerveVertex C A) ≫
        (eqToIso (congrArg (fun v ↦
          pullback (overOfPresheaf D G).hom (SSet.const (X := (Δ[0] : SSet.{u})) v))
          (topNerveMap_vertex Φ A))).hom ≫
        (presheafFiberIsoApexFiber D G (Φ.obj A)).hom ≫
        (simplicialOvercategoryPullbackIsoShared
          (SSet.const vNoneD : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))
          (SSet.const vSomeFA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))).hom =
      pullback.lift (pullback.fst _ _ ≫ overConeApexMap τ) (pullback.snd _ _)
        (by rw [Category.assoc, overConeApexMap_proj, ← Category.assoc, pullback.condition,
              Category.assoc, SSet.const_comp, hmap_some]) ≫
        (simplicialOvercategoryPullbackIsoShared
          (SSet.const vNoneD : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))
          (SSet.const vSomeFA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))).hom := by
    rw [← Category.assoc _ _ (simplicialOvercategoryPullbackIsoShared _ _).hom]
    exact congrArg (· ≫ (simplicialOvercategoryPullbackIsoShared _ _).hom) hfib_comm
  have hEqC1 : coherentNerveVertexEquiv SC vSomeA = coneSome C F A :=
    Equiv.apply_symm_apply _ _
  have hEqC2 : coherentNerveVertexEquiv SC vNone = coneNone C F :=
    Equiv.apply_symm_apply _ _
  have hEqD1 : coherentNerveVertexEquiv SD vSomeFA = coneSome D G (Φ.obj A) :=
    Equiv.apply_symm_apply _ _
  have hEqD2 : coherentNerveVertexEquiv SD vNoneD = coneNone D G :=
    Equiv.apply_symm_apply _ _
  have hrhs :
      cgSingular.map (τ.app A) ≫
        presheafFiberComparison D G (Φ.obj A) ≫
        (presheafFiberIsoApexFiber D G (Φ.obj A)).hom ≫
        (simplicialOvercategoryPullbackIsoShared
          (SSet.const vNoneD : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))
          (SSet.const vSomeFA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))).hom =
      cgSingular.map (τ.app A) ≫
        (eqToIso (by rw [hEqD1, hEqD2]; rfl) :
          cgSingular.obj (G.obj (Φ.obj A)) ≅
            (coherentNerveVertexEquiv SD vSomeFA ⟶[SSet.{u}] coherentNerveVertexEquiv SD vNoneD)).hom ≫
        homToRightMappingSpace (C := SD) vSomeFA vNoneD ≫
        (rightMappingSpaceIso vSomeFA vNoneD).hom := by
    unfold presheafFiberComparison
    dsimp only [SD, vSomeFA, vNoneD]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  refine Eq.trans ?_ hrhs.symm
  unfold presheafFiberComparison
  simp only [Category.assoc]
  calc _ = (eqToIso (by rw [hEqC1, hEqC2]; rfl) :
          cgSingular.obj (F.obj A) ≅
            (coherentNerveVertexEquiv SC vSomeA ⟶[SSet.{u}] coherentNerveVertexEquiv SC vNone)).hom ≫
        homToRightMappingSpace (C := SC) vSomeA vNone ≫
        (rightMappingSpaceIso vSomeA vNone).hom ≫
        (simplicialOvercategoryPullbackIsoShared
          (SSet.const vNone : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))
          (SSet.const vSomeA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))).inv ≫
        pullback.lift (pullback.fst _ _ ≫ overConeApexMap τ) (pullback.snd _ _)
          (by rw [Category.assoc, overConeApexMap_proj, ← Category.assoc, pullback.condition,
                Category.assoc, SSet.const_comp, hmap_some]) ≫
        (simplicialOvercategoryPullbackIsoShared
          (SSet.const vNoneD : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))
          (SSet.const vSomeFA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))).hom := by
          simp only [Category.assoc]
          congr 4
          exact hstep1
    _ = (eqToIso (by rw [hEqC1, hEqC2]; rfl) :
          cgSingular.obj (F.obj A) ≅
            (coherentNerveVertexEquiv SC vSomeA ⟶[SSet.{u}] coherentNerveVertexEquiv SC vNone)).hom ≫
        (homToRightMappingSpace (C := SC) vSomeA vNone ≫ rightMappingSpaceMap fN vSomeA vNone) ≫
        (eqToIso (by rw [hmap_some, hmap_none]) :
          HigherToposTheory.rightMappingSpace (fN.app (op ⦋0⦌) vSomeA) (fN.app (op ⦋0⦌) vNone) ≅
          HigherToposTheory.rightMappingSpace vSomeFA vNoneD).hom ≫
        (rightMappingSpaceIso vSomeFA vNoneD).hom := by
          simp only [Category.assoc, ← hshared]
    _ = cgSingular.map (τ.app A) ≫
        (eqToIso (by rw [hEqD1, hEqD2]; rfl) :
          cgSingular.obj (G.obj (Φ.obj A)) ≅
            (coherentNerveVertexEquiv SD vSomeFA ⟶[SSet.{u}] coherentNerveVertexEquiv SD vNoneD)).hom ≫
        homToRightMappingSpace (C := SD) vSomeFA vNoneD ≫
        (rightMappingSpaceIso vSomeFA vNoneD).hom := by
          change _ ≫ (homToRightMappingSpace (C := SC) vSomeA vNone ≫
              rightMappingSpaceMap (simplicialNerveFunctor.map SΦ) vSomeA vNone) ≫ _ = _
          rw [hnat_rm]
          have hgen : ∀ (y₁ y₂ : (topologicalNerve (ConeCat D G)) _⦋0⦌)
              (hy₁ : fN.app (op ⦋0⦌) vSomeA = y₁) (hy₂ : fN.app (op ⦋0⦌) vNone = y₂)
              (heq1 : coherentNerveVertexEquiv SD y₁ = coneSome D G (Φ.obj A))
              (heq2 : coherentNerveVertexEquiv SD y₂ = coneNone D G),
              (eqToIso (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl) :
                cgSingular.obj (F.obj A) ≅
                  (coherentNerveVertexEquiv SC vSomeA ⟶[SSet.{u}] coherentNerveVertexEquiv SC vNone)).hom ≫
                (LeanFormalizations.Quasicategories.RightMappingComparison.homMap SΦ
                    (coherentNerveVertexEquiv_naturality SΦ vSomeA)
                    (coherentNerveVertexEquiv_naturality SΦ vNone) ≫
                  homToRightMappingSpace (C := SD) (fN.app (op ⦋0⦌) vSomeA) (fN.app (op ⦋0⦌) vNone)) ≫
                (eqToIso (by rw [hy₁, hy₂]) :
                  HigherToposTheory.rightMappingSpace (fN.app (op ⦋0⦌) vSomeA) (fN.app (op ⦋0⦌) vNone) ≅
                  HigherToposTheory.rightMappingSpace y₁ y₂).hom ≫
                (rightMappingSpaceIso y₁ y₂).hom =
              cgSingular.map (τ.app A) ≫
                (eqToIso (by rw [heq1, heq2]; rfl) :
                  cgSingular.obj (G.obj (Φ.obj A)) ≅
                    (coherentNerveVertexEquiv SD y₁ ⟶[SSet.{u}] coherentNerveVertexEquiv SD y₂)).hom ≫
                homToRightMappingSpace (C := SD) y₁ y₂ ≫
                (rightMappingSpaceIso y₁ y₂).hom := by
            rintro y₁ y₂ rfl rfl heq1 heq2
            simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.assoc]
            congr 1
            congr 1
            have hsc1 : coherentNerveVertexEquiv SC vSomeA = coneSome C F A := Equiv.apply_symm_apply _ _
            have hsc2 : coherentNerveVertexEquiv SC vNone = coneNone C F := Equiv.apply_symm_apply _ _
            generalize coherentNerveVertexEquiv SC vSomeA = x₁ at hsc1 ⊢
            generalize coherentNerveVertexEquiv SC vNone = x₂ at hsc2 ⊢
            subst hsc1; subst hsc2
            generalize coherentNerveVertexEquiv SD (fN.app (op ⦋0⦌) vSomeA) = z₁ at heq1 ⊢
            generalize coherentNerveVertexEquiv SD (fN.app (op ⦋0⦌) vNone) = z₂ at heq2 ⊢
            subst heq1; subst heq2
            simp [SΦ, coneMap, cgSingularEnrichmentFunctor,
              LeanFormalizations.Quasicategories.RightMappingComparison.homMap]
          exact hgen vSomeFA vNoneD hmap_some hmap_none
            (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)

theorem presheafFiberComparison_naturality_fst {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) (A : C) :
    presheafFiberComparison C F A ≫
        pullback.fst (overOfPresheaf C F).hom (SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex C A)) ≫
        overOfPresheafMap τ =
      cgSingular.map (τ.app A) ≫ presheafFiberComparison D G (Φ.obj A) ≫
        pullback.fst (overOfPresheaf D G).hom (SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex D (Φ.obj A))) := by
  have h := congrArg (· ≫ pullback.fst (overOfPresheaf D G).hom
      (SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex D (Φ.obj A))))
    (presheafFiberComparison_naturality τ A)
  have hgen : ∀ (w₁ w₂ : (topologicalNerve D) _⦋0⦌) (hw : w₁ = w₂),
      (eqToIso (congrArg (fun v ↦
        pullback (overOfPresheaf D G).hom (SSet.const (X := (Δ[0] : SSet.{u})) v)) hw)).hom ≫
        pullback.fst (overOfPresheaf D G).hom (SSet.const (X := (Δ[0] : SSet.{u})) w₂) =
      pullback.fst (overOfPresheaf D G).hom (SSet.const (X := (Δ[0] : SSet.{u})) w₁) := by
    rintro w₁ _ rfl; exact Category.id_comp _
  simp only [Category.assoc] at h ⊢
  rw [hgen _ _ (topNerveMap_vertex Φ A), fiberMapOfSquare, pullback.lift_fst] at h
  exact h

/-- A morphism of topological presheaves over `𝟙 C` that induces weak homotopy equivalences on all
values `F.obj A ⟶ G.obj A` induces a weak homotopy equivalence on `overOfPresheaf`. -/
theorem simplicialGeometricWeakEquivalences_overOfPresheafHom
    {C : TopologicalCategory.{u, u}} {F G : TopPresheaf C}
    (τ : TopPresheafMap (𝟙 C) F G)
    (hwe : ∀ A : C, simplicialGeometricWeakEquivalences (cgSingular.map (τ.app A))) :
    simplicialGeometricWeakEquivalences (overOfPresheafHom τ).left := by
  have : (topologicalNerve C).Quasicategory := topologicalNerve_quasicategory C
  refine simplicialGeometricWeakEquivalences_of_rightFibration_over_same
    (rightFibrations_overOfPresheaf C F) (rightFibrations_overOfPresheaf C G)
    (overOfPresheafHom τ).left (Over.w (overOfPresheafHom τ)) fun x ↦ ?_
  obtain ⟨A, rfl⟩ : ∃ A : C, topNerveVertex C A = x :=
    ⟨coherentNerveVertexEquiv (EnrichedCat.of SSet.{u} (singularEnrichment C)) x,
      Equiv.symm_apply_apply _ x⟩
  have hnat := presheafFiberComparison_naturality τ A
  have hfib_eq :
      fiberMapOfSquare (overOfPresheafMap τ) (topologicalNerveMap (𝟙 C)) (overOfPresheafMap_w τ)
          (topNerveVertex C A) ≫
        (eqToIso (congrArg (fun v ↦
          pullback (overOfPresheaf C G).hom (SSet.const (X := (Δ[0] : SSet.{u})) v))
          (topNerveMap_vertex (𝟙 C) A))).hom =
      vertexFiberMap (overOfPresheaf C F).hom (overOfPresheaf C G).hom
        (overOfPresheafHom τ).left (Over.w (overOfPresheafHom τ)) (SSet.const (topNerveVertex C A)) := by
    apply pullback.hom_ext
    · have hgen : ∀ (w₁ w₂ : (topologicalNerve C) _⦋0⦌) (h : w₁ = w₂),
          (eqToIso (congrArg (fun v ↦
            pullback (overOfPresheaf C G).hom (SSet.const (X := (Δ[0] : SSet.{u})) v)) h)).hom ≫
            pullback.fst (overOfPresheaf C G).hom (SSet.const (X := (Δ[0] : SSet.{u})) w₂) =
          pullback.fst (overOfPresheaf C G).hom (SSet.const (X := (Δ[0] : SSet.{u})) w₁) := by
        rintro w₁ _ rfl; exact Category.id_comp _
      rw [Category.assoc, hgen _ _ (topNerveMap_vertex (𝟙 C) A)]
      dsimp only [fiberMapOfSquare, vertexFiberMap]
      rw [pullback.lift_fst]
      exact (pullback.lift_fst _ _ _).symm
    · ext
  rw [hfib_eq] at hnat
  exact simplicialGeometricWeakEquivalences.of_precomp (presheafFiberComparison C F A) _
    (simplicialGeometricWeakEquivalences_presheafFiberComparison C F A)
    (hnat.symm ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ (hwe A)
      (simplicialGeometricWeakEquivalences_presheafFiberComparison C G A))

/-! ### Open subpresheaves and Borel open-cover gluing -/

/-- An open subpresheaf of a T2-valued topological presheaf `F : TopPresheaf C`. -/
structure OpenSubpresheaf {C : TopologicalCategory.{u, u}} (F : TopPresheaf C)
    [∀ A : C, T2Space (F.obj A).obj] where
  opens : ∀ A : C, TopologicalSpace.Opens (F.obj A).obj
  act_mem : ∀ (A B : C)
    (f : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B).obj)
    (x : (F.obj B).obj), x ∈ opens B → cgUnderlyingMap (F.act A B) (f, x) ∈ opens A

/-- View an open subpresheaf as a topological presheaf on `C`. -/
abbrev OpenSubpresheaf.toTopPresheaf {C : TopologicalCategory.{u, u}} {F : TopPresheaf C}
    [∀ A : C, T2Space (F.obj A).obj] (U : OpenSubpresheaf F) : TopPresheaf C where
  obj A := cgSubspace (F.obj A) (U.opens A : Set (F.obj A).obj)
  act A B :=
    cgSubspaceLift
      ((𝟙 (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B) ⊗ₘ
        cgSubspaceIncl (F.obj B) (U.opens B : Set (F.obj B).obj)) ≫ F.act A B)
      (fun p ↦ by
        change cgUnderlyingMap (F.act A B)
          (cgUnderlyingMap (𝟙 (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B) ⊗ₘ
            cgSubspaceIncl (F.obj B) (U.opens B : Set (F.obj B).obj)) p) ∈ U.opens A
        rw [cgUnderlyingMap_tensorHom]
        exact U.act_mem A B p.1 p.2.1 p.2.2)
  id_act A := by
    have hmono : ∀ {Y : CompactlyGeneratedWeakHausdorff.{u}}
        {g₁ g₂ : Y ⟶ cgSubspace (F.obj A) (U.opens A : Set (F.obj A).obj)},
        g₁ ≫ cgSubspaceIncl (F.obj A) _ = g₂ ≫ cgSubspaceIncl (F.obj A) _ → g₁ = g₂ := by
      intro Y g₁ g₂ h
      apply cgHom_ext
      intro y
      apply Subtype.ext
      exact congrArg (fun k ↦ cgUnderlyingMap k y) h
    apply hmono
    simp only [Category.assoc, cgSubspaceLift_comp_incl, Category.id_comp,
      MonoidalCategory.id_tensorHom]
    rw [← MonoidalCategory.whisker_exchange_assoc,
      ← MonoidalCategory.leftUnitor_inv_naturality_assoc, F.id_act A, Category.comp_id]
  comp_act A B D := by
    have hmono : ∀ {Y : CompactlyGeneratedWeakHausdorff.{u}}
        {g₁ g₂ : Y ⟶ cgSubspace (F.obj A) (U.opens A : Set (F.obj A).obj)},
        g₁ ≫ cgSubspaceIncl (F.obj A) _ = g₂ ≫ cgSubspaceIncl (F.obj A) _ → g₁ = g₂ := by
      intro Y g₁ g₂ h
      apply cgHom_ext
      intro y
      apply Subtype.ext
      exact congrArg (fun k ↦ cgUnderlyingMap k y) h
    apply hmono
    simp only [Category.assoc, cgSubspaceLift_comp_incl, MonoidalCategory.id_tensorHom]
    rw [← MonoidalCategory.whisker_exchange_assoc,
      ← MonoidalCategory.associator_inv_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, cgSubspaceLift_comp_incl,
      MonoidalCategory.whiskerLeft_comp_assoc, F.comp_act A B D]

/-- Canonical inclusion of an open subpresheaf into the ambient presheaf. -/
def OpenSubpresheaf.incl {C : TopologicalCategory.{u, u}} {F : TopPresheaf C}
    [∀ A : C, T2Space (F.obj A).obj] (U : OpenSubpresheaf F) :
    TopPresheafMap (𝟙 C) U.toTopPresheaf F where
  app A := cgSubspaceIncl (F.obj A) (U.opens A : Set (F.obj A).obj)
  naturality A B := by
    exact cgSubspaceLift_comp_incl _ _

/-- Inclusion between nested open subpresheaves. -/
def OpenSubpresheaf.inclOfLE {C : TopologicalCategory.{u, u}} {F : TopPresheaf C}
    [∀ A : C, T2Space (F.obj A).obj] {U V : OpenSubpresheaf F}
    (h : ∀ A : C, U.opens A ≤ V.opens A) :
    TopPresheafMap (𝟙 C) U.toTopPresheaf V.toTopPresheaf where
  app A := cgSubspaceLift (cgSubspaceIncl (F.obj A) _) (fun x ↦ h A (cgSubspaceVal x).2)
  naturality A B := by
    apply cgSubspace_hom_ext
    simp only [Category.assoc, cgSubspaceLift_comp_incl]
    apply cgHom_ext
    intro p
    change cgUnderlyingMap (F.act A B)
        (cgUnderlyingMap (𝟙 _ ⊗ₘ cgSubspaceIncl (F.obj B) (U.opens B : Set (F.obj B).obj)) p) =
      cgUnderlyingMap (F.act A B)
        (cgUnderlyingMap (𝟙 _ ⊗ₘ cgSubspaceIncl (F.obj B) (V.opens B : Set (F.obj B).obj))
          (cgUnderlyingMap (𝟙 (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B) ⊗ₘ
            cgSubspaceLift (cgSubspaceIncl (F.obj B) (U.opens B : Set (F.obj B).obj))
              (fun x ↦ h B (cgSubspaceVal x).2)) p))
    rw [cgUnderlyingMap_tensorHom, cgUnderlyingMap_tensorHom, cgUnderlyingMap_tensorHom]
    rfl

/-- Restriction of a presheaf map `τ : TopPresheafMap Φ F G` to open subpresheaves. -/
def OpenSubpresheaf.mapOfImage {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D}
    [∀ A : C, T2Space (F.obj A).obj] [∀ B : D, T2Space (G.obj B).obj]
    (τ : TopPresheafMap Φ F G) (U : OpenSubpresheaf F) (V : OpenSubpresheaf G)
    (hτ : ∀ (A : C) (x : (F.obj A).obj), x ∈ U.opens A →
      cgUnderlyingMap (τ.app A) x ∈ V.opens (Φ.obj A)) :
    TopPresheafMap Φ U.toTopPresheaf V.toTopPresheaf where
  app A := cgSubspaceLift (cgSubspaceIncl (F.obj A) _ ≫ τ.app A)
    (fun x ↦ hτ A (cgSubspaceVal x).1 (cgSubspaceVal x).2)
  naturality A B := by
    apply cgSubspace_hom_ext
    apply cgHom_ext
    intro p
    have hnat := congrArg (fun k ↦ cgUnderlyingMap k (p.1, (cgSubspaceVal p.2).1)) (τ.naturality A B)
    change cgUnderlyingMap (τ.app A)
        (cgUnderlyingMap (F.act A B)
          (cgUnderlyingMap (𝟙 _ ⊗ₘ cgSubspaceIncl (F.obj B) (U.opens B : Set (F.obj B).obj)) p)) =
      cgUnderlyingMap (G.act (Φ.obj A) (Φ.obj B))
        (cgUnderlyingMap (𝟙 _ ⊗ₘ cgSubspaceIncl (G.obj (Φ.obj B)) (V.opens (Φ.obj B) : Set (G.obj (Φ.obj B)).obj))
          (cgUnderlyingMap (Φ.map A B ⊗ₘ
            cgSubspaceLift (cgSubspaceIncl (F.obj B) (U.opens B : Set (F.obj B).obj) ≫ τ.app B)
              (fun x ↦ hτ B (cgSubspaceVal x).1 (cgSubspaceVal x).2)) p))
    rw [cgUnderlyingMap_tensorHom, cgUnderlyingMap_tensorHom, cgUnderlyingMap_tensorHom]
    change cgUnderlyingMap (τ.app A) (cgUnderlyingMap (F.act A B) (p.1, (cgSubspaceVal p.2).1)) =
      cgUnderlyingMap (G.act (Φ.obj A) (Φ.obj B))
        (cgUnderlyingMap (Φ.map A B ⊗ₘ τ.app B) (p.1, (cgSubspaceVal p.2).1)) at hnat
    rw [cgUnderlyingMap_tensorHom] at hnat
    exact hnat

theorem OpenSubpresheaf.overOfPresheafMap_inclOfLE_refl {C : TopologicalCategory.{u, u}}
    {F : TopPresheaf C} [∀ A : C, T2Space (F.obj A).obj] (U : OpenSubpresheaf F) :
    overOfPresheafMap (OpenSubpresheaf.inclOfLE (fun A ↦ le_refl (U.opens A))) =
      𝟙 (overOfPresheaf C U.toTopPresheaf).left := by
  rw [← overOfPresheafMap_id U.toTopPresheaf]
  refine overOfPresheafMap_congr _ _ rfl fun A ↦ ?_
  refine Eq.trans ?_ (Category.comp_id _).symm
  apply cgHom_ext
  intro x
  rfl

theorem OpenSubpresheaf.overOfPresheafMap_inclOfLE_comp {C : TopologicalCategory.{u, u}}
    {F : TopPresheaf C} [∀ A : C, T2Space (F.obj A).obj] {U V W : OpenSubpresheaf F}
    (h₁ : ∀ A, U.opens A ≤ V.opens A) (h₂ : ∀ A, V.opens A ≤ W.opens A) :
    overOfPresheafMap (OpenSubpresheaf.inclOfLE h₁) ≫
        overOfPresheafMap (OpenSubpresheaf.inclOfLE h₂) =
      overOfPresheafMap (OpenSubpresheaf.inclOfLE (fun A ↦ (h₁ A).trans (h₂ A))) := by
  rw [← overOfPresheafMap_comp]
  refine overOfPresheafMap_congr _ _ (Category.id_comp (𝟙 C)) fun A ↦ ?_
  change _ = (OpenSubpresheaf.inclOfLE (fun A ↦ (h₁ A).trans (h₂ A))).app A ≫ 𝟙 _
  refine Eq.trans ?_ (Category.comp_id _).symm
  apply cgHom_ext
  intro x
  rfl

theorem OpenSubpresheaf.overOfPresheafMap_inclOfLE_comp_incl {C : TopologicalCategory.{u, u}}
    {F : TopPresheaf C} [∀ A : C, T2Space (F.obj A).obj] {U V : OpenSubpresheaf F}
    (h : ∀ A, U.opens A ≤ V.opens A) :
    overOfPresheafMap (OpenSubpresheaf.inclOfLE h) ≫ overOfPresheafMap V.incl =
      overOfPresheafMap U.incl := by
  rw [← overOfPresheafMap_comp]
  refine overOfPresheafMap_congr _ _ (Category.id_comp (𝟙 C)) fun A ↦ ?_
  change _ = U.incl.app A ≫ 𝟙 _
  refine Eq.trans ?_ (Category.comp_id _).symm
  apply cgHom_ext
  intro x
  rfl

private theorem presheafCoverBorel_ι_eq {C : TopologicalCategory.{u, u}} {F : TopPresheaf C}
    [∀ A : C, T2Space (F.obj A).obj] {P : Type u} [PartialOrder P]
    (χ : P → OpenSubpresheaf F) {r : SimplexCategoryᵒᵖ} {X : SSet.{u}}
    {c₁ c₂ : (nerve P).obj r} (hc : c₁ = c₂)
    (f₁ : X ⟶ (overOfPresheaf C (χ (nerveObjZero c₁)).toTopPresheaf).left)
    (f₂ : X ⟶ (overOfPresheaf C (χ (nerveObjZero c₂)).toTopPresheaf).left)
    (hf : HEq f₁ f₂) :
    f₁ ≫ Sigma.ι (fun c' : (nerve P).obj r ↦
        (overOfPresheaf C (χ (nerveObjZero c')).toTopPresheaf).left) c₁ =
    f₂ ≫ Sigma.ι (fun c' : (nerve P).obj r ↦
        (overOfPresheaf C (χ (nerveObjZero c')).toTopPresheaf).left) c₂ := by
  subst hc
  cases eq_of_heq hf
  rfl

/-- The Borel simplicial object in `Over (topologicalNerve C)` associated to a monotone poset-indexed
family of open subpresheaves `χ : P → OpenSubpresheaf F`. -/
def presheafCoverBorel {C : TopologicalCategory.{u, u}} {F : TopPresheaf C}
    [∀ A : C, T2Space (F.obj A).obj] {P : Type u} [PartialOrder P]
    (χ : P → OpenSubpresheaf F)
    (hχ : ∀ ⦃p q : P⦄, p ≤ q → ∀ A : C, (χ p).opens A ≤ (χ q).opens A) :
    SimplexCategoryᵒᵖ ⥤ Over (topologicalNerve C) where
  obj r := Over.mk (Sigma.desc fun c : (nerve P).obj r ↦
    (overOfPresheaf C (χ (nerveObjZero c)).toTopPresheaf).hom)
  map {r₁ r₂} α := Over.homMk
    (Sigma.desc fun c : (nerve P).obj r₁ ↦
      overOfPresheafMap
        (OpenSubpresheaf.inclOfLE (hχ (nerveObj_le c (Fin.zero_le (α.unop.toOrderHom 0))))) ≫
      Sigma.ι (fun c' : (nerve P).obj r₂ ↦
        (overOfPresheaf C (χ (nerveObjZero c')).toTopPresheaf).left) ((nerve P).map α c))
    (by
      apply Sigma.hom_ext
      intro c
      dsimp only [Over.mk_left, Over.mk_hom]
      refine (Sigma.ι_comp_desc_assoc _ c _).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (overOfPresheafMap _ ≫ ·)
        (Sigma.ι_comp_desc (fun c' : (nerve P).obj r₂ ↦
          (overOfPresheaf C (χ (nerveObjZero c')).toTopPresheaf).hom)
          ((nerve P).map α c))).trans ?_
      refine (overOfPresheafMap_w _).trans ?_
      rw [show topologicalNerveMap (𝟙 C) = 𝟙 _ from topologicalNerveFunctor.map_id C,
        Category.comp_id]
      exact (Sigma.ι_comp_desc (fun c' : (nerve P).obj r₁ ↦
        (overOfPresheaf C (χ (nerveObjZero c')).toTopPresheaf).hom) c).symm)
  map_id r := by
    ext1
    dsimp only [Over.comp_left, Over.id_left, Over.homMk_left, Over.mk_left]
    apply Sigma.hom_ext
    intro c
    rw [Category.comp_id]
    have h1 : Sigma.ι (fun c' : (nerve P).obj r ↦
          (overOfPresheaf C (χ (nerveObjZero c')).toTopPresheaf).left) c ≫
        Sigma.desc (fun c' : (nerve P).obj r ↦
          overOfPresheafMap (OpenSubpresheaf.inclOfLE
            (hχ (nerveObj_le c' (Fin.zero_le ((𝟙 r).unop.toOrderHom 0))))) ≫
          Sigma.ι (fun c'' : (nerve P).obj r ↦
            (overOfPresheaf C (χ (nerveObjZero c'')).toTopPresheaf).left) ((nerve P).map (𝟙 r) c')) =
        overOfPresheafMap (OpenSubpresheaf.inclOfLE
            (hχ (nerveObj_le c (Fin.zero_le ((𝟙 r).unop.toOrderHom 0))))) ≫
          Sigma.ι (fun c'' : (nerve P).obj r ↦
            (overOfPresheaf C (χ (nerveObjZero c'')).toTopPresheaf).left) ((nerve P).map (𝟙 r) c) :=
      Sigma.ι_comp_desc _ c
    refine h1.trans ?_
    have hEq : (nerve P).map (𝟙 r) c = c := ConcreteCategory.congr_hom ((nerve P).map_id r) c
    refine (presheafCoverBorel_ι_eq χ hEq _ (𝟙 _) ?_).trans (Category.id_comp _)
    exact heq_of_eq (OpenSubpresheaf.overOfPresheafMap_inclOfLE_refl _)
  map_comp {r₁ r₂ r₃} α β := by
    ext1
    dsimp only [Over.comp_left, Over.homMk_left, Over.mk_left]
    apply Sigma.hom_ext
    intro c
    have hL : Sigma.ι _ c ≫ Sigma.desc (fun c' : (nerve P).obj r₁ ↦
        overOfPresheafMap (OpenSubpresheaf.inclOfLE
          (hχ (nerveObj_le c' (Fin.zero_le ((α ≫ β).unop.toOrderHom 0))))) ≫
        Sigma.ι (fun c'' : (nerve P).obj r₃ ↦
          (overOfPresheaf C (χ (nerveObjZero c'')).toTopPresheaf).left) ((nerve P).map (α ≫ β) c')) =
      overOfPresheafMap (OpenSubpresheaf.inclOfLE
          (hχ (nerveObj_le c (Fin.zero_le ((α ≫ β).unop.toOrderHom 0))))) ≫
        Sigma.ι (fun c'' : (nerve P).obj r₃ ↦
          (overOfPresheaf C (χ (nerveObjZero c'')).toTopPresheaf).left) ((nerve P).map (α ≫ β) c) :=
      Sigma.ι_comp_desc _ c
    have hR : Sigma.ι _ c ≫
        Sigma.desc (fun c' : (nerve P).obj r₁ ↦
          overOfPresheafMap (OpenSubpresheaf.inclOfLE
            (hχ (nerveObj_le c' (Fin.zero_le (α.unop.toOrderHom 0))))) ≫
          Sigma.ι (fun c'' : (nerve P).obj r₂ ↦
            (overOfPresheaf C (χ (nerveObjZero c'')).toTopPresheaf).left) ((nerve P).map α c')) ≫
        Sigma.desc (fun c' : (nerve P).obj r₂ ↦
          overOfPresheafMap (OpenSubpresheaf.inclOfLE
            (hχ (nerveObj_le c' (Fin.zero_le (β.unop.toOrderHom 0))))) ≫
          Sigma.ι (fun c'' : (nerve P).obj r₃ ↦
            (overOfPresheaf C (χ (nerveObjZero c'')).toTopPresheaf).left) ((nerve P).map β c')) =
      (overOfPresheafMap (OpenSubpresheaf.inclOfLE
          (hχ (nerveObj_le c (Fin.zero_le (α.unop.toOrderHom 0))))) ≫
        overOfPresheafMap (OpenSubpresheaf.inclOfLE
          (hχ (nerveObj_le ((nerve P).map α c) (Fin.zero_le (β.unop.toOrderHom 0)))))) ≫
        Sigma.ι (fun c'' : (nerve P).obj r₃ ↦
          (overOfPresheaf C (χ (nerveObjZero c'')).toTopPresheaf).left)
          ((nerve P).map β ((nerve P).map α c)) := by
      rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, ← Category.assoc]
    refine hL.trans (Eq.trans ?_ hR.symm)
    rw [OpenSubpresheaf.overOfPresheafMap_inclOfLE_comp]
    have hEq : (nerve P).map (α ≫ β) c = (nerve P).map β ((nerve P).map α c) :=
      ConcreteCategory.congr_hom ((nerve P).map_comp α β) c
    exact presheafCoverBorel_ι_eq χ hEq _ _ (heq_of_eq rfl)

theorem rightFibrations_presheafCoverBorel_obj {C : TopologicalCategory.{u, u}} {F : TopPresheaf C}
    [∀ A : C, T2Space (F.obj A).obj] {P : Type u} [PartialOrder P]
    (χ : P → OpenSubpresheaf F)
    (hχ : ∀ ⦃p q : P⦄, p ≤ q → ∀ A : C, (χ p).opens A ≤ (χ q).opens A)
    (r : SimplexCategoryᵒᵖ) :
    rightFibrations ((presheafCoverBorel χ hχ).obj r).hom :=
  rightFibrations_sigmaDesc _ _ fun c ↦ rightFibrations_overOfPresheaf C (χ (nerveObjZero c)).toTopPresheaf

/-- The augmentation natural transformation from `presheafCoverBorel χ hχ` to the constant diagram
at `overOfPresheaf C F`. -/
def presheafCoverBorelToOverNat {C : TopologicalCategory.{u, u}} {F : TopPresheaf C}
    [∀ A : C, T2Space (F.obj A).obj] {P : Type u} [PartialOrder P]
    (χ : P → OpenSubpresheaf F)
    (hχ : ∀ ⦃p q : P⦄, p ≤ q → ∀ A : C, (χ p).opens A ≤ (χ q).opens A) :
    presheafCoverBorel χ hχ ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (overOfPresheaf C F) where
  app r := Over.homMk
    (Sigma.desc fun c : (nerve P).obj r ↦ overOfPresheafMap (χ (nerveObjZero c)).incl)
    (by
      apply Sigma.hom_ext
      intro c
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, overOfPresheafMap_w,
        show topologicalNerveMap (𝟙 C) = 𝟙 _ from topologicalNerveFunctor.map_id C,
        Category.comp_id])
  naturality {r₁ r₂} α := by
    ext1
    apply Sigma.hom_ext
    intro c
    simp only [Over.comp_left, Functor.const_obj_map, Category.comp_id]
    dsimp [presheafCoverBorel]
    rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc,
      OpenSubpresheaf.overOfPresheafMap_inclOfLE_comp_incl]

/-- The canonical augmentation map `diagonalOver (presheafCoverBorel χ hχ) ⟶ overOfPresheaf C F`
in `Over (topologicalNerve C)`. -/
def presheafCoverBorelToOver {C : TopologicalCategory.{u, u}} {F : TopPresheaf C}
    [∀ A : C, T2Space (F.obj A).obj] {P : Type u} [PartialOrder P]
    (χ : P → OpenSubpresheaf F)
    (hχ : ∀ ⦃p q : P⦄, p ≤ q → ∀ A : C, (χ p).opens A ≤ (χ q).opens A) :
    diagonalOver (presheafCoverBorel χ hχ) ⟶ overOfPresheaf C F :=
  diagonalOverMap (presheafCoverBorelToOverNat χ hχ) ≫ (isoDiagonalOverConst (overOfPresheaf C F)).inv

/-! ### Pullback of coproducts in `SSet` and Borel gluing proof -/

private def ssetCoproductEvalIso {I : Type u} (E : I → SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (∐ E).obj n ≅ Σ i : I, (E i).obj n :=
  (Limits.colimitObjIsoColimitCompEvaluation (Discrete.functor E) n) ≪≫
    (Limits.HasColimit.isoOfNatIso
      (Discrete.natIso
        (F := Discrete.functor E ⋙ (CategoryTheory.evaluation _ _).obj n)
        (G := Discrete.functor fun i ↦ (E i).obj n) fun _ ↦ Iso.refl _)) ≪≫
    (Types.coproductIso fun i ↦ (E i).obj n)

private theorem ssetCoproductEvalIso_ι {I : Type u} (E : I → SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (i : I) (x : (E i).obj n) :
    (ssetCoproductEvalIso E n).hom ((Sigma.ι E i).app n x) = ⟨i, x⟩ := by
  have h : (Sigma.ι E i).app n ≫ (ssetCoproductEvalIso E n).hom =
      TypeCat.ofHom (fun t ↦ (⟨i, t⟩ : Σ j : I, (E j).obj n)) := by
    dsimp only [ssetCoproductEvalIso, Sigma.ι]
    rw [Iso.trans_hom, ← Category.assoc, colimitObjIsoColimitCompEvaluation_ι_app_hom,
      Iso.trans_hom, ← Category.assoc, HasColimit.ι_isoOfNatIso_hom]
    simp only [Discrete.natIso_hom_app, Iso.refl_hom, Category.id_comp, Types.coproductIso]
    exact colimit.ι_desc _ _
  exact ConcreteCategory.congr_hom h x

/-- In `SSet`, coproducts commute with pullbacks. -/
private def sigmaPullbackIso {I : Type u} {E : I → SSet.{u}} {B T : SSet.{u}}
    (p : ∀ i, E i ⟶ B) (g : T ⟶ B) :
    (∐ fun i ↦ pullback (p i) g) ≅ pullback (Sigma.desc p) g := by
  let hom : (∐ fun i ↦ pullback (p i) g) ⟶ pullback (Sigma.desc p) g :=
    Sigma.desc fun i ↦ pullback.lift (pullback.fst _ _ ≫ Sigma.ι E i) (pullback.snd _ _)
      (by rw [Category.assoc, Sigma.ι_comp_desc]; exact pullback.condition)
  have hbij : ∀ n : SimplexCategoryᵒᵖ, Function.Bijective (hom.app n) := by
    intro n
    let pbIso (i : I) :=
      (Limits.PreservesPullback.iso ((CategoryTheory.evaluation _ _).obj n) (p i) g) ≪≫
        Types.pullbackIsoPullback ((p i).app n) (g.app n)
    let pbTot :=
      (Limits.PreservesPullback.iso ((CategoryTheory.evaluation _ _).obj n) (Sigma.desc p) g) ≪≫
        Types.pullbackIsoPullback ((Sigma.desc p).app n) (g.app n)
    have hpbTot_fst (z : (pullback (Sigma.desc p) g).obj n) :
        (pbTot.hom z).1.1 = (pullback.fst (Sigma.desc p) g).app n z := by
      have h1 := ConcreteCategory.congr_hom
        (Limits.PreservesPullback.iso_hom_fst ((CategoryTheory.evaluation _ _).obj n)
          (Sigma.desc p) g) z
      exact (Types.pullbackIsoPullback_hom_fst ((Sigma.desc p).app n) (g.app n) _).trans h1
    have hpbTot_snd (z : (pullback (Sigma.desc p) g).obj n) :
        (pbTot.hom z).1.2 = (pullback.snd (Sigma.desc p) g).app n z := by
      have h1 := ConcreteCategory.congr_hom
        (Limits.PreservesPullback.iso_hom_snd ((CategoryTheory.evaluation _ _).obj n)
          (Sigma.desc p) g) z
      exact (Types.pullbackIsoPullback_hom_snd ((Sigma.desc p).app n) (g.app n) _).trans h1
    have hpb_fst (i : I) (w : (pullback (p i) g).obj n) :
        ((pbIso i).hom w).1.1 = (pullback.fst (p i) g).app n w := by
      have h1 := ConcreteCategory.congr_hom
        (Limits.PreservesPullback.iso_hom_fst ((CategoryTheory.evaluation _ _).obj n) (p i) g) w
      exact (Types.pullbackIsoPullback_hom_fst ((p i).app n) (g.app n) _).trans h1
    have hpb_snd (i : I) (w : (pullback (p i) g).obj n) :
        ((pbIso i).hom w).1.2 = (pullback.snd (p i) g).app n w := by
      have h1 := ConcreteCategory.congr_hom
        (Limits.PreservesPullback.iso_hom_snd ((CategoryTheory.evaluation _ _).obj n) (p i) g) w
      exact (Types.pullbackIsoPullback_hom_snd ((p i).app n) (g.app n) _).trans h1
    constructor
    · intro x₁ x₂ h
      rcases h₁ : (ssetCoproductEvalIso (fun i ↦ pullback (p i) g) n).hom x₁ with ⟨i₁, w₁⟩
      rcases h₂ : (ssetCoproductEvalIso (fun i ↦ pullback (p i) g) n).hom x₂ with ⟨i₂, w₂⟩
      have hx₁ : x₁ = (Sigma.ι (fun i ↦ pullback (p i) g) i₁).app n w₁ := by
        apply (ConcreteCategory.bijective_of_isIso (ssetCoproductEvalIso _ n).hom).1
        rw [ssetCoproductEvalIso_ι, h₁]
      have hx₂ : x₂ = (Sigma.ι (fun i ↦ pullback (p i) g) i₂).app n w₂ := by
        apply (ConcreteCategory.bijective_of_isIso (ssetCoproductEvalIso _ n).hom).1
        rw [ssetCoproductEvalIso_ι, h₂]
      rw [hx₁, hx₂] at h ⊢
      have hfst : (Sigma.ι E i₁).app n ((pullback.fst (p i₁) g).app n w₁) =
          (Sigma.ι E i₂).app n ((pullback.fst (p i₂) g).app n w₂) := by
        have h1 : (pullback.fst (Sigma.desc p) g).app n (hom.app n
            ((Sigma.ι (fun i ↦ pullback (p i) g) i₁).app n w₁)) =
            (Sigma.ι E i₁).app n ((pullback.fst (p i₁) g).app n w₁) := by
          change (Sigma.ι (fun i ↦ pullback (p i) g) i₁ ≫ hom ≫ pullback.fst _ _).app n w₁ = _
          simp [hom]
        have h2 : (pullback.fst (Sigma.desc p) g).app n (hom.app n
            ((Sigma.ι (fun i ↦ pullback (p i) g) i₂).app n w₂)) =
            (Sigma.ι E i₂).app n ((pullback.fst (p i₂) g).app n w₂) := by
          change (Sigma.ι (fun i ↦ pullback (p i) g) i₂ ≫ hom ≫ pullback.fst _ _).app n w₂ = _
          simp [hom]
        rw [← h1, ← h2, h]
      have hsnd : (pullback.snd (p i₁) g).app n w₁ = (pullback.snd (p i₂) g).app n w₂ := by
        have h1 : (pullback.snd (Sigma.desc p) g).app n (hom.app n
            ((Sigma.ι (fun i ↦ pullback (p i) g) i₁).app n w₁)) =
            (pullback.snd (p i₁) g).app n w₁ := by
          change (Sigma.ι (fun i ↦ pullback (p i) g) i₁ ≫ hom ≫ pullback.snd _ _).app n w₁ = _
          simp [hom]
        have h2 : (pullback.snd (Sigma.desc p) g).app n (hom.app n
            ((Sigma.ι (fun i ↦ pullback (p i) g) i₂).app n w₂)) =
            (pullback.snd (p i₂) g).app n w₂ := by
          change (Sigma.ι (fun i ↦ pullback (p i) g) i₂ ≫ hom ≫ pullback.snd _ _).app n w₂ = _
          simp [hom]
        rw [← h1, ← h2, h]
      have hsig : (⟨i₁, (pullback.fst (p i₁) g).app n w₁⟩ : Σ i, (E i).obj n) =
          ⟨i₂, (pullback.fst (p i₂) g).app n w₂⟩ := by
        rw [← ssetCoproductEvalIso_ι, ← ssetCoproductEvalIso_ι, hfst]
      have hi : i₁ = i₂ := congrArg Sigma.fst hsig
      subst hi
      have he : (pullback.fst (p i₁) g).app n w₁ = (pullback.fst (p i₁) g).app n w₂ :=
        eq_of_heq (Sigma.ext_iff.mp hsig).2
      have hw : w₁ = w₂ := by
        apply (ConcreteCategory.bijective_of_isIso (pbIso i₁).hom).1
        apply Subtype.ext
        apply Prod.ext
        · rw [hpb_fst, hpb_fst, he]
        · rw [hpb_snd, hpb_snd, hsnd]
      rw [hw]
    · intro z
      rcases hz : (ssetCoproductEvalIso E n).hom ((pullback.fst (Sigma.desc p) g).app n z) with ⟨i, e⟩
      have he_eq : (Sigma.ι E i).app n e = (pullback.fst (Sigma.desc p) g).app n z := by
        apply (ConcreteCategory.bijective_of_isIso (ssetCoproductEvalIso E n).hom).1
        rw [ssetCoproductEvalIso_ι, hz]
      have hcond : (p i).app n e = g.app n ((pullback.snd (Sigma.desc p) g).app n z) := by
        have h1 : (p i).app n e = (Sigma.desc p).app n ((Sigma.ι E i).app n e) := by
          change (p i).app n e = (Sigma.ι E i ≫ Sigma.desc p).app n e
          rw [Sigma.ι_comp_desc]
        rw [h1, he_eq]
        exact ConcreteCategory.congr_hom
          (congrArg (fun k : pullback (Sigma.desc p) g ⟶ B ↦ k.app n) pullback.condition) z
      let w : (pullback (p i) g).obj n :=
        (pbIso i).inv ⟨(e, (pullback.snd (Sigma.desc p) g).app n z), hcond⟩
      refine ⟨(Sigma.ι (fun j ↦ pullback (p j) g) i).app n w, ?_⟩
      apply (ConcreteCategory.bijective_of_isIso pbTot.hom).1
      apply Subtype.ext
      apply Prod.ext
      · rw [hpbTot_fst, hpbTot_fst]
        have h1 : (pullback.fst (Sigma.desc p) g).app n (hom.app n
            ((Sigma.ι (fun j ↦ pullback (p j) g) i).app n w)) =
            (Sigma.ι E i).app n ((pullback.fst (p i) g).app n w) := by
          change (Sigma.ι (fun j ↦ pullback (p j) g) i ≫ hom ≫ pullback.fst _ _).app n w = _
          simp [hom]
        rw [h1, ← hpb_fst]
        have hw' : (pbIso i).hom w = ⟨(e, (pullback.snd (Sigma.desc p) g).app n z), hcond⟩ :=
          ConcreteCategory.congr_hom (pbIso i).inv_hom_id _
        rw [hw']
        exact he_eq
      · rw [hpbTot_snd, hpbTot_snd]
        have h1 : (pullback.snd (Sigma.desc p) g).app n (hom.app n
            ((Sigma.ι (fun j ↦ pullback (p j) g) i).app n w)) =
            (pullback.snd (p i) g).app n w := by
          change (Sigma.ι (fun j ↦ pullback (p j) g) i ≫ hom ≫ pullback.snd _ _).app n w = _
          simp [hom]
        rw [h1, ← hpb_snd]
        have hw' : (pbIso i).hom w = ⟨(e, (pullback.snd (Sigma.desc p) g).app n z), hcond⟩ :=
          ConcreteCategory.congr_hom (pbIso i).inv_hom_id _
        rw [hw']
  have : ∀ n : SimplexCategoryᵒᵖ, IsIso (hom.app n) := fun n ↦
    (isIso_iff_bijective (hom.app n)).2 (hbij n)
  have : IsIso hom := NatIso.isIso_of_isIso_app hom
  exact asIso hom

private theorem sigmaPullbackIso_hom_ι {I : Type u} {E : I → SSet.{u}} {B T : SSet.{u}}
    (p : ∀ i, E i ⟶ B) (g : T ⟶ B) (i : I) :
    Sigma.ι (fun j ↦ pullback (p j) g) i ≫ (sigmaPullbackIso p g).hom =
      pullback.lift (pullback.fst _ _ ≫ Sigma.ι E i) (pullback.snd _ _)
        (by rw [Category.assoc, Sigma.ι_comp_desc]; exact pullback.condition) := by
  dsimp [sigmaPullbackIso]
  exact Sigma.ι_comp_desc _ i

/-- The bisimplicial set of vertex fibers of `presheafCoverBorel χ hχ` over `A : C`. -/
private def presheafCoverFiberBisimplicial {C : TopologicalCategory.{u, u}} {F : TopPresheaf C}
    [∀ A : C, T2Space (F.obj A).obj] {P : Type u} [PartialOrder P]
    (χ : P → OpenSubpresheaf F)
    (hχ : ∀ ⦃p q : P⦄, p ≤ q → ∀ A : C, (χ p).opens A ≤ (χ q).opens A)
    (A : C) : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  presheafCoverBorel χ hχ ⋙
    Over.pullback (SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex C A)) ⋙ Over.forget _

private theorem isPullback_diagonal_presheafCoverFiber {C : TopologicalCategory.{u, u}}
    {F : TopPresheaf C} [∀ A : C, T2Space (F.obj A).obj] {P : Type u} [PartialOrder P]
    (χ : P → OpenSubpresheaf F)
    (hχ : ∀ ⦃p q : P⦄, p ≤ q → ∀ A : C, (χ p).opens A ≤ (χ q).opens A)
    (A : C) :
    IsPullback
      (diagonal.map
        { app := fun r ↦ pullback.fst ((presheafCoverBorel χ hχ).obj r).hom
            (SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex C A))
          naturality := fun _ _ _ ↦
            pullback.lift_fst _ _ _ })
      (diagonalOver (presheafCoverBorel χ hχ ⋙
        Over.pullback (SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex C A)))).hom
      (diagonalOver (presheafCoverBorel χ hχ)).hom
      (SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex C A)) :=
  IsPullback.of_forall_isPullback_app fun n ↦
    (IsPullback.of_hasPullback ((presheafCoverBorel χ hχ).obj n).hom
      (SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex C A))).app n

/-- Dugger's diagonal weak equivalence helper. -/
theorem simplicialGeometricWeakEquivalences_diagonal_map
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y)
    (hf : ∀ n, simplicialGeometricWeakEquivalences (f.app n)) :
    simplicialGeometricWeakEquivalences (diagonal.map f) := by
  let := kanQuillenModelCategory.{u}
  exact (HomotopicalAlgebra.weakEquivalence_iff _).1
    (WeakExponentialLimit.Dugger.bisimplicialDiagonal_map_weakEquivalence f
      fun m ↦ (HomotopicalAlgebra.weakEquivalence_iff _).2 (hf m))

/-- Borel gluing theorem for a poset-indexed monotone family of open subpresheaves: if the open
subpresheaves cover `F.obj A` for every `A : C` and every small singular simplex of `F.obj A`
has weakly contractible cover poset nerve, then `presheafCoverBorelToOver χ hχ` is a weak homotopy
equivalence. -/
theorem simplicialGeometricWeakEquivalences_presheafCoverBorelToOver
    {C : TopologicalCategory.{u, u}} {F : TopPresheaf C}
    [∀ A : C, T2Space (F.obj A).obj] {P : Type u} [PartialOrder P]
    (χ : P → OpenSubpresheaf F)
    (hχ : ∀ ⦃p q : P⦄, p ≤ q → ∀ A : C, (χ p).opens A ≤ (χ q).opens A)
    (hcov : ∀ (A : C) (x : (F.obj A).obj), ∃ p : P, x ∈ (χ p).opens A)
    (hfib : ∀ (A : C) (s : SimplexCategoryᵒᵖ)
      (σ : (TopCat.toSSet.obj (TopCat.of (F.obj A).obj)).obj s),
      (∃ p : P, Set.range σ.down.hom ⊆ ((χ p).opens A : Set (F.obj A).obj)) →
      IsWeaklyContractible
        (nerve { p : P // Set.range σ.down.hom ⊆ ((χ p).opens A : Set (F.obj A).obj) })) :
    simplicialGeometricWeakEquivalences (presheafCoverBorelToOver χ hχ).left := by
  have : (topologicalNerve C).Quasicategory := topologicalNerve_quasicategory C
  refine simplicialGeometricWeakEquivalences_diagonalOver_of_fibers
    (presheafCoverBorel χ hχ)
    (rightFibrations_presheafCoverBorel_obj χ hχ)
    (overOfPresheaf C F)
    (rightFibrations_overOfPresheaf C F)
    (presheafCoverBorelToOver χ hχ) fun x ↦ ?_
  obtain ⟨A, rfl⟩ : ∃ A : C, topNerveVertex C A = x :=
    ⟨coherentNerveVertexEquiv (EnrichedCat.of SSet.{u} (singularEnrichment C)) x,
      Equiv.symm_apply_apply _ x⟩
  let χA : P → TopologicalSpace.Opens (F.obj A).obj := fun p ↦ (χ p).opens A
  have hχA : Monotone χA := fun _ _ h ↦ hχ h A
  let η : openCoverBorel χA hχA ⟶ presheafCoverFiberBisimplicial χ hχ A :=
    { app := fun r ↦
        (Limits.Sigma.map fun c : (nerve P).obj r ↦
          (toSSetSubspaceIsoCgSingular (F.obj A) (χA (nerveObjZero c) : Set (F.obj A).obj)).hom ≫
            presheafFiberComparison C (χ (nerveObjZero c)).toTopPresheaf A) ≫
        (sigmaPullbackIso
          (fun c : (nerve P).obj r ↦ (overOfPresheaf C (χ (nerveObjZero c)).toTopPresheaf).hom)
          (SSet.const (topNerveVertex C A))).hom
      naturality := fun r₁ r₂ α ↦ by
        apply Sigma.hom_ext
        intro c
        rw [← Category.assoc, openCoverBorel_map_ι, Category.assoc, Limits.Sigma.ι_map_assoc,
          Limits.Sigma.ι_map_assoc, sigmaPullbackIso_hom_ι,
          sigmaPullbackIso_hom_ι_assoc]
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst]
          have hpb :
              ((Over.pullback (SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex C A))).map
                ((presheafCoverBorel χ hχ).map α)).left ≫
                pullback.fst ((presheafCoverBorel χ hχ).obj r₂).hom
                  (SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex C A)) =
              pullback.fst ((presheafCoverBorel χ hχ).obj r₁).hom
                (SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex C A)) ≫
                ((presheafCoverBorel χ hχ).map α).left :=
            pullback.lift_fst _ _ _
          change _ ≫ pullback.fst _ _ = _ ≫ _ ≫ _ ≫
            ((Over.pullback (SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex C A))).map
              ((presheafCoverBorel χ hχ).map α)).left ≫ pullback.fst _ _
          rw [hpb, pullback.lift_fst_assoc, Category.assoc]
          dsimp only [presheafCoverBorel]
          rw [Sigma.ι_comp_desc]
          have hnat1 := toSSetSubspaceIsoCgSingular_naturality (X := F.obj A)
            (hχ (nerveObj_le c (Fin.zero_le (α.unop.toOrderHom 0))) A)
          have hnat2 := presheafFiberComparison_naturality_fst
            (OpenSubpresheaf.inclOfLE (hχ (nerveObj_le c (Fin.zero_le (α.unop.toOrderHom 0))))) A
          rw [reassoc_of% hnat1, reassoc_of% hnat2]
          rfl
        · ext ⟨⟨m⟩⟩ s
          exact Subsingleton.elim _ _ }
  have hη_we : simplicialGeometricWeakEquivalences (diagonal.map η) := by
    refine simplicialGeometricWeakEquivalences_diagonal_map η fun r ↦ ?_
    refine simplicialGeometricWeakEquivalences.comp_mem _ _ ?_
      (simplicialGeometricWeakEquivalences.of_isIso _)
    refine simplicialGeometricWeakEquivalences_sigmaMap _ fun c ↦ ?_
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences_presheafFiberComparison C
        (χ (nerveObjZero c)).toTopPresheaf A)
  let pbDiag := isPullback_diagonal_presheafCoverFiber χ hχ A
  have hcomp_eq :
      diagonal.map η ≫ pbDiag.isoPullback.hom ≫
        vertexFiberMap (diagonalOver (presheafCoverBorel χ hχ)).hom (overOfPresheaf C F).hom
          (presheafCoverBorelToOver χ hχ).left (Over.w (presheafCoverBorelToOver χ hχ))
          (SSet.const (topNerveVertex C A)) =
      openCoverBorelToSmall χA hχA ≫ (smallSimplices χA).ι ≫
        (cgSingularIso.app (F.obj A)).inv ≫ presheafFiberComparison C F A := by
    apply pullback.hom_ext
    · ext n s
      have hfst_lhs : (diagonal.map η ≫ pbDiag.isoPullback.hom ≫
          vertexFiberMap (diagonalOver (presheafCoverBorel χ hχ)).hom (overOfPresheaf C F).hom
            (presheafCoverBorelToOver χ hχ).left (Over.w (presheafCoverBorelToOver χ hχ))
            (SSet.const (topNerveVertex C A)) ≫ pullback.fst _ _).app n =
          (η.app n ≫ pullback.fst _ _ ≫
            ((presheafCoverBorelToOverNat χ hχ).app n).left).app n := by
        have h1 : vertexFiberMap (diagonalOver (presheafCoverBorel χ hχ)).hom (overOfPresheaf C F).hom
            (presheafCoverBorelToOver χ hχ).left (Over.w (presheafCoverBorelToOver χ hχ))
            (SSet.const (topNerveVertex C A)) ≫ pullback.fst _ _ =
            pullback.fst _ _ ≫ (presheafCoverBorelToOver χ hχ).left :=
          pullback.lift_fst _ _ _
        rw [h1, reassoc_of% pbDiag.isoPullback_hom_fst]
        rfl
      have hfst_rhs : (openCoverBorelToSmall χA hχA ≫ (smallSimplices χA).ι ≫
          (cgSingularIso.app (F.obj A)).inv ≫ presheafFiberComparison C F A ≫
          pullback.fst _ _).app n =
          ((openCoverBorelNat χA hχA).app n ≫ (smallSimplices χA).ι ≫
            (cgSingularIso.app (F.obj A)).inv ≫ presheafFiberComparison C F A ≫
            pullback.fst _ _).app n := rfl
      have hdeg : η.app n ≫ pullback.fst _ _ ≫ ((presheafCoverBorelToOverNat χ hχ).app n).left =
          (openCoverBorelNat χA hχA).app n ≫ (smallSimplices χA).ι ≫
            (cgSingularIso.app (F.obj A)).inv ≫ presheafFiberComparison C F A ≫
            pullback.fst _ _ := by
        apply Sigma.hom_ext
        intro c
        rw [Limits.Sigma.ι_map_assoc, sigmaPullbackIso_hom_ι_assoc, pullback.lift_fst_assoc]
        dsimp only [presheafCoverBorelToOverNat]
        rw [Sigma.ι_comp_desc]
        have hnat_fst := presheafFiberComparison_naturality_fst (χ (nerveObjZero c)).incl A
        rw [hnat_fst]
        have hincl : (toSSetSubspaceIsoCgSingular (F.obj A) (χA (nerveObjZero c) : Set (F.obj A).obj)).hom ≫
            cgSingular.map (χ (nerveObjZero c)).incl.app A =
            Sigma.ι (fun c' : (nerve P).obj n ↦
              TopCat.toSSet.obj (TopCat.of ↥(χA (nerveObjZero c')))) c ≫
              (openCoverBorelNat χA hχA).app n ≫ (smallSimplices χA).ι ≫
              (cgSingularIso.app (F.obj A)).inv := by
          rw [← cancel_mono (cgSingularIso.app (F.obj A)).hom, Category.assoc, Category.assoc,
            Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          change (toSSetSubspaceIsoCgSingular (F.obj A) _).hom ≫
            cgSingular.map (cgSubspaceIncl (F.obj A) _) ≫ (cgSingularIso.app (F.obj A)).hom = _
          rw [toSSetSubspaceIsoCgSingular_incl]
          dsimp only [openCoverBorelNat]
          rw [Sigma.ι_comp_desc_assoc]
          ext m σ
          rfl
        rw [reassoc_of% hincl]
      exact ConcreteCategory.congr_hom (hfst_lhs.trans ((congrArg (fun k ↦ k.app n) hdeg).trans hfst_rhs.symm)) s
    · ext ⟨⟨m⟩⟩ s
      exact Subsingleton.elim _ _
  have hsing_we : simplicialGeometricWeakEquivalences
      (openCoverBorelToSmall χA hχA ≫ (smallSimplices χA).ι) :=
    simplicialGeometricWeakEquivalences_openCoverBorelToSing χA hχA (hcov A) (hfib A)
  have hrhs_we : simplicialGeometricWeakEquivalences
      (openCoverBorelToSmall χA hχA ≫ (smallSimplices χA).ι ≫
        (cgSingularIso.app (F.obj A)).inv ≫ presheafFiberComparison C F A) := by
    rw [← Category.assoc]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hsing_we
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences_presheafFiberComparison C F A))
  have hlhs_pre : simplicialGeometricWeakEquivalences (diagonal.map η ≫ pbDiag.isoPullback.hom) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ hη_we
      (simplicialGeometricWeakEquivalences.of_isIso _)
  exact simplicialGeometricWeakEquivalences.of_precomp _ _ hlhs_pre
    (by rw [Category.assoc, hcomp_eq]; exact hrhs_we)

/-! ### Functoriality of Borel open covers under presheaf maps -/

/-- The bisimplicial morphism between Borel open covers induced by a presheaf map `τ` sending each
`χF p` into `χG p`. -/
def presheafCoverBorelMapNat {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D}
    [∀ A : C, T2Space (F.obj A).obj] [∀ B : D, T2Space (G.obj B).obj]
    {P : Type u} [PartialOrder P]
    (τ : TopPresheafMap Φ F G)
    (χF : P → OpenSubpresheaf F)
    (hχF : ∀ ⦃p q : P⦄, p ≤ q → ∀ A : C, (χF p).opens A ≤ (χF q).opens A)
    (χG : P → OpenSubpresheaf G)
    (hχG : ∀ ⦃p q : P⦄, p ≤ q → ∀ B : D, (χG p).opens B ≤ (χG q).opens B)
    (hτ : ∀ (p : P) (A : C) (x : (F.obj A).obj), x ∈ (χF p).opens A →
      cgUnderlyingMap (τ.app A) x ∈ (χG p).opens (Φ.obj A)) :
    (presheafCoverBorel χF hχF ⋙ Over.forget _) ⟶
      (presheafCoverBorel χG hχG ⋙ Over.forget _) where
  app r := Limits.Sigma.map fun c : (nerve P).obj r ↦
    overOfPresheafMap (OpenSubpresheaf.mapOfImage τ (χF (nerveObjZero c)) (χG (nerveObjZero c))
      (hτ (nerveObjZero c)))
  naturality {r₁ r₂} α := by
    apply Sigma.hom_ext
    intro c
    dsimp [presheafCoverBorel]
    rw [Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Category.assoc,
      Limits.Sigma.ι_map, Sigma.ι_comp_desc, ← Category.assoc, ← Category.assoc,
      ← overOfPresheafMap_comp, ← overOfPresheafMap_comp]
    congr 1
    refine overOfPresheafMap_congr _ _ (by simp) fun A ↦ ?_
    apply cgHom_ext
    intro x
    apply Subtype.ext
    rfl

/-- The map on Borel diagonals induced by a presheaf map `τ` sending each `χF p` into `χG p`. -/
def presheafCoverBorelMap {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D}
    [∀ A : C, T2Space (F.obj A).obj] [∀ B : D, T2Space (G.obj B).obj]
    {P : Type u} [PartialOrder P]
    (τ : TopPresheafMap Φ F G)
    (χF : P → OpenSubpresheaf F)
    (hχF : ∀ ⦃p q : P⦄, p ≤ q → ∀ A : C, (χF p).opens A ≤ (χF q).opens A)
    (χG : P → OpenSubpresheaf G)
    (hχG : ∀ ⦃p q : P⦄, p ≤ q → ∀ B : D, (χG p).opens B ≤ (χG q).opens B)
    (hτ : ∀ (p : P) (A : C) (x : (F.obj A).obj), x ∈ (χF p).opens A →
      cgUnderlyingMap (τ.app A) x ∈ (χG p).opens (Φ.obj A)) :
    (diagonalOver (presheafCoverBorel χF hχF)).left ⟶
      (diagonalOver (presheafCoverBorel χG hχG)).left :=
  diagonal.map (presheafCoverBorelMapNat τ χF hχF χG hχG hτ)

theorem presheafCoverBorelMap_comp_toOver {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D}
    [∀ A : C, T2Space (F.obj A).obj] [∀ B : D, T2Space (G.obj B).obj]
    {P : Type u} [PartialOrder P]
    (τ : TopPresheafMap Φ F G)
    (χF : P → OpenSubpresheaf F)
    (hχF : ∀ ⦃p q : P⦄, p ≤ q → ∀ A : C, (χF p).opens A ≤ (χF q).opens A)
    (χG : P → OpenSubpresheaf G)
    (hχG : ∀ ⦃p q : P⦄, p ≤ q → ∀ B : D, (χG p).opens B ≤ (χG q).opens B)
    (hτ : ∀ (p : P) (A : C) (x : (F.obj A).obj), x ∈ (χF p).opens A →
      cgUnderlyingMap (τ.app A) x ∈ (χG p).opens (Φ.obj A)) :
    presheafCoverBorelMap τ χF hχF χG hχG hτ ≫ (presheafCoverBorelToOver χG hχG).left =
      (presheafCoverBorelToOver χF hχF).left ≫ overOfPresheafMap τ := by
  ext n s
  have hdeg : (presheafCoverBorelMapNat τ χF hχF χG hχG hτ).app n ≫
      ((presheafCoverBorelToOverNat χG hχG).app n).left =
      ((presheafCoverBorelToOverNat χF hχF).app n).left ≫ overOfPresheafMap τ := by
    apply Sigma.hom_ext
    intro c
    dsimp [presheafCoverBorelMapNat, presheafCoverBorelToOverNat]
    rw [Limits.Sigma.ι_map_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
      ← overOfPresheafMap_comp, ← overOfPresheafMap_comp]
    refine overOfPresheafMap_congr _ _ (by simp) fun A ↦ ?_
    apply cgHom_ext
    intro x
    rfl
  exact ConcreteCategory.congr_hom
    (congrArg (fun k : (presheafCoverBorel χF hχF ⋙ Over.forget _).obj n ⟶ (overOfPresheaf D G).left ↦
      k.app n) hdeg) s

/-- If `τ` induces a weak homotopy equivalence on `overOfPresheaf` for every open piece `p : P`,
then it induces a weak homotopy equivalence on the Borel diagonals. -/
theorem simplicialGeometricWeakEquivalences_presheafCoverBorelMap
    {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D}
    [∀ A : C, T2Space (F.obj A).obj] [∀ B : D, T2Space (G.obj B).obj]
    {P : Type u} [PartialOrder P]
    (τ : TopPresheafMap Φ F G)
    (χF : P → OpenSubpresheaf F)
    (hχF : ∀ ⦃p q : P⦄, p ≤ q → ∀ A : C, (χF p).opens A ≤ (χF q).opens A)
    (χG : P → OpenSubpresheaf G)
    (hχG : ∀ ⦃p q : P⦄, p ≤ q → ∀ B : D, (χG p).opens B ≤ (χG q).opens B)
    (hτ : ∀ (p : P) (A : C) (x : (F.obj A).obj), x ∈ (χF p).opens A →
      cgUnderlyingMap (τ.app A) x ∈ (χG p).opens (Φ.obj A))
    (hwe : ∀ p : P, simplicialGeometricWeakEquivalences
      (overOfPresheafMap (OpenSubpresheaf.mapOfImage τ (χF p) (χG p) (hτ p)))) :
    simplicialGeometricWeakEquivalences (presheafCoverBorelMap τ χF hχF χG hχG hτ) := by
  refine simplicialGeometricWeakEquivalences_diagonal_map _ fun r ↦ ?_
  exact simplicialGeometricWeakEquivalences_sigmaMap _ fun c ↦ hwe (nerveObjZero c)

end

end HigherAlgebra.Topology
