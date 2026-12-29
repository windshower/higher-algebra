module

public import HigherAlgebra.DGCategory.Nerve.HomotopyCategory
public import HigherAlgebra.DGCategory.Nerve.OrdinaryNerve

/-!
# Diagrams in the underlying category

Let `D` be a differential graded category whose type of objects `C` is a category. An
`UnderlyingCategory` of `D` is an identification of the morphisms of `C` with the cycles of degree
`0` of `D` that respects identities and composites.

Let `M` be a model of the differential graded nerve of `D`, and let `G` be a functor from a small
category `J` to `C`. We define the map `M.ofDiagram U G` from the ordinary nerve of `J` to `M`. It
sends a chain in `J` to the family that consists of the composites of its image in `C` and is zero
at the subsets with more than two elements. We describe its vertices and edges.

We also show that an isomorphism up to homotopy in `C` gives an isomorphism in the homotopy
category of `M`.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory

open DGNerve

variable {k : Type u} [CommRing k] {C : Type w}

/-- An identification of the morphisms of a category with the cycles of degree `0` of a
differential graded category with the same objects. -/
structure UnderlyingCategory (D : DGCategory.{w, v} k C) [Category.{v} C] where
  /-- The cycle of a morphism. -/
  equiv {X Y : C} : (X ⟶ Y) ≃ {f : (D.Map X Y).X 0 // (D.Map X Y).d 0 (-1) f = 0}
  /-- The cycle of an identity is the identity. -/
  equiv_id (X : C) : (equiv (𝟙 X)).1 = D.one X
  /-- The cycle of a composite is the composite of the cycles. -/
  equiv_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (equiv (f ≫ g)).1 = D.comp (add_zero 0) (equiv g).1 (equiv f).1

variable {D : DGCategory.{w, v} k C} [Category.{v} C] (U : D.UnderlyingCategory)

/-- Composition with two morphisms on the right is composition with their composite. -/
theorem UnderlyingCategory.comp_comp_right {X Y Z K : C} {p : ℤ} (x : (D.Map Z K).X p)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.comp (add_zero p) (D.comp (add_zero p) x (U.equiv g).1) (U.equiv f).1 =
      D.comp (add_zero p) x (U.equiv (f ≫ g)).1 := by
  rw [U.equiv_comp, D.assoc (add_zero p) (add_zero 0) (add_zero p) (add_zero p)]

/-- Composition with two morphisms on the left is composition with their composite. -/
theorem UnderlyingCategory.comp_comp_left {K X Y Z : C} {p : ℤ} (x : (D.Map K X).X p)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.comp (zero_add p) (U.equiv g).1 (D.comp (zero_add p) (U.equiv f).1 x) =
      D.comp (zero_add p) (U.equiv (f ≫ g)).1 x := by
  rw [U.equiv_comp, ← D.assoc (add_zero 0) (zero_add p) (zero_add p) (zero_add p)]

/-- Two morphisms are homotopic inverses of each other if their composites differ from the
identities by boundaries. -/
def UnderlyingCategory.IsHomotopyInverse {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) : Prop :=
  (∃ z, (D.Map X X).d 1 0 z = (U.equiv (f ≫ g)).1 - (U.equiv (𝟙 X)).1) ∧
    ∃ z, (D.Map Y Y).d 1 0 z = (U.equiv (g ≫ f)).1 - (U.equiv (𝟙 Y)).1

/-- An identity is its own homotopy inverse. -/
theorem UnderlyingCategory.isHomotopyInverse_id (X : C) : U.IsHomotopyInverse (𝟙 X) (𝟙 X) := by
  constructor <;> exact ⟨0, by rw [Category.comp_id, map_zero, sub_self]⟩

namespace NerveModel

variable (M : D.NerveModel)

section Diagram

/-- The map from the ordinary nerve of the underlying category to the differential graded nerve. -/
private noncomputable def ofNerve : CategoryTheory.nerve C ⟶ M.toSSet :=
  (M.exists_nerve_iso_strictSubcomplex U.equiv U.equiv_id
    fun _ _ _ => U.equiv_comp).choose.hom ≫ M.strictSubcomplex.ι

private theorem equiv_ofNerve {n : ℕ} (F : ComposableArrows C n) :
    (M.equiv n ((M.ofNerve U).app (.op ⦋n⦌) F)).1 = ofComposableArrows U.equiv F :=
  (M.exists_nerve_iso_strictSubcomplex U.equiv U.equiv_id
    fun _ _ _ => U.equiv_comp).choose_spec.1 n F

private theorem exists_ofDiagram {J : Type (max w v)} [SmallCategory J] (G : J ⥤ C) :
    ∃ φ : CategoryTheory.nerve J ⟶ M.toSSet, ∀ (n : ℕ) (c : ComposableArrows J n),
      (M.equiv n (φ.app (.op ⦋n⦌) c)).1 = ofComposableArrows U.equiv (c ⋙ G) :=
  ⟨{  app Δ := ↾fun c => (M.ofNerve U).app Δ (c ⋙ G)
      naturality _ _ α := ConcreteCategory.hom_ext _ _ fun c =>
        ConcreteCategory.congr_hom ((M.ofNerve U).naturality α) (c ⋙ G) },
    fun _ c => M.equiv_ofNerve U (c ⋙ G)⟩

variable {J : Type (max w v)} [SmallCategory J] (G : J ⥤ C)

/-- The map from the ordinary nerve of `J` to the differential graded nerve that is given by a
functor from `J` to the underlying category. -/
@[no_expose] noncomputable def ofDiagram : CategoryTheory.nerve J ⟶ M.toSSet :=
  (M.exists_ofDiagram U G).choose

/-- The coherent family of the image of a chain. -/
theorem equiv_ofDiagram {n : ℕ} (c : ComposableArrows J n) :
    (M.equiv n ((M.ofDiagram U G).app (.op ⦋n⦌) c)).1 = ofComposableArrows U.equiv (c ⋙ G) :=
  (M.exists_ofDiagram U G).choose_spec n c

/-- The map of a composite of functors is the composite of the maps. -/
theorem nerveMap_ofDiagram {I : Type (max w v)} [SmallCategory I] (F : I ⥤ J) :
    nerveMap F ≫ M.ofDiagram U G = M.ofDiagram U (F ⋙ G) := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun c => ?_
  exact (M.equiv Δ.unop.len).injective (Subtype.ext
    ((M.equiv_ofDiagram U G (c ⋙ F)).trans (M.equiv_ofDiagram U (F ⋙ G) c).symm))

/-- The object of the image of a vertex. -/
theorem vertex_ofDiagram (c : ComposableArrows J 0) :
    M.vertex ((M.ofDiagram U G).app (.op ⦋0⦌) c) = G.obj (c.obj 0) :=
  congrArg (fun x : D.Family 0 => x.1 0) (M.equiv_ofDiagram U G c)

/-- The two objects and the cycle of the image of an edge. -/
theorem edge_ofDiagram (c : ComposableArrows J 1) :
    M.edge ((M.ofDiagram U G).app (.op ⦋1⦌) c) =
      ⟨G.obj (c.obj 0), G.obj (c.obj 1),
        (U.equiv (G.map (c.map (homOfLE (Fin.zero_le 1))))).1⟩ :=
  (congrArg edgeData (M.equiv_ofDiagram U G c)).trans (Sigma.ext rfl (heq_of_eq
    (Sigma.ext rfl (heq_of_eq (ofComposableArrows_pair U.equiv (c ⋙ G) hasEnds_edge)))))

end Diagram

variable {M U}

/-- If `f` has a homotopy inverse, then every edge with the cycle of `f` is an isomorphism in the
homotopy category. -/
theorem isIso_homMk_of_edge_eq {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X} (h : U.IsHomotopyInverse f g)
    {s t : M.toSSet _⦋0⦌} (E : M.toSSet.Edge s t)
    (hE : M.edge E.edge = ⟨X, Y, (U.equiv f).1⟩) : IsIso (SSet.HomotopyCategory.homMk E) := by
  have key {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)
      (h : ∃ z, (D.Map X X).d 1 0 z = (U.equiv (f ≫ g)).1 - (U.equiv (𝟙 X)).1) :
      SSet.HomotopyCategory.homMk (M.ofCycle (U.equiv f)) ≫
        SSet.HomotopyCategory.homMk (M.ofCycle (U.equiv g)) = 𝟙 _ := by
    rw [U.equiv_comp, U.equiv_id] at h
    exact (homMk_ofCycle_comp _ _ (D.oneCycle X) ((homotopyClass_eq_iff _ _).2 h)).trans
      (homMk_ofCycle_oneCycle X)
  have : IsIso (SSet.HomotopyCategory.homMk (M.ofCycle (U.equiv f))) :=
    ⟨SSet.HomotopyCategory.homMk (M.ofCycle (U.equiv g)), key f g h.1, key g f h.2⟩
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (eqToIso (arrowMk_homMk_ofCycle E (U.equiv f) hE))).1 this

end NerveModel

end HigherAlgebra.DGCategory
