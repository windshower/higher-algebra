module

public import HigherAlgebra.Operad.OperadMap
public import HigherAlgebra.Operad.PreoperadModel
import HigherAlgebra.MarkedSimplicialSet.NaturalMarking
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# The marked simplicial set of an ∞-operad

Let `p : X ⟶ N(Fin∗)` be a map of simplicial sets. We mark the inert edges of `X`. This gives an
object `naturalPreoperad p` of `MarkedOver inertEdges`. If `p` is an ∞-operad, this object is a
marked ∞-operad, and every marked ∞-operad is of this form (`IsMarkedOperad.naturalPreoperad_eq`).
A map between two objects of this form is the same as a map over `N(Fin∗)` that preserves inert
edges (`naturalPreoperadHomEquiv`).
-/

@[expose] public section

open CategoryTheory SSet
open HigherToposTheory (MarkedSSet MarkedSSetOver)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X Y : SSet.{u}}

/-- The simplicial set `X` over `N(Fin∗)` with its inert edges marked. -/
def naturalPreoperad (p : X ⟶ FinitePointed.nerve.{u}) : MarkedOver inertEdges.{u} :=
  ⟨MarkedSSetOver.mk (MarkedSSet.ofEdges X {e | IsInertEdge p e}) p, by
    rintro _ (h | ⟨x, rfl⟩)
    · exact h.1
    · exact SSet.const_comp x p ▸ const_mem_inertEdges _⟩

/-- If `X` is an ∞-category, the marked edges of `naturalPreoperad p` are the inert edges. -/
theorem marked_naturalPreoperad (p : X ⟶ FinitePointed.nerve.{u}) [X.Quasicategory] :
    (naturalPreoperad p).obj.left.marked = {e | IsInertEdge p e} :=
  have : InnerFibration (naturalPreoperad p).obj.hom.hom :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inferInstance
  (naturalPreoperad p).marked_eq_cocartesian rfl

/-- The object `naturalPreoperad p` of an ∞-operad `p` is a marked ∞-operad. -/
theorem isMarkedOperad_naturalPreoperad [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}
    (h : IsInfinityOperad p) : IsMarkedOperad (naturalPreoperad p) :=
  ⟨inferInstanceAs X.Quasicategory, h, marked_naturalPreoperad p⟩

/-- A marked ∞-operad is determined by its map to `N(Fin∗)`. -/
theorem IsMarkedOperad.naturalPreoperad_eq {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    naturalPreoperad Z.obj.hom.hom = Z := by
  obtain ⟨_, -, hm⟩ := hZ
  have h := (marked_naturalPreoperad Z.obj.hom.hom).trans hm.symm
  obtain ⟨⟨⟨X, m, hc⟩, ⟨⟨⟩⟩, ⟨p, hp⟩⟩, hZ⟩ := Z
  have key : ∀ m' hc' hp' hZ', (naturalPreoperad p).obj.left.marked = m' →
      naturalPreoperad p = ⟨⟨⟨X, m', hc'⟩, ⟨⟨⟩⟩, ⟨p, hp'⟩⟩, hZ'⟩ := by
    rintro _ _ _ _ rfl
    rfl
  exact key m hc hp hZ h

/-- Every marked ∞-operad comes from an ∞-operad. -/
theorem IsMarkedOperad.exists_eq_naturalPreoperad {Z : MarkedOver inertEdges.{u}}
    (hZ : IsMarkedOperad Z) :
    ∃ (X : SSet.{u}) (_ : X.Quasicategory) (p : X ⟶ FinitePointed.nerve.{u}),
      IsInfinityOperad p ∧ naturalPreoperad p = Z :=
  ⟨_, hZ.choose, _, hZ.choose_spec.1, hZ.naturalPreoperad_eq⟩

variable {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}

/-- A map over `N(Fin∗)` that preserves inert edges, as a map of marked simplicial sets. -/
def naturalPreoperadMap {F : X ⟶ Y} (hF : IsOperadMap p q F) :
    naturalPreoperad p ⟶ naturalPreoperad q :=
  ObjectProperty.homMk (Over.homMk
    { hom := F
      map_mem := by
        rintro _ (h | ⟨x, rfl⟩)
        · exact Or.inl (hF.2 _ h)
        · exact SSet.const_comp x F ▸ MarkedSSet.const_mem _ _ }
    (MarkedSSet.hom_ext hF.1))

variable (p q) in
/-- The maps between the marked simplicial sets of `p` and `q` are the maps over `N(Fin∗)` that
preserve inert edges. -/
def naturalPreoperadHomEquiv [Y.Quasicategory] :
    (naturalPreoperad p ⟶ naturalPreoperad q) ≃ {F : X ⟶ Y // IsOperadMap p q F} where
  toFun f := ⟨f.hom.left.hom, congrArg (·.hom) (Over.w f.hom), fun _ he ↦
    (marked_naturalPreoperad q).le (f.hom.left.map_mem (Or.inl he))⟩
  invFun F := naturalPreoperadMap F.2
  left_inv _ := MarkedOver.hom_ext rfl
  right_inv _ := rfl

/-- A statement holds for all marked ∞-operads if and only if it holds for all `naturalPreoperad p`,
where `p` is an ∞-operad. -/
theorem forall_isMarkedOperad_iff {P : MarkedOver inertEdges.{u} → Prop} :
    (∀ Z, IsMarkedOperad Z → P Z) ↔
      ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}), IsInfinityOperad p →
        P (naturalPreoperad p) := by
  refine ⟨fun h O _ p hp ↦ h _ (isMarkedOperad_naturalPreoperad hp), fun h Z hZ ↦ ?_⟩
  have := hZ.choose
  exact hZ.naturalPreoperad_eq ▸ h _ _ hZ.choose_spec.1

end HigherAlgebra.Operad
