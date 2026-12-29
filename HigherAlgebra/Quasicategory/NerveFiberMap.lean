module

public import HigherAlgebra.Quasicategory.NerveFiber
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Maps between fibers over the nerve of a category

Let `p : X ⟶ N(C)` and `q : Y ⟶ N(C)` be maps to the nerve of a category, and let `F : Y ⟶ X` be a
map over `N(C)`. We define the induced map `nerveFiberMap F h M` between the fibers over an object
`M` of `C`. If `X` is a quasicategory, then an object `x` of the fiber of `X` belongs to the
essential image of this map if and only if there is an invertible edge over the identity of `M` from
the image of an object of `Y` to `x` (`essImage_nerveFiberMap_iff`).
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X Y : SSet.{u}} {p : X ⟶ nerve C} {q : Y ⟶ nerve C}

/-- The map between the fibers over `M` induced by a map `F` over the nerve of `C`. -/
noncomputable abbrev nerveFiberMap (F : Y ⟶ X) (h : F ≫ p = q) (M : C) :
    nerveFiber q M ⟶ nerveFiber p M :=
  pullback.lift (pullback.fst _ _ ≫ F) (pullback.snd _ _)
    (by rw [Category.assoc, h, pullback.condition])

/-- On objects, the map between the fibers is given by `F`. -/
theorem nerveFiberι_nerveFiberMap_app (F : Y ⟶ X) (h : F ≫ p = q) {M : C}
    (y : (nerveFiber q M) _⦋0⦌) :
    (nerveFiberι p M).app (op ⦋0⦌) ((nerveFiberMap F h M).app (op ⦋0⦌) y) =
      F.app (op ⦋0⦌) ((nerveFiberι q M).app (op ⦋0⦌) y) :=
  ConcreteCategory.congr_hom (congr_app (pullback.lift_fst _ _ _ :
    nerveFiberMap F h M ≫ nerveFiberι p M = nerveFiberι q M ≫ F) (op ⦋0⦌)) y

/-- An object `c` of the fiber over `M` belongs to the essential image of the map induced by `F` if
and only if there is an invertible edge over the identity of `M` from the image of an object to
`c`. -/
theorem essImage_nerveFiberMap_iff [X.Quasicategory] (F : Y ⟶ X) (h : F ≫ p = q) {M : C}
    (c : (nerveFiber p M) _⦋0⦌) :
    (mapHomotopyCategory (nerveFiberMap F h M)).essImage (HomotopyCategory.mk c) ↔
      ∃ (y : Y _⦋0⦌) (k : Edge (F.app (op ⦋0⦌) y) ((nerveFiberι p M).app (op ⦋0⦌) c)),
        q.app (op ⦋0⦌) y = ComposableArrows.mk₀ M ∧ EdgeOver p k (𝟙 M) ∧
          Nonempty k.InvStruct := by
  constructor
  · rintro ⟨y, ⟨i⟩⟩
    obtain ⟨y, rfl⟩ : ∃ y', y = HomotopyCategory.mk y' := ⟨HomotopyCategory.objEquiv y, rfl⟩
    let i' : HomotopyCategory.mk ((nerveFiberMap F h M).app (op ⦋0⦌) y) ≅
      HomotopyCategory.mk c := i
    obtain ⟨k, hk⟩ :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i'.hom
    have : IsIso (homMk k) := hk ▸ i'.isIso_hom
    obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 this
    exact ⟨(nerveFiberι q M).app (op ⦋0⦌) y,
      (k.map (nerveFiberι p M)).ofEq (nerveFiberι_nerveFiberMap_app F h y) rfl, nerveFiber_over y,
      edgeOver_map_nerveFiberι k, ⟨(I.map (nerveFiberι p M)).ofEq rfl⟩⟩
  · rintro ⟨y, k, hy, hk, ⟨I⟩⟩
    obtain ⟨y, rfl⟩ := exists_nerveFiber_vertex hy
    obtain ⟨l, hl⟩ := exists_nerveFiber_edge (a := (nerveFiberMap F h M).app (op ⦋0⦌) y) (b := c)
      (k.ofEq (nerveFiberι_nerveFiberMap_app F h y).symm rfl) hk
    have : IsIso (homMk k) := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 ⟨I⟩
    have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
    have hl' : IsIso (homMk l) := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
      (nonempty_invStruct_of_nerveFiber_edge l (hl ▸ isCocartesianEdge_of_isIso_homMk p k))
    exact ⟨HomotopyCategory.mk y, ⟨@asIso _ _ _ _ (homMk l) hl'⟩⟩

end HigherAlgebra.Quasicategory
