module

public import HigherAlgebra.Additive.ComplementedSections
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherAlgebra.Limits.PushoutCoproduct
import HigherAlgebra.Limits.SquareCancellation
import HigherAlgebra.Pointed.ZeroEdges
import HigherAlgebra.Stable.Biproducts
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SliceCounitSquares

/-!
# Sections and idempotents in a stable quasicategory

Let `f : B ⟶ A` be a morphism with a section `s` in a stable quasicategory, and let `K` be the fiber
of `f`. The pullback of `K ⟶ B` along `s` is the fiber of the identity of `A`, so it is a zero
object. By stability this pullback square is a pushout square, and `B` is the coproduct of `A` and
`K`. So the homotopy category has complements of sections. It also has binary biproducts. Therefore
an idempotent of an object splits if countably many copies of this object have a coproduct.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Additive
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- In a stable quasicategory the fiber of a morphism `f` is a complement of every section of
`f`. -/
theorem IsStable.hasComplementsOfSections [HasZeroMorphisms C.HomotopyCategory] (hC : IsStable C) :
    HasComplementsOfSections C.HomotopyCategory := by
  intro A B f _
  induction A using SSet.HomotopyCategory.rec with | _ A
  induction B using SSet.HomotopyCategory.rec with | _ B
  obtain ⟨z, hz⟩ := hC.1
  have hz' := Pointed.isZero_homotopyCategory_mk hz
  have edge {a b : C _⦋0⦌} (g : mk a ⟶ mk b) : ∃ e : Edge a b, homMk e = g :=
    exists_edge_of_homotopyCategory_hom g
  have hid (a : C _⦋0⦌) : IsIso (homMk (Edge.id a)) := by
    rw [SSet.HomotopyCategory.homMk_id]; infer_instance
  obtain ⟨f, rfl⟩ := edge f
  obtain ⟨za, -⟩ := edge (0 : mk z ⟶ mk A)
  -- the fiber `K` of `f`
  obtain ⟨K, k, q, R, hR, hR'⟩ := hC.exists_isPullbackSquare f za
  refine ⟨mk K, homMk k, ?_, fun s hs => ?_⟩
  · rw [hR'.homMk_comp_eq, hz'.eq_of_tgt (homMk q) 0, zero_comp]
  obtain ⟨s, rfl⟩ := edge s
  -- the pullback of `K ⟶ B` along the section is a zero object
  obtain ⟨O, hO⟩ := SliceClassification.exists_square_of_comp_eq (Edge.id z) za za (Edge.id A)
    (hz'.eq_of_src _ _)
  obtain ⟨zk, L, hL, -, hL'⟩ := exists_isSquareWithSides_of_paste hO hR'.swap
    ((isPullbackSquare_swap R).2 hR) (bc := s)
    (hs.trans (SSet.HomotopyCategory.homMk_id A).symm)
  have hL' : IsPullbackSquare L := hL'.2
    ((isPullbackSquare_swap O).1 (hO.swap.isPullbackSquare_of_isIso (hid z) (hid A)))
  exact nonempty_isColimit_binaryCofan
    ((hC.isPushoutSquare_iff_isPullbackSquare _).2 ((isPullbackSquare_swap L).2 hL')) hL.swap hz.1

/-- A coproduct of a family of objects is a coproduct in the homotopy category. -/
private theorem exists_isColimit_cofan {A : Type u} {x : A → C _⦋0⦌}
    {q : simplicialRightCone (nerve (Discrete A)) ⟶ C}
    (h : simplicialRightConeDiagram.app _ ≫ q = discreteDiagram x) (hq : IsColimitDiagram q) :
    ∃ c : Cofan fun a => mk (x a), Nonempty (IsColimit c) := by
  have e (a) : (colimitConeDiagram q).app (.op ⦋0⦌) (discreteVertex a) = x a :=
    (congrArg (fun f => f.app (.op ⦋0⦌) (discreteVertex a)) h).trans (discreteDiagram_app_zero x a)
  obtain rfl := funext e
  exact ⟨_, IsCoproductDiagram.nonempty_isColimit_cofan hq⟩

/-- Let `C` be a stable quasicategory and let `x` be an object such that countably many copies of
`x` have a coproduct. Then every idempotent of `x` in the homotopy category splits. -/
theorem IsStable.exists_splitting_of_coproduct (hC : IsStable C) {A : Type u} (n : A ≃ ℕ)
    {x : C _⦋0⦌} {q : simplicialRightCone (nerve (Discrete A)) ⟶ C}
    (hq : simplicialRightConeDiagram.app _ ≫ q = discreteDiagram fun _ => x)
    (hq' : IsColimitDiagram q) (e : mk x ⟶ mk x) (he : e ≫ e = e) :
    ∃ (y : C _⦋0⦌) (i : mk y ⟶ mk x) (r : mk x ⟶ mk y), i ≫ r = 𝟙 _ ∧ r ≫ i = e := by
  obtain ⟨z, hz⟩ := id hC.1
  let := (Pointed.isZero_homotopyCategory_mk hz).hasZeroMorphisms
  have := hC.hasBinaryBiproducts
  obtain ⟨c, ⟨hc⟩⟩ := exists_isColimit_cofan hq hq'
  obtain ⟨y, i, r, h⟩ := hC.hasComplementsOfSections.exists_splitting n hc e he
  induction y using SSet.HomotopyCategory.rec with | _ y
  exact ⟨y, i, r, h⟩

end HigherAlgebra.Stable
