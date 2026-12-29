module

public import HigherAlgebra.Quasicategory.ColocalizingEdge
public import HigherToposTheory.Chapter5.PresentableFibrations
import HigherAlgebra.Quasicategory.ColocalizingEdgeFiber
import HigherAlgebra.Quasicategory.FiberEquivalences
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.MappingSpaceComponents

/-!
# Comparison of colocalizing edges with the same target

Let `P` be a property of the objects of a quasicategory. Two colocalizing edges `d₀ ⟶ x` and
`d₁ ⟶ x` whose sources have the property `P` differ by an equivalence `d₀ ⟶ d₁`. We give two
variants of this fact.

* In the first, `d₀`, `d₁` and `x` are objects of a fiber of a coCartesian fibration, and the edge
  `d₀ ⟶ x` is only known to be colocalizing in the total space
  (`IsColocalizing.exists_isIso_strictFiber`). The equivalence is an edge of the fiber.
* In the second, the equivalence is an edge of the full subcategory on the objects with the property
  `P`, and it is unique up to homotopy (`IsColocalizing.exists_edge_fullSubcategory`).
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory)
open HigherToposTheory.PresentableFibrations (strictFiber)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X : SSet.{u}} [X.Quasicategory] {P : ObjectProperty X.HomotopyCategory}

/-- Let `P` be a property that is preserved along `p`-coCartesian edges. Let `e₀ : d₀ ⟶ x` and
`e₁ : d₁ ⟶ x` be edges of a fiber of `p` whose sources have the property. If `e₁` is colocalizing in
the fiber and `e₀` is colocalizing in `X`, then they differ by an invertible edge of the fiber. -/
theorem IsColocalizing.exists_isIso_strictFiber {S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S}
    (hp : IsCocartesianFibration p)
    (hP : ∀ {x y : X _⦋0⦌} (e : Edge x y), IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) →
      P (HomotopyCategory.mk x) → P (HomotopyCategory.mk y))
    {s : S _⦋0⦌} [(strictFiber p s).Quasicategory] {d₀ d₁ x : (strictFiber p s) _⦋0⦌}
    {e₀ : Edge d₀ x} {e₁ : Edge d₁ x}
    (h₁ : IsColocalizing (P.inverseImage (mapHomotopyCategory (pullback.fst p (SSet.const s)))) e₁)
    (h₀ : IsColocalizing P (e₀.map (pullback.fst p (SSet.const s))))
    (hd₀ : P (HomotopyCategory.mk ((pullback.fst p (SSet.const s)).app (op ⦋0⦌) d₀)))
    (hd₁ : P (HomotopyCategory.mk ((pullback.fst p (SSet.const s)).app (op ⦋0⦌) d₁))) :
    ∃ k : Edge d₀ d₁, homMk k ≫ homMk e₁ = homMk e₀ ∧ IsIso (homMk k) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let i : strictFiber p s ⟶ X := pullback.fst p (SSet.const s)
  obtain ⟨g, hg⟩ := (h₁.bijective_comp_homMk (z := d₀) hd₀).2 (homMk e₀)
  obtain ⟨k, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
  refine ⟨k, hg, ?_⟩
  obtain ⟨τ⟩ := nonempty_compStruct_iff.2 hg
  have h₁' : IsColocalizing P (e₁.map i) := IsColocalizing.map_strictFiber hp hP hd₁ h₁
  obtain ⟨g', _, hg'⟩ := h₀.exists_isIso h₁' hd₀ hd₁
  have h : homMk (k.map i) = g' :=
    (h₁'.bijective_comp_homMk hd₀).1 ((homMk_comp_homMk (τ.map i)).trans hg'.symm)
  have : IsIso (homMk (k.map i)) := h ▸ ‹IsIso g'›
  exact isIso_homMk_of_isPullback_point (IsPullback.of_hasPullback p (SSet.const s)) k

/-- Let `e₁ : d₁ ⟶ x` be a colocalizing edge and `k : d₀ ⟶ d₁` an invertible edge, where `d₀` and
`d₁` have the property `P`. Then there is an invertible edge `k'` of the full subcategory whose
composite with `e₁` is that of `k`. It is unique up to homotopy. -/
theorem IsColocalizing.exists_edge_fullSubcategory
    {d₀ d₁ : (fullSubcategory X P : SSet.{u}) _⦋0⦌} {x : X _⦋0⦌} {e₁ : Edge d₁.val x}
    (h₁ : IsColocalizing P e₁) (k : Edge d₀.val d₁.val) [IsIso (homMk k)] :
    ∃ k' : Edge d₀ d₁, IsIso (homMk k') ∧ ∀ l : Edge d₀ d₁,
      homMk (l.map (fullSubcategory X P).ι) ≫ homMk e₁ = homMk k ≫ homMk e₁ ↔
        homMk l = homMk k' := by
  obtain ⟨k, rfl⟩ := exists_fullSubcategory_edge k
  obtain ⟨hι⟩ := (HigherToposTheory.isFullyFaithful_fullSubcategory_ι P).ordinary
  have : IsIso ((mapHomotopyCategory (fullSubcategory X P).ι).map (homMk k)) := ‹IsIso (homMk _)›
  refine ⟨k, hι.isIso_of_isIso_map (homMk k), fun l ↦ ⟨fun h ↦ hι.map_injective
    ((h₁.bijective_comp_homMk (prop_fullSubcategory d₀)).1 h), fun h ↦ ?_⟩⟩
  have h' : homMk (l.map (fullSubcategory X P).ι) = homMk (k.map (fullSubcategory X P).ι) :=
    congrArg (mapHomotopyCategory (fullSubcategory X P).ι).map h
  exact congrArg (· ≫ homMk e₁) h'

end HigherAlgebra.Quasicategory
