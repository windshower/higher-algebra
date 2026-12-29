module

public import HigherAlgebra.Operad.Examples
public import HigherAlgebra.Operad.NaturalPreoperad
import HigherAlgebra.Operad.PointedOperadAlgebras
import HigherAlgebra.Operad.SectionRestriction

/-!
# The arrow `⟨0⟩ ⟶ ⟨1⟩` in the ∞-operad `𝔼₀`

The ∞-operad `𝔼₀` is the nerve of the category of finite pointed sets and the maps with at most one
preimage for each ordinary element. It contains the arrow `⟨0⟩ ⟶ ⟨1⟩`. The inclusion of this arrow
is a weak equivalence in the model structure for ∞-operads. This means that it induces weak homotopy
equivalences on the mapping spaces into all ∞-operads
(`simplicialGeometricWeakEquivalences_precomp_pointedArrow`).
-/

public section

open CategoryTheory HigherAlgebra.SimplicialCategory SSet
open HigherToposTheory (nerveEdge simplicialGeometricWeakEquivalences)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (atMostOnePreimage)

/-- The inclusion of the arrow `α : ⟨0⟩ ⟶ ⟨1⟩` into the ∞-operad `𝔼₀` induces weak homotopy
equivalences on the mapping spaces into all ∞-operads. -/
theorem simplicialGeometricWeakEquivalences_precomp_pointedArrow
    (α : (⟨FinitePointed.obj 0⟩ : WideSubcategory atMostOnePreimage.{u}) ⟶ ⟨FinitePointed.obj 1⟩)
    {A : MarkedOver inertEdges.{u}} (i : A ⟶ naturalPreoperad
      (nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})))
    (φ : A.obj.left.obj ≅ Δ[1]) (hφ : φ.hom ≫ nerveEdge α = i.hom.left.hom)
    {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences (precomp i Z) :=
  hZ.simplicialGeometricWeakEquivalences_precomp_of_sections isInfinityOperad_atMostOnePreimage
    (nerveEdge α) (fun _ h₁ h₂ ↦ exists_trivialKanFibrations_pointedAlgebras h₁ h₂ α) i φ hφ

end HigherAlgebra.Operad
