module

public import HigherAlgebra.MarkedSimplicialSet.RestrictedMarking

/-!
# Simplicial sets with degenerate marked edges over a base

Let `T` be a set of edges of `S` that contains the degenerate edges. A map `g : K ⟶ S` gives the
object `MarkedOver.flat hT g` of `MarkedOver T`, in which only the degenerate edges are marked. The
maps from it to an object `Y` are the maps of simplicial sets over `S`. So fiber products in
`MarkedOver T` have the fiber product as underlying simplicial set
(`MarkedOver.isPullback_hom_left_hom`).
-/

@[expose] public section

open CategoryTheory Limits
open HigherToposTheory (MarkedSSet MarkedSSetOver)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

/-- The simplicial set `K` over `S` with only the degenerate edges marked. -/
def flat (hT : ∀ s, SSet.const s ∈ T) {K : SSet.{u}} (g : K ⟶ S) : MarkedOver T :=
  ⟨MarkedSSetOver.mk (MarkedSSet.flat.obj K) g, by
    rintro _ ⟨x, rfl⟩
    exact SSet.const_comp x g ▸ hT _⟩

/-- A map of simplicial sets over `S` as a map out of an object with degenerate marked edges. -/
def flatLift (hT : ∀ s, SSet.const s ∈ T) {K : SSet.{u}} {g : K ⟶ S} {Y : MarkedOver T}
    (a : K ⟶ Y.obj.left.obj) (h : a ≫ Y.obj.hom.hom = g) : flat hT g ⟶ Y :=
  ObjectProperty.homMk (Over.homMk ⟨a, by
    rintro _ ⟨x, rfl⟩
    exact SSet.const_comp x a ▸ Y.obj.left.const_mem _⟩ (MarkedSSet.hom_ext h))

/-- The underlying square of simplicial sets of a fiber product in `MarkedOver T` is a fiber
product. -/
theorem isPullback_hom_left_hom (hT : ∀ s, SSet.const s ∈ T) {A X Y Z : MarkedOver T} {f : A ⟶ X}
    {g : A ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z} (sq : IsPullback f g a b) :
    IsPullback f.hom.left.hom g.hom.left.hom a.hom.left.hom b.hom.left.hom := by
  have w {V V' : MarkedOver T} (k : V ⟶ V') : k.hom.left.hom ≫ V'.obj.hom.hom = V.obj.hom.hom :=
    congrArg (·.hom) (Over.w k.hom)
  have hw (t : PullbackCone a.hom.left.hom b.hom.left.hom) :
      t.snd ≫ Y.obj.hom.hom = t.fst ≫ X.obj.hom.hom := by
    rw [← w a, ← w b, ← Category.assoc, ← Category.assoc, t.condition]
  let x (t : PullbackCone a.hom.left.hom b.hom.left.hom) := flatLift hT t.fst rfl
  let y (t : PullbackCone a.hom.left.hom b.hom.left.hom) := flatLift hT t.snd (hw t)
  have hxy (t) : x t ≫ a = y t ≫ b := hom_ext t.condition
  refine ⟨⟨congrArg (·.hom.left.hom) sq.w⟩, ⟨PullbackCone.IsLimit.mk _
    (fun t ↦ (sq.lift _ _ (hxy t)).hom.left.hom)
    (fun t ↦ congrArg (·.hom.left.hom) (sq.lift_fst _ _ (hxy t)))
    (fun t ↦ congrArg (·.hom.left.hom) (sq.lift_snd _ _ (hxy t))) fun t m h₁ h₂ ↦ ?_⟩⟩
  have hm : m ≫ A.obj.hom.hom = t.fst ≫ X.obj.hom.hom := by rw [← w f, ← Category.assoc, h₁]
  refine congrArg (·.hom.left.hom) (sq.hom_ext (k := flatLift hT m hm) (l := sq.lift _ _ (hxy t))
    ?_ ?_)
  · exact (hom_ext h₁).trans (sq.lift_fst _ _ _).symm
  · exact (hom_ext h₂).trans (sq.lift_snd _ _ _).symm

end HigherAlgebra.MarkedOver
