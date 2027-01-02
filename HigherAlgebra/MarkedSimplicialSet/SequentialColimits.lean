module

public import HigherAlgebra.MarkedSimplicialSet.Cofibrations
import HigherAlgebra.MarkedSimplicialSet.MarkedCones
import HigherAlgebra.SimplicialSet.SequentialColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Sequential colimits of marked simplicial sets

Let `F` be a sequence of marked simplicial sets over `S` whose marked edges have their images in
`T`. Its colimit is the colimit of the underlying simplicial sets, and an edge of the colimit is
marked if and only if it is the image of a marked edge of some `F n` (`exists_isColimit_sequence`).
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u v

namespace HigherAlgebra.MarkedOver

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

/-- Let `c` be a cocone in `MarkedOver T` whose underlying cocone of simplicial sets is a colimit.
If every marked edge of the point of `c` is the image of a marked edge of some object of the
diagram, then `c` is a colimit. -/
theorem nonempty_isColimit {J : Type*} [Category* J] {F : J ⥤ MarkedOver T} {c : Cocone F}
    (hc : IsColimit ((forgetBase T ⋙ HigherToposTheory.MarkedSSet.forget).mapCocone c))
    (h : ∀ e ∈ c.pt.obj.left.marked, ∃ j, ∃ e' ∈ (F.obj j).obj.left.marked,
      e' ≫ (c.ι.app j).hom.left.hom = e) : Nonempty (IsColimit c) :=
  ⟨isColimitOfReflects (forgetBase T)
    (HigherToposTheory.MarkedSSet.isColimitOfIsColimitForget _ hc fun e he ↦ .inl (h e he))⟩

/-- A sequence of marked simplicial sets over `S` has a colimit that is also a colimit of the
underlying simplicial sets and whose marked edges come from the objects of the sequence. -/
theorem exists_isColimit_sequence (F : ULift.{v} ℕ ⥤ MarkedOver T) :
    ∃ c : Cocone F, Nonempty (IsColimit c) ∧
      Nonempty (IsColimit ((forgetBase T ⋙ HigherToposTheory.MarkedSSet.forget).mapCocone c)) ∧
        ∀ e ∈ c.pt.obj.left.marked, ∃ j, ∃ e' ∈ (F.obj j).obj.left.marked,
          e' ≫ (c.ι.app j).hom.left.hom = e := by
  let U := forgetBase T ⋙ HigherToposTheory.MarkedSSet.forget
  have : HasColimitsOfShape (ULift.{v} ℕ) SSet.{u} :=
    hasColimitsOfShape_of_equivalence (ULift.orderIso (α := ℕ)).symm.equivalence
  let c := colimit.cocone (F ⋙ U)
  have hc : IsColimit c := colimit.isColimit _
  let b : Cocone (F ⋙ U) :=
    ⟨S, { app j := (F.obj j).obj.hom.hom, naturality _ _ f := hom_comp (F.map f) }⟩
  let M : Set ((Δ[1] : SSet.{u}) ⟶ c.pt) :=
    {e | ∃ j, ∃ e' ∈ (F.obj j).obj.left.marked, e' ≫ c.ι.app j = e}
  let A : MarkedOver T := ⟨HigherToposTheory.MarkedSSetOver.mk
    { obj := c.pt
      marked := M
      const_mem x := by
        obtain ⟨n, a, ha⟩ :=
          SimplicialSet.exists_comp_ι_eq_of_isColimit_sequence hc (SSet.yonedaEquiv.symm x)
        refine ⟨_, _, (F.obj (ULift.up n)).obj.left.const_mem (SSet.yonedaEquiv a), ?_⟩
        refine (SSet.const_comp _ (c.ι.app (ULift.up n))).trans (congrArg SSet.const ?_)
        exact (SSet.yonedaEquiv_comp a (c.ι.app _)).symm.trans
          ((congrArg SSet.yonedaEquiv ha).trans (Equiv.apply_symm_apply _ _)) } (hc.desc b), by
    rintro _ ⟨j, e, he, rfl⟩
    exact ((Category.assoc _ _ _).trans (congrArg (e ≫ ·) (hc.fac b j))).symm ▸
      (F.obj j).property e he⟩
  let c' : Cocone F :=
    { pt := A
      ι :=
        { app j := ObjectProperty.homMk (Over.homMk ⟨c.ι.app j, fun he ↦ ⟨j, _, he, rfl⟩⟩
            (HigherToposTheory.MarkedSSet.hom_ext (hc.fac b j)))
          naturality i j f := MarkedOver.hom_ext (c.ι.naturality f) } }
  exact ⟨c', nonempty_isColimit hc fun _ he ↦ he, ⟨hc⟩, fun _ he ↦ he⟩

end HigherAlgebra.MarkedOver
