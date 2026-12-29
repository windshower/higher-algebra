module

public import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Operad.NaturalPreoperad
import HigherAlgebra.Quasicategory.MapsOverBaseChange

/-!
# Fiber products of ∞-operads over `N(Fin∗)`

Let `p : X ⟶ N(Fin∗)` and `q : Y ⟶ N(Fin∗)` be ∞-operads with fiber product `T`. Then `T` is an
∞-operad, its projection to `Y` is a fibration of ∞-operads, and an edge of `T` is inert if and only
if both its images are inert (`IsInfinityOperad.of_isPullback_nerve`). This follows from the model
structure for ∞-operads. There the ∞-operads are the fibrant objects, and `T` is their product.

Algebras over `Y` with values in `X` are the sections of `T` over `Y` that preserve inert edges
(`exists_algebraSubcomplex_iso_of_isPullback_nerve`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalClosed SSet
open HigherToposTheory (MarkedSSet MarkedSSetOver)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X Y T : SSet.{u}} {k : T ⟶ X} {t : T ⟶ Y} {p : X ⟶ FinitePointed.nerve.{u}}
  {q : Y ⟶ FinitePointed.nerve.{u}}

/-- The fiber product `T` of two ∞-operads over `N(Fin∗)` is an ∞-operad. The projection `t` to one
factor is a fibration of ∞-operads. An edge of `T` is inert if and only if both its images are
inert. -/
theorem IsInfinityOperad.of_isPullback_nerve [X.Quasicategory] [Y.Quasicategory]
    (sq : IsPullback k t p q) (hp : IsInfinityOperad p) (hq : IsInfinityOperad q) :
    ∃ _ : T.Quasicategory, IsInfinityOperad (t ≫ q) ∧ IsOperadFibration (t ≫ q) q t ∧
      ∀ e, IsInertEdge (t ≫ q) e ↔ IsInertEdge p (e ≫ k) ∧ IsInertEdge q (e ≫ t) := by
  let P := naturalPreoperad p
  let R := naturalPreoperad q
  -- the marked simplicial set `T` in which an edge is marked if both its images are inert
  let W : MarkedOver inertEdges.{u} :=
    ⟨MarkedSSetOver.mk
      { obj := T
        marked := {e | e ≫ k ∈ P.obj.left.marked ∧ e ≫ t ∈ R.obj.left.marked}
        const_mem := fun x ↦ ⟨SSet.const_comp x k ▸ MarkedSSet.const_mem _ _,
          SSet.const_comp x t ▸ MarkedSSet.const_mem _ _⟩ } (t ≫ q),
      fun e he ↦ (congrArg (· ∈ inertEdges.{u}) (Category.assoc e t q)).mp (R.property _ he.2)⟩
  let F : W ⟶ R := ObjectProperty.homMk (Over.homMk ⟨t, fun he ↦ he.2⟩ (MarkedSSet.hom_ext rfl))
  let G : W ⟶ P := ObjectProperty.homMk (Over.homMk ⟨k, fun he ↦ he.1⟩ (MarkedSSet.hom_ext sq.w))
  obtain ⟨M, -, -, -, -, -, hf, hF⟩ := exists_modelCategory.{u}
  let := M
  have : IsFibrant P := (hf P).2 (isMarkedOperad_naturalPreoperad hp)
  have h : Fibration F := by
    rw [fibration_iff, ← trivialCofibrations_rlp]
    intro A B i hi
    obtain ⟨_, _⟩ := (mem_trivialCofibrations_iff i).1 hi
    refine ⟨fun {a b} sq' ↦ ?_⟩
    have sP : CommSq (a ≫ G) i (terminal.from P) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
    have w : sP.lift.hom.left.hom ≫ p = b.hom.left.hom ≫ q :=
      (congrArg MarkedSSet.Hom.hom (Over.w sP.lift.hom)).trans
        (congrArg MarkedSSet.Hom.hom (Over.w b.hom)).symm
    let l : B ⟶ W := ObjectProperty.homMk (Over.homMk
      ⟨sq.lift _ _ w, fun {e} he ↦
        ⟨(congrArg (· ∈ P.obj.left.marked) ((Category.assoc _ _ _).trans
            (congrArg (e ≫ ·) (sq.lift_fst _ _ w)))).mpr (sP.lift.hom.left.map_mem he),
          (congrArg (· ∈ R.obj.left.marked) ((Category.assoc _ _ _).trans
            (congrArg (e ≫ ·) (sq.lift_snd _ _ w)))).mpr (b.hom.left.map_mem he)⟩⟩
      (MarkedSSet.hom_ext ((sq.lift_snd_assoc _ _ w _).trans
        (congrArg MarkedSSet.Hom.hom (Over.w b.hom)))))
    refine ⟨⟨⟨l, ?_, MarkedOver.hom_ext (sq.lift_snd _ _ w)⟩⟩⟩
    refine MarkedOver.hom_ext (sq.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq.lift_fst _ _ w)).trans ?_)
      exact congrArg (·.hom.left.hom) sP.fac_left
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq.lift_snd _ _ w)).trans ?_)
      exact congrArg (·.hom.left.hom) sq'.w.symm
  obtain ⟨⟨_, h₁, h₂⟩, h₃⟩ := (hF F (isMarkedOperad_naturalPreoperad hq)).1 h
  have h₄ (e) : IsInertEdge (t ≫ q) e ↔ IsInertEdge p (e ≫ k) ∧ IsInertEdge q (e ≫ t) := by
    refine (Set.ext_iff.1 h₂ e).symm.trans (and_congr ?_ ?_)
    · exact Set.ext_iff.1 (marked_naturalPreoperad p) _
    · exact Set.ext_iff.1 (marked_naturalPreoperad q) _
  exact ⟨‹_›, h₁, ⟨⟨rfl, fun e he ↦ ((h₄ e).1 he).2⟩, h₃⟩, h₄⟩

/-- Let `T` be the fiber product of `p : X ⟶ N(Fin∗)` and `q : Y ⟶ N(Fin∗)`, and suppose that an
edge of `T` is inert if and only if both its images are inert. Then algebras over `Y` with values in
`X` are the sections of `T` over `Y` that preserve inert edges. -/
theorem exists_algebraSubcomplex_iso_of_isPullback_nerve (sq : IsPullback k t p q)
    (h : ∀ e, IsInertEdge (t ≫ q) e ↔ IsInertEdge p (e ≫ k) ∧ IsInertEdge q (e ≫ t)) :
    ∃ i : (algebraSubcomplex q p : SSet.{u}) ≅ (relativeAlgebraSubcomplex q (𝟙 Y) t : SSet.{u}),
      i.hom ≫ mapsOverInclusion (𝟙 Y) t _ ≫ (ihom Y).map k = mapsOverInclusion q p _ := by
  obtain ⟨i, hi⟩ := exists_mapsOverSubcomplex_iso_of_isPullback sq (Category.id_comp q)
    (Q := IsOperadMap (𝟙 _ ≫ q) (t ≫ q)) (Q' := IsOperadMap q p) fun F hF ↦ by
      refine and_congr (iff_of_true ?_ ?_) (forall₂_congr fun e he ↦ ?_)
      · rw [← Category.assoc, hF]
      · rw [Category.assoc, sq.w, ← Category.assoc, hF, Category.id_comp]
      · rw [h, Category.assoc, Category.assoc, hF, Category.comp_id]
        exact and_iff_left ((congrArg (IsInertEdge · e) (Category.id_comp q)).mp he)
  exact ⟨i.symm, (Iso.inv_comp_eq i).2 hi.symm⟩

end HigherAlgebra.Operad
