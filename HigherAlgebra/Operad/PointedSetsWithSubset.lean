module

public import HigherAlgebra.Operad.MonoidalSubcategory
public import HigherAlgebra.Quasicategory.NerveFiberMap
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import HigherAlgebra.FinitePointed.Fiber
import HigherAlgebra.Operad.MonoidalFunctorImage
import HigherAlgebra.Operad.NerveCriterion
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Finite pointed sets with a subset

Let `FinitePointed.WithSubset` be the category of finite pointed sets with a subset of the ordinary
elements. A morphism is a map of pointed sets that sends each element of the subset to an element of
the subset or to the basepoint. The functor `FinitePointed.WithSubset.forget` to finite pointed sets
is an opfibration: the subset of the target of a coCartesian morphism is the image of the subset of
the source.

The nerve of this functor is a coCartesian fibration
(`Operad.isCocartesianFibration_nerveMap_withSubset`) and an ∞-operad
(`Operad.isInfinityOperad_nerveMap_withSubset`). It is the symmetric monoidal category given by the
ordered set of two truth values with the disjunction as product.

The functor `FinitePointed.WithSubset.full` sends a finite pointed set to the same set with the
subset of all ordinary elements. It is a fully faithful section of the forgetful functor, and a map
of ∞-operads (`Operad.isOperadMap_nerveMap_withSubset_full`). It does not preserve all coCartesian
edges, because the unit of the disjunction is the value false. Its essential image is not stable
under the operations (`Operad.not_isStableUnderOperations_essImage_withSubset_full`).
-/

@[expose] public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace FinitePointed

/-- A finite pointed set with a subset of the ordinary elements. -/
structure WithSubset : Type u where
  /-- The finite pointed set. -/
  base : FinitePointed.{u}
  /-- The subset of the ordinary elements. -/
  subset : Set (ULift.{u} (Fin base.arity))

namespace WithSubset

/-- The map `f` sends the elements of `S` to elements of `T` or to the basepoint. -/
def MapsInto {M N : FinitePointed.{u}} (f : M ⟶ N) (S : Set (ULift.{u} (Fin M.arity)))
    (T : Set (ULift.{u} (Fin N.arity))) : Prop :=
  ∀ j ∈ S, ∀ i, f.toFun (some j) = some i → i ∈ T

variable {L M N : FinitePointed.{u}} {f : L ⟶ M} {g : M ⟶ N} {S : Set (ULift.{u} (Fin L.arity))}
  {T : Set (ULift.{u} (Fin M.arity))} {U : Set (ULift.{u} (Fin N.arity))}

/-- The identity maps every set of ordinary elements into itself. -/
theorem mapsInto_id (S : Set (ULift.{u} (Fin L.arity))) : MapsInto (𝟙 L) S S :=
  fun _ hj _ h ↦ Option.some.inj h ▸ hj

/-- The composite `f ≫ g` maps `S` into `U` if and only if `g` maps the image of `S` into `U`. -/
theorem mapsInto_comp_iff :
    MapsInto (f ≫ g) S U ↔ MapsInto g {i | ∃ j ∈ S, f.toFun (some j) = some i} U := by
  constructor
  · rintro h i ⟨j, hj, hi⟩ k hk
    exact h j hj k ((congrArg g.toFun hi).trans hk)
  · intro h j hj k hk
    change g.toFun (f.toFun (some j)) = some k at hk
    cases hi : f.toFun (some j) with
    | none => rw [hi, g.map_point] at hk; cases hk
    | some i => exact h i ⟨j, hj, hi⟩ k (hi ▸ hk)

/-- Composites of maps that respect the subsets respect the subsets. -/
theorem MapsInto.comp (hf : MapsInto f S T) (hg : MapsInto g T U) : MapsInto (f ≫ g) S U :=
  mapsInto_comp_iff.2 fun i ⟨j, hj, hi⟩ ↦ hg i (hf j hj i hi)

instance : SmallCategory WithSubset.{u} where
  Hom A B := {f : A.base ⟶ B.base // MapsInto f A.subset B.subset}
  id A := ⟨𝟙 _, mapsInto_id _⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩

/-- The functor that forgets the subset. -/
def forget : WithSubset.{u} ⥤ FinitePointed.{u} where
  obj A := A.base
  map f := f.1

/-- The functor that sends a finite pointed set to the same set with the full subset. -/
def full : FinitePointed.{u} ⥤ WithSubset.{u} where
  obj M := ⟨M, Set.univ⟩
  map f := ⟨f, fun _ _ _ _ ↦ trivial⟩

instance : full.{u}.Full where
  map_surjective f := ⟨f.1, rfl⟩

instance : full.{u}.Faithful where
  map_injective h := congrArg Subtype.val h

/-- A morphism is strongly coCartesian if every element of the subset of the target is the image of
an element of the subset of the source. -/
theorem isStronglyCocartesian_forget {A B : WithSubset.{u}} (φ : A ⟶ B)
    (h : ∀ i ∈ B.subset, ∃ j ∈ A.subset, φ.1.toFun (some j) = some i) :
    forget.IsStronglyCocartesian (forget.map φ) φ where
  universal_property' {C} g ψ _ := by
    have h' : φ.1 ≫ g = ψ.1 := IsHomLift.eq_of_isHomLift forget (forget.map φ ≫ g) ψ
    let χ : B ⟶ C := ⟨g, fun i hi ↦ mapsInto_comp_iff.1 (h' ▸ ψ.2) i (h i hi)⟩
    exact ⟨χ, ⟨IsHomLift.map (p := forget) χ, Subtype.ext h'⟩,
      fun χ' ⟨_, _⟩ ↦ Subtype.ext (IsHomLift.eq_of_isHomLift forget g χ').symm⟩

/-- Every morphism from the image of an object has a strongly coCartesian lift. -/
theorem exists_isStronglyCocartesian (A : WithSubset.{u}) {N : FinitePointed.{u}}
    (f : A.base ⟶ N) : ∃ (B : WithSubset.{u}) (φ : A ⟶ B), forget.IsStronglyCocartesian f φ := by
  let φ : A ⟶ ⟨N, {i | ∃ j ∈ A.subset, f.toFun (some j) = some i}⟩ :=
    ⟨f, fun j hj _ h ↦ ⟨j, hj, h⟩⟩
  exact ⟨_, φ, isStronglyCocartesian_forget φ fun _ h ↦ h⟩

/-- The morphism `ρ N i` maps `T` into `U` if and only if `i ∈ T` implies that the ordinary element
of `⟨1⟩` belongs to `U`. -/
theorem mapsInto_ρ_iff {T : Set (ULift.{u} (Fin N.arity))} {i : ULift.{u} (Fin N.arity)}
    {U : Set (ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity))} :
    MapsInto (ρ N i) T U ↔ (i ∈ T → ⟨0⟩ ∈ U) := by
  constructor
  · exact fun h hi ↦ h i hi ⟨0⟩ ((comp_ρ_toFun_eq_some_iff (𝟙 N) i _ _).2 rfl)
  · intro h j hj k hk
    obtain rfl := Option.some.inj ((comp_ρ_toFun_eq_some_iff (𝟙 N) i k (some j)).1 hk)
    exact FinitePointed.eq_up_zero k ▸ h hj

/-- The condition on `f` can be checked after composition with the morphisms `ρ N i`. -/
theorem mapsInto_of_comp_ρ (f : M ⟶ N) {T : Set (ULift.{u} (Fin M.arity))}
    {U : Set (ULift.{u} (Fin N.arity))} (h : ∀ i, MapsInto (f ≫ ρ N i) T {_x | i ∈ U}) :
    MapsInto f T U :=
  fun j hj i hi ↦ h i j hj ⟨0⟩ ((comp_ρ_toFun_eq_some_iff f i _ _).2 hi)

end WithSubset

end FinitePointed

namespace Operad

open FinitePointed (WithSubset allToOne ρ)
open HigherAlgebra.Quasicategory (nerveFiberMap)

/-- If all morphisms have strongly coCartesian lifts, then the nerve of a functor is a coCartesian
fibration. -/
private theorem isCocartesianFibration_nerveMap {E C : Type u} [SmallCategory E]
    [SmallCategory C] (F : E ⥤ C)
    (h : ∀ (a : E) (c : C) (f : F.obj a ⟶ c), ∃ (b : E) (φ : a ⟶ b),
      F.IsStronglyCocartesian f φ) : IsCocartesianFibration (nerveMap.{u, u} F) := by
  have : InnerFibration (nerveMap.{u, u} F) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  refine (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge _).2
    ⟨this, fun g x hx ↦ ?_⟩
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  rw [SSet.yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm] at hx
  replace hx := SSet.yonedaEquiv.symm.injective hx
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨c, d, f, rfl⟩ := ComposableArrows.mk₁_surjective g
  obtain rfl : F.obj a = c := congrArg (fun z : ComposableArrows C 0 ↦ z.left) hx
  obtain ⟨b, φ, hφ⟩ := h a d f
  obtain rfl : F.obj b = d := IsHomLift.codomain_eq F f φ
  obtain rfl : f = F.map φ := IsHomLift.eq_of_isHomLift F f φ
  refine ⟨SSet.yonedaEquiv.symm (ComposableArrows.mk₁ φ), ?_, ?_,
    Quasicategory.isCocartesianEdge_nerveMap F φ⟩
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve E) _ _).trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  · exact (SSet.yonedaEquiv_symm_comp (X := nerve E) _ _).trans (congrArg _ (nerveMap_app_mk₁ F φ))

/-- The nerve of the category of finite pointed sets with a subset is a coCartesian fibration over
the nerve of the category of finite pointed sets. -/
theorem isCocartesianFibration_nerveMap_withSubset :
    IsCocartesianFibration (nerveMap.{u, u} WithSubset.forget) :=
  isCocartesianFibration_nerveMap _ fun A _ f ↦ A.exists_isStronglyCocartesian f

/-- The nerve of the category of finite pointed sets with a subset is an ∞-operad. -/
theorem isInfinityOperad_nerveMap_withSubset :
    IsInfinityOperad (nerveMap.{u, u} WithSubset.forget) := by
  have mem {N : FinitePointed.{u}} (T : Set (ULift.{u} (Fin N.arity))) (i) :
      WithSubset.MapsInto (ρ N i) T {_x | i ∈ T} := WithSubset.mapsInto_ρ_iff.2 id
  refine isInfinityOperad_nerveMap _ (fun A N f _ ↦ A.exists_isStronglyCocartesian f)
    (fun B ↦ ?_) (fun N z hz ↦ ?_)
  · let e (i) : B ⟶ ⟨FinitePointed.obj 1, {_x | i ∈ B.subset}⟩ := ⟨ρ _ i, mem _ i⟩
    refine ⟨_, e, fun i ↦ WithSubset.isStronglyCocartesian_forget (e i) fun k hk ↦
      ⟨i, hk, FinitePointed.eq_up_zero k ▸
        (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 _) i _ _).2 rfl⟩,
      fun A f g hg ↦ ?_⟩
    have hg' (i) : f ≫ ρ _ i = (g i).1 :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ WithSubset.forget A ⟨FinitePointed.obj 1, _⟩ _ (g i) (hg i)
    let h : A ⟶ B := ⟨f, WithSubset.mapsInto_of_comp_ρ f fun i ↦ by rw [hg' i]; exact (g i).2⟩
    exact ⟨h, ⟨IsHomLift.map (p := WithSubset.forget) h, fun i ↦ Subtype.ext (hg' i)⟩,
      fun h' ⟨_, _⟩ ↦ Subtype.ext (IsHomLift.eq_of_isHomLift WithSubset.forget f h').symm⟩
  · have hz' (i) : ∃ U, z i = ⟨FinitePointed.obj 1, U⟩ := by
      have hi := hz i
      generalize z i = b at hi ⊢
      obtain ⟨b, U⟩ := b
      obtain rfl : b = _ := hi
      exact ⟨U, rfl⟩
    choose U hU using hz'
    obtain rfl : z = fun i ↦ ⟨FinitePointed.obj 1, U i⟩ := funext hU
    let e (i) : (⟨N, {i | ⟨0⟩ ∈ U i}⟩ : WithSubset) ⟶ ⟨FinitePointed.obj 1, U i⟩ :=
      ⟨ρ _ i, WithSubset.mapsInto_ρ_iff.2 id⟩
    refine ⟨_, e, rfl, fun i ↦ WithSubset.isStronglyCocartesian_forget (e i) fun k hk ↦ ?_⟩
    rw [FinitePointed.eq_up_zero k] at hk ⊢
    exact ⟨i, hk, (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 _) i _ _).2 rfl⟩

/-- The section that takes the full subset is a map of ∞-operads. -/
theorem isOperadMap_nerveMap_withSubset_full :
    IsOperadMap (𝟙 _) (nerveMap.{u, u} WithSubset.forget) (nerveMap.{u, u} WithSubset.full) := by
  refine ⟨rfl, fun e he ↦ ⟨he.1, ?_⟩⟩
  obtain ⟨⟨M, N, f, he, hf⟩, -⟩ := he
  obtain rfl : e = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) :=
    (Category.comp_id e).symm.trans he
  have : WithSubset.forget.IsStronglyCocartesian (WithSubset.forget.map (WithSubset.full.map f))
      (WithSubset.full.map f) :=
    WithSubset.isStronglyCocartesian_forget _ fun i _ ↦ by
      obtain ⟨x, hx, -⟩ := hf i
      cases x with
      | none => rw [f.map_point] at hx; cases hx
      | some j => exact ⟨j, trivial, hx⟩
  have h := (SSet.yonedaEquiv_symm_comp (X := FinitePointed.nerve.{u}) (ComposableArrows.mk₁ f)
    (nerveMap.{u, u} WithSubset.full)).trans
      (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ WithSubset.full f))
  exact h ▸ Quasicategory.isCocartesianEdge_nerveMap WithSubset.forget (WithSubset.full.map f)

/-- The essential image of the section that takes the full subset is not stable under the
operations: it does not contain the unit, which is the empty subset of `⟨1⟩`. -/
theorem not_isStableUnderOperations_essImage_withSubset_full
    (h : nerveMap.{u, u} WithSubset.full ≫ nerveMap.{u, u} WithSubset.forget ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _) :
    ¬ IsStableUnderOperations (𝟙 FinitePointed.nerve.{u}) (nerveMap.{u, u} WithSubset.forget)
      (fiberClass (mapHomotopyCategory (nerveFiberMap (nerveMap.{u, u} WithSubset.full) h
        (FinitePointed.obj 1))).essImage) := by
  intro hs
  -- The empty direct sum `A`, and the coCartesian edge to the unit `B`.
  let A : WithSubset.{u} := ⟨FinitePointed.obj 0, ∅⟩
  let B : WithSubset.{u} := ⟨FinitePointed.obj 1, ∅⟩
  have em (i : ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity)) : False := Fin.elim0 i.down
  let φ : A ⟶ B := ⟨allToOne _, fun _ hj ↦ hj.elim⟩
  have : WithSubset.forget.IsStronglyCocartesian (WithSubset.forget.map φ) φ :=
    WithSubset.isStronglyCocartesian_forget φ fun _ hi ↦ hi.elim
  have hB := hs (N := FinitePointed.obj 0) (x := nerveEquiv.symm A) (y := nerveEquiv.symm B)
    (z := fun i ↦ (em i).elim) (e := fun i ↦ (em i).elim) (d := nerve.edgeMk φ)
    ⟨nerveMap_app_mk₀ WithSubset.forget A, fun i ↦ (em i).elim⟩ (fun i ↦ (em i).elim)
    (nerveMap_app_mk₁ WithSubset.forget φ)
    (Quasicategory.isCocartesianEdge_nerveMap WithSubset.forget φ) fun i ↦ (em i).elim
  -- So there is an edge over the identity from an object with the full subset to `B`.
  obtain ⟨M, k, hM, hk, -⟩ := (fiberClass_essImage_iff _ _).1 hB
  obtain ⟨M, rfl⟩ := nerveEquiv.symm.surjective M
  obtain rfl : M = FinitePointed.obj 1 :=
    congrArg (fun z : ComposableArrows FinitePointed.{u} 0 ↦ z.left) hM
  let k' : Edge (X := nerve WithSubset.{u})
      (nerveEquiv.symm (WithSubset.full.obj (FinitePointed.obj 1))) (nerveEquiv.symm B) :=
    Edge.mk k.edge (k.src_eq.trans (nerveMap_app_mk₀ WithSubset.full _)) k.tgt_eq
  obtain ⟨ψ, hψ⟩ := nerve.edgeMk_surjective k'
  have hψ' : ComposableArrows.mk₁ (WithSubset.forget.map ψ) =
      ComposableArrows.mk₁ (𝟙 (FinitePointed.obj.{u} 1)) := by
    refine (nerveMap_app_mk₁ WithSubset.forget ψ).symm.trans (Eq.trans ?_ hk)
    exact congrArg ((nerveMap.{u, u} WithSubset.forget).app (op ⦋1⦌))
      (congrArg (fun e : Edge (X := nerve WithSubset.{u}) _ _ ↦ e.edge) hψ)
  have hψ₁ : ψ.1 = 𝟙 (FinitePointed.obj.{u} 1) := Quasicategory.mk₁_injective hψ'
  let i : ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity) := ⟨(0 : Fin 1)⟩
  have hi : ψ.1.toFun (some i) = some i :=
    congrArg (fun g : FinitePointed.obj.{u} 1 ⟶ FinitePointed.obj 1 ↦ g.toFun (some i)) hψ₁
  exact ψ.2 i trivial i hi

end Operad

end HigherAlgebra
