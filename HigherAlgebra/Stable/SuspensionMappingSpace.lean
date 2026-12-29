module

public import HigherAlgebra.Quasicategories.LoopSpaces
public import HigherAlgebra.Stable.PointwiseSuspension
public import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.Stable.FunctorCategory
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories

/-!
# The mapping space out of a suspension

Let `S` be a suspension of `X` in a stable quasicategory `C`, and let `o` be a null map from `X` to
`Y`. We construct an equivalence from the mapping space from `S` to `Y` to the space of loops at `o`
in the mapping space from `X` to `Y`.

A family of arrows from `S` to `Y`, indexed by a simplicial set `T`, is an arrow in the stable
quasicategory of `T`-diagrams. Its loop class there gives a family of loops, which is unique up to
homotopy. Conversely every family of loops comes from a family of arrows. The equivalence is the
family of loops of the universal family. This description also shows that it is natural for functors
that preserve zero objects and the suspension square.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero cylinderMappingFiber cylinderMappingFiberVertexEquiv
  cylinderMappingFiber_kanComplex exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.WeakExponentialLimit (constantDiagrams)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

attribute [local instance] cylinderMappingFiber_kanComplex HigherToposTheory.quasicategory_ihom

variable {C D T : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {X S Y : C _⦋0⦌}
  {s : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
  {o : (cylinderMappingFiber X Y) _⦋0⦌}

private theorem areHomotopic_ihom_map (T : SSet.{u}) {A B : SSet.{u}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) :
    AreHomotopic ((ihom T).map f) ((ihom T).map g) := by
  have w (f : A ⟶ B) : (ihom T).map f = curry ((ihom.ev T).app A ≫ f) := by
    rw [curry_natural_right, ← uncurry_id_eq_ev, curry_uncurry, Category.id_comp]
  rw [w, w, areHomotopic_curry_iff]
  exact h.comp_left _

private theorem exists_map_eq {A B : SSet.{u}} (i : A ≅ B) {a a' : A _⦋0⦌}
    (e : SSet.Edge (i.hom.app _ a) (i.hom.app _ a')) : ∃ e' : SSet.Edge a a', e'.map i.hom = e := by
  have h (x : A _⦋0⦌) : i.inv.app _ (i.hom.app _ x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id _) x
  refine ⟨.mk (i.inv.app _ e.edge) ((e.map i.inv).src_eq.trans (h a))
    ((e.map i.inv).tgt_eq.trans (h a')), SSet.Edge.ext ?_⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app i.inv_hom_id _) e.edge

private theorem homMk_map_eq_iff {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (i : A ≅ B)
    {a a' : A _⦋0⦌} (e e' : SSet.Edge a a') :
    SSet.HomotopyCategory.homMk (e.map i.hom) = SSet.HomotopyCategory.homMk (e'.map i.hom) ↔
      SSet.HomotopyCategory.homMk e = SSet.HomotopyCategory.homMk e' := by
  have : (SSet.mapHomotopyCategory i.hom).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (MorphismProperty.of_isIso _ i.hom)
  exact ⟨fun h => (SSet.mapHomotopyCategory i.hom).map_injective h,
    fun h => congrArg (SSet.mapHomotopyCategory i.hom).map h⟩

/-! ### Families of loops -/

private theorem isNullMap_family (ho : IsNullMap o) :
    IsNullMap ((familyIso T X Y).hom.app _ (constVertex T o)) := by
  rw [← constantDiagrams_app T o, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    constantDiagrams_comp_familyIso_hom]
  exact ho.map (constantDiagrams T C)
    (fun z hz => by rw [constantDiagrams_app]; exact isZero_constVertex hz) _ _

/-- Let `s` be a suspension square from `X` to `S` and let `o` be a null map from `X` to `Y`. The
family `β` of loops at `o` is a family of loops of the family `α` of arrows from `S` to `Y`: in the
quasicategory of `T`-diagrams, `α` has the loop `β`. -/
def IsLoopFamily (hC : IsStable C) (hs : IsSuspensionSquare X S s) (ho : IsNullMap o)
    (α : T ⟶ cylinderMappingFiber S Y) (β : T ⟶ cylinderMappingFiber o o) : Prop :=
  IsLoopOf (isSuspensionSquare_constSquare (K := T) hC hs) (isNullMap_family ho)
    (familyEdge α) ((familyEdge β).map (familyIso T X Y).hom)

namespace IsLoopFamily

variable {hC : IsStable C} {hs : IsSuspensionSquare X S s} {ho : IsNullMap o}
  {α α' : T ⟶ cylinderMappingFiber S Y} {β β' : T ⟶ cylinderMappingFiber o o}

private theorem homMk_eq_iff :
    SSet.HomotopyCategory.homMk ((familyEdge β).map (familyIso T X Y).hom) =
      SSet.HomotopyCategory.homMk ((familyEdge β').map (familyIso T X Y).hom) ↔
        AreHomotopic β β' := by
  rw [homMk_map_eq_iff, homMk_familyEdge_eq_iff]

/-- The family of loops is determined up to homotopy. -/
theorem areHomotopic_right (h : IsLoopFamily hC hs ho α β) (h' : IsLoopFamily hC hs ho α β') :
    AreHomotopic β β' :=
  homMk_eq_iff.1 (Eq.trans (Eq.symm h) h')

/-- The family of arrows is determined up to homotopy. -/
theorem areHomotopic_left (h : IsLoopFamily hC hs ho α β) (h' : IsLoopFamily hC hs ho α' β) :
    AreHomotopic α α' :=
  (homMk_familyEdge_eq_iff _ _).1 (IsLoopOf.homMk_eq h h')

/-- A homotopic family of loops is a family of loops of the same arrows. -/
theorem of_areHomotopic_right (h : IsLoopFamily hC hs ho α β) (w : AreHomotopic β β') :
    IsLoopFamily hC hs ho α β' :=
  Eq.trans h (homMk_eq_iff.2 w)

/-- Homotopic families of arrows have the same families of loops. -/
theorem of_areHomotopic_left (h : IsLoopFamily hC hs ho α β) (w : AreHomotopic α α') :
    IsLoopFamily hC hs ho α' β :=
  (congrArg (fun θ => (loopClass _ _ θ).asIso.hom)
    ((homMk_familyEdge_eq_iff _ _).2 w.symm)).trans h

variable (hC hs ho)

/-- Every family of arrows from `S` to `Y` has a family of loops. -/
theorem exists_right (α : T ⟶ cylinderMappingFiber S Y) : ∃ β, IsLoopFamily hC hs ho α β := by
  obtain ⟨γ, h⟩ := IsLoopOf.exists_right (isSuspensionSquare_constSquare (K := T) hC hs)
    (isNullMap_family ho) (familyEdge α)
  obtain ⟨γ', rfl⟩ := exists_map_eq _ γ
  obtain ⟨β, rfl⟩ := exists_familyEdge_eq γ'
  exact ⟨β, h⟩

/-- Every family of loops at `o` is a family of loops of a family of arrows from `S` to `Y`. -/
theorem exists_left (β : T ⟶ cylinderMappingFiber o o) : ∃ α, IsLoopFamily hC hs ho α β := by
  obtain ⟨e, h⟩ := IsLoopOf.exists_left (isSuspensionSquare_constSquare (K := T) hC hs)
    (isNullMap_family ho) ((familyEdge β).map (familyIso T X Y).hom)
  obtain ⟨α, rfl⟩ := exists_familyEdge_eq e
  exact ⟨α, h⟩

/-- The constant family at a null map has the constant family of constant loops. -/
theorem const {o' : (cylinderMappingFiber S Y) _⦋0⦌} (ho' : IsNullMap o') :
    IsLoopFamily (T := T) hC hs ho (SSet.const o') (SSet.const (constLoop o)) := by
  refine (isLoopOf_id hC hs ho ho').map hC ((IsStable.functorCategory T hC)) (constantDiagrams T C)
    (fun z hz => by rw [constantDiagrams_app]; exact isZero_constVertex hz) _ rfl
    (constantDiagrams_app T X) (constantDiagrams_app T S) (constantDiagrams_app T Y)
    (AreHomotopic.refl _) ?_ _ (familyEdge_const o') ?_
  · rw [← constantDiagrams_comp_familyIso_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
      constantDiagrams_app]
  · rw [← constantDiagrams_comp_familyIso_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
    refine congrArg ((familyIso T X Y).hom.app _) ((familyEdge_const _).trans ?_)
    rw [vertexEquiv_constLoop]

variable {hC hs ho}

/-- Families of loops are natural in the index. -/
theorem comp_left (h : IsLoopFamily hC hs ho α β) {T' : SSet.{u}} (k : T' ⟶ T) :
    IsLoopFamily hC hs ho (k ≫ α) (k ≫ β) := by
  obtain ⟨z, hz⟩ := hC.1
  refine IsLoopOf.map (IsStable.functorCategory T hC) (IsStable.functorCategory T' hC) h
    ((pre k).app C) (fun _ => isZero_app_of_isZero _ (isZero_constVertex hz)
      (by rw [pre_app_constVertex]; exact isZero_constVertex hz)) _ ?_
    (pre_app_constVertex k X) (pre_app_constVertex k S) (pre_app_constVertex k Y)
    (AreHomotopic.refl _) ?_ _ (familyEdge_comp_left k α) ?_
  · rw [constSquare, constSquare, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← Functor.map_comp, constantDiagrams_comp_pre]
  · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, familyIso_hom_comp_pre,
      NatTrans.comp_app, ConcreteCategory.comp_apply, pre_app_constVertex]
  · rw [SSet.Edge.map_edge, SSet.Edge.map_edge, ← ConcreteCategory.comp_apply,
      ← NatTrans.comp_app, familyIso_hom_comp_pre, familyEdge_comp_left]
    rfl

/-- Families of loops are natural for functors that preserve zero objects and the suspension
square. The map `U` of mapping spaces is only assumed to be homotopic to the one induced by the
functor. -/
theorem map (h : IsLoopFamily hC hs ho α β) (hD : IsStable D) (F : C ⟶ D)
    (hF : ∀ z, IsZero C z → IsZero D (F.app (op ⦋0⦌) z)) {X' S' Y' : D _⦋0⦌}
    {s'} (hs' : IsSuspensionSquare X' S' s') (hss' : ((ihom _).map F).app _ s = s')
    (hX : F.app _ X = X') (hS : F.app _ S = S') (hY : F.app _ Y = Y')
    {U : cylinderMappingFiber X Y ⟶ cylinderMappingFiber X' Y'}
    (hU : AreHomotopic (mappingFiberMap F hX hY) U) {o' : (cylinderMappingFiber X' Y') _⦋0⦌}
    (hUo : U.app _ o = o') (ho' : IsNullMap o') :
    IsLoopFamily hD hs' ho' (α ≫ mappingFiberMap F hS hY) (β ≫ mappingFiberMap U hUo hUo) := by
  obtain ⟨z, hz⟩ := hC.1
  have hu (x) (hx : F.app _ X = x) (y) (hy : F.app _ Y = y) :
      mappingFiberMap ((ihom T).map F) ((ihom_map_app_constVertex F X).trans (congrArg _ hx))
        ((ihom_map_app_constVertex F Y).trans (congrArg _ hy)) =
      (familyIso T X Y).inv ≫ (ihom T).map (mappingFiberMap F hx hy) ≫ (familyIso T x y).hom := by
    rw [Iso.eq_inv_comp, familyIso_hom_comp_map]
  have hc (n) (v) : (familyIso T X Y).inv.app n ((familyIso T X Y).hom.app n v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (familyIso T X Y).hom_inv_id n) v
  refine IsLoopOf.map (IsStable.functorCategory T hC) (IsStable.functorCategory T hD) h
    ((ihom T).map F) (fun _ => isZero_app_of_isZero _ (isZero_constVertex hz)
      (by rw [ihom_map_app_constVertex]; exact isZero_constVertex (hF z hz))) _ ?_
    ((ihom_map_app_constVertex F X).trans (congrArg _ hX))
    ((ihom_map_app_constVertex F S).trans (congrArg _ hS))
    ((ihom_map_app_constVertex F Y).trans (congrArg _ hY))
    (U := (familyIso T X Y).inv ≫ (ihom T).map U ≫ (familyIso T X' Y').hom) ?_ ?_ _
    (familyEdge_comp_mappingFiberMap F hS hY α) ?_
  · rw [constSquare, constSquare, ← hss', ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← Functor.map_comp, constantDiagrams_comp_ihom_map, Functor.map_comp]
    rfl
  · rw [hu]
    exact ((areHomotopic_ihom_map T hU).comp_right _).comp_left _
  · simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [hc, ihom_map_app_constVertex, hUo]
  · simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.Edge.map_edge]
    rw [hc, familyEdge_comp_mappingFiberMap]

end IsLoopFamily

/-! ### The mapping space out of a suspension -/

/-- Let `S` be a suspension of `X` in a stable quasicategory. For all null maps `o'` from `S` to `Y`
and `o` from `X` to `Y`, there is an equivalence from the mapping space from `S` to `Y` to the space
of loops at `o` which sends `o'` to the constant loop. It sends every family of arrows to a family
of loops of these arrows. -/
theorem exists_suspensionLoopMap (hC : IsStable C) (hs : IsSuspensionSquare X S s)
    (ho : IsNullMap o) {o' : (cylinderMappingFiber S Y) _⦋0⦌} (ho' : IsNullMap o') :
    ∃ φ : cylinderMappingFiber S Y ⟶ cylinderMappingFiber o o, φ.app _ o' = constLoop o ∧
      SSet.categoricalEquivalences φ ∧ IsLoopFamily hC hs ho (𝟙 _) φ := by
  obtain ⟨φ₀, h₀⟩ := IsLoopFamily.exists_right hC hs ho (𝟙 (cylinderMappingFiber S Y))
  have h₁ := h₀.comp_left (SSet.const o' : (Δ[0] : SSet.{u}) ⟶ _)
  rw [Category.comp_id] at h₁
  have : Mono (SSet.const o' : (Δ[0] : SSet.{u}) ⟶ cylinderMappingFiber S Y) :=
    SSet.stdSimplex.isTerminalObj₀.mono_from _
  obtain ⟨φ, h, hφ⟩ := exists_areHomotopic_extension _ φ₀
    (h₁.areHomotopic_right (IsLoopFamily.const hC hs ho ho'))
  have h₂ := h₀.of_areHomotopic_right hφ
  refine ⟨φ, ?_, ?_, h₂⟩
  · simpa [SSet.const_app] using
      ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0)
  · obtain ⟨ψ, h₃⟩ := IsLoopFamily.exists_left hC hs ho (𝟙 (cylinderMappingFiber o o))
    have h₄ := h₂.comp_left ψ
    have h₅ := h₃.comp_left φ
    rw [Category.comp_id] at h₄ h₅
    have h₆ : AreHomotopic (φ ≫ ψ) (𝟙 _) := h₅.areHomotopic_left h₂
    have h₇ : AreHomotopic (ψ ≫ φ) (𝟙 _) := h₄.areHomotopic_right h₃
    exact (SSet.categoricalEquivalences_iff_exists_inverse _).2
      ⟨ψ, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₆,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₇⟩

end HigherAlgebra.Stable
