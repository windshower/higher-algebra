module

public import HigherAlgebra.Operad.NaturalPreoperad
public import HigherAlgebra.Operad.TrivialOperad
import HigherAlgebra.MarkedSimplicialSet.FlatObject
import HigherAlgebra.Operad.SectionRestriction
import HigherAlgebra.Operad.TrivialOperadAlgebras

/-!
# ∞-operads over the trivial ∞-operad and their fiber over `⟨1⟩`

Let `r : O ⟶ N(Fin∗)` be an ∞-operad whose structure map factors through the trivial ∞-operad. The
inclusion of the fiber over `⟨1⟩` into `O` is a weak equivalence in the model structure for
∞-operads. This means that it induces weak homotopy equivalences on the mapping spaces into all
∞-operads (`simplicialGeometricWeakEquivalences_precomp_of_isPullback`).

For the proof let `Z` be an ∞-operad and let `T` be the fiber product of `Z` and `O`. Its projection
to `O` is a coCartesian fibration. Maps of ∞-operads from `O` to `Z` are sections of `T`, and by the
results on algebras over the trivial ∞-operad such sections restrict by a trivial Kan fibration to
all sections over the fiber over `⟨1⟩`.

In particular the inclusion of `⟨1⟩` into the trivial ∞-operad is a weak equivalence
(`simplicialGeometricWeakEquivalences_precomp_trivialOperad`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory Limits MonoidalCategory MonoidalClosed SSet
open HigherToposTheory (MarkedSSet IsCocartesianFibration fullSubcategory overMappingSpace
  simplicialGeometricWeakEquivalences trivialKanFibrations)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (inert)

/-- Let `O` and `Z` be ∞-operads such that the structure map of `O` factors through the trivial
∞-operad. The projection of the fiber product of `Z` and `O` to `O` is a coCartesian fibration. -/
theorem HasInertLifts.isCocartesianFibration_of_isPullback_comp {O X T : SSet.{u}}
    [O.Quasicategory] [X.Quasicategory] {q : X ⟶ FinitePointed.nerve.{u}} (hq : HasInertLifts q)
    {p : O ⟶ nerve (WideSubcategory inert.{u})} {k : T ⟶ X} {t : T ⟶ O}
    (sq : IsPullback k t q (p ≫ trivialOperad)) : IsCocartesianFibration t := by
  have sq₁ := IsPullback.of_hasPullback q trivialOperad.{u}
  have := quasicategory_of_isPullback_trivialOperad sq₁
  have w : k ≫ q = (t ≫ p) ≫ trivialOperad := sq.w.trans (Category.assoc _ _ _).symm
  exact HigherToposTheory.isCocartesianFibration_of_isPullback
    (IsPullback.of_right ((congrArg (fun f ↦ IsPullback f t q (p ≫ trivialOperad))
      (sq₁.lift_fst _ _ w)).mpr sq) (sq₁.lift_snd _ _ w) sq₁)
    (hq.isCocartesianFibration_of_isPullback sq₁)

/-- Let `O` be an ∞-operad whose structure map factors through the trivial ∞-operad. The inclusion
of the fiber over `⟨1⟩` into `O` induces weak homotopy equivalences on the mapping spaces into all
∞-operads. -/
theorem simplicialGeometricWeakEquivalences_precomp_of_isPullback {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} (h : IsInfinityOperad r)
    {p : O ⟶ nerve (WideSubcategory inert.{u})} (hp : p ≫ trivialOperad = r)
    {A : MarkedOver inertEdges.{u}} (i : A ⟶ naturalPreoperad r)
    (sq : IsPullback i.hom.left.hom (stdSimplex.isTerminalObj₀.from _) r
      (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))))
    {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences (precomp i Z) := by
  subst hp
  have hr : Subcomplex.range (p ≫ trivialOperad) ≤ Subcomplex.range trivialOperad := by
    rintro n _ ⟨x, rfl⟩
    exact ⟨p.app n x, rfl⟩
  have hF := isPullback_fullSubcategory_overOne hr
  have := hZ.choose
  exact hZ.simplicialGeometricWeakEquivalences_precomp_of_sections h
    (fullSubcategory O (overOne (p ≫ trivialOperad))).ι (fun _ h₁ _ ↦
      exists_trivialKanFibrations_restriction_overOne h hr
        (hZ.choose_spec.1.1.isCocartesianFibration_of_isPullback_comp
          (IsPullback.of_hasPullback _ _)) h₁) i
    (sq.isoIsPullback _ _ hF) (sq.isoIsPullback_hom_fst _ _ hF)

/-- The fiber over `⟨1⟩` of the trivial ∞-operad is a point. -/
theorem isPullback_trivialOperad_one :
    IsPullback (SSet.const (ComposableArrows.mk₀ ⟨FinitePointed.obj 1⟩) :
        (Δ[0] : SSet.{u}) ⟶ nerve (WideSubcategory inert.{u})) (𝟙 _) trivialOperad.{u}
      (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) :=
  have w := SSet.const_comp (X := Δ[0]) (Y := nerve (WideSubcategory inert.{u}))
    (ComposableArrows.mk₀ ⟨FinitePointed.obj 1⟩) trivialOperad.{u}
  IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ s.snd)
    (fun s ↦ (cancel_mono trivialOperad.{u}).1 ((Category.assoc _ _ _).trans
      ((congrArg (s.snd ≫ ·) w).trans s.condition.symm)))
    (fun _ ↦ Category.comp_id _) fun _ _ _ h ↦ (Category.comp_id _).symm.trans h)

/-- Let `i` be the inclusion of the point `⟨1⟩` into the trivial ∞-operad, and let `A` be the fiber
product of `i` with an ∞-operad `Y` over the trivial ∞-operad. The projection from `A` to `Y`
induces weak homotopy equivalences on the mapping spaces into all ∞-operads. -/
theorem simplicialGeometricWeakEquivalences_precomp_of_isPullback_trivialOperad
    {A P Y : MarkedOver inertEdges.{u}} (hY : IsMarkedOperad Y)
    {i : P ⟶ naturalPreoperad trivialOperad.{u}} (φ : P.obj.left.obj ≅ Δ[0])
    (hi : i.hom.left.hom = SSet.const (ComposableArrows.mk₀ ⟨FinitePointed.obj 1⟩))
    {f : A ⟶ Y} {g : A ⟶ P} {p : Y ⟶ naturalPreoperad trivialOperad.{u}} (sq : IsPullback f g p i)
    {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences (precomp f Z) := by
  obtain ⟨O, _, r, hr, rfl⟩ := hY.exists_eq_naturalPreoperad
  have hφ : φ.hom ≫ SSet.const (ComposableArrows.mk₀ ⟨FinitePointed.obj 1⟩) = i.hom.left.hom :=
    (SSet.comp_const _ _).trans hi.symm
  have sq₁ := (isPullback_hom_left_hom const_mem_inertEdges.{u} sq).of_iso (Iso.refl _) (Iso.refl _)
    φ (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans hφ.symm)
  have key (r' : O ⟶ FinitePointed.nerve.{u}) (h : p.hom.left.hom ≫ trivialOperad = r') :
      IsPullback f.hom.left.hom (stdSimplex.isTerminalObj₀.from _) r'
        (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) := by
    subst h
    have h := sq₁.paste_vert isPullback_trivialOperad_one
    rwa [stdSimplex.isTerminalObj₀.hom_ext ((g.hom.left.hom ≫ φ.hom) ≫ 𝟙 _)
      (stdSimplex.isTerminalObj₀.from _)] at h
  have hp := congrArg (·.hom) (Over.w p.hom)
  exact simplicialGeometricWeakEquivalences_precomp_of_isPullback hr hp f (key r hp) hZ

/-- The inclusion of the point `⟨1⟩` into the trivial ∞-operad induces weak homotopy equivalences on
the mapping spaces into all ∞-operads. -/
theorem simplicialGeometricWeakEquivalences_precomp_trivialOperad {A : MarkedOver inertEdges.{u}}
    (i : A ⟶ naturalPreoperad trivialOperad.{u}) (φ : A.obj.left.obj ≅ Δ[0])
    (hi : i.hom.left.hom = SSet.const (ComposableArrows.mk₀ ⟨FinitePointed.obj 1⟩))
    {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences (precomp i Z) := by
  refine simplicialGeometricWeakEquivalences_precomp_of_isPullback (p := 𝟙 _)
    isInfinityOperad_inert.{u} (Category.id_comp _) i ?_ hZ
  exact IsPullback.of_iso isPullback_trivialOperad_one φ.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans ((Iso.eq_inv_comp φ).2 ((SSet.comp_const _ _).trans hi.symm)))
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (Category.comp_id _) (Category.comp_id _)

end HigherAlgebra.Operad
