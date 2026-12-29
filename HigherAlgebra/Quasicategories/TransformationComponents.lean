module

public import HigherToposTheory.Chapter5.AdjunctionUnitExchange
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
-- The definition of the class `natTransHom` of a transformation is not exposed, and no public lemma
-- computes the image of this class under evaluation at a vertex.
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison

/-!
# Components of morphisms between functors

Let `f` and `g` be functors from a simplicial set `K` to a quasicategory `Y`. A morphism from `f` to
`g` in the homotopy category of `Fun(K, Y)` has a component `natTransComponent φ x` at each vertex
`x` of `K`. This is a morphism of the homotopy category of `Y`. The components are compatible with
composition and whiskering, and a morphism is an isomorphism if all its components are.

Let `η` be a unit for the functors `f : C ⟶ D` and `g : D ⟶ C`. The components of `η` and of its
counit are the unit and the counit of an adjunction between the homotopy categories
(`exists_adjunction_natTransComponent`). If one of the two functors is fully faithful, then the
components of the unit or of the counit are universal in the homotopy category. The counit also
gives a bijection between the morphisms `a ⟶ b ≫ g` and the morphisms `a ≫ f ⟶ b` for functors `a`
and `b` on the same simplicial set (`bijective_natTransWhiskerRight_comp_counit`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.SliceClassification (homEdge homotopyPrecomp homotopyPostcomp)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {K L Y Z : SSet.{u}} {f g h : K ⟶ Y}

private theorem map_evalAtVertex_obj (f : K ⟶ Y) (x : K _⦋0⦌) :
    (mapHomotopyCategory (evalAtVertex x Y)).obj (functorHomotopyObj f) =
      mk (f.app (op ⦋0⦌) x) :=
  congrArg mk (evalAtVertex_functionSpaceVertexEquiv f x)

/-- The component at a vertex `x` of a morphism between functors in the homotopy category of the
functor quasicategory. -/
noncomputable def natTransComponent (φ : functorHomotopyObj f ⟶ functorHomotopyObj g)
    (x : K _⦋0⦌) : mk (f.app (op ⦋0⦌) x) ⟶ mk (g.app (op ⦋0⦌) x) :=
  eqToHom (map_evalAtVertex_obj f x).symm ≫ (mapHomotopyCategory (evalAtVertex x Y)).map φ ≫
    eqToHom (map_evalAtVertex_obj g x)

/-- The component of the class of a transformation is the class of its component. -/
theorem natTransComponent_natTransHom (H : SSet.Homotopy f g) (x : K _⦋0⦌) :
    natTransComponent (natTransHom H) x = homMk (homEdge H x) := by
  refine eqToHom_homMk_eqToHom ((natTransEdge H).map (evalAtVertex x Y)) (homEdge H x) ?_ _ _
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, SliceClassification.homEdge_yoneda]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (MonoidalClosed.curry H.h)) ≫ _ = _
  rw [Equiv.symm_apply_apply, comp_evalAtVertex, MonoidalClosed.uncurry_curry]

/-- The components of an identity are identities. -/
@[simp]
theorem natTransComponent_id (f : K ⟶ Y) (x : K _⦋0⦌) :
    natTransComponent (𝟙 (functorHomotopyObj f)) x = 𝟙 _ := by
  rw [natTransComponent, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans,
    eqToHom_refl]

/-- The components of a composite are the composites of the components. -/
@[simp]
theorem natTransComponent_comp (φ : functorHomotopyObj f ⟶ functorHomotopyObj g)
    (ψ : functorHomotopyObj g ⟶ functorHomotopyObj h) (x : K _⦋0⦌) :
    natTransComponent (φ ≫ ψ) x = natTransComponent φ x ≫ natTransComponent ψ x := by
  simp only [natTransComponent, Functor.map_comp, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

variable [Y.Quasicategory]

/-- The components of `φ` followed by the functor `k` are the values of `k` on the components of
`φ`. -/
theorem natTransComponent_whiskerRight (k : Y ⟶ Z)
    (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) (x : K _⦋0⦌) :
    natTransComponent (natTransWhiskerRight k rfl rfl φ) x =
      (mapHomotopyCategory k).map (natTransComponent φ x) := by
  obtain ⟨H, rfl⟩ := exists_natTransHom_eq φ
  rw [natTransWhiskerRight_natTransHom k rfl rfl H (homotopyPostcomp k H) rfl,
    natTransComponent_natTransHom, natTransComponent_natTransHom,
    SliceClassification.homEdge_homotopyPostcomp, SSet.mapHomotopyCategory_map_homMk]

/-- The components of `φ` followed by the functor `k`, with any names for the composites. -/
theorem natTransComponent_whiskerRight_eq (k : Y ⟶ Z) {f' g' : K ⟶ Z} (hf : f ≫ k = f')
    (hg : g ≫ k = g') (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) (x : K _⦋0⦌) :
    natTransComponent (natTransWhiskerRight k hf hg φ) x =
      eqToHom (congrArg (fun t ↦ mk (t.app (op ⦋0⦌) x)) hf.symm) ≫
        (mapHomotopyCategory k).map (natTransComponent φ x) ≫
          eqToHom (congrArg (fun t ↦ mk (t.app (op ⦋0⦌) x)) hg) := by
  subst hf hg
  exact (natTransComponent_whiskerRight k φ x).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The components of the restriction of `φ` along `k` are components of `φ`. -/
theorem natTransComponent_whiskerLeft (k : L ⟶ K)
    (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) (x : L _⦋0⦌) :
    natTransComponent (natTransWhiskerLeft k rfl rfl φ) x =
      natTransComponent φ (k.app (op ⦋0⦌) x) := by
  obtain ⟨H, rfl⟩ := exists_natTransHom_eq φ
  rw [natTransWhiskerLeft_natTransHom k rfl rfl H (homotopyPrecomp k H) rfl,
    natTransComponent_natTransHom, natTransComponent_natTransHom]
  exact congrArg homMk (SliceClassification.homEdge_homotopyPrecomp k H x)

/-- The components of a morphism between functors are natural. -/
theorem natTransComponent_naturality [K.Quasicategory]
    (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) {x y : K _⦋0⦌} (e : mk x ⟶ mk y) :
    (mapHomotopyCategory f).map e ≫ natTransComponent φ y =
      natTransComponent φ x ≫ (mapHomotopyCategory g).map e := by
  obtain ⟨H, rfl⟩ := exists_natTransHom_eq φ
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom e
  rw [natTransComponent_natTransHom, natTransComponent_natTransHom]
  exact SliceClassification.homEdge_naturality H e

/-- A morphism between functors is an isomorphism if and only if all its components are. -/
theorem isIso_iff_isIso_natTransComponent (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) :
    IsIso φ ↔ ∀ x, IsIso (natTransComponent φ x) := by
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff φ).trans
    (forall_congr' fun x ↦ ?_)
  rw [natTransComponent, isIso_comp_left_iff, isIso_comp_right_iff]
  rfl

section Adjunctions

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
  {η : AdjunctionUnitTransformation f g}

omit [D.Quasicategory] in
/-- The components of a unit transformation are natural. -/
theorem natTransComponent_unit_naturality (η : AdjunctionUnitTransformation f g) {x y : C _⦋0⦌}
    (e : mk x ⟶ mk y) :
    e ≫ (natTransComponent (natTransHom η) y : mk y ⟶ mk (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) y))) =
      natTransComponent (natTransHom η) x ≫
        (mapHomotopyCategory g).map ((mapHomotopyCategory f).map e) := by
  have h := natTransComponent_naturality (natTransHom η) e
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom e
  exact h

/-- The components of a unit and of its counit are the unit and the counit of an adjunction between
the homotopy categories. -/
theorem exists_adjunction_natTransComponent (hη : η.IsUnit) :
    ∃ adj : mapHomotopyCategory f ⊣ mapHomotopyCategory g,
      (∀ c, adj.unit.app (mk c) = natTransComponent (natTransHom η) c) ∧
        ∀ d, adj.counit.app (mk d) = natTransComponent hη.counit d := by
  obtain ⟨adj, h⟩ := hη.hasPointwiseCounit.exists_adjunction
  have h' (c : C _⦋0⦌) : adj.unit.app (mk c) = natTransComponent (natTransHom η) c :=
    (h c).trans (natTransComponent_natTransHom η c).symm
  refine ⟨adj, h', fun d ↦ ?_⟩
  have key := congrArg (natTransComponent · d) hη.right_triangle
  simp only [natTransComponent_comp, natTransComponent_id] at key
  replace key : natTransComponent (natTransHom η) (g.app (op ⦋0⦌) d) ≫
      (mapHomotopyCategory g).map (natTransComponent hη.counit d) = 𝟙 _ :=
    (congrArg₂ (· ≫ ·) (natTransComponent_whiskerLeft g (natTransHom η) d)
      (natTransComponent_whiskerRight g hη.counit d)).symm.trans key
  apply (adj.homEquiv ((mapHomotopyCategory g).obj (mk d)) (mk d)).injective
  have e := adj.homEquiv_unit (X := (mapHomotopyCategory g).obj (mk d)) (Y := mk d)
    (f := natTransComponent hη.counit d)
  refine (adj.homEquiv_unit _ _ _).trans ((adj.right_triangle_components (mk d)).trans
    (Eq.trans ?_ e.symm))
  exact key.symm.trans (congrArg (· ≫ _) (h' _).symm)

/-- If the right adjoint `g` is fully faithful, then the components of the unit are universal among
the morphisms to the values of `g`. -/
theorem bijective_natTransComponent_unit_comp (hη : η.IsUnit)
    (hg : SimplicialMap.IsFullyFaithful g) (c : C _⦋0⦌) (d : D _⦋0⦌) :
    Function.Bijective fun φ : mk ((f ≫ g).app (op ⦋0⦌) c) ⟶ mk (g.app (op ⦋0⦌) d) ↦
      natTransComponent (natTransHom η) c ≫ φ := by
  obtain ⟨adj, h, -⟩ := exists_adjunction_natTransComponent hη
  obtain ⟨hg⟩ := hg.ordinary
  refine (Function.Bijective.of_comp_iff _ (hg.homEquiv (X := mk (f.app (op ⦋0⦌) c))
    (Y := mk d)).bijective).1 ?_
  exact (congrArg Function.Bijective (funext fun φ ↦ (congrArg (· ≫ _) (h c).symm).trans
    (adj.homEquiv_unit _ _ _).symm)).mpr (adj.homEquiv (mk c) (mk d)).bijective

/-- If the left adjoint `f` is fully faithful, then the components of the counit are universal among
the morphisms from the values of `f`. -/
theorem bijective_comp_natTransComponent_counit (hη : η.IsUnit)
    (hf : SimplicialMap.IsFullyFaithful f) (c : C _⦋0⦌) (d : D _⦋0⦌) :
    Function.Bijective fun φ : mk (f.app (op ⦋0⦌) c) ⟶ mk ((g ≫ f).app (op ⦋0⦌) d) ↦
      φ ≫ natTransComponent hη.counit d := by
  obtain ⟨adj, -, h⟩ := exists_adjunction_natTransComponent hη
  obtain ⟨hf⟩ := hf.ordinary
  refine (Function.Bijective.of_comp_iff _ (hf.homEquiv (X := mk c)
    (Y := mk (g.app (op ⦋0⦌) d))).bijective).1 ?_
  exact (congrArg Function.Bijective (funext fun φ ↦ (congrArg (_ ≫ ·) (h d).symm).trans
    (adj.homEquiv_counit _ _ _).symm)).mpr (adj.homEquiv (mk c) (mk d)).symm.bijective

/-- The counit of an adjunction gives a bijection between the morphisms `a ⟶ b ≫ g` and the
morphisms `a ≫ f ⟶ b` in the homotopy categories of functors. -/
theorem bijective_natTransWhiskerRight_comp_counit (hη : η.IsUnit) (a : K ⟶ C) (b : K ⟶ D) :
    Function.Bijective fun φ : functorHomotopyObj a ⟶ functorHomotopyObj (b ≫ g) ↦
      natTransWhiskerRight f rfl (Category.assoc b g f) φ ≫
        natTransWhiskerLeft b rfl (Category.comp_id b) hη.counit := by
  let ηa : SSet.Homotopy a ((a ≫ f) ≫ g) := homotopyPrecomp a η
  have hb := hη.bijective_natTransWhiskerRight a rfl b ηa rfl
  refine Function.bijective_iff_has_inverse.2
    ⟨fun ψ ↦ natTransHom ηa ≫ natTransWhiskerRight g rfl rfl ψ, ?_⟩
  suffices key : Function.LeftInverse
      (fun ψ ↦ natTransHom ηa ≫ natTransWhiskerRight g rfl rfl ψ)
      (fun φ : functorHomotopyObj a ⟶ functorHomotopyObj (b ≫ g) ↦
        natTransWhiskerRight f rfl (Category.assoc b g f) φ ≫
          natTransWhiskerLeft b rfl (Category.comp_id b) hη.counit) from
    ⟨key, key.rightInverse_of_injective hb.1⟩
  intro φ
  have h₁ : natTransHom ηa = natTransWhiskerLeft a (Category.comp_id a) rfl (natTransHom η) :=
    (natTransWhiskerLeft_natTransHom a (Category.comp_id a) rfl η ηa rfl).symm
  have h₂ := natTransWhisker_exchange (a := a) (a' := b ≫ g) (k := 𝟙 C) (k' := f ≫ g)
    (Category.comp_id a) (Category.comp_id (b ≫ g)) rfl rfl φ (natTransHom η)
  rw [natTransWhiskerRight_id_functor] at h₂
  dsimp only
  rw [natTransWhiskerRight_comp g rfl rfl rfl,
    ← natTransWhiskerRight_comp_functor f g rfl (Category.assoc b g f) rfl rfl rfl rfl, h₁]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) ?_).trans (Category.comp_id φ))))
  rw [natTransWhiskerLeft_comp_functor b g (Category.comp_id g) (Category.assoc g f g).symm rfl
      rfl (Category.comp_id _) rfl,
    natTransWhiskerRight_natTransWhiskerLeft b g rfl (Category.comp_id b) rfl
      (Category.id_comp g) rfl rfl rfl rfl]
  refine (natTransWhiskerLeft_comp b _ _ _ _ _).symm.trans ?_
  rw [hη.right_triangle, natTransWhiskerLeft_id]

end Adjunctions

end HigherAlgebra.Quasicategories
