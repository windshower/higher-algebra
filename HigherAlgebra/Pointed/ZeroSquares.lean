module

public import HigherAlgebra.Pointed.NullTriangles
public import HigherAlgebra.Limits.SquareMaps
public import LeanFormalizations.Quasicategories.SimplicialSquareGluing
public import Mathlib.CategoryTheory.Endomorphism
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Loops of zero squares

A zero square from `X` to `Y` is a square in a quasicategory with `X` at 00, `Y` at 11 and zero
objects at 10 and 01. Its two halves are null triangles with the same long edge. They give two paths
from a base point to this long edge, and the first path followed by the reverse of the second one is
a loop in the mapping space from `X` to `Y`.

Every loop class comes from a zero square. Two zero squares give the same loop class exactly when
there is a map between them that is the identity at 00 and 11. The transposed square gives the
inverse loop class. A functor that preserves zero objects acts on zero squares and, by a
homomorphism, on their loop classes.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Limits (HasSquareMap)
open HigherAlgebra.Quasicategories (edge_app_zero edge_app_one)
open LeanFormalizations.Quasicategories (IsZero cylinderMappingFiber cylinderMappingFiber_kanComplex
  cylinderMappingFiberMap HasSimplicialHomotopyInverse
  cylinderMappingFiberInclusion
  isPullback_pre_of_isPushout exists_edge_of_homotopyCategory_hom SimplicialSquareGluing.isPushout)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing (triangle10 triangle01)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}}

/-- The square `q` has `X` at 00 and `Y` at 11, and its values at 10 and 01 are zero objects. -/
structure IsZeroSquare (X Y : C _⦋0⦌) (q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌) :
    Prop where
  zero_zero : (evalAtVertex (squareShapeVertex 0 0) C).app (op ⦋0⦌) q = X
  one_one : (evalAtVertex (squareShapeVertex 1 1) C).app (op ⦋0⦌) q = Y
  one_zero : IsZero C ((evalAtVertex (squareShapeVertex 1 0) C).app (op ⦋0⦌) q)
  zero_one : IsZero C ((evalAtVertex (squareShapeVertex 0 1) C).app (op ⦋0⦌) q)

open nullTriangles

variable {X Y : C _⦋0⦌}

private theorem eval₁₀ (i : Fin 3) (j k : Fin 2) (h : triangle10.{u}.app (op ⦋0⦌)
    (SSet.stdSimplex.obj₀Equiv.symm i) = squareShapeVertex j k := by exact Prod.ext rfl rfl) :
    (pre triangle10).app C ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm i) C =
      evalAtVertex (squareShapeVertex j k) C := by
  rw [pre_app_comp_evalAtVertex, h]

private theorem eval₀₁ (i : Fin 3) (j k : Fin 2) (h : triangle01.{u}.app (op ⦋0⦌)
    (SSet.stdSimplex.obj₀Equiv.symm i) = squareShapeVertex j k := by exact Prod.ext rfl rfl) :
    (pre triangle01).app C ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm i) C =
      evalAtVertex (squareShapeVertex j k) C := by
  rw [pre_app_comp_evalAtVertex, h]

/-- The two halves of a family of zero squares. -/
private theorem exists_halves {K : SSet.{u}} (S : K ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (h₀₀ : S ≫ evalAtVertex (squareShapeVertex 0 0) C = SSet.const X)
    (h₁₁ : S ≫ evalAtVertex (squareShapeVertex 1 1) C = SSet.const Y)
    (h₁₀ : ∀ v : K _⦋0⦌, IsZero C ((S ≫ evalAtVertex (squareShapeVertex 1 0) C).app (op ⦋0⦌) v))
    (h₀₁ : ∀ v : K _⦋0⦌, IsZero C ((S ≫ evalAtVertex (squareShapeVertex 0 1) C).app (op ⦋0⦌) v)) :
    ∃ a b : K ⟶ nullTriangles X Y, a ≫ triangle = S ≫ (pre triangle10).app C ∧
      b ≫ triangle = S ≫ (pre triangle01).app C ∧ a ≫ longEdge = b ≫ longEdge := by
  obtain ⟨a, ha⟩ := exists_lift_of_ends (X := X) (Y := Y) (S ≫ (pre triangle10).app C)
    (by rw [Category.assoc, eval₁₀ 0 0 0, h₀₀]) (by rw [Category.assoc, eval₁₀ 2 1 1, h₁₁])
    (by rw [Category.assoc, eval₁₀ 1 1 0]; exact h₁₀)
  obtain ⟨b, hb⟩ := exists_lift_of_ends (X := X) (Y := Y) (S ≫ (pre triangle01).app C)
    (by rw [Category.assoc, eval₀₁ 0 0 0, h₀₀]) (by rw [Category.assoc, eval₀₁ 2 1 1, h₁₁])
    (by rw [Category.assoc, eval₀₁ 1 0 1]; exact h₀₁)
  refine ⟨a, b, ha, hb, ?_⟩
  rw [← cancel_mono (cylinderMappingFiberInclusion X Y), Category.assoc, Category.assoc,
    ← triangle_pre_δ, ← Category.assoc, ← Category.assoc, ha, hb, Category.assoc, Category.assoc,
    (isPullback_pre_of_isPushout SimplicialSquareGluing.isPushout C).w]

/-- Two families of null triangles with the same long edges are the halves of a family of
squares. -/
private theorem exists_glue {K : SSet.{u}} (a b : K ⟶ nullTriangles X Y)
    (h : a ≫ longEdge = b ≫ longEdge) :
    ∃ S : K ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C,
      S ≫ (pre triangle10).app C = a ≫ triangle ∧ S ≫ (pre triangle01).app C = b ≫ triangle ∧
      S ≫ evalAtVertex (squareShapeVertex 0 0) C = SSet.const X ∧
      S ≫ evalAtVertex (squareShapeVertex 1 1) C = SSet.const Y ∧
      (∀ v : K _⦋0⦌, IsZero C ((S ≫ evalAtVertex (squareShapeVertex 1 0) C).app (op ⦋0⦌) v)) ∧
      ∀ v : K _⦋0⦌, IsZero C ((S ≫ evalAtVertex (squareShapeVertex 0 1) C).app (op ⦋0⦌) v) := by
  have hp := isPullback_pre_of_isPushout SimplicialSquareGluing.isPushout.{u} C
  have w : (a ≫ triangle) ≫ (pre (SSet.stdSimplex.δ (1 : Fin 3))).app C =
      (b ≫ triangle) ≫ (pre (SSet.stdSimplex.δ (1 : Fin 3))).app C := by
    rw [Category.assoc, Category.assoc, triangle_pre_δ, reassoc_of% h]
  have h₁ := hp.lift_fst _ _ w
  have h₂ := hp.lift_snd _ _ w
  refine ⟨hp.lift _ _ w, h₁, h₂, ?_, ?_, fun v => ?_, fun v => ?_⟩
  · rw [← eval₁₀ 0 0 0, ← Category.assoc, h₁, Category.assoc, triangle_evalAtVertex_zero,
      SSet.comp_const]
  · rw [← eval₁₀ 2 1 1, ← Category.assoc, h₁, Category.assoc, triangle_evalAtVertex_two,
      SSet.comp_const]
  · rw [← eval₁₀ 1 1 0, ← Category.assoc, h₁, Category.assoc]
    exact isZero_middle _
  · rw [← eval₀₁ 1 0 1, ← Category.assoc, h₂, Category.assoc]
    exact isZero_middle _

/-- The maps to the two triangles determine a simplex of squares. -/
private theorem square_ext {n : SimplexCategoryᵒᵖ}
    {x y : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).obj n}
    (h : ((pre triangle10).app C).app n x = ((pre triangle10).app C).app n y)
    (h' : ((pre triangle01).app C).app n x = ((pre triangle01).app C).app n y) : x = y := by
  have hp := isPullback_pre_of_isPushout SimplicialSquareGluing.isPushout.{u} C
  apply SSet.yonedaEquiv.symm.injective
  refine hp.hom_ext ?_ ?_ <;> apply SSet.yonedaEquiv.injective
  · rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  · rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

/-- The null triangles `a` and `b` are the halves of the square `q`: the triangle `a` goes through
the vertex 10, and `b` goes through the vertex 01. They have the same long edge. -/
structure IsHalves (q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌)
    (a b : (nullTriangles X Y) _⦋0⦌) : Prop where
  first : triangle.app _ a = ((pre triangle10).app C).app _ q
  second : triangle.app _ b = ((pre triangle01).app C).app _ q
  longEdge : longEdge.app _ a = longEdge.app _ b

private theorem yonedaEquiv_const_one (z : C _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const z : (Δ[1] : SSet.{u}) ⟶ C) = C.σ 0 z :=
  congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => C.map f.op z) (SimplexCategory.isTerminalZero.hom_ext _ _)

private theorem const_app_zero {D K : SSet.{u}} (x : D _⦋0⦌) (F : D ⟶ C) (v : K _⦋0⦌) :
    (SSet.const x ≫ F).app _ v = F.app _ x := by
  simp

private theorem comp_eq_const {D : SSet.{u}} (x : D _⦋1⦌) (F : D ⟶ C) (z : C _⦋0⦌)
    (h : F.app _ x = C.σ 0 z) : SSet.yonedaEquiv.symm x ≫ F = SSet.const z := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h]
  exact (yonedaEquiv_const_one z).symm

private theorem edge_app {D : SSet.{u}} {x y : D _⦋0⦌} (e : SSet.Edge x y)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) : (SSet.yonedaEquiv.symm e.edge).app _ v = x ∨
      (SSet.yonedaEquiv.symm e.edge).app _ v = y := by
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i
  · exact .inl (edge_app_zero e)
  · exact .inr (edge_app_one e)

variable {q q' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}

/-- A zero square consists of two null triangles. -/
theorem IsZeroSquare.exists_isHalves (h : IsZeroSquare X Y q) :
    ∃ a b : (nullTriangles X Y) _⦋0⦌, IsHalves q a b := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_halves (X := X) (Y := Y) (K := Δ[0]) (SSet.const q)
    (by rw [SSet.const_comp, h.zero_zero]) (by rw [SSet.const_comp, h.one_one])
    (fun _ => by rw [const_app_zero]; exact h.one_zero)
    (fun _ => by rw [const_app_zero]; exact h.zero_one)
  refine ⟨SSet.yonedaEquiv a, SSet.yonedaEquiv b, ?_, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, ha, SSet.const_comp, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, hb, SSet.const_comp, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, hab, SSet.yonedaEquiv_comp]

private theorem exists_isHalves_of_longEdge_eq (a b : (nullTriangles X Y) _⦋0⦌)
    (h : longEdge.app _ a = longEdge.app _ b) : ∃ q, IsZeroSquare X Y q ∧ IsHalves q a b := by
  obtain ⟨S, h₁, h₂, h₀₀, h₁₁, h₁₀, h₀₁⟩ := exists_glue (X := X) (Y := Y) (K := Δ[0]) (SSet.const a)
    (SSet.const b) (by rw [SSet.const_comp, SSet.const_comp, h])
  obtain ⟨q, rfl⟩ : ∃ q, SSet.const q = S :=
    ⟨SSet.yonedaEquiv S, SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)⟩
  rw [SSet.const_comp] at h₀₀ h₁₁
  rw [SSet.const_comp, SSet.const_comp] at h₁ h₂
  have w {D : SSet.{u}} {x y : D _⦋0⦌} (h : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D) = SSet.const y) :
      x = y := by
    rw [← SSet.yonedaEquiv_const x, h, SSet.yonedaEquiv_const]
  have h₁₀ := h₁₀ (SSet.yonedaEquiv (𝟙 _))
  have h₀₁ := h₀₁ (SSet.yonedaEquiv (𝟙 _))
  rw [const_app_zero] at h₁₀ h₀₁
  exact ⟨q, ⟨w h₀₀, w h₁₁, h₁₀, h₀₁⟩,
    (w h₁).symm, (w h₂).symm, h⟩

/-- A map of zero squares that is the identity at 00 and 11 consists of two maps of null
triangles. -/
private theorem exists_edges (h : IsZeroSquare X Y q) (h' : IsZeroSquare X Y q')
    {a b a' b' : (nullTriangles X Y) _⦋0⦌} (ha : IsHalves q a b) (ha' : IsHalves q' a' b')
    (e : SSet.Edge q q')
    (h₀ : (e.map (evalAtVertex (squareShapeVertex 0 0) C)).edge = C.σ 0 X)
    (h₁ : (e.map (evalAtVertex (squareShapeVertex 1 1) C)).edge = C.σ 0 Y) :
    ∃ (f : SSet.Edge a a') (g : SSet.Edge b b'),
      (f.map longEdge).edge = (g.map longEdge).edge := by
  have hz (w) (h : IsZero C ((evalAtVertex w C).app _ q))
      (h' : IsZero C ((evalAtVertex w C).app _ q')) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      IsZero C ((SSet.yonedaEquiv.symm e.edge ≫ evalAtVertex w C).app _ v) := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    obtain h₀ | h₀ := edge_app e v <;> rwa [h₀]
  obtain ⟨f, g, hf, hg, hfg⟩ := exists_halves (X := X) (Y := Y) (SSet.yonedaEquiv.symm e.edge)
    (comp_eq_const _ _ _ h₀) (comp_eq_const _ _ _ h₁)
    (hz _ h.one_zero h'.one_zero) (hz _ h.zero_one h'.zero_one)
  have hf := congrArg SSet.yonedaEquiv hf
  have hg := congrArg SSet.yonedaEquiv hg
  have hfg := congrArg SSet.yonedaEquiv hfg
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hf hg
  have inj := (mono_iff_injective ((triangle (X := X) (Y := Y)).app (op ⦋0⦌))).1 inferInstance
  refine ⟨SSet.Edge.mk (SSet.yonedaEquiv f) (inj ?_) (inj ?_),
    SSet.Edge.mk (SSet.yonedaEquiv g) (inj ?_) (inj ?_), hfg⟩
  · rw [SSet.δ_naturality_apply, hf, ← SSet.δ_naturality_apply, e.src_eq, ha.first]
  · rw [SSet.δ_naturality_apply, hf, ← SSet.δ_naturality_apply, e.tgt_eq, ha'.first]
  · rw [SSet.δ_naturality_apply, hg, ← SSet.δ_naturality_apply, e.src_eq, ha.second]
  · rw [SSet.δ_naturality_apply, hg, ← SSet.δ_naturality_apply, e.tgt_eq, ha'.second]

private theorem exists_edge_of_edges
    {a b a' b' : (nullTriangles X Y) _⦋0⦌} (ha : IsHalves q a b) (ha' : IsHalves q' a' b')
    (f : SSet.Edge a a') (g : SSet.Edge b b')
    (h : (f.map longEdge).edge = (g.map longEdge).edge) :
    ∃ e : SSet.Edge q q', (e.map (evalAtVertex (squareShapeVertex 0 0) C)).edge = C.σ 0 X ∧
      (e.map (evalAtVertex (squareShapeVertex 1 1) C)).edge = C.σ 0 Y := by
  obtain ⟨S, h₁, h₂, h₀₀, h₁₁, -, -⟩ := exists_glue (X := X) (Y := Y)
    (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm g.edge) (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg _ h)
  have h₁ := congrArg SSet.yonedaEquiv h₁
  have h₂ := congrArg SSet.yonedaEquiv h₂
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h₁ h₂
  refine ⟨SSet.Edge.mk (SSet.yonedaEquiv S) (square_ext ?_ ?_) (square_ext ?_ ?_),
    (congrArg SSet.yonedaEquiv h₀₀).trans (yonedaEquiv_const_one X),
    (congrArg SSet.yonedaEquiv h₁₁).trans (yonedaEquiv_const_one Y)⟩
  · rw [SSet.δ_naturality_apply, h₁, ← SSet.δ_naturality_apply, f.src_eq, ha.first]
  · rw [SSet.δ_naturality_apply, h₂, ← SSet.δ_naturality_apply, g.src_eq, ha.second]
  · rw [SSet.δ_naturality_apply, h₁, ← SSet.δ_naturality_apply, f.tgt_eq, ha'.first]
  · rw [SSet.δ_naturality_apply, h₂, ← SSet.δ_naturality_apply, g.tgt_eq, ha'.second]

/-! ### The loop class of a zero square -/

section Loop

variable [C.Quasicategory]

/-- The loop class of a zero square `q` from `X` to `Y`, based at a null triangle `t`. It is an
automorphism of the long edge of `t` in the homotopy category of the mapping space. The loop goes
from `t` to the long edge of `q` through the vertex 10 and returns through the vertex 01. -/
noncomputable def loop (t : (nullTriangles X Y) _⦋0⦌) (h : IsZeroSquare X Y q) :
    Aut (SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t)) :=
  let a := h.exists_isHalves.choose
  let b := h.exists_isHalves.choose_spec.choose
  have hab : IsHalves q a b := h.exists_isHalves.choose_spec.choose_spec
  .of {
    hom := path t a ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hab.longEdge) ≫ path b t
    inv := path t b ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hab.longEdge.symm) ≫ path a t }

omit [C.Quasicategory] in
private theorem IsHalves.unique {a b a' b' : (nullTriangles X Y) _⦋0⦌} (h : IsHalves q a b)
    (h' : IsHalves q a' b') : a = a' ∧ b = b' := by
  have inj := (mono_iff_injective ((triangle (X := X) (Y := Y)).app (op ⦋0⦌))).1 inferInstance
  exact ⟨inj (h.first.trans h'.first.symm), inj (h.second.trans h'.second.symm)⟩

private theorem loop_asIso_hom (t : (nullTriangles X Y) _⦋0⦌) (h : IsZeroSquare X Y q)
    {a b : (nullTriangles X Y) _⦋0⦌} (hab : IsHalves q a b) : (loop t h).asIso.hom =
      path t a ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hab.longEdge) ≫ path b t := by
  obtain ⟨rfl, rfl⟩ := hab.unique h.exists_isHalves.choose_spec.choose_spec
  rfl

/-- The loop class, followed by the path through the vertex 01, is the path through the
vertex 10. -/
theorem loop_hom_comp_path (t : (nullTriangles X Y) _⦋0⦌) (h : IsZeroSquare X Y q)
    {a b : (nullTriangles X Y) _⦋0⦌} (hab : IsHalves q a b) : (loop t h).asIso.hom ≫ path t b =
      path t a ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hab.longEdge) := by
  rw [loop_asIso_hom t h hab]
  simp

/-- A change of the base point conjugates the loop class by the path between the base points. -/
theorem autMulEquivOfIso_pathIso_loop (t t' : (nullTriangles X Y) _⦋0⦌)
    (h : IsZeroSquare X Y q) : Aut.autMulEquivOfIso (pathIso t t') (loop t h) = loop t' h := by
  obtain ⟨a, b, hab⟩ := h.exists_isHalves
  refine Aut.ext (Iso.ext ?_)
  change path t' t ≫ (loop t h).asIso.hom ≫ path t t' = _
  simp [loop_asIso_hom _ _ hab]

private theorem exists_edge_homMk_eq {D : SSet.{u}} [D.Quasicategory] {x y : D _⦋0⦌}
    (φ : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    ∃ e : SSet.Edge x y, SSet.HomotopyCategory.homMk e = φ :=
  exists_edge_of_homotopyCategory_hom φ

private theorem exists_edge_of_hom_eq {a b : (nullTriangles X Y) _⦋0⦌}
    {x y : (cylinderMappingFiber X Y) _⦋0⦌} (ha : longEdge.app _ a = x) (hb : longEdge.app _ b = y)
    (e : SSet.Edge x y) (he : eqToHom (congrArg SSet.HomotopyCategory.mk ha) ≫
      SSet.HomotopyCategory.homMk e ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hb.symm) =
        path a b) : ∃ f : SSet.Edge a b, (f.map longEdge).edge = e.edge := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at he
  obtain ⟨f, hf⟩ := exists_edge_of_homMk_eq e he
  exact ⟨f, congrArg _ hf⟩

private theorem homMk_congr {D : SSet.{u}} {x y x' y' : D _⦋0⦌} (e : SSet.Edge x y)
    (e' : SSet.Edge x' y') (hx : x = x') (hy : y = y') (h : e.edge = e'.edge) :
    SSet.HomotopyCategory.homMk e = eqToHom (congrArg SSet.HomotopyCategory.mk hx) ≫
      SSet.HomotopyCategory.homMk e' ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hy.symm) := by
  subst hx hy
  obtain rfl := SSet.Edge.ext h
  simp

/-- Two zero squares have the same loop class exactly when there is a map between them that is the
identity at 00 and at 11. -/
theorem loop_eq_loop_iff (t : (nullTriangles X Y) _⦋0⦌) (h : IsZeroSquare X Y q)
    (h' : IsZeroSquare X Y q') : loop t h = loop t h' ↔
      HasSquareMap q q' (𝟙 (SSet.HomotopyCategory.mk X)) (𝟙 (SSet.HomotopyCategory.mk Y)) := by
  obtain ⟨a, b, hab⟩ := h.exists_isHalves
  obtain ⟨a', b', hab'⟩ := h'.exists_isHalves
  have key : loop t h = loop t h' ↔ path a a' ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk hab'.longEdge) =
        eqToHom (congrArg SSet.HomotopyCategory.mk hab.longEdge) ≫ path b b' := by
    rw [Aut.ext_iff, Iso.ext_iff, loop_asIso_hom t h hab, loop_asIso_hom t h' hab']
    constructor <;> intro w
    · have := congrArg (fun z => path a t ≫ z ≫ path t b') w
      simpa using this.symm
    · have := congrArg (fun z => path t a ≫ z ≫ path b' t) w
      simpa using this.symm
  rw [key]
  constructor
  · intro w
    obtain ⟨f, -⟩ := exists_edge_homMk_eq
      (default : SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk a')
    obtain ⟨g, hg⟩ := exists_edge_of_hom_eq hab.longEdge.symm hab'.longEdge.symm (f.map longEdge)
      (by rw [homMk_map_longEdge, w, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
    obtain ⟨e, h₀, h₁⟩ := exists_edge_of_edges hab hab' f g hg.symm
    exact ⟨e, .id X, .id Y, h₀, h₁, SSet.HomotopyCategory.homMk_id _,
      SSet.HomotopyCategory.homMk_id _⟩
  · intro w
    obtain ⟨e, h₀, h₁⟩ := w.exists_edge (.id X) (SSet.HomotopyCategory.homMk_id _) (.id Y)
      (SSet.HomotopyCategory.homMk_id _)
    obtain ⟨f, g, hfg⟩ := exists_edges h h' hab hab' e h₀ h₁
    rw [← homMk_map_longEdge f, ← homMk_map_longEdge g, homMk_congr _ _ hab.longEdge
      hab'.longEdge hfg]
    simp

/-- Every loop class is the loop class of a zero square. -/
theorem exists_loop_eq (t : (nullTriangles X Y) _⦋0⦌)
    (g : Aut (SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t))) :
    ∃ (q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌) (h : IsZeroSquare X Y q),
      loop t h = g := by
  have := cylinderMappingFiber_kanComplex X Y
  obtain ⟨e, he⟩ := exists_edge_homMk_eq g.asIso.hom
  obtain ⟨a, ha, f, hf⟩ := exists_edge_of_edge t e
  obtain ⟨q, hq, hab⟩ := exists_isHalves_of_longEdge_eq a t ha
  refine ⟨q, hq, Aut.ext (Iso.ext ?_)⟩
  rw [loop_asIso_hom t hq hab, path_self, Category.comp_id, ← homMk_map_longEdge f,
    homMk_congr _ _ rfl ha hf, he]
  simp

omit [C.Quasicategory] in
/-- The transpose of a zero square is a zero square. -/
theorem IsZeroSquare.swap (h : IsZeroSquare X Y q) :
    IsZeroSquare X Y (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C).app _ q) := by
  have w (i j : Fin 2) : (evalAtVertex (squareShapeVertex i j) C).app _
      (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C).app _ q) =
        (evalAtVertex (squareShapeVertex j i) C).app _ q := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, pre_app_comp_evalAtVertex]
    rfl
  exact ⟨(w _ _).trans h.zero_zero, (w _ _).trans h.one_one, w _ _ ▸ h.zero_one,
    w _ _ ▸ h.one_zero⟩

/-- The transpose of a zero square has the inverse loop class. -/
theorem loop_swap (t : (nullTriangles X Y) _⦋0⦌) (h : IsZeroSquare X Y q) :
    loop t h.swap = (loop t h)⁻¹ := by
  obtain ⟨a, b, hab⟩ := h.exists_isHalves
  have hba : IsHalves (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C).app _ q) b a := by
    refine ⟨hab.second.trans ?_, hab.first.trans ?_, hab.longEdge.symm⟩
    all_goals
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map]
      rfl
  refine eq_inv_of_mul_eq_one_left (Aut.ext (Iso.ext ?_))
  change (loop t h).asIso.hom ≫ (loop t h.swap).asIso.hom = 𝟙 _
  rw [loop_asIso_hom t h hab, loop_asIso_hom t h.swap hba]
  simp

end Loop

/-! ### Functors -/

section Map

variable {D : SSet.{u}} (F : C ⟶ D) (hF : ∀ z, IsZero C z → IsZero D (F.app (op ⦋0⦌) z))

include hF in
/-- The image of a zero square under a functor that preserves zero objects is a zero square. -/
theorem IsZeroSquare.map (h : IsZeroSquare X Y q) :
    IsZeroSquare (F.app (op ⦋0⦌) X) (F.app (op ⦋0⦌) Y) (((ihom _).map F).app (op ⦋0⦌) q) := by
  have w (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) : (evalAtVertex v D).app (op ⦋0⦌)
      (((ihom _).map F).app (op ⦋0⦌) q) = F.app (op ⦋0⦌) ((evalAtVertex v C).app (op ⦋0⦌) q) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ihom_map_comp_evalAtVertex v F) (op ⦋0⦌)) q
  exact ⟨(w _).trans (congrArg _ h.zero_zero), (w _).trans (congrArg _ h.one_one),
    w _ ▸ hF _ h.one_zero, w _ ▸ hF _ h.zero_one⟩

private theorem isHalves_map {a b : (nullTriangles X Y) _⦋0⦌} (h : IsHalves q a b)
    {μ : nullTriangles X Y ⟶ nullTriangles (F.app (op ⦋0⦌) X) (F.app (op ⦋0⦌) Y)}
    (h₁ : μ ≫ triangle = triangle ≫ (ihom (Δ[2] : SSet.{u})).map F)
    (h₂ : μ ≫ longEdge = longEdge ≫ cylinderMappingFiberMap F X Y) :
    IsHalves (((ihom _).map F).app (op ⦋0⦌) q) (μ.app _ a) (μ.app _ b) := by
  have w₁ (s) : triangle.app _ (μ.app _ s) =
      ((ihom (Δ[2] : SSet.{u})).map F).app _ (triangle.app _ s) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) s
  have w₂ (s) : longEdge.app _ (μ.app _ s) =
      (cylinderMappingFiberMap F X Y).app _ (longEdge.app _ s) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) s
  have w (m : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) :
      ((pre m).app D).app _ (((ihom _).map F).app (op ⦋0⦌) q) =
        ((ihom (Δ[2] : SSet.{u})).map F).app _ (((pre m).app C).app _ q) := by
    have h := (pre m).naturality F
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, h]
    rfl
  exact ⟨by rw [w₁, h.first, w], by rw [w₁, h.second, w], by rw [w₂, w₂, h.longEdge]⟩

variable [C.Quasicategory] [D.Quasicategory]

private theorem path_map
    {μ : nullTriangles X Y ⟶ nullTriangles (F.app (op ⦋0⦌) X) (F.app (op ⦋0⦌) Y)}
    (h : μ ≫ longEdge = longEdge ≫ cylinderMappingFiberMap F X Y)
    (h' : ∀ s, (SSet.mapHomotopyCategory (cylinderMappingFiberMap F X Y)).obj
      (SSet.HomotopyCategory.mk (longEdge.app _ s)) =
        SSet.HomotopyCategory.mk (longEdge.app _ (μ.app _ s)))
    (s t : (nullTriangles X Y) _⦋0⦌) :
    (SSet.mapHomotopyCategory (cylinderMappingFiberMap F X Y)).map (path s t) =
      eqToHom (h' s) ≫ path (μ.app _ s) (μ.app _ t) ≫ eqToHom (h' t).symm := by
  obtain ⟨e, -⟩ := exists_edge_homMk_eq
    (default : SSet.HomotopyCategory.mk s ⟶ SSet.HomotopyCategory.mk t)
  have w (s) : longEdge.app _ (μ.app _ s) =
      (cylinderMappingFiberMap F X Y).app _ (longEdge.app _ s) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) s
  rw [← homMk_map_longEdge e, ← homMk_map_longEdge (e.map μ),
    SSet.mapHomotopyCategory_map_homMk]
  exact homMk_congr _ _ (w s).symm (w t).symm
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e.edge).symm

private theorem conjugate_map {H K : Type*} [Category* H] [Category* K] (G : H ⥤ K) {t a b : H}
    {T A B : K} (ht : G.obj t = T) (ha : G.obj a = A) (hb : G.obj b = B) (hab : a = b)
    (hAB : A = B) {p : t ⟶ a} {r : b ⟶ t} {P : T ⟶ A} {R : B ⟶ T}
    (hp : G.map p = eqToHom ht ≫ P ≫ eqToHom ha.symm)
    (hr : G.map r = eqToHom hb ≫ R ≫ eqToHom ht.symm) :
    (eqToIso ht).inv ≫ G.map (p ≫ eqToHom hab ≫ r) ≫ (eqToIso ht).hom =
      P ≫ eqToHom hAB ≫ R := by
  subst ht ha hb hab
  simp [hp, hr]

/-- Let `F` be a functor that preserves zero objects. The image of the loop class of a zero square
under the map of mapping spaces is the loop class of the image square, for a base point whose long
edge is the image of the long edge of `t`. -/
theorem exists_loop_map (t : (nullTriangles X Y) _⦋0⦌) :
    ∃ (t' : (nullTriangles (F.app (op ⦋0⦌) X) (F.app (op ⦋0⦌) Y)) _⦋0⦌)
      (e : (SSet.mapHomotopyCategory (cylinderMappingFiberMap F X Y)).obj
        (SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t)) =
          SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t')),
      ∀ {q} (h : IsZeroSquare X Y q), Aut.autMulEquivOfIso (eqToIso e)
        ((SSet.mapHomotopyCategory (cylinderMappingFiberMap F X Y)).mapAut _ (loop t h)) =
          loop t' (h.map F hF) := by
  obtain ⟨μ, h₁, h₂⟩ := nullTriangles.exists_map (X := X) (Y := Y) F hF
  let G := SSet.mapHomotopyCategory (cylinderMappingFiberMap F X Y)
  have h' (s) : G.obj (SSet.HomotopyCategory.mk (longEdge.app _ s)) =
      SSet.HomotopyCategory.mk (longEdge.app _ (μ.app _ s)) :=
    congrArg SSet.HomotopyCategory.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) s).symm
  refine ⟨μ.app _ t, h' t, fun {q} h => ?_⟩
  obtain ⟨a, b, hab⟩ := h.exists_isHalves
  refine Aut.ext (Iso.ext ?_)
  have hab' := isHalves_map F hab h₁ h₂
  rw [loop_asIso_hom _ _ hab']
  change (eqToIso (h' t)).inv ≫ G.map (loop t h).asIso.hom ≫ (eqToIso (h' t)).hom = _
  rw [loop_asIso_hom t h hab]
  exact conjugate_map G (h' t) (h' a) (h' b) (congrArg _ hab.longEdge)
    (congrArg _ hab'.longEdge) (path_map F h₂ h' t a) (path_map F h₂ h' b t)

/-- A functor that preserves zero objects induces a homomorphism between the groups of loop classes.
It is bijective if the functor is an equivalence on the mapping space. -/
theorem exists_monoidHom_loop (t : (nullTriangles X Y) _⦋0⦌)
    (t' : (nullTriangles (F.app (op ⦋0⦌) X) (F.app (op ⦋0⦌) Y)) _⦋0⦌) :
    ∃ κ : Aut (SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t)) →*
        Aut (SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t')),
      (∀ {q} (h : IsZeroSquare X Y q), κ (loop t h) = loop t' (h.map F hF)) ∧
        (HasSimplicialHomotopyInverse (cylinderMappingFiberMap F X Y) → Function.Bijective κ) := by
  let G := SSet.mapHomotopyCategory (cylinderMappingFiberMap F X Y)
  obtain ⟨t₀, e, he⟩ := exists_loop_map F hF t
  let κ := (Aut.autMulEquivOfIso (eqToIso e)).trans (Aut.autMulEquivOfIso (pathIso t₀ t'))
  refine ⟨κ.toMonoidHom.comp (G.mapAut _), fun {q} h => ?_, fun hi => ?_⟩
  · rw [← autMulEquivOfIso_pathIso_loop t₀ t', ← he h]
    rfl
  · have := cylinderMappingFiber_kanComplex X Y
    have := cylinderMappingFiber_kanComplex (F.app (op ⦋0⦌) X) (F.app (op ⦋0⦌) Y)
    have : G.IsEquivalence := SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences
      ((SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hi)
    exact κ.bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful G).autMulEquivOfFullyFaithful _).bijective

end Map

end HigherAlgebra.Pointed
