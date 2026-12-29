module

public import HigherAlgebra.Limits.Rectangles
public import HigherAlgebra.Pointed.CofiberSequences
public import HigherAlgebra.Pointed.ZeroSquares
import HigherToposTheory.Chapter5.KappaCofinalUndercategoryMap
import HigherToposTheory.Chapter6.PresheafToposCotensors
import LeanFormalizations.Quasicategories.InternalHomPushout

/-!
# Distinguished triangles from cofiber sequences

Let `A` be a cofiber sequence `X ⟶ Y ⟶ Z` in a pointed quasicategory, and let `s` be a square with
`X` at 00, `S` at 11 and zero objects at the other two vertices. There is exactly one morphism
`Z ⟶ S` of the homotopy category that is the value at 11 of a map of squares from `A` to `s` with
the identity at 00. This is the boundary map of `A`. If `s` is a suspension square, then `S` is the
suspension of `X`, and the classes of `X ⟶ Y ⟶ Z ⟶ S` are a distinguished triangle.

We prove that a commutative square between the first maps of two cofiber sequences extends to a map
of squares, and that boundary maps are natural for maps of squares.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge)
open HigherToposTheory.PresheafToposCotensors (curry_app_vertex)
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} {A A' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
  {s s' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌} {X Y Z S X' Y' Z' S' : C _⦋0⦌}

/-! ### Maps of cofiber sequences -/

/-- Edges lift along a map that is a trivial Kan fibration onto a full simplicial subset. -/
private theorem exists_edge_lift {E B : SSet.{u}} {P : ObjectProperty B.HomotopyCategory}
    {θ : E ⟶ (HigherToposTheory.fullSubcategory B P : SSet.{u})} (hθ : trivialKanFibrations θ)
    {p : E ⟶ B} (hp : θ ≫ (HigherToposTheory.fullSubcategory B P).ι = p) {x x' : E _⦋0⦌}
    {b b' : B _⦋0⦌} (hb : p.app (op ⦋0⦌) x = b) (hb' : p.app (op ⦋0⦌) x' = b')
    (e : SSet.Edge b b') : ∃ d : SSet.Edge x x', p.app (op ⦋1⦌) d.edge = e.edge := by
  subst hp hb hb'
  have h : e.edge ∈ (HigherToposTheory.fullSubcategory B P).obj (op ⦋1⦌) := by
    have h' := range_le_fullSubcategory_of_vertices P (SSet.yonedaEquiv.symm e.edge)
      (SSet.stdSimplex.obj₀Equiv.symm.surjective.forall.2 fun i => by
        fin_cases i
        · exact (congrArg (fun z => P (mk z)) (edge_app_zero e)).mpr
            ((mem_fullSubcategory_obj_zero _ _).1 (θ.app _ x).2)
        · exact (congrArg (fun z => P (mk z)) (edge_app_one e)).mpr
            ((mem_fullSubcategory_obj_zero _ _).1 (θ.app _ x').2))
    refine h' _ ⟨SSet.yonedaEquiv (𝟙 _), ?_⟩
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  obtain ⟨d, hd⟩ := exists_edge_lift_of_trivialKanFibrations hθ x x'
    (SSet.Edge.mk ⟨e.edge, h⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))
  exact ⟨d, congrArg Subtype.val hd⟩

/-- A cofiber sequence as a vertex of the simplicial set of cofiber sequences. -/
private theorem exists_vertex (hA : IsCofiberSequence A) :
    ∃ x : (cofiberSequences C : SSet.{u}) _⦋0⦌, x.1 = SSet.functionSpaceVertexEquiv _ C A ∧
      (topEdge C).app (op ⦋0⦌) x = SSet.functionSpaceVertexEquiv _ C (squareTopEdge A) := by
  have h : SSet.functionSpaceVertexEquiv _ C A ∈ (cofiberSequences C).obj (op ⦋0⦌) := by
    refine (mem_fullSubcategory_obj_zero _ _).2 ?_
    exact (Equiv.symm_apply_apply (SSet.functionSpaceVertexEquiv _ C) A).symm ▸ hA
  exact ⟨⟨_, h⟩, rfl, SSet.functionSpaceVertexEquiv_pre SSet.ι₀ A⟩

namespace IsCofiberSequence

variable [C.Quasicategory]

/-- Every homotopy between the top edges of two cofiber sequences extends to a homotopy between the
cofiber sequences. -/
theorem exists_homotopy (hC : IsPointed C) (hA : IsCofiberSequence A) (hA' : IsCofiberSequence A')
    (G : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (h₀ : squareTopEdge G = squareTopEdge A)
    (h₁ : squareBottomEdge G = squareTopEdge A') :
    ∃ N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C,
      SSet.ι₀ ≫ N = A ∧ SSet.ι₁ ≫ N = A' ∧ SSet.ι₀ ▷ Δ[1] ≫ N = G := by
  obtain ⟨θ, hθ, hT⟩ := exists_trivialKanFibrations_topEdge hC
  obtain ⟨x, hx, hxt⟩ := exists_vertex hA
  obtain ⟨x', hx', hxt'⟩ := exists_vertex hA'
  obtain ⟨e, he⟩ := exists_edge_eq (curry G)
  have w₀ : (topEdge C).app (op ⦋0⦌) x =
      (curry G).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) :=
    hxt.trans ((curry_app_vertex G _).trans (congrArg _ h₀)).symm
  have w₁ : (topEdge C).app (op ⦋0⦌) x' =
      (curry G).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) :=
    hxt'.trans ((curry_app_vertex G _).trans (congrArg _ h₁)).symm
  obtain ⟨d, hd⟩ := exists_edge_lift hT hθ w₀ w₁ e
  let m := SSet.yonedaEquiv.symm (d.map (cofiberSequences C).ι).edge
  have hv (k) := curry_app_vertex (uncurry m) k
  simp only [curry_uncurry] at hv
  refine ⟨uncurry m, (SSet.functionSpaceVertexEquiv _ C).injective ?_,
    (SSet.functionSpaceVertexEquiv _ C).injective ?_, ?_⟩
  · exact (hv _).symm.trans ((edge_app_zero _).trans hx)
  · exact (hv _).symm.trans ((edge_app_one _).trans hx')
  · rw [← uncurry_pre_app, ← uncurry_curry G, ← he, ← hd]
    refine congrArg uncurry ?_
    rw [SSet.yonedaEquiv_symm_comp]
    rfl

/-- Let `A` be a cofiber sequence that starts at `X`, and let `s` be a zero square that starts at
`X'`. Every morphism from `X` to `X'` is the value at 00 of a map of squares from `A` to `s`. This
map has exactly one value at 11. -/
theorem existsUnique_hasSquareMap (hA : IsCofiberSequence A) (hs : IsZeroSquare X' S' s')
    (hX : A.app (op ⦋0⦌) (squareShapeVertex 0 0) = X)
    (hZ : A.app (op ⦋0⦌) (squareShapeVertex 1 1) = Z) (φ : mk X ⟶ mk X') :
    ∃! ψ : mk Z ⟶ mk S', HasSquareMap (SSet.functionSpaceVertexEquiv _ C A) s' φ ψ :=
  HasSquareMap.existsUnique hA.2 rfl hs.one_zero.2 hs.zero_one.2
    ((evalAtVertex_app_functionSpaceVertexEquiv _ _).trans hX) hs.zero_zero
    ((evalAtVertex_app_functionSpaceVertexEquiv _ _).trans hZ) hs.one_one φ

end IsCofiberSequence

/-- The square `A` is a cofiber sequence whose arrows represent the morphisms `f` and `g`. -/
structure RepresentsCofiberSequence (A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (f : mk X ⟶ mk Y)
    (g : mk Y ⟶ mk Z) : Prop where
  intro ::
  /-- The square is a cofiber sequence. -/
  isCofiberSequence : IsCofiberSequence A
  /-- The top edge represents the first map. -/
  top : Represents (squareTopEdge A) f
  /-- The right edge represents the second map. -/
  right : Represents (squareRightEdge A) g

/-- The morphism `h` is the boundary map of the square `A` with respect to the zero square `s`. It
is the value at 11 of a map from `A` to `s` that is the identity at 00. -/
@[expose] def IsBoundaryMap (X : C _⦋0⦌) (A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (s : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌) (h : mk Z ⟶ mk S) : Prop :=
  HasSquareMap (SSet.functionSpaceVertexEquiv _ C A) s (𝟙 (mk X)) h

variable [C.Quasicategory] {f : mk X ⟶ mk Y} {g : mk Y ⟶ mk Z} {f' : mk X' ⟶ mk Y'}
  {g' : mk Y' ⟶ mk Z'}

/-- Boundary maps are natural. Let `γ` be the value at 11 of a map of squares from the cofiber
sequence `A` to `A'`, and let `τ` be the value at 11 of a map from `s` to `s'` with the same value
at 00. Then `γ` and `τ` commute with the boundary maps. -/
theorem IsBoundaryMap.comp_eq_comp (hA : IsCofiberSequence A) (hs' : IsZeroSquare X' S' s')
    {h : mk Z ⟶ mk S} {h' : mk Z' ⟶ mk S'} (hh : IsBoundaryMap X A s h)
    (hh' : IsBoundaryMap X' A' s' h') {φ : mk X ⟶ mk X'} {γ : mk Z ⟶ mk Z'} {τ : mk S ⟶ mk S'}
    (hγ : HasSquareMap (SSet.functionSpaceVertexEquiv _ C A) (SSet.functionSpaceVertexEquiv _ C A')
      φ γ) (hτ : HasSquareMap s s' φ τ) : γ ≫ h' = h ≫ τ := by
  obtain ⟨N, h₀, -, hφ, hγ'⟩ := hasSquareMap_iff_exists_represents.1 hγ
  have h₁ := HasSquareMap.comp hγ hh'
  have h₂ := HasSquareMap.comp hh hτ
  rw [Category.comp_id] at h₁
  rw [Category.id_comp] at h₂
  exact (hA.existsUnique_hasSquareMap hs' (h₀ ▸ hφ.app_zero) (h₀ ▸ hγ'.app_zero) φ).unique h₁ h₂

namespace RepresentsCofiberSequence

omit [C.Quasicategory] in
/-- The vertex 00 of the cofiber sequence. -/
theorem app_zero_zero (h : RepresentsCofiberSequence A f g) :
    A.app (op ⦋0⦌) (squareShapeVertex 0 0) = X :=
  h.top.app_zero

omit [C.Quasicategory] in
/-- The vertex 11 of the cofiber sequence. -/
theorem app_one_one (h : RepresentsCofiberSequence A f g) :
    A.app (op ⦋0⦌) (squareShapeVertex 1 1) = Z :=
  h.right.app_one

/-- A cofiber sequence has exactly one boundary map. -/
theorem existsUnique_isBoundaryMap (h : RepresentsCofiberSequence A f g)
    (hs : IsZeroSquare X S s) : ∃! δ : mk Z ⟶ mk S, IsBoundaryMap X A s δ :=
  h.isCofiberSequence.existsUnique_hasSquareMap hs h.app_zero_zero h.app_one_one _

/-- A commutative square between the first maps of two cofiber sequences extends to a map of
squares. -/
theorem exists_hasSquareMap (hC : IsPointed C) (h : RepresentsCofiberSequence A f g)
    (h' : RepresentsCofiberSequence A' f' g') {a : mk X ⟶ mk X'} {b : mk Y ⟶ mk Y'}
    (w : f ≫ b = a ≫ f') :
    ∃ c : mk Z ⟶ mk Z', HasSquareMap (SSet.functionSpaceVertexEquiv _ C A)
      (SSet.functionSpaceVertexEquiv _ C A') a c ∧ g ≫ c = b ≫ g' := by
  obtain ⟨α, hα⟩ := exists_arrow_represents a
  obtain ⟨β, hβ⟩ := exists_arrow_represents b
  obtain ⟨G, h₀, rfl, rfl, h₁⟩ := h.top.exists_square hβ hα h'.top w
  obtain ⟨N, rfl, rfl, hN⟩ :=
    h.isCofiberSequence.exists_homotopy hC h'.isCofiberSequence G h₀ h₁
  obtain ⟨c, hc⟩ := exists_represents (X := Z) (Y := Z')
    (lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ N) h.app_one_one h'.app_one_one
  have hN' (i : Fin 2) : lift (SSet.const (squareShapeVertex i 0)) (𝟙 _) ≫ N =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ G := by
    rw [← hN, CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
    rfl
  refine ⟨c, hasSquareMap_iff_exists_represents.2 ⟨N, rfl, rfl, ?_, hc⟩, ?_⟩
  · rw [hN' 0]
    exact hα
  · refine comp_eq_comp_of_homotopy N
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)) h.right h'.right ?_ hc
    exact (congrArg (Represents · b) (hN' 1)).mpr hβ

end RepresentsCofiberSequence

/-! ### Distinguished triangles -/

/-- The morphisms `f`, `g`, `h` form a distinguished triangle with respect to the square `s` from
`X` to `S`. This means that `f` and `g` are represented by a cofiber sequence with boundary map
`h`. -/
@[expose] def IsDistinguishedTriangle (s : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌)
    (f : mk X ⟶ mk Y) (g : mk Y ⟶ mk Z) (h : mk Z ⟶ mk S) : Prop :=
  ∃ A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, RepresentsCofiberSequence A f g ∧ IsBoundaryMap X A s h

/-- If all arrows have cofibers, then every morphism is the first map of a distinguished
triangle. -/
theorem exists_isDistinguishedTriangle (hc : ∀ a : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber a)
    (hs : IsZeroSquare X S s) (f : mk X ⟶ mk Y) :
    ∃ (Z : C _⦋0⦌) (g : mk Y ⟶ mk Z) (h : mk Z ⟶ mk S), IsDistinguishedTriangle s f g h := by
  obtain ⟨a, ha⟩ := exists_arrow_represents f
  obtain ⟨A, hA, rfl⟩ := hc a
  obtain ⟨g, hg⟩ := exists_represents (squareRightEdge A) ha.app_one rfl
  have h : RepresentsCofiberSequence A f g := ⟨hA, ha, hg⟩
  obtain ⟨δ, hδ, -⟩ := h.existsUnique_isBoundaryMap hs
  exact ⟨_, g, δ, A, h, hδ⟩

/-- A commutative square between the first maps of two distinguished triangles extends to a map of
triangles. Here `τ` is the map from `S` to `S'` given by a map of squares from `s` to `s'`. -/
theorem IsDistinguishedTriangle.exists_map (hC : IsPointed C) (hs' : IsZeroSquare X' S' s')
    {h : mk Z ⟶ mk S} {h' : mk Z' ⟶ mk S'} (t : IsDistinguishedTriangle s f g h)
    (t' : IsDistinguishedTriangle s' f' g' h') {a : mk X ⟶ mk X'} {b : mk Y ⟶ mk Y'}
    {τ : mk S ⟶ mk S'} (hτ : HasSquareMap s s' a τ) (w : f ≫ b = a ≫ f') :
    ∃ c : mk Z ⟶ mk Z', g ≫ c = b ≫ g' ∧ h ≫ τ = c ≫ h' := by
  obtain ⟨A, hA, hh⟩ := t
  obtain ⟨A', hA', hh'⟩ := t'
  obtain ⟨c, hc, hgc⟩ := hA.exists_hasSquareMap hC hA' w
  exact ⟨c, hgc, (hh.comp_eq_comp hA.isCofiberSequence hs' hh' hc hτ).symm⟩

end HigherAlgebra.Pointed
