module

public import HigherAlgebra.Pointed.TriangleRectangles

/-!
# The octahedron of two composable arrows

Let `X ⟶ Y ⟶ U` be a cofiber sequence and let `g : Y ⟶ Z` be an arrow. Suppose that the pushout `W`
of `U` and `Z` under `Y` exists and that `U ⟶ W` has a cofiber `V`. Then there is a diagram

`X ⟶ Y ⟶ Z`
`0 ⟶ U ⟶ W`
`0 ⟶ 0 ⟶ V`

in which all small squares are pushout squares. Its large squares are cofiber sequences
`X ⟶ Z ⟶ W` and `Y ⟶ Z ⟶ V`. The boundary maps of the four cofiber sequences satisfy the relations
of the octahedral axiom.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge isPushoutSquare_braiding_iff)
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory] {X Y Z U V W : C _⦋0⦌}

/-- Two adjacent pushout squares `A` and `B` have an outer pushout square `O` whose horizontal edges
are composites. There are maps of squares from `A` to `O` and from `O` to `B`. -/
private theorem exists_paste {A B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {f : mk X ⟶ mk Y}
    {g : mk Y ⟶ mk Z} {p : mk V ⟶ mk U} {q : mk U ⟶ mk W} (hA : IsPushoutSquare A)
    (hB : IsPushoutSquare B) (hBA : squareRightEdge A = squareLeftEdge B)
    (hf : Represents (squareTopEdge A) f) (hg : Represents (squareTopEdge B) g)
    (hp : Represents (squareBottomEdge A) p) (hq : Represents (squareBottomEdge B) q) :
    ∃ O : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare O ∧
      squareLeftEdge O = squareLeftEdge A ∧ squareRightEdge O = squareRightEdge B ∧
      Represents (squareTopEdge O) (f ≫ g) ∧ Represents (squareBottomEdge O) (p ≫ q) ∧
      HasSquareMap (SSet.functionSpaceVertexEquiv _ C A) (SSet.functionSpaceVertexEquiv _ C O)
        (𝟙 (mk X)) q ∧
      HasSquareMap (SSet.functionSpaceVertexEquiv _ C O) (SSet.functionSpaceVertexEquiv _ C B)
        f (𝟙 (mk W)) := by
  obtain ⟨P, rfl, rfl⟩ := exists_rectangle A B hBA
  refine ⟨outerSquareInclusion ≫ P, (isPushoutSquare_right_iff_outer_of_left P hA).1 hB, rfl, rfl,
    ?_, ?_, hasSquareMap_left_outer P hf.app_zero hq, hasSquareMap_outer_right P hf hq.app_one⟩
  · obtain ⟨l, hl⟩ := exists_represents (squareTopEdge (outerSquareInclusion ≫ P))
      hf.app_zero hg.app_one
    rwa [Represents.comp_eq (T := lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ P)
      hf hg hl]
  · obtain ⟨l, hl⟩ := exists_represents (squareBottomEdge (outerSquareInclusion ≫ P))
      hp.app_zero hq.app_one
    rwa [Represents.comp_eq (T := lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ P)
      hp hq hl]

section Transpose

omit [C.Quasicategory]

variable (A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)

private theorem topEdge_braiding : squareTopEdge ((β_ _ _).hom ≫ A) = squareLeftEdge A :=
  rfl

private theorem bottomEdge_braiding : squareBottomEdge ((β_ _ _).hom ≫ A) = squareRightEdge A :=
  rfl

private theorem leftEdge_braiding : squareLeftEdge ((β_ _ _).hom ≫ A) = squareTopEdge A :=
  rfl

private theorem rightEdge_braiding : squareRightEdge ((β_ _ _).hom ≫ A) = squareBottomEdge A :=
  rfl

end Transpose

/-- The version of `exists_paste` for two squares on top of each other. -/
private theorem exists_paste_vertical {A B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {f : mk X ⟶ mk Y}
    {g : mk Y ⟶ mk Z} {p : mk V ⟶ mk U} {q : mk U ⟶ mk W} (hA : IsPushoutSquare A)
    (hB : IsPushoutSquare B) (hBA : squareTopEdge B = squareBottomEdge A)
    (hf : Represents (squareLeftEdge A) f) (hg : Represents (squareLeftEdge B) g)
    (hp : Represents (squareRightEdge A) p) (hq : Represents (squareRightEdge B) q) :
    ∃ O : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare O ∧
      squareTopEdge O = squareTopEdge A ∧ squareBottomEdge O = squareBottomEdge B ∧
      Represents (squareRightEdge O) (p ≫ q) ∧
      HasSquareMap (SSet.functionSpaceVertexEquiv _ C A) (SSet.functionSpaceVertexEquiv _ C O)
        (𝟙 (mk X)) q ∧
      HasSquareMap (SSet.functionSpaceVertexEquiv _ C O) (SSet.functionSpaceVertexEquiv _ C B)
        f (𝟙 (mk W)) := by
  rw [← topEdge_braiding] at hf hg
  rw [← bottomEdge_braiding] at hp hq
  obtain ⟨O, hO, hl, hr, -, hb, h₁, h₂⟩ := exists_paste ((isPushoutSquare_braiding_iff A).2 hA)
    ((isPushoutSquare_braiding_iff B).2 hB)
    (by rw [rightEdge_braiding, leftEdge_braiding, hBA]) hf hg hp hq
  replace h₁ := h₁.transpose
  replace h₂ := h₂.transpose
  rw [SymmetricCategory.symmetry_assoc] at h₁ h₂
  refine ⟨(β_ _ _).hom ≫ O, (isPushoutSquare_braiding_iff O).2 hO, ?_, ?_, ?_, h₁, h₂⟩
  · rw [topEdge_braiding, hl, leftEdge_braiding]
  · rw [bottomEdge_braiding, hr, rightEdge_braiding]
  · rwa [rightEdge_braiding]

omit [C.Quasicategory] in
/-- The corner 01 is a vertex of the left edge. -/
private theorem isZero_zero_one_of_leftEdge {O A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h : squareLeftEdge O = squareLeftEdge A)
    (hA : IsZero C (A.app (op ⦋0⦌) (squareShapeVertex 0 1))) :
    IsZero C (O.app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
  have := congrArg (fun a => IsZero C (a.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1))) h
  exact this.mpr hA

omit [C.Quasicategory] in
/-- The corner 01 is a vertex of the bottom edge. -/
private theorem isZero_zero_one_of_bottomEdge {O A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h : squareBottomEdge O = squareBottomEdge A)
    (hA : IsZero C (A.app (op ⦋0⦌) (squareShapeVertex 0 1))) :
    IsZero C (O.app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
  have := congrArg (fun a => IsZero C (a.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))) h
  exact this.mpr hA

/-- The octahedron of two composable morphisms `f : X ⟶ Y` and `g : Y ⟶ Z`. The cofiber sequence `A`
represents `f` and `u : Y ⟶ U`, and `B` is a pushout square of `u` and `g`. The squares `sX`, `sY`
and `sU` define the boundary maps, and `τf` and `τu` are the maps between them induced by `f` and
`u`. -/
theorem exists_octahedron {A B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {SX SY SU : C _⦋0⦌}
    {sX sY sU : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌} (hsX : IsZeroSquare X SX sX)
    (hsY : IsZeroSquare Y SY sY) (hsU : IsZeroSquare U SU sU) {f : mk X ⟶ mk Y} {u : mk Y ⟶ mk U}
    {d : mk U ⟶ mk SX} {g : mk Y ⟶ mk Z} (hA : RepresentsCofiberSequence A f u)
    (hd : IsBoundaryMap X A sX d) (hB : IsPushoutSquare B)
    (hBA : squareRightEdge A = squareLeftEdge B) (hg : Represents (squareTopEdge B) g)
    (hc : HasCofiber (squareBottomEdge B)) {τf : mk SX ⟶ mk SY} (hτf : HasSquareMap sX sY f τf)
    {τu : mk SY ⟶ mk SU} (hτu : HasSquareMap sY sU u τu) :
    ∃ (V W : C _⦋0⦌) (d' : mk V ⟶ mk SY) (w : mk Z ⟶ mk W) (d'' : mk W ⟶ mk SX) (φ : mk U ⟶ mk W)
      (ψ : mk W ⟶ mk V), IsDistinguishedTriangle sY g (w ≫ ψ) d' ∧
        IsDistinguishedTriangle sX (f ≫ g) w d'' ∧
        IsDistinguishedTriangle sU φ ψ (d' ≫ τu) ∧
        u ≫ φ = g ≫ w ∧ φ ≫ d'' = d ∧ ψ ≫ d' = d'' ≫ τf := by
  have hu : Represents (squareLeftEdge B) u := hBA ▸ hA.right
  obtain ⟨o, ho⟩ := exists_represents (squareBottomEdge A) (X := A.app _ (squareShapeVertex 0 1))
    rfl hA.app_one_one
  obtain ⟨φ, hφ⟩ := exists_represents (squareBottomEdge B) hu.app_one rfl
  obtain ⟨w, hw⟩ := exists_represents (squareRightEdge B) hg.app_one rfl
  -- The outer square `O` of `A` and `B` is a cofiber sequence of `f ≫ g`.
  obtain ⟨O, hO, hOl, hOr, hOt, -, hAO, hOB⟩ :=
    exists_paste hA.isCofiberSequence.2 hB hBA hA.top hg ho hφ
  have hO : RepresentsCofiberSequence O (f ≫ g) w :=
    ⟨⟨isZero_zero_one_of_leftEdge hOl hA.isCofiberSequence.1, hO⟩, hOt,
      (congrArg (Represents · w) hOr).mpr hw⟩
  obtain ⟨d'', hd'', -⟩ := hO.existsUnique_isBoundaryMap hsX
  -- The square `E` is a cofiber sequence of the lower arrow of `B`.
  obtain ⟨E, hE, hEB⟩ := hc
  have hE₀ : Represents (squareTopEdge E) φ := (congrArg (Represents · φ) hEB).mpr hφ
  obtain ⟨ψ, hψ⟩ := exists_represents (squareRightEdge E) hE₀.app_one rfl
  obtain ⟨o', ho'⟩ := exists_represents (squareLeftEdge E) hE₀.app_zero rfl
  have hE' : RepresentsCofiberSequence E φ ψ := ⟨hE, hE₀, hψ⟩
  obtain ⟨θ, hθ, -⟩ := hE'.existsUnique_isBoundaryMap hsU
  -- The vertical outer square `K` of `B` and `E` is a cofiber sequence of `g`.
  obtain ⟨K, hK, hKt, hKb, hKr, hBK, hKE⟩ := exists_paste_vertical hB hE.2 hEB hu ho' hw hψ
  have hK : RepresentsCofiberSequence K g (w ≫ ψ) :=
    ⟨⟨isZero_zero_one_of_bottomEdge hKb hE.1, hK⟩, (congrArg (Represents · g) hKt).mpr hg, hKr⟩
  obtain ⟨d', hd', -⟩ := hK.existsUnique_isBoundaryMap hsY
  have hOK := hOB.comp hBK
  rw [Category.comp_id, Category.id_comp] at hOK
  have e : θ = d' ≫ τu := by
    simpa using hd'.comp_eq_comp hK.isCofiberSequence hsU hθ hKE hτu
  refine ⟨_, _, d', w, d'', φ, ψ, ⟨_, hK, hd'⟩, ⟨_, hO, hd''⟩, ⟨_, hE', e ▸ hθ⟩,
    (hg.comp_eq_comp hw hu hφ).symm, ?_, hd''.comp_eq_comp hO.isCofiberSequence hsY hd' hOK hτf⟩
  have := hd.comp_eq_comp hA.isCofiberSequence hsX hd'' hAO (.id hsX.zero_zero hsX.one_one)
  rwa [Category.comp_id] at this

end HigherAlgebra.Pointed
