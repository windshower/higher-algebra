module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter4.ConcreteJoin
import HigherToposTheory.Chapter5.ConesOnProducts
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.SimplicialJoinRecognition

/-!
# Cone points

A vertex `v` of a simplicial set `X` is a right cone point if `X` is isomorphic to a right cone
`K ⋆ Δ[0]` by an isomorphism that sends the cone point to `v`.

* `puncture v` is the full simplicial subset of `X` on the vertices different from `v`. For the
  cone point of `K ⋆ Δ[0]` it is the image of `K` (`mem_puncture_simplicialJoinInr_iff`).
* If `v` is a right cone point, then there is exactly one isomorphism from the right cone on
  `puncture v` to `X` that is the inclusion on the base and sends the cone point to `v`
  (`IsRightConePoint.existsUnique_iso`).
* Pairs of right cone points are right cone points of products (`IsRightConePoint.prod`).

For the proofs we use a second description. A vertex is a right cone point when every simplex
extends uniquely by copies of `v` at its end, and when there is a map from `X` to the interval that
takes the value `1` exactly at `v`. The statement on products follows from the theorem that the
union product of two right cone inclusions is a right cone inclusion.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories (UniqueMixedSimplices mono_rightConeInclusion)
open HigherToposTheory.DiagramDecomposition
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (BlockOperator)
open AugmentedSimplexCategory (inl' inr')
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

noncomputable section

/-! ### Definitions -/

/-- The full simplicial subset on the vertices different from `v`. -/
@[expose] def puncture {X : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ X) : X.Subcomplex :=
  HigherToposTheory.fullSubcategory X fun x ↦ HomotopyCategory.objEquiv x ≠ yonedaEquiv v

/-- A simplex lies in `puncture v` when none of its vertices is `v`. -/
theorem mem_puncture_iff {X : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ X) {n : ℕ} (x : X _⦋n⦌) :
    x ∈ (puncture v).obj (op ⦋n⦌) ↔
      ∀ i : Fin (n + 1), X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x ≠ yonedaEquiv v := by
  rw [puncture, mem_fullSubcategory_obj]
  constructor
  · exact fun h i ↦ h (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
  · intro h f
    obtain ⟨i, rfl⟩ : ∃ i, f = SimplexCategory.const ⦋0⦌ ⦋n⦌ i :=
      ⟨f 0, SimplexCategory.eq_const_of_zero f⟩
    exact h i

/-- The vertex `v` is the cone point of `X` for some isomorphism from a right cone to `X`. -/
@[expose] def IsRightConePoint {X : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ X) : Prop :=
  ∃ (K : SSet.{u}) (e : simplicialJoin K Δ[0] ≅ X), simplicialJoinInr K Δ[0] ≫ e.hom = v

/-- The cone point of a right cone is a right cone point. -/
theorem isRightConePoint_simplicialJoinInr (K : SSet.{u}) :
    IsRightConePoint (simplicialJoinInr K Δ[0]) :=
  ⟨K, Iso.refl _, Category.comp_id _⟩

/-- Isomorphisms preserve right cone points. -/
theorem IsRightConePoint.comp_iso {X Y : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ X}
    (h : IsRightConePoint v) (e : X ≅ Y) : IsRightConePoint (v ≫ e.hom) := by
  obtain ⟨K, g, hg⟩ := h
  exact ⟨K, g ≪≫ e, by rw [Iso.trans_hom, reassoc_of% hg]⟩

/-! ### Simplices of the interval -/

private abbrev toPoint (X : SSet.{u}) : X ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from X

private theorem toPoint_ext {X : SSet.{u}} (f g : X ⟶ (Δ[0] : SSet.{u})) : f = g :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem eq_const_iff {n : ℕ} (w : (Δ[n] : SSet.{u}) ⟶ Δ[1]) (k : Fin 2) :
    w = SSet.const (stdSimplex.obj₀Equiv.symm k) ↔
      ∀ i, stdSimplex.objEquiv (yonedaEquiv w) i = k := by
  rw [← yonedaEquiv.injective.eq_iff, ← stdSimplex.objEquiv.injective.eq_iff]
  constructor
  · intro h i
    rw [h]
    rfl
  · intro h
    ext i : 3
    exact (h i).trans rfl

private theorem ne_one_iff (a : Fin 2) : a ≠ 1 ↔ a = 0 := by
  revert a
  decide

/-! ### The second description -/

/-- Every simplex extends uniquely by copies of `v`, and a map to the interval detects `v`. -/
private structure ConeVertex {X : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ X) : Prop where
  extend : UniqueMixedSimplices (𝟙 X) v
  coordinate : ∃ c : X ⟶ (Δ[1] : SSet.{u}), ∀ n (w : (Δ[n] : SSet.{u}) ⟶ X),
    w ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm 1) ↔ w = toPoint _ ≫ v

private theorem precomp {X Y Z W : SSet.{u}} {i : X ⟶ W} {j : Y ⟶ W}
    (h : UniqueMixedSimplices i j) (f : Z ⟶ X) : UniqueMixedSimplices (f ≫ i) j :=
  fun p q x y ↦ by simpa using h (x ≫ f) y

private theorem ConeVertex.mixed {X Z : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ X} (h : ConeVertex v)
    (f : Z ⟶ X) : UniqueMixedSimplices f v := by
  simpa using precomp h.extend f

private theorem ConeVertex.comp_iso {X Y : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ X}
    (h : ConeVertex v) (e : X ≅ Y) : ConeVertex (v ≫ e.hom) := by
  refine ⟨fun p q x y ↦ ?_, ?_⟩
  · obtain ⟨t, ⟨h₁, h₂⟩, hu⟩ := h.extend (x ≫ e.inv) y
    refine ⟨t ≫ e.hom, ⟨?_, ?_⟩, fun s ⟨s₁, s₂⟩ ↦ ?_⟩
    · rw [← Category.assoc, h₁]
      simp
    · rw [← Category.assoc, h₂]
      simp
    · rw [← hu (s ≫ e.inv) ⟨by rw [← Category.assoc, s₁]; simp,
        by rw [← Category.assoc, s₂]; simp⟩]
      simp
  · obtain ⟨c, hc⟩ := h.coordinate
    refine ⟨e.inv ≫ c, fun n w ↦ ?_⟩
    rw [← Category.assoc, hc, Iso.comp_inv_eq, Category.assoc]

private theorem coordinate_eq_one_iff {X : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ X}
    {c : X ⟶ (Δ[1] : SSet.{u})} (hc : ∀ n (w : (Δ[n] : SSet.{u}) ⟶ X),
      w ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm 1) ↔ w = toPoint _ ≫ v)
    {n : ℕ} (x : X _⦋n⦌) (i : Fin (n + 1)) :
    stdSimplex.objEquiv (c.app _ x) i = 1 ↔
      X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x = yonedaEquiv v := by
  have h := hc 0 (yonedaEquiv.symm (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x))
  rw [eq_const_iff, toPoint_ext (toPoint _) (𝟙 _), Category.id_comp, yonedaEquiv_comp,
    Equiv.apply_symm_apply, Equiv.symm_apply_eq] at h
  rw [← h, NatTrans.naturality_apply]
  constructor
  · intro h j
    rw [← h]
    rfl
  · intro h
    rw [← h 0]
    rfl

private theorem ConeVertex.existsUnique_iso {X : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ X}
    (h : ConeVertex v) : ∃! e : simplicialJoin (puncture v : SSet.{u}) Δ[0] ≅ X,
      simplicialJoinInl _ _ ≫ e.hom = (puncture v).ι ∧ simplicialJoinInr _ _ ≫ e.hom = v := by
  obtain ⟨c, hc⟩ := h.coordinate
  have um : UniqueMixedSimplices (puncture v).ι v := h.mixed _
  obtain ⟨f, ⟨h₁, h₂⟩, hu⟩ := um.existsUnique
  have key : ∀ n (w : (Δ[n] : SSet.{u}) ⟶ X),
      w ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm 0) ↔
        yonedaEquiv w ∈ (puncture v).obj (op ⦋n⦌) := fun n w ↦ by
    rw [eq_const_iff, mem_puncture_iff]
    refine forall_congr' fun i ↦ ?_
    rw [Ne, ← coordinate_eq_one_iff hc, yonedaEquiv_comp]
    exact (ne_one_iff _).symm
  have : Mono v := ⟨fun a b _ ↦ toPoint_ext a b⟩
  have : IsIso f := by
    refine um.isIso c ?_ ?_ ?_ ?_ f h₁ h₂
    · apply SSet.hom_ext
      rintro ⟨⟨n⟩⟩
      apply ConcreteCategory.hom_ext
      intro x
      have := congrArg yonedaEquiv
        ((key n (yonedaEquiv.symm x.1)).2 (by rw [Equiv.apply_symm_apply]; exact x.2))
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at this
      exact this
    · exact (hc 0 v).2 (by rw [toPoint_ext (toPoint _) (𝟙 _), Category.id_comp])
    · intro n w hw
      refine ⟨yonedaEquiv.symm ⟨_, (key n w).1 hw⟩, yonedaEquiv.injective ?_⟩
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    · exact fun n w hw ↦ ⟨_, (hc n w).1 hw⟩
  exact ⟨@asIso _ _ _ _ f this, ⟨h₁, h₂⟩, fun e he ↦ Iso.ext (hu _ he)⟩

/-! ### The cone point of a right cone -/

/-- An operator that fixes the front block and preserves the back block fixes the simplices of a
right cone, because the point has one simplex in each degree. -/
private theorem restrict_eq_self {K : SSet.{u}} {n : ℕ}
    (t : (joinFamily K (Δ[0] : SSet.{u})).Simplex n) (α : Fin (n + 1) →o Fin (n + 1))
    (h : ∀ i, i.val < t.shape.frontCount → α i = i)
    (h' : ∀ i, t.shape.frontCount ≤ i.val → t.shape.frontCount ≤ (α i).val) :
    t.restrict α = t := by
  obtain ⟨s, hs, d⟩ := t
  have hs' : s.frontCount + s.backCount = n + 1 := hs
  let j (i : Fin s.backCount) : Fin (n + 1) := ⟨s.frontCount + i.val, by omega⟩
  have hj (i) := h' (j i) (Nat.le_add_right _ _)
  let o : BlockOperator s s := ⟨OrderHom.id, ⟨fun i ↦ ⟨(α (j i)).val - s.frontCount, by
      have := hj i
      have := (α (j i)).isLt
      dsimp only at *
      omega⟩, fun a b hab ↦ by
      have : j a ≤ j b := Nat.add_le_add_left hab _
      exact Nat.sub_le_sub_right (α.monotone this) _⟩⟩
  refine (CutFamily.Simplex.restrict_of_operator (D := joinFamily K (Δ[0] : SSet.{u}))
    ⟨s, hs, d⟩ o hs α ?_).trans ?_
  · intro i
    induction i using Fin.addCases with
    | left i =>
      rw [BlockOperator.toOrderHom_front, h (Fin.cast hs (Fin.castAdd _ i)) i.isLt]
      rfl
    | right i =>
      rw [BlockOperator.toOrderHom_back]
      have := hj i
      change s.frontCount + ((α (j i)).val - s.frontCount) = (α (j i)).val
      dsimp only at this
      omega
  · congr 1
    have hid {Z : SSet.{u}} {m : ℕ} (x : Z _⦋m⦌) : Z.map (𝟙 ⦋m⦌).op x = x := by
      rw [op_id, Functor.map_id_apply]
    have : ∀ m, Subsingleton ((Δ[0] : SSet.{u}).obj (op ⦋m⦌)) := fun m ↦
      ⟨fun a b ↦ yonedaEquiv.symm.injective (toPoint_ext _ _)⟩
    cases s with
    | leftOnly k => exact hid (Z := K) d
    | rightOnly k => exact (this k).elim _ _
    | mixed k l => exact Prod.ext (hid (Z := K) d.1) ((this l).elim _ _)

private theorem projection_eq_one_iff {D : CutFamily.{u}} {n : ℕ} (t : D.Simplex n)
    (i : Fin (n + 1)) :
    stdSimplex.objEquiv (D.projection.app (op ⦋n⦌) t) i = 1 ↔ t.shape.frontCount ≤ i.val := by
  change stdSimplex.objMk₁.{u} t.cut i = 1 ↔ _
  rw [stdSimplex.objMk₁_apply]
  split_ifs with h
  · simp only [Fin.isValue, zero_ne_one, false_iff, not_le]
    exact h
  · simp only [true_iff]
    exact not_lt.1 h

/-- The map that collapses the vertices after `p` to `p`. -/
private def collapse (p q : ℕ) : ⦋p + q + 1⦌ ⟶ ⦋p⦌ := SimplexCategory.mkHom
  ⟨fun i ↦ ⟨min i.val p, by omega⟩, fun a b h ↦ by
    change min a.val p ≤ min b.val p
    exact min_le_min_right _ h⟩

private theorem inl'_collapse (p q : ℕ) : inl' ⦋p⦌ ⦋q⦌ ≫ collapse p q = 𝟙 _ := by
  ext i : 3
  apply Fin.ext
  change min ((inl' ⦋p⦌ ⦋q⦌).toOrderHom i).val p = i.val
  rw [AugmentedSimplexCategory.inl'_eval]
  exact min_eq_left (Nat.lt_succ_iff.1 i.isLt)

private theorem projection_eq_const_one_iff (K : SSet.{u}) (n : ℕ)
    (w : (Δ[n] : SSet.{u}) ⟶ (joinFamily K (Δ[0] : SSet.{u})).toSSet) :
    w ≫ (joinFamily K (Δ[0] : SSet.{u})).projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) ↔ w = toPoint _ ≫ concreteJoinInr := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := CutFamily.exists_rightOnly_of_comp_projection w h
    apply yonedaEquiv.injective
    rw [hx, yonedaEquiv_comp, ← show (x : (Δ[0] : SSet.{u}) _⦋n⦌) = yonedaEquiv (toPoint Δ[n]) from
      yonedaEquiv.symm.injective (toPoint_ext _ _)]
    rfl
  · rintro rfl
    apply yonedaEquiv.injective
    rw [Category.assoc, yonedaEquiv_comp]
    exact CutFamily.projection_app_rightOnly (D := joinFamily K (Δ[0] : SSet.{u})) _

private theorem exists_eq_comp_concreteJoinInl {K : SSet.{u}} {n : ℕ}
    (x : (Δ[n] : SSet.{u}) ⟶ (joinFamily K (Δ[0] : SSet.{u})).toSSet)
    (h : ∀ i, stdSimplex.objEquiv (yonedaEquiv (x ≫ (joinFamily K Δ[0]).projection)) i ≠ 1) :
    ∃ y : (Δ[n] : SSet.{u}) ⟶ K, x = y ≫ concreteJoinInl := by
  obtain ⟨y, hy⟩ := CutFamily.exists_leftOnly_of_comp_projection
    (D := joinFamily K (Δ[0] : SSet.{u})) x
      ((eq_const_iff _ _).2 fun i ↦ (ne_one_iff _).1 (h i))
  refine ⟨yonedaEquiv.symm (y : K _⦋n⦌), yonedaEquiv.injective ?_⟩
  rw [hy, yonedaEquiv_comp]
  exact congrArg (fun z ↦ (concreteJoinInl (L := K) (Y := (Δ[0] : SSet.{u}))).app (op ⦋n⦌) z)
    (Equiv.apply_symm_apply yonedaEquiv (y : K _⦋n⦌)).symm

private theorem coneVertex_concreteJoinInr (K : SSet.{u}) :
    ConeVertex (concreteJoinInr (L := K) (Y := (Δ[0] : SSet.{u}))) := by
  let D := joinFamily K (Δ[0] : SSet.{u})
  refine ⟨fun p q x y ↦ ?_, D.projection, projection_eq_const_one_iff K⟩
  rw [toPoint_ext y (toPoint _)]
  by_cases hx : (yonedaEquiv x : D.Simplex p).shape.frontCount ≤ p
  · -- The last vertex of `x` is the cone point, so the extension is degenerate.
    have hlast : ∀ t : (Δ[p + q + 1] : SSet.{u}) ⟶ D.toSSet,
        stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ t = x → t = stdSimplex.map (collapse p q) ≫ x := by
      rintro t rfl
      apply yonedaEquiv.injective
      rw [← Category.assoc, ← Functor.map_comp, ← yonedaEquiv_naturality]
      rw [← yonedaEquiv_naturality] at hx
      generalize (yonedaEquiv t : D.Simplex (p + q + 1)) = T at hx ⊢
      have h₀ : T.shape.frontCount ≤ p := by
        have := (T.lt_frontCount_restrict (inl' ⦋p⦌ ⦋q⦌).toOrderHom (Fin.last p)).2
        rw [AugmentedSimplexCategory.inl'_eval] at this
        by_contra hc
        exact absurd (this (not_le.1 hc)) (not_lt.2 hx)
      have hv : ∀ i : Fin (p + q + 1 + 1),
          ((collapse p q ≫ inl' ⦋p⦌ ⦋q⦌).toOrderHom i).val = min i.val p := by
        intro i
        change ((inl' ⦋p⦌ ⦋q⦌).toOrderHom ((collapse p q).toOrderHom i)).val = _
        rw [AugmentedSimplexCategory.inl'_eval]
        rfl
      refine (restrict_eq_self T (collapse p q ≫ inl' ⦋p⦌ ⦋q⦌).toOrderHom
        (fun i hi ↦ Fin.ext ?_) (fun i hi ↦ ?_)).symm
      · rw [hv]
        omega
      · rw [hv]
        omega
    refine ⟨stdSimplex.map (collapse p q) ≫ x, ⟨?_, ?_⟩,
      fun t ht ↦ hlast t (ht.1.trans (Category.comp_id _))⟩
    · rw [← Category.assoc, ← Functor.map_comp, inl'_collapse, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
    · rw [← projection_eq_const_one_iff, eq_const_iff]
      intro i
      rw [Category.assoc, Category.assoc, ← Category.assoc, ← Functor.map_comp,
        ← yonedaEquiv_naturality, yonedaEquiv_comp]
      change stdSimplex.objEquiv (D.projection.app _ (yonedaEquiv x))
        ((inr' ⦋p⦌ ⦋q⦌ ≫ collapse p q).toOrderHom i) = 1
      refine (projection_eq_one_iff (D := D) (yonedaEquiv x) _).2 ?_
      change _ ≤ min ((inr' ⦋p⦌ ⦋q⦌).toOrderHom i).val p
      rw [AugmentedSimplexCategory.inr'_eval]
      change _ ≤ min (p + 1 + i.val) p
      omega
  · -- Otherwise `x` is a simplex of `K`.
    obtain ⟨x', rfl⟩ := exists_eq_comp_concreteJoinInl x fun i ↦ by
      rw [yonedaEquiv_comp]
      refine (projection_eq_one_iff (D := D) (yonedaEquiv x) i).not.2 ?_
      have : i.val < p + 1 := i.isLt
      omega
    simpa using uniqueMixedSimplices_concreteJoin x' (toPoint _)

private theorem coneVertex_simplicialJoinInr (K : SSet.{u}) :
    ConeVertex (simplicialJoinInr K Δ[0]) := by
  have := (coneVertex_concreteJoinInr K).comp_iso (concreteJoinIso K (Δ[0] : SSet.{u})).symm
  rwa [show concreteJoinInr ≫ (concreteJoinIso K (Δ[0] : SSet.{u})).symm.hom =
    simplicialJoinInr K Δ[0] from concreteJoinInr_comp_inv] at this

private theorem IsRightConePoint.coneVertex {X : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ X}
    (h : IsRightConePoint v) : ConeVertex v := by
  obtain ⟨K, e, rfl⟩ := h
  exact (coneVertex_simplicialJoinInr K).comp_iso e

/-! ### The isomorphism with the cone on the punctured simplicial set -/

section IsRightConePoint

variable {X : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ X}

/-- If `v` is a right cone point, then exactly one isomorphism from the right cone on `puncture v`
to `X` is the inclusion on the base and sends the cone point to `v`. -/
theorem IsRightConePoint.existsUnique_iso (h : IsRightConePoint v) :
    ∃! e : simplicialJoin (puncture v : SSet.{u}) Δ[0] ≅ X,
      simplicialJoinInl _ _ ≫ e.hom = (puncture v).ι ∧ simplicialJoinInr _ _ ≫ e.hom = v :=
  h.coneVertex.existsUnique_iso

/-- Two maps from a right cone to `X` are equal if they agree on the base and both send the cone
point to the right cone point `v`. -/
theorem IsRightConePoint.hom_ext (h : IsRightConePoint v) {M : SSet.{u}}
    {a b : simplicialJoin M Δ[0] ⟶ X}
    (hl : simplicialJoinInl M Δ[0] ≫ a = simplicialJoinInl M Δ[0] ≫ b)
    (ha : simplicialJoinInr M Δ[0] ≫ a = v) (hb : simplicialJoinInr M Δ[0] ≫ b = v) : a = b :=
  (h.coneVertex.mixed (simplicialJoinInl M Δ[0] ≫ b)).existsUnique.unique ⟨hl, ha⟩ ⟨rfl, hb⟩

/-- Every map to `X` extends to the right cone, with the cone point sent to `v`. -/
theorem IsRightConePoint.exists_extension (h : IsRightConePoint v) {M : SSet.{u}} (f : M ⟶ X) :
    ∃ g : simplicialJoin M Δ[0] ⟶ X,
      simplicialJoinInl M Δ[0] ≫ g = f ∧ simplicialJoinInr M Δ[0] ≫ g = v :=
  (h.coneVertex.mixed f).existsUnique.exists

/-- A vertex of a right cone outside the base is the cone point. -/
private theorem eq_point_of_notMem_range {K X : SSet.{u}} (e : simplicialJoin K Δ[0] ≅ X)
    (x : (Δ[0] : SSet.{u}) ⟶ X)
    (hx : yonedaEquiv x ∉ (Subcomplex.range (simplicialJoinInl K Δ[0] ≫ e.hom)).obj _) :
    x = simplicialJoinInr K Δ[0] ≫ e.hom := by
  rw [← Iso.comp_inv_eq]
  apply yonedaEquiv.injective
  rcases simplicialJoin_vertex_mem_range K Δ[0] (yonedaEquiv (x ≫ e.inv)) with ⟨k, hk⟩ | ⟨t, ht⟩
  · refine absurd ⟨k, ?_⟩ hx
    rw [NatTrans.comp_app_apply, hk, ← yonedaEquiv_comp, Category.assoc, e.inv_hom_id,
      Category.comp_id]
  · rw [← ht]
    exact congrArg _ (yonedaEquiv.symm.injective (toPoint_ext _ _))

/-- A pair of right cone points is a right cone point of the product. -/
theorem IsRightConePoint.prod {Y : SSet.{u}} {w : (Δ[0] : SSet.{u}) ⟶ Y}
    (hv : IsRightConePoint v) (hw : IsRightConePoint w) : IsRightConePoint (lift v w) := by
  obtain ⟨K, e, rfl⟩ := hv
  obtain ⟨L, g, rfl⟩ := hw
  let U := Subcomplex.unionProd (Subcomplex.range (simplicialJoinInl K Δ[0] ≫ e.hom))
    (Subcomplex.range (simplicialJoinInl L Δ[0] ≫ g.hom))
  obtain ⟨h, hh⟩ : ∃ h : simplicialJoin (U : SSet.{u}) Δ[0] ≅ X ⊗ Y,
      simplicialJoinInl _ _ ≫ h.hom = U.ι :=
    IsRightConeInclusion.unionProd ⟨e, rfl⟩ ⟨g, rfl⟩
  refine ⟨U, h, ?_⟩
  -- The cone point of the product does not lie in the union product.
  have hp : SSet.yonedaEquiv (simplicialJoinInr (U : SSet.{u}) Δ[0] ≫ h.hom) ∉ U.obj _ := by
    intro hm
    refine IsRightConeInclusion.comp_diagram_ne_point (U : SSet.{u})
      (SSet.yonedaEquiv.symm ⟨_, hm⟩) ((cancel_mono h.hom).1 ((Category.assoc _ _ _).trans ?_))
    refine (congrArg _ hh).trans (SSet.yonedaEquiv.injective ?_)
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  obtain ⟨h₁, h₂⟩ := not_or.1 (mt (Subcomplex.mem_unionProd_iff _ _ _).2 hp)
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.lift_fst]
    exact eq_point_of_notMem_range e _ (by rwa [SSet.yonedaEquiv_comp])
  · rw [CartesianMonoidalCategory.lift_snd]
    exact eq_point_of_notMem_range g _ (by rwa [SSet.yonedaEquiv_comp])

/-- A simplex that has a right cone point `v` among its vertices ends in `v`. -/
theorem IsRightConePoint.map_last_eq (h : IsRightConePoint v) {n : ℕ} {x : X _⦋n⦌}
    (hx : x ∉ (puncture v).obj (op ⦋n⦌)) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x = yonedaEquiv v := by
  obtain ⟨c, hc⟩ := h.coneVertex.coordinate
  rw [mem_puncture_iff] at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  rw [← coordinate_eq_one_iff hc] at hi ⊢
  have h : stdSimplex.objEquiv (c.app _ x) i ≤ stdSimplex.objEquiv (c.app _ x) (Fin.last n) :=
    (stdSimplex.objEquiv (c.app _ x)).toOrderHom.monotone (Fin.le_last i)
  rw [hi] at h
  exact le_antisymm (Fin.le_last _) h

end IsRightConePoint

/-- The point is a right cone point of itself. -/
theorem isRightConePoint_id : IsRightConePoint (𝟙 (Δ[0] : SSet.{u})) := by
  have h : ConeVertex (𝟙 (Δ[0] : SSet.{u})) :=
    ⟨fun p q x y ↦ ⟨toPoint _, ⟨toPoint_ext _ _, toPoint_ext _ _⟩, fun _ _ ↦ toPoint_ext _ _⟩,
      SSet.const (stdSimplex.obj₀Equiv.symm 1),
      fun n w ↦ ⟨fun _ ↦ toPoint_ext _ _, fun _ ↦ rfl⟩⟩
  obtain ⟨e, he, -⟩ := h.existsUnique_iso
  exact ⟨_, e, he.2⟩

/-- The cone point of the right cone on the point is the vertex `1` of the interval. -/
theorem simplicialJoinInr_simplicialJoinStdIso :
    simplicialJoinInr Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ _) := by
  rw [simplicialJoinStdIso_inr]
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i
  rfl

/-- The vertex `1` is a right cone point of the interval. -/
theorem isRightConePoint_const_one :
    IsRightConePoint (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  ⟨_, simplicialJoinStdIso 0 0, simplicialJoinInr_simplicialJoinStdIso⟩

/-! ### The base of a right cone -/

/-- A monomorphism that sends `v` to `w` detects the simplices that avoid these vertices. -/
theorem app_mem_puncture_iff {X Y : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ X}
    {w : (Δ[0] : SSet.{u}) ⟶ Y} (g : X ⟶ Y) [Mono g] (hg : v ≫ g = w) {n : ℕ} (x : X _⦋n⦌) :
    g.app _ x ∈ (puncture w).obj (op ⦋n⦌) ↔ x ∈ (puncture v).obj (op ⦋n⦌) := by
  rw [mem_puncture_iff, mem_puncture_iff]
  refine forall_congr' fun i ↦ not_congr ?_
  rw [← hg, yonedaEquiv_comp, ← NatTrans.naturality_apply]
  exact ((mono_iff_injective (g.app (op ⦋0⦌))).1 inferInstance).eq_iff

/-- The base of a right cone consists of the simplices that avoid the cone point. -/
theorem mem_puncture_simplicialJoinInr_iff (K : SSet.{u}) {n : ℕ}
    (x : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋n⦌) :
    x ∈ (puncture (simplicialJoinInr K (Δ[0] : SSet.{u}))).obj (op ⦋n⦌) ↔
      ∃ y : K _⦋n⦌, (simplicialJoinInl K (Δ[0] : SSet.{u})).app _ y = x := by
  let D := joinFamily K (Δ[0] : SSet.{u})
  let i := (concreteJoinIso K (Δ[0] : SSet.{u})).symm
  have hi : concreteJoinInr ≫ i.hom = simplicialJoinInr K Δ[0] := concreteJoinInr_comp_inv
  have hi' : concreteJoinInl ≫ i.hom = simplicialJoinInl K Δ[0] := concreteJoinInl_comp_inv
  constructor
  · intro hx
    have e : i.hom.app _ (i.inv.app _ x) = x := by
      rw [← NatTrans.comp_app_apply, i.inv_hom_id]
      rfl
    rw [← e, app_mem_puncture_iff i.hom hi, mem_puncture_iff] at hx
    obtain ⟨y, hy⟩ := exists_eq_comp_concreteJoinInl (yonedaEquiv.symm (i.inv.app _ x)) fun j ↦ by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (coordinate_eq_one_iff (projection_eq_const_one_iff K) _ j).not.2 (hx j)
    refine ⟨yonedaEquiv y, ?_⟩
    rw [← hi', NatTrans.comp_app_apply, ← yonedaEquiv_comp, ← hy, Equiv.apply_symm_apply, e]
  · rintro ⟨y, rfl⟩
    rw [← hi', NatTrans.comp_app_apply, app_mem_puncture_iff i.hom hi, mem_puncture_iff]
    intro j h
    rw [← coordinate_eq_one_iff (projection_eq_const_one_iff K)] at h
    exact absurd j.isLt (not_lt.2 ((projection_eq_one_iff (D := D) _ j).1 h))

private local instance mono_inl (K : SSet.{u}) : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) :=
  mono_rightConeInclusion K

/-- A monomorphism of right cones that preserves the cone points is induced by a monomorphism of the
bases. -/
theorem exists_base_mono {K K' : SSet.{u}}
    (g : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialJoin K' Δ[0]) [Mono g]
    (hg : simplicialJoinInr K Δ[0] ≫ g = simplicialJoinInr K' Δ[0]) :
    ∃ i : K ⟶ K', Mono i ∧
      simplicialJoinBifunctor.map (Prod.mkHom i (𝟙 (Δ[0] : SSet.{u}))) = g := by
  have hr : Subcomplex.range (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ g) ≤
      Subcomplex.range (simplicialJoinInl K' (Δ[0] : SSet.{u})) := by
    rintro ⟨⟨n⟩⟩ _ ⟨y, rfl⟩
    refine (mem_puncture_simplicialJoinInr_iff K' _).1 ?_
    rw [NatTrans.comp_app_apply]
    exact (app_mem_puncture_iff g hg _).2 ((mem_puncture_simplicialJoinInr_iff K _).2 ⟨y, rfl⟩)
  let i : K ⟶ K' := Subcomplex.toRange _ ≫ Subcomplex.homOfLE hr ≫
    inv (Subcomplex.toRange (simplicialJoinInl K' (Δ[0] : SSet.{u})))
  have hi : i ≫ simplicialJoinInl K' Δ[0] = simplicialJoinInl K Δ[0] ≫ g := by
    have : inv (Subcomplex.toRange (simplicialJoinInl K' (Δ[0] : SSet.{u}))) ≫
        simplicialJoinInl K' Δ[0] =
          (Subcomplex.range (simplicialJoinInl K' (Δ[0] : SSet.{u}))).ι := by
      rw [IsIso.inv_comp_eq]
      rfl
    rw [Category.assoc, Category.assoc, this]
    rfl
  exact ⟨i, mono_of_mono_fac hi, (isRightConePoint_simplicialJoinInr K').hom_ext
    ((simplicialJoinInl_naturality _ _).trans hi)
    ((simplicialJoinInr_naturality _ _).trans (Category.id_comp _)) hg⟩

/-- An isomorphism of right cones that preserves the cone points is induced by an isomorphism of
the bases. -/
theorem exists_base_iso {K K' : SSet.{u}}
    (g : simplicialJoin K (Δ[0] : SSet.{u}) ≅ simplicialJoin K' Δ[0])
    (hg : simplicialJoinInr K Δ[0] ≫ g.hom = simplicialJoinInr K' Δ[0]) :
    ∃ i : K ≅ K', simplicialJoinBifunctor.map (Prod.mkHom i.hom (𝟙 (Δ[0] : SSet.{u}))) = g.hom := by
  obtain ⟨i, -, hi⟩ := exists_base_mono g.hom hg
  obtain ⟨j, -, hj⟩ := exists_base_mono g.inv (by rw [← hg]; simp)
  have hi' : i ≫ simplicialJoinInl K' Δ[0] = simplicialJoinInl K Δ[0] ≫ g.hom := by
    rw [← hi]
    exact (simplicialJoinInl_naturality _ _).symm
  have hj' : j ≫ simplicialJoinInl K Δ[0] = simplicialJoinInl K' Δ[0] ≫ g.inv := by
    rw [← hj]
    exact (simplicialJoinInl_naturality _ _).symm
  refine ⟨⟨i, j, ?_, ?_⟩, hi⟩
  · rw [← cancel_mono (simplicialJoinInl K (Δ[0] : SSet.{u})), Category.assoc, hj',
      ← Category.assoc, hi']
    simp
  · rw [← cancel_mono (simplicialJoinInl K' (Δ[0] : SSet.{u})), Category.assoc, hi',
      ← Category.assoc, hj']
    simp

end

end HigherAlgebra.SimplicialSet
