module

public import HigherAlgebra.Quasicategories.TransformationComponents
public import HigherAlgebra.Stable.TruncationPair
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter6.RTopPullbacks.LocalizationReduction

/-!
# Truncations commute

Let `(A, B)` and `(A', B')` be truncation pairs on a stable quasicategory `C` such that one of the
classes `B` and `B'` contains the other. Let `R` be a right adjoint of the inclusion of the full
subcategory on `A`, and `L` a left adjoint of the inclusion of the full subcategory on `B'`. For a
t-structure these are the functors `τ≥n` and `τ≤m`. We show that `L` preserves `A`, that `R`
preserves `B'`, and that the exchange map from `R` followed by `L` to `L` followed by `R` is an
isomorphism.

The main step is `bijective_comp_of_square`, a statement about one object `x`. If `B ≤ B'`, choose a
fiber sequence `c ⟶ x ⟶ y₀` with `c` in `A'` and `y₀` in `B'`, and a fiber sequence `v ⟶ y₀ ⟶ b`
with `v` in `A` and `b` in `B`. Let `a₀` be the pullback of `x` and `v` over `y₀`. The map `a₀ ⟶ v`
has the same fiber `c` as `x ⟶ y₀`, and `a₀ ⟶ x` has the same cofiber `b` as `v ⟶ y₀`. So `a₀ ⟶ x`
is the truncation of `x` to `A`, and `a₀ ⟶ v` is the truncation of `a₀` to `B'`. Hence `v` is both
iterated truncations of `x`. If `B' ≤ B`, both are zero. The statement about functors follows,
because a natural transformation is an isomorphism if its components are.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty_mk)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

section Pasting

variable {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
  {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}

/-- Let `a ⟶ c` be a side of a pullback square. The opposite side `x ⟶ b` has the same cofiber. -/
theorem HasFiberSequence.exists_of_isPullbackSquare_right {e : C _⦋0⦌} {k : Edge c e}
    (h : HasFiberSequence ac k) (hσ : IsPullbackSquare σ) (hs : IsSquareWithSides σ xa xb ac bc) :
    ∃ l : Edge b e, HasFiberSequence xb l := by
  obtain ⟨τ, z, p, q, hτ, ht⟩ := h
  obtain ⟨l, hl⟩ : ∃ l : Edge b e, homMk l = homMk bc ≫ homMk k :=
    exists_edge_of_homotopyCategory_hom (homMk bc ≫ homMk k)
  obtain ⟨ρ, p', hρ, hr⟩ := ((isPullbackSquare_swap σ).2 hσ).exists_paste hτ.2 hs.swap ht hl.symm
  refine ⟨l, ρ, z, p', q, ⟨?_, hρ⟩, hr⟩
  rw [hr.corners.2.2.1, ← ht.corners.2.2.1]
  exact hτ.1

/-- Let `b ⟶ c` be a side of a pullback square. The opposite side `x ⟶ a` has an isomorphic
fiber. -/
theorem HasFiberSequence.exists_of_isPullbackSquare_left (hC : IsStable C) {k : C _⦋0⦌}
    {i : Edge k b} (h : HasFiberSequence i bc) (hσ : IsPullbackSquare σ)
    (hs : IsSquareWithSides σ xa xb ac bc) :
    ∃ (k' : C _⦋0⦌) (j : Edge k' x), HasFiberSequence j xa ∧ Nonempty (mk k ≅ mk k') := by
  obtain ⟨k', j, hj⟩ := hC.exists_hasFiberSequence_left xa
  refine ⟨k', j, hj, ?_⟩
  obtain ⟨τ, z, p, q, hτ, ht⟩ := hj
  obtain ⟨τ', z', p', q', hτ', ht'⟩ := h
  obtain ⟨r, hr⟩ : ∃ r : Edge z c, homMk r = homMk q ≫ homMk ac :=
    exists_edge_of_homotopyCategory_hom (homMk q ≫ homMk ac)
  obtain ⟨ρ, l, hρ, hl⟩ := ((isPullbackSquare_swap τ).2 hτ.2).exists_paste hσ ht.swap hs hr.symm
  refine nonempty_iso_of_isFiberSequence hτ' ⟨?_, (isPullbackSquare_swap ρ).2 hρ⟩ ht' hl.swap
    (Iso.refl _) (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  rw [hl.swap.corners.2.2.1, ← ht.corners.2.2.1]
  exact hτ.1

end Pasting

/-- A morphism into the second object is an isomorphism if both objects represent the same maps. -/
theorem isIso_of_bijective_comp {D : Type*} [Category* D] {S : ObjectProperty D}
    {U V Y : D} (hU : S U) (hV : S V) {w : U ⟶ Y} {v : V ⟶ Y}
    (hw : ∀ Z, S Z → Function.Bijective fun φ : Z ⟶ U ↦ φ ≫ w)
    (hv : ∀ Z, S Z → Function.Bijective fun φ : Z ⟶ V ↦ φ ≫ v) {k : U ⟶ V} (h : k ≫ v = w) :
    IsIso k := by
  obtain ⟨l, hl⟩ := (hw V hV).2 v
  dsimp only at hl
  refine ⟨l, (hw U hU).1 ?_, (hv V hV).1 ?_⟩
  · simp only [Category.assoc, hl, h, Category.id_comp]
  · simp only [Category.assoc, hl, h, Category.id_comp]

private theorem exists_iso_of_bijective_comp {D : Type*} [Category* D] {S : ObjectProperty D}
    {U V Y : D} (hU : S U) (hV : S V) {w : U ⟶ Y} {v : V ⟶ Y}
    (hw : ∀ Z, S Z → Function.Bijective fun φ : Z ⟶ U ↦ φ ≫ w)
    (hv : ∀ Z, S Z → Function.Bijective fun φ : Z ⟶ V ↦ φ ≫ v) : ∃ k : U ≅ V, k.hom ≫ v = w := by
  obtain ⟨k, hk⟩ := (hv U hU).2 w
  have := isIso_of_bijective_comp hU hV hw hv hk
  exact ⟨asIso k, hk⟩

/-- Two objects that represent the same maps out of `X` are isomorphic under `X`. -/
theorem exists_iso_of_comp_bijective {D : Type*} [Category* D] {S : ObjectProperty D}
    {U V X : D} (hU : S U) (hV : S V) {w : X ⟶ U} {v : X ⟶ V}
    (hw : ∀ Z, S Z → Function.Bijective fun φ : U ⟶ Z ↦ w ≫ φ)
    (hv : ∀ Z, S Z → Function.Bijective fun φ : V ⟶ Z ↦ v ≫ φ) : ∃ k : U ≅ V, w ≫ k.hom = v := by
  obtain ⟨k, hk⟩ := (hw V hV).2 v
  obtain ⟨l, hl⟩ := (hv U hU).2 w
  dsimp only at hk hl
  refine ⟨⟨k, l, (hw U hU).1 ?_, (hv V hV).1 ?_⟩, hk⟩
  · simp only [reassoc_of% hk, hl, Category.comp_id]
  · simp only [reassoc_of% hl, hk, Category.comp_id]

private theorem isIso_of_eqToHom_comp {D : Type*} [Category* D] {X Y Z : D} (h : X = Y)
    (k : Y ⟶ Z) (hk : IsIso (eqToHom h ≫ k)) : IsIso k := by
  subst h
  simpa using hk

namespace IsTruncationPair

variable {A B A' B' : ObjectProperty C.HomotopyCategory}

/-- The first class of a truncation pair is closed under extensions. -/
theorem left_of_hasFiberSequence (hC : IsStable C) (h : IsTruncationPair A B) {a x b : C _⦋0⦌}
    {f : Edge a x} {g : Edge x b} (hfg : HasFiberSequence f g) (ha : A (mk a)) (hb : A (mk b)) :
    A (mk x) := by
  have : C.op.Quasicategory := quasicategory_op
  exact (oppositeObjectProperty_mk _ _).1 ((h.opposite hC).right_of_hasFiberSequence
    (isStable_op_iff.2 hC) (hfg.op hC) ((oppositeObjectProperty_mk _ _).2 hb)
    ((oppositeObjectProperty_mk _ _).2 ha))

/-- Let `B` and `B'` be the second classes of two truncation pairs, and suppose that one of them
contains the other. If `q : x ⟶ y` is universal among the maps from `x` to `B'` and `x` is in the
first class `A` of the pair of `B`, then `y` is in `A`. -/
theorem left_of_bijective_comp (hC : IsStable C) (h : IsTruncationPair A B)
    (hB : B ≤ B' ∨ B' ≤ B) {x y : C _⦋0⦌} {q : mk x ⟶ mk y} (hy : B' (mk y))
    (hq : ∀ t, B' t → Function.Bijective fun φ : mk y ⟶ t ↦ q ≫ φ) (hx : A (mk x)) :
    A (mk y) := by
  refine (h.left_iff hC).2 fun b hb ↦ ?_
  obtain hB | hB := hB
  · have := h.subsingleton_hom hx hb
    exact (hq _ (hB _ hb)).1.subsingleton
  · have := h.subsingleton_hom hx (hB _ hy)
    have hz := hC.isZero_of_subsingleton (hq _ hy).1.subsingleton
    exact ⟨hom_ext_of_isZero_left hz⟩

/-- Let `B` and `B'` be the second classes of two truncation pairs, and suppose that one of them
contains the other. If `p : a ⟶ x` is universal among the maps from the first class `A` of the pair
of `B` to `x`, and `x` is in `B'`, then `a` is in `B'`. -/
theorem right_of_bijective_comp (hC : IsStable C) (h : IsTruncationPair A B)
    (h' : IsTruncationPair A' B') (hB : B ≤ B' ∨ B' ≤ B) {a x : C _⦋0⦌} {p : mk a ⟶ mk x}
    (ha : A (mk a)) (hp : ∀ t, A t → Function.Bijective fun φ : t ⟶ mk a ↦ φ ≫ p)
    (hx : B' (mk x)) : B' (mk a) := by
  refine (h'.right_iff hC).2 fun t ht ↦ ?_
  obtain hB | hB := hB
  · have := h'.subsingleton_hom ht hx
    have hA : A (mk t) := (h.left_iff hC).2 fun b hb ↦ h'.subsingleton_hom ht (hB _ hb)
    exact (hp _ hA).1.subsingleton
  · have := h.subsingleton_hom ha (hB _ hx)
    have hz := hC.isZero_of_subsingleton (hp _ ha).1.subsingleton
    exact ⟨hom_ext_of_isZero_right hz⟩

/-- **Truncations commute.** Let `B` and `B'` be the second classes of the truncation pairs `(A, B)`
and `(A', B')`, and suppose that one of them contains the other. Consider a commutative square
```
a ⟶ u
|    |
x ⟶ y
```
in the homotopy category. Suppose that `a ⟶ x` is universal among the maps from `A` to `x`, and that
`a ⟶ u` and `x ⟶ y` are universal among the maps to `B'`. Then `u ⟶ y` is universal among the maps
from `A` to `y`. -/
theorem bijective_comp_of_square (hC : IsStable C) (h : IsTruncationPair A B)
    (h' : IsTruncationPair A' B') (hB : B ≤ B' ∨ B' ≤ B) {a x y u : C _⦋0⦌}
    {p : mk a ⟶ mk x} {q : mk x ⟶ mk y} {r : mk a ⟶ mk u} {w : mk u ⟶ mk y}
    (hw : r ≫ w = p ≫ q) (ha : A (mk a))
    (hp : ∀ t, A t → Function.Bijective fun φ : t ⟶ mk a ↦ φ ≫ p) (hy : B' (mk y))
    (hq : ∀ t, B' t → Function.Bijective fun φ : mk y ⟶ t ↦ q ≫ φ) (hu : B' (mk u))
    (hr : ∀ t, B' t → Function.Bijective fun φ : mk u ⟶ t ↦ r ≫ φ) :
    ∀ t, A t → Function.Bijective fun φ : t ⟶ mk u ↦ φ ≫ w := by
  obtain hB | hB := hB
  · obtain ⟨c, y₀, f, g, hfg, hc, hy₀⟩ := h'.exists_hasFiberSequence x
    obtain ⟨v, b, k, l, hkl, hv, hb⟩ := h.exists_hasFiberSequence y₀
    -- The pullback of `v ⟶ y₀ ⟵ x` is another model of `a`.
    obtain ⟨a₀, xv, xx, σ, hσ, hs⟩ := hC.exists_isPullbackSquare k g
    obtain ⟨m, hm⟩ := hkl.exists_of_isPullbackSquare_right hσ hs
    obtain ⟨c', j, hj, ⟨i⟩⟩ := hfg.exists_of_isPullbackSquare_left hC hσ hs
    have hc' := h'.isClosedUnderIsomorphisms_left.of_iso i hc
    have hv' : B' (mk v) := h'.right_of_hasFiberSequence_left hC hkl hy₀ (hB _ hb)
    have hA {t : C _⦋0⦌} (ht : A' (mk t)) : A (mk t) :=
      (h.left_iff hC).2 fun b hb ↦ h'.subsingleton_hom ht (hB _ hb)
    have ha₀ : A (mk a₀) := h.left_of_hasFiberSequence hC hj (hA hc') hv
    obtain ⟨α, hα⟩ := exists_iso_of_bijective_comp ha ha₀ hp
      fun t ht ↦ h.bijective_comp_homMk hC hm ha₀ hb (w := SSet.HomotopyCategory.objEquiv t) ht
    obtain ⟨ψ, hψ⟩ := exists_iso_of_comp_bijective hy₀ hy
      (fun t ht ↦
        h'.bijective_homMk_comp hC hfg hc hy₀ (w := SSet.HomotopyCategory.objEquiv t) ht) hq
    obtain ⟨ν, hν⟩ := exists_iso_of_comp_bijective hu hv' hr (v := α.hom ≫ homMk xv) fun t ht ↦
      (congrArg Function.Bijective (funext fun _ ↦ Category.assoc _ _ _)).mpr
        (α.homFromEquiv.symm.bijective.comp
          (h'.bijective_homMk_comp hC hj hc' hv' (w := SSet.HomotopyCategory.objEquiv t) ht))
    have key : w = ν.hom ≫ homMk k ≫ ψ.hom := by
      refine (hr _ hy).1 ?_
      dsimp only
      rw [hw, reassoc_of% hν, ← hα, ← hψ, Category.assoc, reassoc_of% hs.homMk_comp_eq]
    intro t ht
    refine (congrArg Function.Bijective (funext fun φ ↦ ?_)).mpr ((ψ.homToEquiv.bijective.comp
      (h.bijective_comp_homMk hC hkl hv hb (w := SSet.HomotopyCategory.objEquiv t) ht)).comp
        ν.homToEquiv.bijective)
    rw [key, ← Category.assoc, ← Category.assoc]
    rfl
  · intro t ht
    have hu' := h.left_of_bijective_comp hC (.inr hB) hu hr ha
    have hz := hC.isZero_of_subsingleton (h.subsingleton_hom hu' (hB _ hu))
    have h₁ := h.subsingleton_hom (x := SSet.HomotopyCategory.objEquiv t) ht (hB _ hu)
    have h₂ := h.subsingleton_hom (x := SSet.HomotopyCategory.objEquiv t) ht (hB _ hy)
    obtain ⟨e⟩ := nonempty_edge_of_isZero_right hz (SSet.HomotopyCategory.objEquiv t)
    exact ⟨fun _ _ _ ↦ h₁.elim _ _, fun _ ↦ ⟨homMk e, h₂.elim _ _⟩⟩

section Functors

variable {L : C ⟶ (fullSubcategory C B' : SSet.{u})} {R : C ⟶ (fullSubcategory C A : SSet.{u})}
  {i : (fullSubcategory C (A ⊓ B') : SSet.{u}) ⟶ (fullSubcategory C B' : SSet.{u})}

private theorem bijective_unit_comp {η : AdjunctionUnitTransformation L (fullSubcategory C B').ι}
    (hη : η.IsUnit) (x : C _⦋0⦌) (t : C.HomotopyCategory) (ht : B' t) :
    Function.Bijective fun φ : mk (L.app (op ⦋0⦌) x).val ⟶ t ↦
      (natTransComponent (natTransHom η) x : mk x ⟶ mk (L.app (op ⦋0⦌) x).val) ≫ φ :=
  bijective_natTransComponent_unit_comp hη (isFullyFaithful_fullSubcategory_ι B') x
    ⟨SSet.HomotopyCategory.objEquiv t, (mem_fullSubcategory_obj_zero B' _).2 ht⟩

private theorem bijective_comp_counit {η : AdjunctionUnitTransformation (fullSubcategory C A).ι R}
    (hη : η.IsUnit) (x : C _⦋0⦌) (t : C.HomotopyCategory) (ht : A t) :
    Function.Bijective fun φ : t ⟶ mk (R.app (op ⦋0⦌) x).val ↦
      φ ≫ (natTransComponent hη.counit x : mk (R.app (op ⦋0⦌) x).val ⟶ mk x) :=
  bijective_comp_natTransComponent_counit hη (isFullyFaithful_fullSubcategory_ι A)
    ⟨SSet.HomotopyCategory.objEquiv t, (mem_fullSubcategory_obj_zero A _).2 ht⟩ x

/-- A left adjoint of the inclusion of the full subcategory on `B'` sends the objects of `A` to
objects of `A`. -/
theorem left_app_leftAdjoint (hC : IsStable C) (h : IsTruncationPair A B)
    (hB : B ≤ B' ∨ B' ≤ B) (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B').ι)
    {x : C _⦋0⦌} (hx : A (mk x)) : A (mk (L.app (op ⦋0⦌) x).val) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  exact h.left_of_bijective_comp hC hB ((mem_fullSubcategory_obj_zero B' _).1 (L.app _ _).2)
    (bijective_unit_comp hη x) hx

/-- A right adjoint of the inclusion of the full subcategory on `A` sends the objects of `B'` to
objects of `B'`. -/
theorem right_app_rightAdjoint (hC : IsStable C) (h : IsTruncationPair A B)
    (h' : IsTruncationPair A' B') (hB : B ≤ B' ∨ B' ≤ B)
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C A).ι R) {x : C _⦋0⦌} (hx : B' (mk x)) :
    B' (mk (R.app (op ⦋0⦌) x).val) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hR
  exact h.right_of_bijective_comp hC h' hB ((mem_fullSubcategory_obj_zero A _).1 (R.app _ _).2)
    (bijective_comp_counit hη x) hx

/-- Let `L` be a left adjoint of the inclusion of the full subcategory on `B'`. There is exactly one
functor from the full subcategory on `A` to the full subcategory on `A ⊓ B'` that agrees with `L`
after the inclusions. -/
theorem existsUnique_restrict_leftAdjoint (hC : IsStable C) (h : IsTruncationPair A B)
    (hB : B ≤ B' ∨ B' ≤ B) (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B').ι)
    (hi : i ≫ (fullSubcategory C B').ι = (fullSubcategory C (A ⊓ B')).ι) :
    ∃! L' : (fullSubcategory C A : SSet.{u}) ⟶ (fullSubcategory C (A ⊓ B') : SSet.{u}),
      L' ≫ i = (fullSubcategory C A).ι ≫ L := by
  have : Mono i := mono_of_mono_fac hi
  have hr : SSet.Subcomplex.range ((fullSubcategory C A).ι ≫ L ≫ (fullSubcategory C B').ι) ≤
      fullSubcategory C (A ⊓ B') :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦
      ⟨h.left_app_leftAdjoint hC hB hL ((mem_fullSubcategory_obj_zero A _).1 x.2),
        (mem_fullSubcategory_obj_zero B' _).1 (L.app _ _).2⟩
  refine ⟨SSet.Subcomplex.lift _ hr, ?_, fun L' hL' ↦ ?_⟩
  · dsimp only
    rw [← cancel_mono (fullSubcategory C B').ι, Category.assoc, hi, SSet.Subcomplex.lift_ι,
      Category.assoc]
  · rw [← cancel_mono i, hL', ← cancel_mono (fullSubcategory C B').ι, Category.assoc,
      Category.assoc, hi, SSet.Subcomplex.lift_ι]

/-- The inclusion of a full subcategory in a larger one is fully faithful. -/
private theorem isFullyFaithful_of_comp_ι {V W : ObjectProperty C.HomotopyCategory}
    {k : (fullSubcategory C V : SSet.{u}) ⟶ (fullSubcategory C W : SSet.{u})}
    (hk : k ≫ (fullSubcategory C W).ι = (fullSubcategory C V).ι) :
    SimplicialMap.IsFullyFaithful k :=
  isFullyFaithful_restrict_fullSubcategories
    (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
      (SSet.categoricalEquivalences.id_mem C))
    (hk.trans (Category.comp_id _).symm)

/-- Let `R` be a right adjoint of the inclusion of the full subcategory on `A`. It restricts to a
functor from the full subcategory on `B'` to the full subcategory on `A ⊓ B'`, and the restriction
is a right adjoint of the inclusion `i`. -/
theorem exists_restrict_rightAdjoint (hC : IsStable C) (h : IsTruncationPair A B)
    (h' : IsTruncationPair A' B') (hB : B ≤ B' ∨ B' ≤ B)
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C A).ι R)
    (hi : i ≫ (fullSubcategory C B').ι = (fullSubcategory C (A ⊓ B')).ι)
    {j : (fullSubcategory C (A ⊓ B') : SSet.{u}) ⟶ (fullSubcategory C A : SSet.{u})}
    (hj : j ≫ (fullSubcategory C A).ι = (fullSubcategory C (A ⊓ B')).ι) :
    ∃ R' : (fullSubcategory C B' : SSet.{u}) ⟶ (fullSubcategory C (A ⊓ B') : SSet.{u}),
      R' ≫ j = (fullSubcategory C B').ι ≫ R ∧ IsQuasicategoryLeftAdjoint i R' := by
  have hr : SSet.Subcomplex.range ((fullSubcategory C B').ι ≫ R ≫ (fullSubcategory C A).ι) ≤
      fullSubcategory C (A ⊓ B') :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦
      ⟨(mem_fullSubcategory_obj_zero A _).1 (R.app _ _).2,
        h.right_app_rightAdjoint hC h' hB hR ((mem_fullSubcategory_obj_zero B' _).1 x.2)⟩
  have hR' : SSet.Subcomplex.lift _ hr ≫ j = (fullSubcategory C B').ι ≫ R := by
    rw [← cancel_mono (fullSubcategory C A).ι, Category.assoc, hj, SSet.Subcomplex.lift_ι,
      Category.assoc]
  refine ⟨SSet.Subcomplex.lift _ hr, hR',
    isQuasicategoryLeftAdjoint_of_fullyFaithful (isFullyFaithful_of_comp_ι hj)
      (isFullyFaithful_fullSubcategory_ι B') hR ?_ ?_⟩
  · rw [hj, hi]
    exact AreHomotopic.refl _
  · rw [hR']
    exact AreHomotopic.refl _

/-- **The exchange isomorphism of two truncations.** Let `L` be a left adjoint of the inclusion of
the full subcategory on `B'`, and `R` a right adjoint of the inclusion of the full subcategory on
`A`. Let `L'` be a restriction of `L` to the full subcategories on `A` and `A ⊓ B'`, and let `R'` be
a right adjoint of the inclusion `i`. There is exactly one morphism `R ≫ L' ⟶ L ≫ R'` whose
composite with the counit of `R'` is the value of `L` on the counit of `R`. It is an isomorphism. -/
theorem exists_exchangeIso (hC : IsStable C) (h : IsTruncationPair A B)
    (h' : IsTruncationPair A' B') (hB : B ≤ B' ∨ B' ≤ B)
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B').ι)
    (hi : i ≫ (fullSubcategory C B').ι = (fullSubcategory C (A ⊓ B')).ι)
    {L' : (fullSubcategory C A : SSet.{u}) ⟶ (fullSubcategory C (A ⊓ B') : SSet.{u})}
    (hL' : L' ≫ i = (fullSubcategory C A).ι ≫ L)
    {R' : (fullSubcategory C B' : SSet.{u}) ⟶ (fullSubcategory C (A ⊓ B') : SSet.{u})}
    {η : AdjunctionUnitTransformation (fullSubcategory C A).ι R} (hη : η.IsUnit)
    {η' : AdjunctionUnitTransformation i R'} (hη' : η'.IsUnit) :
    ∃ θ : functorHomotopyObj (R ≫ L') ≅ functorHomotopyObj (L ≫ R'),
      ∀ θ' : functorHomotopyObj (R ≫ L') ⟶ functorHomotopyObj (L ≫ R'),
        natTransWhiskerRight i rfl (Category.assoc L R' i) θ' ≫
            natTransWhiskerLeft L rfl (Category.comp_id L) hη'.counit =
          natTransWhiskerRight L (show (R ≫ (fullSubcategory C A).ι) ≫ L = (R ≫ L') ≫ i by
              rw [Category.assoc, Category.assoc, hL'])
            (Category.id_comp L) hη.counit ↔ θ' = θ.hom := by
  obtain ⟨ηL, hηL⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  have hb := bijective_natTransWhiskerRight_comp_counit hη' (R ≫ L') L
  obtain ⟨θ, hθ⟩ := hb.2 (natTransWhiskerRight L (show (R ≫ (fullSubcategory C A).ι) ≫ L =
    (R ≫ L') ≫ i by rw [Category.assoc, Category.assoc, hL']) (Category.id_comp L) hη.counit)
  suffices IsIso θ from
    ⟨asIso θ, fun θ' ↦ ⟨fun e ↦ hb.1 (e.trans hθ.symm), fun e ↦ by rw [e]; exact hθ⟩⟩
  refine (isIso_iff_isIso_natTransComponent θ).2 fun x ↦ ?_
  have hff := isFullyFaithful_of_comp_ι hi
  obtain ⟨hF⟩ := hff.ordinary
  obtain ⟨hG⟩ := (isFullyFaithful_fullSubcategory_ι B').ordinary
  let F := mapHomotopyCategory i
  let G := mapHomotopyCategory (fullSubcategory C B').ι
  let a := R.app (op ⦋0⦌) x
  let l : mk (L.app (op ⦋0⦌) a.val) ⟶ mk (L.app (op ⦋0⦌) x) :=
    (mapHomotopyCategory L).map (natTransComponent hη.counit x)
  have hL₀ : i.app (op ⦋0⦌) (L'.app (op ⦋0⦌) a) = L.app (op ⦋0⦌) a.val :=
    ConcreteCategory.congr_hom (congr_app hL' (op ⦋0⦌)) a
  have key : F.map (natTransComponent θ x) ≫ natTransComponent hη'.counit (L.app (op ⦋0⦌) x) =
      eqToHom (congrArg mk hL₀) ≫ l := by
    refine (congrArg₂ (· ≫ ·) (natTransComponent_whiskerRight i θ x)
      (natTransComponent_whiskerLeft L hη'.counit x)).symm.trans
        ((natTransComponent_comp _ _ x).symm.trans ((congrArg (natTransComponent · x) hθ).trans ?_))
    exact (natTransComponent_whiskerRight_eq L _ _ hη.counit x).trans
      (congrArg (_ ≫ ·) (Category.comp_id _))
  have hl : ∀ t, A t → Function.Bijective fun φ : t ⟶ mk (L.app (op ⦋0⦌) a.val).val ↦
      φ ≫ G.map l := by
    refine h.bijective_comp_of_square hC h' hB (natTransComponent_unit_naturality ηL
      (natTransComponent hη.counit x)).symm ((mem_fullSubcategory_obj_zero A _).1 a.2)
      (bijective_comp_counit hη x) ((mem_fullSubcategory_obj_zero B' _).1 (L.app _ _).2)
      (bijective_unit_comp hηL x) ((mem_fullSubcategory_obj_zero B' _).1 (L.app _ _).2)
      (bijective_unit_comp hηL a.val)
  have hl' (z : (fullSubcategory C (A ⊓ B') : SSet.{u}) _⦋0⦌) :
      Function.Bijective fun φ : F.obj (mk z) ⟶ mk (L.app (op ⦋0⦌) a.val) ↦ φ ≫ l := by
    refine (Function.Bijective.of_comp_iff' hG.homEquiv.bijective _).1 ?_
    refine (congrArg Function.Bijective (funext fun φ ↦ G.map_comp φ l)).mpr
      ((hl _ ?_).comp hG.homEquiv.bijective)
    have hz : mk (i.app (op ⦋0⦌) z).val = mk z.val := congrArg (fun k ↦ mk (k.app (op ⦋0⦌) z)) hi
    exact (congrArg A hz).mpr ((mem_fullSubcategory_obj_zero _ _).1 z.2).1
  -- So the map between their sources is an isomorphism.
  have := isIso_of_bijective_comp (S := fun Z ↦ ∃ z, F.obj (mk z) = Z) ⟨_, congrArg mk hL₀⟩ ⟨_, rfl⟩
    (w := l) (k := eqToHom (congrArg mk hL₀.symm) ≫ F.map (natTransComponent θ x))
    (by rintro _ ⟨z, rfl⟩; exact hl' z) (by
      rintro _ ⟨z, rfl⟩
      exact bijective_comp_natTransComponent_counit hη' hff z (L.app (op ⦋0⦌) x))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans
      ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp l))))
  exact @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ hF _ _ _
    (isIso_of_eqToHom_comp _ _ this)

end Functors

end IsTruncationPair

end HigherAlgebra.Stable
