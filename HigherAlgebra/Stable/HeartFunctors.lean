module

public import HigherAlgebra.Stable.ShiftFunctors
public import HigherAlgebra.Stable.TruncationPair
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.TruncationExchange
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# Functors to the heart of a t-structure

Let `(A, A')` and `(B', B)` be truncation pairs on a stable quasicategory `C` such that one of the
second classes `A'` and `B` contains the other. A double truncation is the coreflection to `A`
followed by the reflection to `B`. It is a functor from `C` to the full subcategory on `A ⊓ B`. We
show that it exists, that it is unique up to homotopy, that the other order of the two truncations
gives a homotopic functor, and that it is homotopic to the identity on the full subcategory on
`A ⊓ B`.

For a t-structure with classes `P` and `Q`, the full subcategory on `P ⊓ Q` is the heart, and the
double truncation is the functor `π₀` from `C` to the heart. The functor `πₙ` is a shift by `-n`
followed by `π₀`. It vanishes on the objects in degrees `> n` and on the objects in degrees `< n`,
because the shift moves the degrees by `-n`, a truncation keeps the degrees of an object, and an
object that lies in both classes of a truncation pair is zero.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero)
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- A functor `π` to the full subcategory on `A ⊓ B` is a double truncation if it is a right adjoint
of the inclusion of the full subcategory on `A`, followed by a left adjoint of the inclusion of the
full subcategory on `B`. -/
@[expose] def IsDoubleTruncation (A B : ObjectProperty C.HomotopyCategory)
    (π : C ⟶ (fullSubcategory C (A ⊓ B) : SSet.{u})) : Prop :=
  ∃ (L : C ⟶ (fullSubcategory C B : SSet.{u})) (R : C ⟶ (fullSubcategory C A : SSet.{u})),
    IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι ∧
      IsQuasicategoryLeftAdjoint (fullSubcategory C A).ι R ∧
        π ≫ (fullSubcategory C (A ⊓ B)).ι =
          (R ≫ (fullSubcategory C A).ι) ≫ L ≫ (fullSubcategory C B).ι

/-- A functor `π` to the full subcategory on `P ⊓ Q` is an `n`th homotopy object functor if it is a
shift by `-n` followed by a double truncation. -/
@[expose] def IsHomotopyObjectFunctor (P Q : ObjectProperty C.HomotopyCategory) (n : ℤ)
    (π : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})) : Prop :=
  ∃ (σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})), IsSuspensionSection σ ∧ IsLoopSection τ ∧
      IsDoubleTruncation P Q π₀ ∧ π = shiftFunctor σ τ (-n) ≫ π₀

omit [C.Quasicategory] in
/-- The value of a functor to a full subcategory lies in the class. -/
private theorem prop_app {K : SSet.{u}} {V : ObjectProperty C.HomotopyCategory}
    (F : K ⟶ (fullSubcategory C V : SSet.{u})) (x : K _⦋0⦌) : V (mk (F.app (op ⦋0⦌) x).val) :=
  (mem_fullSubcategory_obj_zero V _).1 (F.app _ x).2

/-- Homotopic functors have isomorphic values. -/
private theorem nonempty_iso_app {K : SSet.{u}} [K.Quasicategory] {F G : K ⟶ C}
    (h : AreHomotopic F G) (x : K _⦋0⦌) :
    Nonempty (mk (F.app (op ⦋0⦌) x) ≅ mk (G.app (op ⦋0⦌) x)) :=
  h.nonempty_mapHomotopyCategory_iso.map fun e ↦ e.app (mk x)

private theorem areHomotopic_of_iso {K D : SSet.{u}} {F G : K ⟶ D}
    (e : functorHomotopyObj F ≅ functorHomotopyObj G) : AreHomotopic F G := by
  unfold AreHomotopic
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨e⟩

/-- Let `R` be a right adjoint of the inclusion of the full subcategory on `Q`. On the full
subcategory on a smaller class, `R` is homotopic to the identity. -/
theorem areHomotopic_ι_comp_rightAdjoint {P Q : ObjectProperty C.HomotopyCategory} (hPQ : P ≤ Q)
    {R : C ⟶ (fullSubcategory C Q : SSet.{u})}
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C Q).ι R) :
    AreHomotopic ((fullSubcategory C P).ι ≫ R ≫ (fullSubcategory C Q).ι)
      (fullSubcategory C P).ι := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hR
  obtain ⟨adj, h₁, -⟩ := exists_adjunction_natTransComponent hη
  obtain ⟨hι⟩ := (isFullyFaithful_fullSubcategory_ι Q).ordinary
  have := hι.full
  have := hι.faithful
  have : IsIso (natTransHom η) := (isIso_iff_isIso_natTransComponent _).2 fun x ↦ by
    rw [← h₁]
    exact (inferInstance : IsIso (adj.unit.app (mk x)))
  have h := ((areHomotopic_of_iso (asIso (natTransHom η))).symm.comp_right
    (fullSubcategory C Q).ι).comp_left (SSet.Subcomplex.homOfLE
      (show fullSubcategory C P ≤ fullSubcategory C Q from fun _ _ hs v ↦ hPQ _ (hs v)))
  rwa [Category.assoc, Category.id_comp, ← Category.assoc, SSet.Subcomplex.homOfLE_ι] at h

namespace IsTruncationPair

variable {A A' B B' : ObjectProperty C.HomotopyCategory}
  {L : C ⟶ (fullSubcategory C B : SSet.{u})} {R : C ⟶ (fullSubcategory C A : SSet.{u})}

/-- The coreflection to `A` followed by the reflection to `B` has values in `A ⊓ B`. -/
theorem range_rightAdjoint_comp_leftAdjoint_le (hC : IsStable C) (h : IsTruncationPair A A')
    (hB : A' ≤ B ∨ B ≤ A') (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι) :
    SSet.Subcomplex.range ((R ≫ (fullSubcategory C A).ι) ≫ L ≫ (fullSubcategory C B).ι) ≤
      fullSubcategory C (A ⊓ B) :=
  range_le_fullSubcategory_of_vertices _ _ fun x ↦
    ⟨h.left_app_leftAdjoint hC hB hL (prop_app R x), prop_app L _⟩

/-- The reflection to `B` followed by the coreflection to `A` has values in `A ⊓ B`. -/
theorem range_leftAdjoint_comp_rightAdjoint_le (hC : IsStable C) (h : IsTruncationPair A A')
    (h' : IsTruncationPair B' B) (hB : A' ≤ B ∨ B ≤ A')
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C A).ι R) :
    SSet.Subcomplex.range ((L ≫ (fullSubcategory C B).ι) ≫ R ≫ (fullSubcategory C A).ι) ≤
      fullSubcategory C (A ⊓ B) :=
  range_le_fullSubcategory_of_vertices _ _ fun x ↦
    ⟨prop_app R _, h.right_app_rightAdjoint hC h' hB hR (prop_app L x)⟩

/-- The two orders of the coreflection to `A` and the reflection to `B` give homotopic functors. -/
theorem areHomotopic_exchange (hC : IsStable C) (h : IsTruncationPair A A')
    (h' : IsTruncationPair B' B) (hB : A' ≤ B ∨ B ≤ A')
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι)
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C A).ι R) :
    AreHomotopic ((R ≫ (fullSubcategory C A).ι) ≫ L ≫ (fullSubcategory C B).ι)
      ((L ≫ (fullSubcategory C B).ι) ≫ R ≫ (fullSubcategory C A).ι) := by
  let i : (fullSubcategory C (A ⊓ B) : SSet.{u}) ⟶ (fullSubcategory C B : SSet.{u}) :=
    SSet.Subcomplex.homOfLE fun _ _ hs v ↦ (hs v).2
  let j : (fullSubcategory C (A ⊓ B) : SSet.{u}) ⟶ (fullSubcategory C A : SSet.{u}) :=
    SSet.Subcomplex.homOfLE fun _ _ hs v ↦ (hs v).1
  have hi : i ≫ (fullSubcategory C B).ι = (fullSubcategory C (A ⊓ B)).ι :=
    SSet.Subcomplex.homOfLE_ι _
  have hj : j ≫ (fullSubcategory C A).ι = (fullSubcategory C (A ⊓ B)).ι :=
    SSet.Subcomplex.homOfLE_ι _
  obtain ⟨L', hL', -⟩ := h.existsUnique_restrict_leftAdjoint hC hB hL hi
  obtain ⟨R', hR', hadj⟩ := h.exists_restrict_rightAdjoint hC h' hB hR hi hj
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hR
  obtain ⟨η', hη'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hadj
  obtain ⟨θ, -⟩ := exists_exchangeIso hC h h' hB hL hi hL' hη hη'
  have key := (areHomotopic_of_iso θ).comp_right (fullSubcategory C (A ⊓ B)).ι
  have h₁ : (R ≫ L') ≫ (fullSubcategory C (A ⊓ B)).ι =
      (R ≫ (fullSubcategory C A).ι) ≫ L ≫ (fullSubcategory C B).ι := by
    rw [← hi, Category.assoc, ← Category.assoc L', hL', Category.assoc, Category.assoc]
  have h₂ : (L ≫ R') ≫ (fullSubcategory C (A ⊓ B)).ι =
      (L ≫ (fullSubcategory C B).ι) ≫ R ≫ (fullSubcategory C A).ι := by
    rw [← hj, Category.assoc, ← Category.assoc R', hR', Category.assoc, Category.assoc]
  rwa [h₁, h₂] at key

/-- Double truncations exist. -/
theorem exists_isDoubleTruncation (hC : IsStable C) (h : IsTruncationPair A A')
    (h' : IsTruncationPair B' B) (hB : A' ≤ B ∨ B ≤ A') : ∃ π, IsDoubleTruncation A B π := by
  obtain ⟨L, hL⟩ := h'.isReflectiveSubcategory hC
  obtain ⟨R, hR⟩ := h.exists_isQuasicategoryLeftAdjoint_ι hC
  exact ⟨SSet.Subcomplex.lift _ (h.range_rightAdjoint_comp_leftAdjoint_le (R := R) hC hB hL),
    L, R, hL, hR, SSet.Subcomplex.lift_ι _ _⟩

/-- An object that lies in both classes of a truncation pair is zero. -/
theorem isZero_of_mem (hC : IsStable C) (h : IsTruncationPair A A') {x : C _⦋0⦌} (hx : A (mk x))
    (hx' : A' (mk x)) : IsZero C x :=
  hC.isZero_of_subsingleton (h.subsingleton_hom hx hx')

end IsTruncationPair

namespace IsDoubleTruncation

variable {A A' B B' : ObjectProperty C.HomotopyCategory}
  {π π' : C ⟶ (fullSubcategory C (A ⊓ B) : SSet.{u})}

/-- Double truncations are unique up to homotopy. -/
theorem areHomotopic (hπ : IsDoubleTruncation A B π) (hπ' : IsDoubleTruncation A B π') :
    AreHomotopic π π' := by
  obtain ⟨L, R, hL, hR, h⟩ := hπ
  obtain ⟨L', R', hL', hR', h'⟩ := hπ'
  apply PresheafToposCotensors.areHomotopic_of_comp_fullSubcategory_ι
  rw [h, h']
  exact (((hR.areHomotopic_rightAdjoint hR').comp_right _).comp_right _).trans
    (((hL.areHomotopic_leftAdjoint_of_universe hL').comp_right _).comp_left _)

/-- A double truncation is homotopic to the composite of the two truncations in the other order. -/
theorem areHomotopic_of_exchange (hC : IsStable C) (h : IsTruncationPair A A')
    (h' : IsTruncationPair B' B) (hB : A' ≤ B ∨ B ≤ A') (hπ : IsDoubleTruncation A B π)
    {L : C ⟶ (fullSubcategory C B : SSet.{u})} {R : C ⟶ (fullSubcategory C A : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι)
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C A).ι R)
    (hπ' : π' ≫ (fullSubcategory C (A ⊓ B)).ι =
      (L ≫ (fullSubcategory C B).ι) ≫ R ≫ (fullSubcategory C A).ι) : AreHomotopic π π' := by
  let ρ := SSet.Subcomplex.lift _ (h.range_rightAdjoint_comp_leftAdjoint_le (R := R) hC hB hL)
  have hρ : IsDoubleTruncation A B ρ := ⟨L, R, hL, hR, SSet.Subcomplex.lift_ι _ _⟩
  refine (hπ.areHomotopic hρ).trans ?_
  apply PresheafToposCotensors.areHomotopic_of_comp_fullSubcategory_ι
  rw [hπ', SSet.Subcomplex.lift_ι]
  exact h.areHomotopic_exchange hC h' hB hL hR

/-- On the full subcategory on `A ⊓ B` a double truncation is homotopic to the identity. -/
theorem areHomotopic_ι_comp (hπ : IsDoubleTruncation A B π) :
    AreHomotopic ((fullSubcategory C (A ⊓ B)).ι ≫ π)
      (𝟙 (fullSubcategory C (A ⊓ B) : SSet.{u})) := by
  obtain ⟨L, R, hL, hR, h⟩ := hπ
  apply PresheafToposCotensors.areHomotopic_of_comp_fullSubcategory_ι
  have key := (areHomotopic_ι_comp_rightAdjoint (P := A ⊓ B) inf_le_left hR).comp_right
    (L ≫ (fullSubcategory C B).ι)
  rw [Category.assoc] at key
  rw [Category.assoc, h, Category.id_comp]
  exact key.trans (areHomotopic_ι_comp_leftAdjoint inf_le_right hL)

/-- Let `(B', B)` be a truncation pair with `B' ≤ A`. A double truncation to `A` and `B` vanishes on
the objects of `B'`. -/
theorem isZero_of_left (hC : IsStable C) (h' : IsTruncationPair B' B) (hA : B' ≤ A)
    (hπ : IsDoubleTruncation A B π) {x : C _⦋0⦌} (hx : B' (mk x)) :
    IsZero C (π.app (op ⦋0⦌) x).val := by
  obtain ⟨L, R, hL, hR, h⟩ := hπ
  have := h'.isClosedUnderIsomorphisms_left
  obtain ⟨e⟩ := nonempty_iso_app (areHomotopic_ι_comp_rightAdjoint hA hR)
    ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hx⟩
  have hRx : B' (mk (R.app (op ⦋0⦌) x).val) := B'.prop_of_iso e.symm hx
  have key : (π.app (op ⦋0⦌) x).val = (L.app (op ⦋0⦌) (R.app (op ⦋0⦌) x).val).val :=
    congrArg (fun k ↦ k.app (op ⦋0⦌) x) h
  rw [key]
  exact h'.isZero_of_mem hC (h'.left_app_leftAdjoint hC (.inl le_rfl) hL hRx) (prop_app L _)

/-- Let `(A, A')` be a truncation pair with `A' ≤ B`. A double truncation to `A` and `B` vanishes on
the objects of `A'`. -/
theorem isZero_of_right (hC : IsStable C) (h' : IsTruncationPair A A') (hB : A' ≤ B)
    (hπ : IsDoubleTruncation A B π) {x : C _⦋0⦌} (hx : A' (mk x)) :
    IsZero C (π.app (op ⦋0⦌) x).val := by
  obtain ⟨L, R, hL, hR, h⟩ := hπ
  have hRx := h'.right_app_rightAdjoint hC h' (.inl le_rfl) hR hx
  -- The object `R x` is zero, and `L` fixes the objects of `A'`.
  obtain ⟨e⟩ := nonempty_iso_app (areHomotopic_ι_comp_leftAdjoint hB hL)
    ⟨_, (mem_fullSubcategory_obj_zero _ _).2 hRx⟩
  have key : (π.app (op ⦋0⦌) x).val = (L.app (op ⦋0⦌) (R.app (op ⦋0⦌) x).val).val :=
    congrArg (fun k ↦ k.app (op ⦋0⦌) x) h
  rw [key]
  exact isZero_of_nonempty_iso (h'.isZero_of_mem hC (prop_app R x) hRx) ⟨e.symm⟩

end IsDoubleTruncation

section Shift

variable {P Q : ObjectProperty C.HomotopyCategory}
  {σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} {x : C _⦋0⦌}

omit [C.Quasicategory] in
private theorem isSuspension_of_isSuspensionSquare {x y : C _⦋0⦌}
    {q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌} (hq : IsSuspensionSquare x y q) :
    IsSuspension x y := by
  obtain ⟨h, h₁₀, h₀, h₁⟩ := isSuspensionSquare_iff.1 hq
  obtain ⟨ρ, rfl⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective q
  rw [evalAtVertex_app_functionSpaceVertexEquiv] at h₁₀ h₀ h₁
  rw [Equiv.symm_apply_apply] at h
  exact ⟨ρ, h, h₁₀, h₀, h₁⟩

omit [C.Quasicategory] in
private theorem isSuspension_of_isSuspensionSection (hσ : IsSuspensionSection σ) (x : C _⦋0⦌) :
    IsSuspension x ((suspension σ).app (op ⦋0⦌) x) :=
  isSuspension_of_isSuspensionSquare (hσ.isSuspensionSquare x)

omit [C.Quasicategory] in
private theorem isSuspension_of_isLoopSection (hC : IsStable C) (hτ : IsLoopSection τ)
    (x : C _⦋0⦌) : IsSuspension ((loopFunctor τ).app (op ⦋0⦌) x) x :=
  isSuspension_of_isSuspensionSquare
    (hC.isSuspensionSquare_iff_isLoopSquare.2 (hτ.isLoopSquare x))

/-- The shift by `n` sends the objects of `shift P k` to objects of `shift P (k + n)`. -/
theorem IsStable.shift_shiftFunctor_app (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms)
    (hσ : IsSuspensionSection σ) (hτ : IsLoopSection τ) {k : ℤ} (hx : shift P k (mk x)) (n : ℤ) :
    shift P (k + n) (mk ((shiftFunctor σ τ n).app (op ⦋0⦌) x)) := by
  have h₁ (n : ℕ) : shift P (k + n) (mk ((functorPow (suspension σ) n).app (op ⦋0⦌) x)) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact hx
    | succ n ih =>
      rw [functorPow, Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc,
        ← shift_shift hC hP]
      exact ((isSuspension_of_isSuspensionSection hσ _).shift_one_iff hC
        (isClosedUnderIsomorphisms_shift hC hP _)).2 ih
  have h₂ (n : ℕ) : shift P (k - n) (mk ((functorPow (loopFunctor τ) n).app (op ⦋0⦌) x)) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, sub_zero]
      exact hx
    | succ n ih =>
      rw [functorPow, Function.iterate_succ_apply', Nat.cast_succ, ← sub_sub]
      refine ((isSuspension_of_isLoopSection hC hτ _).shift_one_iff hC
        (isClosedUnderIsomorphisms_shift hC hP _)).1 ?_
      rwa [shift_shift hC hP, sub_add_cancel]
  unfold shiftFunctor functorZPow
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact h₁ m
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    obtain rfl : n = -(m : ℤ) := by omega
    rw [neg_neg]
    exact h₂ m

end Shift

namespace IsTStructure

variable {P Q : ObjectProperty C.HomotopyCategory}
  {π π' : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})}

/-- For a t-structure the objects in degrees `≥ n` are in degrees `≥ m` if `m ≤ n`. -/
theorem shift_left_antitone (hC : IsStable C) (h : IsTStructure P Q) : Antitone (shift P) := by
  refine antitone_int_of_succ_le fun n ↦ ?_
  have := shift_mono h.2.2.2.1.1 n
  rwa [shift_shift hC h.1, add_comm] at this

/-- The objects in degrees `≥ 0` and in degrees `≤ -1` form a truncation pair. -/
theorem isTruncationPair_left (hC : IsStable C) (h : IsTStructure P Q) :
    IsTruncationPair P (shift Q (-1)) := by
  simpa only [shift_zero hC h.1, zero_sub] using h.isTruncationPair hC 0

/-- The objects in degrees `≥ 1` and in degrees `≤ 0` form a truncation pair. -/
theorem isTruncationPair_right (hC : IsStable C) (h : IsTStructure P Q) :
    IsTruncationPair (shift P 1) Q := by
  simpa only [shift_zero hC h.2.1, zero_add] using h.isTruncationPair_add_one hC 0

/-- The homotopy object functors of a t-structure exist. -/
theorem exists_isHomotopyObjectFunctor (hC : IsStable C) (h : IsTStructure P Q) (n : ℤ) :
    ∃ π, IsHomotopyObjectFunctor P Q n π := by
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  obtain ⟨π₀, h₀⟩ := (h.isTruncationPair_left hC).exists_isDoubleTruncation hC
    (h.isTruncationPair_right hC) (.inl h.2.2.2.1.2)
  exact ⟨_, σ, τ, π₀, hσ, hτ, h₀, rfl⟩

end IsTStructure

namespace IsHomotopyObjectFunctor

variable {P Q : ObjectProperty C.HomotopyCategory} {n : ℤ}
  {π π' : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})}

/-- The homotopy object functors are unique up to homotopy. -/
theorem areHomotopic (hC : IsStable C) (hπ : IsHomotopyObjectFunctor P Q n π)
    (hπ' : IsHomotopyObjectFunctor P Q n π') : AreHomotopic π π' := by
  obtain ⟨σ, τ, π₀, hσ, hτ, h₀, rfl⟩ := hπ
  obtain ⟨σ', τ', π₀', hσ', hτ', h₀', rfl⟩ := hπ'
  exact ((hC.areHomotopic_shiftFunctor hσ hσ' hτ hτ' (-n)).comp_right π₀).trans
    ((h₀.areHomotopic h₀').comp_left _)

/-- The `n`th homotopy object of an object in degrees `≥ m` is zero if `n < m`. -/
theorem isZero_of_lt (hC : IsStable C) (h : IsTStructure P Q)
    (hπ : IsHomotopyObjectFunctor P Q n π) {m : ℤ} (hm : n < m) {x : C _⦋0⦌}
    (hx : shift P m (mk x)) : IsZero C (π.app (op ⦋0⦌) x).val := by
  obtain ⟨σ, τ, π₀, hσ, hτ, h₀, rfl⟩ := hπ
  refine h₀.isZero_of_left hC (h.isTruncationPair_right hC) h.2.2.2.1.1 ?_
  exact h.shift_left_antitone hC (show 1 ≤ m + -n by omega) _
    (hC.shift_shiftFunctor_app h.1 hσ hτ hx (-n))

/-- The `n`th homotopy object of an object in degrees `≤ m` is zero if `m < n`. -/
theorem isZero_of_gt (hC : IsStable C) (h : IsTStructure P Q)
    (hπ : IsHomotopyObjectFunctor P Q n π) {m : ℤ} (hm : m < n) {x : C _⦋0⦌}
    (hx : shift Q m (mk x)) : IsZero C (π.app (op ⦋0⦌) x).val := by
  obtain ⟨σ, τ, π₀, hσ, hτ, h₀, rfl⟩ := hπ
  refine h₀.isZero_of_right hC (h.isTruncationPair_left hC) h.2.2.2.1.2 ?_
  exact h.shift_right_mono hC (show m + -n ≤ -1 by omega) _
    (hC.shift_shiftFunctor_app h.2.1 hσ hτ hx (-n))

end IsHomotopyObjectFunctor

end HigherAlgebra.Stable
