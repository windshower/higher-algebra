module

public import HigherAlgebra.Nerve.Integers
public import HigherAlgebra.Stable.Evaluation
public import HigherAlgebra.Stable.PointwiseTruncationPair
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Pointed.FiberUniqueness
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Towers for a t-structure

Let `C` be a stable quasicategory with a t-structure whose classes `C≥0` and `C≤0` are `P` and `Q`.
We study diagrams `x` in `C` indexed by the ordered set of integers. The diagram is a tower if `x n`
lies in `C≤-n` and for `m ≤ n` the map `x m ⟶ x n` is a truncation `τ≤-n`. The left completion of
`C` is the full subcategory of `Fun(ℤ, C)` on the towers.

A diagram is a tower exactly when `x n` lies in `C≤-n` and the cofiber of `x m ⟶ x n` lies in
`C≥2-n` for `m ≤ n`. Both conditions are easy to use, because the evaluation at `n` and the cofiber
of `x m ⟶ x n` are exact functors of the diagram `x`. In particular the pointwise truncation of a
diagram with the second property is a tower.

A monotone function `v` from the integers to the integers gives the diagram `n ↦ x (v n)`. If
`v ≤ w`, then there is a natural transformation from the diagram for `v` to the diagram for `w`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open LeanFormalizations.Quasicategories (IsZero)
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

namespace IsTStructure

variable {P Q : ObjectProperty C.HomotopyCategory} {a x b : C _⦋0⦌} {f : Edge a x} {g : Edge x b}

/-- The classes `C≥n` decrease with `n`. -/
theorem shift_le_shift (hC : IsStable C) (h : IsTStructure P Q) {m n : ℤ} (hmn : m ≤ n) :
    shift P n ≤ shift P m := by
  intro X hX
  obtain ⟨x, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective X
  refine ((h.isTruncationPair hC m).left_iff hC).2 fun b hb ↦ ?_
  exact (h.isTruncationPair hC n).subsingleton_hom hX
    (h.shift_right_mono hC (sub_le_sub_right hmn 1) _ hb)

/-- The class `C≥n` is closed under extensions. -/
theorem shift_middle (hC : IsStable C) (h : IsTStructure P Q) {n : ℤ} (hfg : HasFiberSequence f g)
    (ha : shift P n (mk a)) (hb : shift P n (mk b)) : shift P n (mk x) := by
  have : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  exact IsTruncationPair.right_of_hasFiberSequence (C := C.op) (isStable_op_iff.2 hC)
    ((h.isTruncationPair hC n).opposite hC) (hfg.op hC)
    ((PointwiseKanExtension.oppositeObjectProperty_mk _ _).2 hb)
    ((PointwiseKanExtension.oppositeObjectProperty_mk _ _).2 ha) |>
      (PointwiseKanExtension.oppositeObjectProperty_mk _ _).1

/-- The cofiber of a map from an object of `C≥n` to an object of `C≥n+1` lies in `C≥n+1`. -/
theorem shift_last (hC : IsStable C) (h : IsTStructure P Q) {n : ℤ} (hfg : HasFiberSequence f g)
    (ha : shift P n (mk a)) (hx : shift P (n + 1) (mk x)) : shift P (n + 1) (mk b) := by
  obtain ⟨c, k, hk, hs⟩ := hfg.exists_rotate hC
  refine h.shift_middle hC hk hx ?_
  rw [← shift_shift hC h.1]
  exact (hs.shift_one_iff hC (isClosedUnderIsomorphisms_shift hC h.1 n)).2 ha

/-- The fiber of a map from an object of `C≥n` to an object of `C≥n+1` lies in `C≥n`. -/
theorem shift_first (hC : IsStable C) (h : IsTStructure P Q) {n : ℤ} (hfg : HasFiberSequence f g)
    (hx : shift P n (mk x)) (hb : shift P (n + 1) (mk b)) : shift P n (mk a) := by
  obtain ⟨d, k, hk, hs⟩ := hfg.exists_rotate_back hC
  refine h.shift_middle hC hk ?_ hx
  rw [← shift_shift hC h.1] at hb
  exact (hs.shift_one_iff hC (isClosedUnderIsomorphisms_shift hC h.1 n)).1 hb

/-- The class `C≤n` is closed under extensions. -/
theorem shift_right_middle (hC : IsStable C) (h : IsTStructure P Q) {n : ℤ}
    (hfg : HasFiberSequence f g) (ha : shift Q n (mk a)) (hb : shift Q n (mk b)) :
    shift Q n (mk x) :=
  (h.isTruncationPair_add_one hC n).right_of_hasFiberSequence hC hfg ha hb

/-- The cofiber of a map from an object of `C≤n` to an object of `C≤n+1` lies in `C≤n+1`. -/
theorem shift_right_last (hC : IsStable C) (h : IsTStructure P Q) {n : ℤ}
    (hfg : HasFiberSequence f g) (ha : shift Q n (mk a)) (hx : shift Q (n + 1) (mk x)) :
    shift Q (n + 1) (mk b) := by
  obtain ⟨c, k, hk, hs⟩ := hfg.exists_rotate hC
  refine h.shift_right_middle hC hk hx ?_
  rw [← shift_shift hC h.2.1]
  exact (hs.shift_one_iff hC (isClosedUnderIsomorphisms_shift hC h.2.1 n)).2 ha

/-- The fiber of a map from an object of `C≤n` to an object of `C≤n+1` lies in `C≤n`. -/
theorem shift_right_first (hC : IsStable C) (h : IsTStructure P Q) {n : ℤ}
    (hfg : HasFiberSequence f g) (hx : shift Q n (mk x)) (hb : shift Q (n + 1) (mk b)) :
    shift Q n (mk a) := by
  obtain ⟨d, k, hk, hs⟩ := hfg.exists_rotate_back hC
  refine h.shift_right_middle hC hk ?_ hx
  rw [← shift_shift hC h.2.1] at hb
  exact (hs.shift_one_iff hC (isClosedUnderIsomorphisms_shift hC h.2.1 n)).1 hb

/-- An object of `C≥n` and of `C≤m` with `m < n` is zero. -/
theorem isZero (hC : IsStable C) (h : IsTStructure P Q) {m n : ℤ} (hmn : m < n)
    (hx : shift P n (mk x)) (hx' : shift Q m (mk x)) : IsZero C x :=
  hC.isZero_of_subsingleton ((h.isTruncationPair_add_one hC m).subsingleton_hom
    (h.shift_le_shift hC hmn _ hx) hx')

end IsTStructure

omit [C.Quasicategory] in
/-- A diagram `F` indexed by the integers is a tower for the class `Q` if `F n` lies in `Q[-n]`, and
for `m ≤ n` the map `F m ⟶ F n` is a localization with respect to `Q[-n]`. If `Q` is the class `C≤0`
of a t-structure, then `F n` is the truncation `τ≤-n (F m)`. -/
@[expose] def IsTower (Q : ObjectProperty C.HomotopyCategory) (F : intNerve ⟶ C) : Prop :=
  (∀ n, shift Q (-n) (mk (F.app (op ⦋0⦌) (intVertex n)))) ∧
    ∀ (m n : ℤ) (h : m ≤ n), IsLocalizationMorphism (shift Q (-n)) (intArrow m n h ≫ F)

omit [C.Quasicategory] in
/-- The left completion for the class `Q`: the full subcategory of `Fun(ℤ, C)` on the towers. -/
@[expose] def leftCompletion (Q : ObjectProperty C.HomotopyCategory) :
    ((ihom intNerve).obj C).Subcomplex :=
  fullSubcategory ((ihom intNerve).obj C) fun X ↦
    IsTower Q ((SSet.functionSpaceVertexEquiv intNerve C).symm (SSet.HomotopyCategory.objEquiv X))

/-- The value at `n` of a diagram indexed by the integers. -/
@[expose] noncomputable def towerValue (x : ((ihom intNerve).obj C) _⦋0⦌) (n : ℤ) : C _⦋0⦌ :=
  ((SSet.functionSpaceVertexEquiv intNerve C).symm x).app (op ⦋0⦌) (intVertex n)

/-- The map `x m ⟶ x n` of a diagram `x` indexed by the integers. -/
@[expose] noncomputable def towerEdge (x : ((ihom intNerve).obj C) _⦋0⦌) {m n : ℤ} (h : m ≤ n) :
    Edge (towerValue x m) (towerValue x n) :=
  (intEdge h).map ((SSet.functionSpaceVertexEquiv intNerve C).symm x)

omit [C.Quasicategory] in
/-- The map `x m ⟶ x n` of a diagram, as a map from `Δ[1]`. -/
theorem yonedaEquiv_symm_towerEdge (x : ((ihom intNerve).obj C) _⦋0⦌) {m n : ℤ} (h : m ≤ n) :
    SSet.yonedaEquiv.symm (towerEdge x h).edge =
      intArrow m n h ≫ (SSet.functionSpaceVertexEquiv intNerve C).symm x :=
  yonedaEquiv_symm_edge_map _ _

omit [C.Quasicategory] in
/-- The evaluation functor at `n` sends a diagram to its value at `n`. -/
theorem evalAtVertex_app_eq_towerValue (x : ((ihom intNerve).obj C) _⦋0⦌) (n : ℤ) :
    (evalAtVertex (intVertex n) C).app (op ⦋0⦌) x = towerValue x n :=
  evalAtVertex_app_eq _ _

/-- The values at `n` of a fiber sequence of diagrams form a fiber sequence. -/
theorem HasFiberSequence.exists_towerValue (hC : IsStable C)
    {x y z : ((ihom intNerve).obj C) _⦋0⦌} {f : Edge x y}
    {g : Edge y z} (h : HasFiberSequence f g) (n : ℤ) :
    ∃ (f' : Edge (towerValue x n) (towerValue y n)) (g' : Edge (towerValue y n) (towerValue z n)),
      HasFiberSequence f' g' := by
  have := h.map (isExact_evalAtVertex hC (intVertex n))
  rw [← evalAtVertex_app_eq_towerValue, ← evalAtVertex_app_eq_towerValue,
    ← evalAtVertex_app_eq_towerValue]
  exact ⟨_, _, this⟩

/-- The diagrams whose value at `n` lies in `R[c-n]`. -/
@[expose] def diagonalShift (R : ObjectProperty C.HomotopyCategory) (c : ℤ) :
    ObjectProperty ((ihom intNerve).obj C).HomotopyCategory :=
  pointwiseProperty fun k ↦ shift R (c - level k)

omit [C.Quasicategory] in
/-- A diagram `x` is in `diagonalShift R c` exactly when `x n` lies in `R[c-n]` for all `n`. -/
theorem diagonalShift_iff {R : ObjectProperty C.HomotopyCategory} {c : ℤ}
    {x : ((ihom intNerve).obj C) _⦋0⦌} :
    diagonalShift R c (mk x) ↔ ∀ n, shift R (c - n) (mk (towerValue x n)) := by
  simp only [← evalAtVertex_app_eq_towerValue]
  refine ⟨fun h n ↦ h (intVertex n), fun h k ↦ ?_⟩
  have := h (level k)
  rw [intVertex_level] at this
  exact this

/-- The diagrams with values in `P[c-n]` at `n` and those with values in `Q[c-1-n]` at `n` form a
truncation pair. -/
theorem IsTStructure.isTruncationPair_diagonalShift (hC : IsStable C)
    {P Q : ObjectProperty C.HomotopyCategory} (h : IsTStructure P Q) (c : ℤ) :
    IsTruncationPair (C := (ihom intNerve).obj C) (diagonalShift P (c + 1))
      (diagonalShift Q c) := by
  refine isTruncationPair_pointwiseProperty hC (fun k ↦ ?_)
    fun e ↦ h.shift_right_mono hC (sub_le_sub_left (level_le e) c)
  rw [add_sub_right_comm]
  exact h.isTruncationPair_add_one hC _

/-- The cofiber of the map `x m ⟶ x n`, as a functor of the diagram `x`. -/
noncomputable def IsStable.stepCofiber (hC : IsStable C) {m n : ℤ} (h : m ≤ n) :
    (ihom intNerve).obj C ⟶ C :=
  (hC.exists_isExact_cofiber (intEdge h)).choose

/-- The cofiber of `x m ⟶ x n` is an exact functor of the diagram `x`. -/
theorem IsStable.isExact_stepCofiber (hC : IsStable C) {m n : ℤ} (h : m ≤ n) :
    IsExact (hC.stepCofiber h) :=
  (hC.exists_isExact_cofiber (intEdge h)).choose_spec.1

/-- The object `hC.stepCofiber h x` is the cofiber of `x m ⟶ x n`. -/
theorem IsStable.exists_hasFiberSequence_stepCofiber (hC : IsStable C) {m n : ℤ} (h : m ≤ n)
    (x : ((ihom intNerve).obj C) _⦋0⦌) :
    ∃ g : Edge (towerValue x n) ((hC.stepCofiber h).app (op ⦋0⦌) x),
      HasFiberSequence (towerEdge x h) g := by
  have := (hC.exists_isExact_cofiber (intEdge h)).choose_spec.2
    ((SSet.functionSpaceVertexEquiv intNerve C).symm x)
  rwa [Equiv.apply_symm_apply] at this

/-- The diagrams such that for `m ≤ n` the cofiber of the map from the value at `m` to the value at
`n` lies in `P[c-n]`. -/
@[expose] def cofiberShift (hC : IsStable C) (P : ObjectProperty C.HomotopyCategory) (c : ℤ) :
    ObjectProperty ((ihom intNerve).obj C).HomotopyCategory := fun X ↦
  ∀ (m n : ℤ) (h : m ≤ n), shift P (c - n) ((SSet.mapHomotopyCategory (hC.stepCofiber h)).obj X)

/-- The condition of `cofiberShift` for the object given by a diagram `x`. -/
theorem cofiberShift_iff (hC : IsStable C) {P : ObjectProperty C.HomotopyCategory} {c : ℤ}
    {x : ((ihom intNerve).obj C) _⦋0⦌} : cofiberShift hC P c (mk x) ↔
      ∀ (m n : ℤ) (h : m ≤ n), shift P (c - n) (mk ((hC.stepCofiber h).app (op ⦋0⦌) x)) :=
  Iff.rfl

/-- **Characterization of towers.** A diagram `x` is a tower exactly when `x n` lies in `Q[-n]` and
for `m ≤ n` the cofiber of `x m ⟶ x n` lies in `P[2-n]`. -/
theorem IsTStructure.isTower_iff (hC : IsStable C) {P Q : ObjectProperty C.HomotopyCategory}
    (h : IsTStructure P Q) (x : ((ihom intNerve).obj C) _⦋0⦌) :
    IsTower Q ((SSet.functionSpaceVertexEquiv intNerve C).symm x) ↔
      diagonalShift Q 0 (mk x) ∧ cofiberShift hC P 2 (mk x) := by
  rw [diagonalShift_iff]
  simp only [zero_sub]
  refine and_congr_right fun hx ↦ forall₂_congr fun m n ↦ forall_congr' fun hmn ↦ ?_
  rw [← yonedaEquiv_symm_towerEdge]
  obtain ⟨g, hg⟩ := hC.exists_hasFiberSequence_stepCofiber hmn x
  obtain ⟨d, k, hk, hs⟩ := hg.exists_rotate_back hC
  have key : shift P (2 - n) (mk ((hC.stepCofiber hmn).app (op ⦋0⦌) x)) ↔
      shift P (-n + 1) (mk d) := by
    rw [← hs.shift_one_iff hC (isClosedUnderIsomorphisms_shift hC h.1 _), shift_shift hC h.1]
    exact iff_of_eq (congrArg (fun k ↦ shift P k _) (by ring))
  have hp := h.isTruncationPair_add_one hC (-n)
  exact ⟨fun h' ↦ key.2 (hp.left_of_isLocalizationMorphism hC hk h'),
    fun h' ↦ hp.isLocalizationMorphism hC hk (key.1 h') (hx n)⟩

/-- The objects of the left completion, by the values and the cofibers of the maps. -/
theorem mem_leftCompletion_iff (hC : IsStable C) {P Q : ObjectProperty C.HomotopyCategory}
    (h : IsTStructure P Q) (x : ((ihom intNerve).obj C) _⦋0⦌) :
    x ∈ (leftCompletion Q).obj (op ⦋0⦌) ↔
      diagonalShift Q 0 (mk x) ∧ cofiberShift hC P 2 (mk x) :=
  (mem_fullSubcategory_obj_zero _ _).trans (h.isTower_iff hC x)

section CofiberShift

variable {P Q : ObjectProperty C.HomotopyCategory} {x y z : ((ihom intNerve).obj C) _⦋0⦌}
  {f : Edge x y} {g : Edge y z}

/-- The class `cofiberShift hC P c` is closed under extensions. -/
theorem IsTStructure.cofiberShift_middle (hC : IsStable C) (h : IsTStructure P Q) {c : ℤ}
    (hfg : HasFiberSequence f g) (hx : cofiberShift hC P c (mk x))
    (hz : cofiberShift hC P c (mk z)) :
    cofiberShift hC P c (mk y) := fun m n hmn ↦
  h.shift_middle hC (hfg.map (hC.isExact_stepCofiber hmn)) (hx m n hmn) (hz m n hmn)

/-- The cofiber of a map from an object of `cofiberShift hC P c` to an object of
`cofiberShift hC P (c + 1)` lies in `cofiberShift hC P (c + 1)`. -/
theorem IsTStructure.cofiberShift_last (hC : IsStable C) (h : IsTStructure P Q) {c : ℤ}
    (hfg : HasFiberSequence f g) (hx : cofiberShift hC P c (mk x))
    (hy : cofiberShift hC P (c + 1) (mk y)) : cofiberShift hC P (c + 1) (mk z) := fun m n hmn ↦ by
  rw [add_sub_right_comm]
  exact h.shift_last hC (hfg.map (hC.isExact_stepCofiber hmn)) (hx m n hmn)
    (add_sub_right_comm c 1 n ▸ hy m n hmn)

/-- The fiber of a map from an object of `cofiberShift hC P c` to an object of
`cofiberShift hC P (c + 1)` lies in `cofiberShift hC P c`. -/
theorem IsTStructure.cofiberShift_first (hC : IsStable C) (h : IsTStructure P Q) {c : ℤ}
    (hfg : HasFiberSequence f g) (hy : cofiberShift hC P c (mk y))
    (hz : cofiberShift hC P (c + 1) (mk z)) : cofiberShift hC P c (mk x) := fun m n hmn ↦
  h.shift_first hC (hfg.map (hC.isExact_stepCofiber hmn)) (hy m n hmn)
    (add_sub_right_comm c 1 n ▸ hz m n hmn)

/-- If `x n` lies in `P[c-n]` for all `n`, then so do the cofibers of the maps `x m ⟶ x n`. -/
theorem IsTStructure.cofiberShift_of_diagonalShift (hC : IsStable C) (h : IsTStructure P Q) {c : ℤ}
    (hx : diagonalShift P c (mk x)) : cofiberShift hC P c (mk x) := fun m n hmn ↦ by
  rw [diagonalShift_iff] at hx
  obtain ⟨g, hg⟩ := hC.exists_hasFiberSequence_stepCofiber hmn x
  have := h.shift_last hC (n := c - n - 1) hg (h.shift_le_shift hC (by omega) _ (hx m))
    (by rw [sub_add_cancel]; exact hx n)
  rwa [sub_add_cancel] at this

/-- The last term of a fiber sequence is zero if the first edge is an equivalence. -/
private theorem isZero_of_isEquivalenceEdge (hC : IsStable C) {a x b : C _⦋0⦌} {f : Edge a x}
    {g : Edge x b} (hfg : HasFiberSequence f g)
    (hf : IsEquivalenceEdge (SSet.yonedaEquiv.symm f.edge)) : IsZero C b := by
  obtain ⟨σ, o, p, q, hσ, hs⟩ := hfg
  have ho : IsZero C o := hs.corners.2.2.1 ▸ hσ.1
  have h : IsEquivalenceEdge (SSet.ι₁ ≫ σ) :=
    (isPushoutSquare_iff_isEquivalenceEdge_ι₁ σ (hs.left ▸ hf)).1
      ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ).2
  have : IsIso (homMk q) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ σ))) q
      ((congrArg SSet.yonedaEquiv hs.right).symm.trans (Equiv.apply_symm_apply _ _)) h
  exact isZero_of_nonempty_iso ho ⟨asIso (homMk q)⟩

/-- The maps of a constant diagram have zero cofibers. -/
theorem IsTStructure.cofiberShift_const (hC : IsStable C) (h : IsTStructure P Q) (c : ℤ)
    (z : C _⦋0⦌) : cofiberShift hC P c
      (mk (SSet.functionSpaceVertexEquiv intNerve C (SSet.const z))) := fun m n hmn ↦ by
  obtain ⟨g, hg⟩ := hC.exists_hasFiberSequence_stepCofiber hmn
    (SSet.functionSpaceVertexEquiv intNerve C (SSet.const z))
  have hz : IsZero C _ := isZero_of_isEquivalenceEdge hC hg (by
    rw [yonedaEquiv_symm_towerEdge, Equiv.symm_apply_apply, SSet.comp_const]
    exact isEquivalenceEdge_const z)
  exact ((h.isTruncationPair hC _).left_iff hC).2 fun b _ ↦
    ⟨fun f g ↦ hom_ext_of_isZero_left hz f g⟩

/-- Let `y` be a diagram such that the cofibers of its maps lie in `P[2-n]`. Then the pointwise
truncation of `y` is a tower. -/
theorem IsTStructure.mem_leftCompletion_of_hasFiberSequence (hC : IsStable C)
    (h : IsTStructure P Q) (hfg : HasFiberSequence f g) (hx : diagonalShift P 1 (mk x))
    (hy : cofiberShift hC P 2 (mk y)) (hz : diagonalShift Q 0 (mk z)) :
    z ∈ (leftCompletion Q).obj (op ⦋0⦌) :=
  (mem_leftCompletion_iff hC h z).2
    ⟨hz, h.cofiberShift_last hC hfg (h.cofiberShift_of_diagonalShift hC hx) hy⟩

end CofiberShift

/-- The towers for the class `Q` whose values lie in the class `R`. -/
@[expose] def leftCompletionClass (Q R : ObjectProperty C.HomotopyCategory) :
    ObjectProperty (leftCompletion Q : SSet.{u}).HomotopyCategory := fun X ↦
  SSet.Subcomplex.range ((SSet.functionSpaceVertexEquiv intNerve C).symm
    (SSet.HomotopyCategory.objEquiv
      ((SSet.mapHomotopyCategory (leftCompletion Q).ι).obj X))) ≤ fullSubcategory C R

omit [C.Quasicategory] in
/-- A tower `x` is in `leftCompletionClass Q R` exactly when all `x n` lie in `R`. -/
theorem leftCompletionClass_iff {Q R : ObjectProperty C.HomotopyCategory}
    {x : (leftCompletion Q : SSet.{u}) _⦋0⦌} :
    leftCompletionClass Q R (mk x) ↔ ∀ n, R (mk (towerValue x.1 n)) := by
  refine ⟨fun h n ↦ (mem_fullSubcategory_obj_zero _ _).1 (h _ ⟨intVertex n, rfl⟩), fun h ↦
    range_le_fullSubcategory_of_vertices _ _ fun k ↦ ?_⟩
  have := h (level k)
  rw [towerValue, intVertex_level] at this
  exact this

section Reindexing

/-- The diagram `n ↦ x (v n)` for a monotone function `v`, as a functor of the diagram `x`. -/
@[expose] noncomputable def reindexDiagram (C : SSet.{u}) (v : ℤ → ℤ) (hv : Monotone v) :
    (ihom intNerve).obj C ⟶ (ihom intNerve).obj C :=
  (pre (intMap v hv)).app C

omit [C.Quasicategory] in
/-- The identity function gives the identity functor. -/
theorem reindexDiagram_id : reindexDiagram C id monotone_id = 𝟙 _ := by
  rw [reindexDiagram, intMap_id, pre_id]
  rfl

omit [C.Quasicategory] in
/-- The diagram `n ↦ x (v n)` is the composition of the map given by `v` with the diagram `x`. -/
theorem functionSpaceVertexEquiv_symm_reindexDiagram (v : ℤ → ℤ) (hv : Monotone v)
    (x : ((ihom intNerve).obj C) _⦋0⦌) :
    (SSet.functionSpaceVertexEquiv intNerve C).symm ((reindexDiagram C v hv).app (op ⦋0⦌) x) =
      intMap v hv ≫ (SSet.functionSpaceVertexEquiv intNerve C).symm x := by
  obtain ⟨F, rfl⟩ := (SSet.functionSpaceVertexEquiv intNerve C).surjective x
  apply (SSet.functionSpaceVertexEquiv intNerve C).injective
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  exact SSet.functionSpaceVertexEquiv_pre _ _

omit [C.Quasicategory] in
/-- The value at `n` of the diagram `n ↦ x (v n)` is `x (v n)`. -/
@[simp]
theorem towerValue_reindexDiagram (v : ℤ → ℤ) (hv : Monotone v) (x : ((ihom intNerve).obj C) _⦋0⦌)
    (n : ℤ) : towerValue ((reindexDiagram C v hv).app (op ⦋0⦌) x) n = towerValue x (v n) := by
  rw [towerValue, functionSpaceVertexEquiv_symm_reindexDiagram]
  exact congrArg _ (intMap_app_intVertex v hv n)

/-- The diagram `n ↦ x (v n)` is an exact functor of the diagram `x`. -/
theorem isExact_reindexDiagram (hC : IsStable C) (v : ℤ → ℤ) (hv : Monotone v) :
    IsExact (reindexDiagram C v hv) :=
  isExact_pre hC _

/-- Fiber sequences whose first edges agree have isomorphic last terms. -/
theorem HasFiberSequence.nonempty_iso_last (hC : IsStable C) {a x b a' x' b' : C _⦋0⦌}
    {f : Edge a x} {g : Edge x b} {f' : Edge a' x'} {g' : Edge x' b'} (h : HasFiberSequence f g)
    (h' : HasFiberSequence f' g') (he : f.edge = f'.edge) : Nonempty (mk b ≅ mk b') := by
  obtain ⟨σ, o, p, q, hσ, hs⟩ := h
  obtain ⟨τ, o', p', q', hτ, ht⟩ := h'
  have := ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ).nonempty_iso
    ((hC.isFiberSequence_iff_isCofiberSequence τ).1 hτ)
    (hs.left.symm.trans ((congrArg _ he).trans ht.left))
  rwa [hs.corners.2.2.2, ht.corners.2.2.2] at this

/-- The maps of the diagram `n ↦ x (v n)` have the same cofibers as the maps of the diagram `x`. -/
theorem IsStable.nonempty_iso_stepCofiber_reindexDiagram (hC : IsStable C) (v : ℤ → ℤ)
    (hv : Monotone v) (x : ((ihom intNerve).obj C) _⦋0⦌) {m n : ℤ} (h : m ≤ n) :
    Nonempty (mk ((hC.stepCofiber h).app (op ⦋0⦌) ((reindexDiagram C v hv).app (op ⦋0⦌) x)) ≅
      mk ((hC.stepCofiber (hv h)).app (op ⦋0⦌) x)) := by
  obtain ⟨g, hg⟩ := hC.exists_hasFiberSequence_stepCofiber h
    ((reindexDiagram C v hv).app (op ⦋0⦌) x)
  obtain ⟨g', hg'⟩ := hC.exists_hasFiberSequence_stepCofiber (hv h) x
  refine hg.nonempty_iso_last hC hg' (SSet.yonedaEquiv.symm.injective ?_)
  rw [yonedaEquiv_symm_towerEdge, yonedaEquiv_symm_towerEdge,
    functionSpaceVertexEquiv_symm_reindexDiagram, ← intArrow_comp_intMap, Category.assoc]

/-- The cylinder of the transformation given by a homotopy between two maps to the nerve. -/
private noncomputable def restriction {K L : SSet.{u}} (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ L) :
    (ihom L).obj C ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom K).obj C :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) ≫ (ihom.ev L).app C)

omit [C.Quasicategory] in
private theorem lift_const_restriction {K L : SSet.{u}} (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ L)
    (i : Fin 2) : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
      restriction (C := C) h = (pre (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
        h)).app C := by
  have h₁ : K ◁ lift (𝟙 ((ihom L).obj C)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) =
        (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ h) ▷ (ihom L).obj C := rfl
  rw [restriction, ← curry_natural_left, reassoc_of% h₁]
  exact (curry_pre_app _ _).symm.trans (by
    rw [← uncurry_id_eq_ev, curry_uncurry, Category.id_comp])

omit [C.Quasicategory] in
private theorem lift_restriction_evalAtVertex {K L : SSet.{u}} (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ L)
    (F : L ⟶ C) (k : K _⦋0⦌) :
    lift (SSet.const (SSet.functionSpaceVertexEquiv L C F)) (𝟙 _) ≫ restriction h ≫
      evalAtVertex k C = lift (SSet.const k) (𝟙 _) ≫ h ≫ F := by
  rw [← Category.assoc, comp_evalAtVertex, uncurry_natural_left, restriction, uncurry_curry]
  have h₁ : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫
      K ◁ lift (SSet.const (SSet.functionSpaceVertexEquiv L C F)) (𝟙 _) ≫
        lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) =
      (lift (SSet.const k) (𝟙 _) ≫ h) ≫
        lift (𝟙 _) (SSet.const (SSet.functionSpaceVertexEquiv L C F)) := by
    rw [CartesianMonoidalCategory.comp_lift (_ ≫ h), SSet.comp_const, Category.comp_id]
    rfl
  have h₂ : lift (𝟙 L) (SSet.const (SSet.functionSpaceVertexEquiv L C F)) ≫
      (ihom.ev L).app C = F := by
    have h := LocalEquivalences.functionSpaceVertexEquiv_symm_app (𝟙 _)
      (SSet.functionSpaceVertexEquiv L C F)
    rw [uncurry_id_eq_ev, NatTrans.id_app, ConcreteCategory.id_apply, Equiv.symm_apply_apply] at h
    exact h.symm
  rw [reassoc_of% h₁, h₂]

/-- For monotone functions `v ≤ w` there is a natural transformation `x (v n) ⟶ x (w n)`, given by
the maps of the diagram `x`. -/
theorem exists_homotopy_reindexDiagram (C : SSet.{u}) (v w : ℤ → ℤ) (hv : Monotone v)
    (hw : Monotone w) (h : ∀ n, v n ≤ w n) :
    ∃ η : SSet.Homotopy (reindexDiagram C v hv) (reindexDiagram C w hw),
      ∀ (x : ((ihom intNerve).obj C) _⦋0⦌) (n : ℤ),
        lift (SSet.const x) (𝟙 _) ≫ η.h ≫ evalAtVertex (intVertex n) C =
          SSet.yonedaEquiv.symm (towerEdge x (h n)).edge := by
  let H := intHomotopy v w hv hw h
  have h₀ (k : intNerve _⦋0⦌) : H.h.app (op ⦋0⦌) (k, SSet.stdSimplex.obj₀Equiv.symm 0) =
      (intMap v hv).app (op ⦋0⦌) k := ConcreteCategory.congr_hom (congr_app H.h₀ (op ⦋0⦌)) k
  have h₁ (k : intNerve _⦋0⦌) : H.h.app (op ⦋0⦌) (k, SSet.stdSimplex.obj₀Equiv.symm 1) =
      (intMap w hw).app (op ⦋0⦌) k := ConcreteCategory.congr_hom (congr_app H.h₁ (op ⦋0⦌)) k
  have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hH (n : ℤ) : lift (SSet.const (intVertex n)) (𝟙 _) ≫ H.h = intArrow (v n) (w n) (h n) := by
    refine intNerve_hom_ext fun x ↦ ?_
    have e : (lift (SSet.const (intVertex n)) (𝟙 _) ≫ H.h).app (op ⦋0⦌) x =
        H.h.app (op ⦋0⦌) (intVertex n, x) :=
      congrArg (H.h.app (op ⦋0⦌)) (Prod.ext (const_app_zero_vertex (intVertex n) x) rfl)
    refine (congrArg level e).trans (Eq.trans ?_ (level_intArrow (h n) x).symm)
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    rw [Equiv.apply_symm_apply]
    obtain rfl | rfl := hi i
    · rw [h₀, level_intMap, ite_eq_left rfl, level_intVertex]
    · rw [h₁, level_intMap, ite_eq_right (by decide), level_intVertex]
  refine ⟨⟨restriction H.h, ?_, ?_, ((SSet.Subcomplex.isInitialBot).isInitialObj
      (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩, fun x n ↦ ?_⟩
  · exact (lift_const_restriction H.h 0).trans (congrArg (fun f ↦ (pre f).app C) H.h₀)
  · exact (lift_const_restriction H.h 1).trans (congrArg (fun f ↦ (pre f).app C) H.h₁)
  · obtain ⟨F, rfl⟩ := (SSet.functionSpaceVertexEquiv intNerve C).surjective x
    refine (lift_restriction_evalAtVertex H.h F _).trans ?_
    rw [yonedaEquiv_symm_towerEdge, Equiv.symm_apply_apply, ← Category.assoc, hH]

/-- For monotone functions `v ≤ w` the maps `x (v n) ⟶ x (w n)` form a natural transformation. The
value at `n` of its cofiber is the cofiber of `x (v n) ⟶ x (w n)`. -/
theorem IsStable.exists_homotopy_stepCofiber (hC : IsStable C) (v w : ℤ → ℤ) (hv : Monotone v)
    (hw : Monotone w) (h : ∀ n, v n ≤ w n) :
    ∃ η : SSet.Homotopy (reindexDiagram C v hv) (reindexDiagram C w hw),
      ∀ {x c : ((ihom intNerve).obj C) _⦋0⦌} (g : Edge _ c), HasFiberSequence (homEdge η x) g →
        ∀ n : ℤ, Nonempty (mk (towerValue c n) ≅
          mk ((hC.stepCofiber (h n)).app (op ⦋0⦌) x)) := by
  obtain ⟨η, hη⟩ := exists_homotopy_reindexDiagram C v w hv hw h
  refine ⟨η, fun {x c} g hg n ↦ ?_⟩
  obtain ⟨g', hg'⟩ := hC.exists_hasFiberSequence_stepCofiber (h n) x
  rw [← evalAtVertex_app_eq_towerValue]
  refine (hg.map (isExact_evalAtVertex hC (intVertex n))).nonempty_iso_last hC hg'
    (SSet.yonedaEquiv.symm.injective ?_)
  rw [yonedaEquiv_symm_edge_map, homEdge_yoneda, Category.assoc, hη]

end Reindexing

end HigherAlgebra.Stable
