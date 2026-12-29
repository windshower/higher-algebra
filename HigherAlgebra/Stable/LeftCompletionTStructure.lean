module

public import HigherAlgebra.Stable.Towers
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Stable.FullSubcategory
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.LeftCompletion
import HigherAlgebra.Stable.LocalizedCofibers
import HigherAlgebra.Stable.TruncationSequence

/-!
# The t-structure on the left completion

Let `C` be a stable quasicategory with a t-structure whose classes `C≥0` and `C≤0` are `P` and `Q`.
We prove that the towers with values in `C≥0` and those with values in `C≤0` form a t-structure on
the left completion of `C`.

Suspensions in the left completion are not computed pointwise. If `w` is the pointwise suspension of
a tower `x`, then `w n` is in `C≤1-n`, and the diagram `n ↦ w (n + 1)` is a tower. The fiber of the
map from `w` to this tower has contractible mapping spaces to all towers. So this tower is the
suspension of `x` in the left completion. It follows that the towers with values in `C≥k` are the
`k`-fold suspensions of those with values in `C≥0`, and similarly for `C≤k`.

For the fiber sequence of a tower `t` we take the pointwise truncations `x n ⟶ t n ⟶ y n` with
`x n` in `C≥0` and `y n` in `C≤-1`. If `n ≥ 1`, then `x n` is zero, because `t n` is in `C≤-n`. If
`m ≤ n ≤ 0`, then the cofiber of `t m ⟶ t n` is in `C≥2`, so `y m ⟶ y n` is an equivalence. In both
cases the cofibers of `x m ⟶ x n` and `y m ⟶ y n` are in `C≥2-n`, so that `x` and `y` are towers.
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

variable {C : SSet.{u}} [C.Quasicategory] {P Q R : ObjectProperty C.HomotopyCategory}

section Suspension

/-- The diagram `n ↦ x (n + 1)`. -/
private noncomputable abbrev advance (C : SSet.{u}) :
    (ihom intNerve).obj C ⟶ (ihom intNerve).obj C :=
  reindexDiagram C (fun n ↦ n + 1) fun _ _ h ↦ add_le_add_left h 1

/-- The maps `x n ⟶ x (n + 1)` form a natural transformation. The value at `n` of its cofiber is
the cofiber of `x n ⟶ x (n + 1)`. -/
private theorem exists_advance_homotopy (hC : IsStable C) :
    ∃ η : SSet.Homotopy (𝟙 _) (advance C), ∀ {x c : ((ihom intNerve).obj C) _⦋0⦌} (g : Edge _ c),
      HasFiberSequence (homEdge η x) g → ∀ n : ℤ, Nonempty (mk (towerValue c n) ≅
        mk ((hC.stepCofiber (lt_add_one n).le).app (op ⦋0⦌) x)) := by
  have := hC.exists_homotopy_stepCofiber id (fun n ↦ n + 1) monotone_id
    (fun _ _ h ↦ add_le_add_left h 1) fun n ↦ (lt_add_one n).le
  rwa [reindexDiagram_id] at this

/-- Let `y` be a suspension of the tower `x` in the left completion. Then `y n` is a suspension of
`x (n + 1)`. -/
theorem IsSuspension.towerValue_leftCompletion (hC : IsStable C) (h : IsTStructure P Q)
    {x y : (leftCompletion Q : SSet.{u}) _⦋0⦌} (hxy : IsSuspension x y) (n : ℤ) :
    IsSuspension (towerValue x.1 (n + 1)) (towerValue y.1 n) := by
  have hE := hC.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (leftCompletion Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hT := h.isStable_leftCompletion hC
  obtain ⟨hxQ, hxP⟩ := (mem_leftCompletion_iff hC h x.1).1 x.2
  obtain ⟨w, hw⟩ := hE.exists_isSuspension x.1
  have hw' (n : ℤ) : IsSuspension (towerValue x.1 n) (towerValue w n) := by
    have := hw.map hE hC (isExact_evalAtVertex hC (intVertex n))
    rwa [evalAtVertex_app_eq_towerValue, evalAtVertex_app_eq_towerValue] at this
  have hK {m n : ℤ} (hmn : m ≤ n) :
      shift P (3 - n) (mk ((hC.stepCofiber hmn).app (op ⦋0⦌) w)) := by
    have := (((hw.map hE hC (hC.isExact_stepCofiber hmn)).shift_one_iff hC
      (isClosedUnderIsomorphisms_shift hC h.1 _)).2 ((cofiberShift_iff hC).1 hxP m n hmn))
    rwa [shift_shift hC h.1, show (2 - n + 1 : ℤ) = 3 - n by ring] at this
  -- The diagram `n ↦ w (n + 1)` is a tower.
  let v := (advance C).app (op ⦋0⦌) w
  have hvn (n : ℤ) : towerValue v n = towerValue w (n + 1) :=
    towerValue_reindexDiagram (fun n ↦ n + 1) _ w n
  have hv : v ∈ (leftCompletion Q).obj (op ⦋0⦌) := by
    refine (mem_leftCompletion_iff hC h v).2 ⟨diagonalShift_iff.2 fun n ↦ ?_,
      (cofiberShift_iff hC).2 fun m n hmn ↦ ?_⟩
    · have := ((hw' (n + 1)).shift_one_iff hC (isClosedUnderIsomorphisms_shift hC h.2.1 _)).2
        (diagonalShift_iff.1 hxQ (n + 1))
      rw [shift_shift hC h.2.1, show (0 - (n + 1) + 1 : ℤ) = 0 - n by ring] at this
      rwa [hvn]
    · obtain ⟨i⟩ := hC.nonempty_iso_stepCofiber_reindexDiagram (fun n ↦ n + 1)
        (fun _ _ h ↦ add_le_add_left h 1) w hmn
      have := hK (add_le_add_left hmn 1)
      rw [show (3 - (n + 1) : ℤ) = 2 - n by ring] at this
      exact (isClosedUnderIsomorphisms_shift hC h.1 _).of_iso i.symm this
  -- The fiber of `w ⟶ v` has contractible mapping spaces to all towers.
  obtain ⟨η, hη⟩ := exists_advance_homotopy hC
  obtain ⟨c, g, hg⟩ := hE.exists_hasFiberSequence_right (homEdge η w)
  obtain ⟨a, k, hk, hac⟩ := hg.exists_rotate_back hE
  have ha : diagonalShift P 1 (mk a) := diagonalShift_iff.2 fun n ↦ by
    have hn := hac.map hE hC (isExact_evalAtVertex hC (intVertex n))
    rw [evalAtVertex_app_eq_towerValue, evalAtVertex_app_eq_towerValue] at hn
    refine (hn.shift_one_iff hC (isClosedUnderIsomorphisms_shift hC h.1 _)).1 ?_
    rw [shift_shift hC h.1, show (1 - n + 1 : ℤ) = 3 - (n + 1) by ring]
    exact (isClosedUnderIsomorphisms_shift hC h.1 _).of_iso (hη g hg n).some.symm (hK _)
  have hxv : IsSuspension x (⟨v, hv⟩ : (leftCompletion Q : SSet.{u}) _⦋0⦌) := by
    refine isSuspension_fullSubcategory hE (fun z hz ↦ ?_) hw hk fun z hz ↦
      (h.isTruncationPair_diagonalShift hC 0).isWeaklyContractible_leftMappingSpace hE ha
        ((mem_leftCompletion_iff hC h z).1 ((mem_fullSubcategory_obj_zero _ _).2 hz)).1
    exact (mem_fullSubcategory_obj_zero _ _).1 (h.mem_leftCompletion_of_isZero hC hz)
  obtain ⟨i⟩ := hxv.nonempty_iso_right hT hxy (Iso.refl _)
  refine (hw' (n + 1)).congr ⟨Iso.refl _⟩ ?_
  rw [← hvn, ← evalAtVertex_app_eq_towerValue, ← evalAtVertex_app_eq_towerValue]
  exact ⟨(SSet.mapHomotopyCategory
    ((leftCompletion Q).ι ≫ evalAtVertex (intVertex n) C)).mapIso i⟩

end Suspension

omit [C.Quasicategory] in
private theorem pointwiseProperty_iff_towerValue {x : ((ihom intNerve).obj C) _⦋0⦌} :
    pointwiseProperty (fun _ : intNerve.{u} _⦋0⦌ ↦ R) (mk x) ↔
      ∀ n, R (mk (towerValue x n)) := by
  refine ⟨fun hx n ↦ ?_, fun hx k ↦ ?_⟩
  · rw [← evalAtVertex_app_eq_towerValue]
    exact hx (intVertex n)
  · have := hx (level k)
    rw [← evalAtVertex_app_eq_towerValue, intVertex_level] at this
    exact this

omit [C.Quasicategory] in
/-- The class of the towers with values in `R` grows with `R`. -/
theorem leftCompletionClass_mono {R' : ObjectProperty C.HomotopyCategory} (hR : R ≤ R') :
    leftCompletionClass Q R ≤ leftCompletionClass Q R' := by
  intro X
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  rw [leftCompletionClass_iff, leftCompletionClass_iff]
  exact fun hx n ↦ hR _ (hx n)

omit [C.Quasicategory] in
/-- The class of the towers with values in `R` is closed under isomorphisms if `R` is. -/
theorem isClosedUnderIsomorphisms_leftCompletionClass (hR : R.IsClosedUnderIsomorphisms) :
    (leftCompletionClass Q R).IsClosedUnderIsomorphisms := by
  constructor
  intro X Y
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
  intro i hx
  rw [leftCompletionClass_iff] at hx ⊢
  intro n
  have j := (SSet.mapHomotopyCategory
    ((leftCompletion Q).ι ≫ evalAtVertex (intVertex n) C)).mapIso i
  refine hR.of_iso (X := mk (towerValue x.1 n)) ?_ (hx n)
  rw [← evalAtVertex_app_eq_towerValue, ← evalAtVertex_app_eq_towerValue]
  exact j

/-- The towers with values in `R[k]` are the `k`-fold suspensions of the towers with values in
`R`. -/
theorem IsTStructure.shift_leftCompletionClass (hC : IsStable C) (h : IsTStructure P Q)
    (hR : R.IsClosedUnderIsomorphisms) (k : ℤ) :
    shift (leftCompletionClass Q R) k = leftCompletionClass Q (shift R k) := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (leftCompletion Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hT := h.isStable_leftCompletion hC
  ext X
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  obtain ⟨s, hs, rfl⟩ := hT.exists_isSuspensionFamily x (0 + k)
  rw [hs.shift_iff hT (isClosedUnderIsomorphisms_leftCompletionClass hR), leftCompletionClass_iff,
    leftCompletionClass_iff]
  have key (n : ℤ) : shift R k (mk (towerValue (s (0 + k)).1 (n - (0 + k)))) ↔
      R (mk (towerValue (s 0).1 (n - 0))) := by
    refine IsSuspensionFamily.shift_iff (s := fun j ↦ towerValue (s j).1 (n - j)) hC hR
      (fun j ↦ ?_) 0 k
    have := (hs j).towerValue_leftCompletion hC h (n - (j + 1))
    rwa [show n - (j + 1) + 1 = n - j by ring] at this
  refine ⟨fun H n ↦ ?_, fun H n ↦ ?_⟩
  · have := (key (n + (0 + k))).2 (H _)
    rwa [add_sub_cancel_right] at this
  · have := (key n).1 (H _)
    rwa [sub_zero] at this

/-- A fiber sequence between objects of a full subcategory comes from a fiber sequence in the full
subcategory. -/
private theorem exists_isFiberSequence_fullSubcategory {P : ObjectProperty C.HomotopyCategory}
    (hz : ∀ z, IsZero C z → P (mk z)) {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    (h : HasFiberSequence f g) (hx : P (mk x)) (hy : P (mk y)) (hz' : P (mk z)) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcategory C P : SSet.{u}), IsFiberSequence σ ∧
      (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)).1 = x ∧
      (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)).1 = y ∧
      (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)).1 = z := by
  obtain ⟨σ, o, p, q, hσ, hs⟩ := h
  have ho : IsZero C o := hs.corners.2.2.1 ▸ hσ.1
  let ρ := SSet.Subcomplex.lift σ (range_le_fullSubcategory_of_vertices P σ (by
    rintro ⟨u, v⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective u
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i <;> fin_cases j
    · exact (congrArg (fun v ↦ P (mk v)) hs.corners.1).mpr hx
    · exact (congrArg (fun v ↦ P (mk v)) hs.corners.2.2.1).mpr (hz o ho)
    · exact (congrArg (fun v ↦ P (mk v)) hs.corners.2.1).mpr hy
    · exact (congrArg (fun v ↦ P (mk v)) hs.corners.2.2.2).mpr hz'))
  exact ⟨ρ, isFiberSequence_of_fullSubcategory_ι
    ((congrArg IsFiberSequence (SSet.Subcomplex.lift_ι _ _)).mpr hσ), hs.corners.1,
      hs.corners.2.1, hs.corners.2.2.2⟩

/-- Let `x ⟶ t ⟶ y` be the pointwise truncation of a tower `t` with `x n` in `C≥0` and `y n` in
`C≤-1`. Then `x` and `y` are towers. -/
private theorem mem_leftCompletion_truncation (hC : IsStable C) (h : IsTStructure P Q)
    {x t y : ((ihom intNerve).obj C) _⦋0⦌} {f : Edge x t} {g : Edge t y}
    (hfg : HasFiberSequence f g) (hx : ∀ n, P (mk (towerValue x n)))
    (hy : ∀ n, shift Q (-1) (mk (towerValue y n))) (ht : t ∈ (leftCompletion Q).obj (op ⦋0⦌)) :
    x ∈ (leftCompletion Q).obj (op ⦋0⦌) ∧ y ∈ (leftCompletion Q).obj (op ⦋0⦌) := by
  have hE := hC.functorCategory intNerve.{u}
  rw [mem_leftCompletion_iff hC h] at ht ⊢
  rw [mem_leftCompletion_iff hC h]
  have hx' (n : ℤ) : shift P 0 (mk (towerValue x n)) := by
    rw [shift_zero hC h.1]
    exact hx n
  have hQ (n : ℤ) : shift Q (0 - n) (mk (towerValue x n)) ∧
      shift Q (0 - n) (mk (towerValue y n)) := by
    obtain ⟨f', g', hn⟩ := hfg.exists_towerValue hC n
    refine (h.isTruncationPair hC 0).right_of_hasFiberSequence_of_le hC
      (h.isTruncationPair_add_one hC (0 - n)) ?_ hn (hx' n) (hy n) (diagonalShift_iff.1 ht.1 n)
    exact (le_total (0 - 1) (0 - n)).imp (fun H ↦ h.shift_right_mono hC H)
      (fun H ↦ h.shift_right_mono hC H)
  have hP {m n : ℤ} (hmn : m ≤ n) :
      shift P (2 - n) (mk ((hC.stepCofiber hmn).app (op ⦋0⦌) x)) ∧
        shift P (2 - n) (mk ((hC.stepCofiber hmn).app (op ⦋0⦌) y)) := by
    have hK := hfg.map (hC.isExact_stepCofiber hmn)
    have hKt := (cofiberShift_iff hC).1 ht.2 m n hmn
    obtain ⟨i, hi⟩ := hC.exists_hasFiberSequence_stepCofiber hmn x
    obtain ⟨j, hj⟩ := hC.exists_hasFiberSequence_stepCofiber hmn y
    have hKx : shift P (-1 + 1) (mk ((hC.stepCofiber hmn).app (op ⦋0⦌) x)) :=
      h.shift_last hC hi (h.shift_le_shift hC (by decide) _ (hx' m)) (hx' n)
    by_cases hn : 1 ≤ n
    · -- Here `x n` is zero, so that the cofiber of `x m ⟶ x n` is a suspension of `x m`.
      have hz := h.isZero hC (show 0 - n < 0 by omega) (hx' n) (hQ n).1
      have hKx' : shift P (0 + 1) (mk ((hC.stepCofiber hmn).app (op ⦋0⦌) x)) :=
        h.shift_last hC hi (hx' m) (((h.isTruncationPair hC _).left_iff hC).2 fun b _ ↦
          ⟨hom_ext_of_isZero_left hz⟩)
      have hKx'' := h.shift_le_shift hC (show 2 - n ≤ 0 + 1 by omega) _ hKx'
      refine ⟨hKx'', ?_⟩
      rw [show (2 - n : ℤ) = 1 - n + 1 by ring] at hKt ⊢
      exact h.shift_last hC hK (h.shift_le_shift hC (by omega) _ hKx') hKt
    · -- Here the cofiber of `y m ⟶ y n` is zero.
      have hKy : shift P (0 + 1) (mk ((hC.stepCofiber hmn).app (op ⦋0⦌) y)) :=
        h.shift_last hC hK hKx (h.shift_le_shift hC (by omega) _ hKt)
      have hKy' : shift Q (-1 + 1) (mk ((hC.stepCofiber hmn).app (op ⦋0⦌) y)) :=
        h.shift_right_last hC hj (hy m) (h.shift_right_mono hC (by decide) _ (hy n))
      have hz := h.isZero hC (by decide) hKy hKy'
      obtain ⟨e⟩ := hK.nonempty_iso_of_isZero_right hz
      exact ⟨(isClosedUnderIsomorphisms_shift hC h.1 _).of_iso e.symm hKt,
        ((h.isTruncationPair hC _).left_iff hC).2 fun b _ ↦ ⟨hom_ext_of_isZero_left hz⟩⟩
  exact ⟨⟨diagonalShift_iff.2 fun n ↦ (hQ n).1, (cofiberShift_iff hC).2 fun _ _ hmn ↦ (hP hmn).1⟩,
    ⟨diagonalShift_iff.2 fun n ↦ (hQ n).2, (cofiberShift_iff hC).2 fun _ _ hmn ↦ (hP hmn).2⟩⟩

/-- **The t-structure on the left completion.** The towers with values in `C≥0` and those with
values in `C≤0` form a t-structure on the left completion. -/
theorem IsTStructure.isTStructure_leftCompletion (hC : IsStable C) (h : IsTStructure P Q) :
    IsTStructure (leftCompletionClass Q P) (leftCompletionClass Q Q) := by
  have hE := hC.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hp : IsTruncationPair P (shift Q (-1)) := by
    have := h.isTruncationPair hC 0
    rwa [shift_zero hC h.1, zero_sub] at this
  have hp' := isTruncationPair_pointwiseProperty (K := intNerve.{u}) hC (fun _ ↦ hp)
    fun _ ↦ le_rfl
  refine ⟨isClosedUnderIsomorphisms_leftCompletionClass h.1,
    isClosedUnderIsomorphisms_leftCompletionClass h.2.1, fun X Y hX hY ↦ ?_, ?_, fun x ↦ ?_⟩
  · rw [h.shift_leftCompletionClass hC h.2.1] at hY
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
    have := hp'.subsingleton_hom
      (pointwiseProperty_iff_towerValue.2 (leftCompletionClass_iff.1 hX))
      (pointwiseProperty_iff_towerValue.2 (leftCompletionClass_iff.1 hY))
    let e := (isFullyFaithful_fullSubcategory_ι _).ordinary.some.homEquiv (X := mk x) (Y := mk y)
    exact ⟨fun φ ψ ↦ e.injective (this.elim (e φ) (e ψ))⟩
  · rw [h.shift_leftCompletionClass hC h.1, h.shift_leftCompletionClass hC h.2.1]
    exact ⟨leftCompletionClass_mono h.2.2.2.1.1, leftCompletionClass_mono h.2.2.2.1.2⟩
  · obtain ⟨a, b, f, g, hfg, ha, hb⟩ := hp'.exists_hasFiberSequence x.1
    have ha' := pointwiseProperty_iff_towerValue.1 ha
    have hb' := pointwiseProperty_iff_towerValue.1 hb
    obtain ⟨haT, hbT⟩ := mem_leftCompletion_truncation hC h hfg ha' hb' x.2
    obtain ⟨σ, hσ, h₀, h₁, h₂⟩ := exists_isFiberSequence_fullSubcategory
      (fun z hz ↦ (mem_fullSubcategory_obj_zero _ z).1 (h.mem_leftCompletion_of_isZero hC hz)) hfg
      ((mem_fullSubcategory_obj_zero _ _).1 haT) ((mem_fullSubcategory_obj_zero _ _).1 x.2)
      ((mem_fullSubcategory_obj_zero _ _).1 hbT)
    refine ⟨σ, hσ, Subtype.ext h₁, ?_, ?_⟩
    · exact leftCompletionClass_iff.2 fun n ↦ (congrArg (fun v ↦ P (mk (towerValue v n))) h₀).mpr
        (ha' n)
    · rw [h.shift_leftCompletionClass hC h.2.1]
      exact leftCompletionClass_iff.2 fun n ↦
        (congrArg (fun v ↦ shift Q (-1) (mk (towerValue v n))) h₂).mpr (hb' n)

end HigherAlgebra.Stable
