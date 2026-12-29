module

public import HigherAlgebra.Stable.Towers
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.ContractibleMappingSpaces
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.LocalizedCofibers
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter6.RTopPullbacks.LocalizationReduction

/-!
# The left completion of a stable quasicategory

Let `C` be a stable quasicategory with a t-structure whose classes `C≥0` and `C≤0` are `P` and `Q`.
We prove that the left completion of `C`, the full subcategory of `Fun(ℤ, C)` on the towers, is
stable. It is not closed under cofibers in `Fun(ℤ, C)`, so we use the criterion of
`IsStable.fullSubcategory_of_localizedCofibers`. The class `N` in this criterion consists of the
diagrams `n` whose value at `k` lies in `P[1-k]` and in `Q[1-k]`.

The cofiber `w` of a map of towers has a pointwise truncation `w ⟶ w'` with values in `Q[-k]`. This
truncation is a tower, and its fiber is in `N`. For the fiber `x` of a map of towers, the diagram
`k ↦ x (k - 1)` has a pointwise truncation `x'`, which is a tower. The map from this diagram to `x`
factors through `x'`, and the cofiber of `x' ⟶ x` is in `N`.

There are no maps from `n` in `N` to a tower `y`, because `n k` is in `P[1-k]` and `y k` in `Q[-k]`.
There are also no maps `y ⟶ n`. The restriction of such a map along the natural transformation
`y (k - 1) ⟶ y k` is zero, so the map factors through a diagram whose value at `k` is the cofiber of
`y (k - 1) ⟶ y k`. This cofiber is in `P[2-k]`, and `n k` is in `Q[1-k]`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homEdge_naturality)
open LeanFormalizations.Quasicategories (IsZero leftMappingSpace
  exists_edge_of_homotopyCategory_hom)
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- A map out of the middle term of a fiber sequence factors through the last term if its
restriction to the first term factors through a zero object. -/
private theorem HasFiberSequence.exists_homMk_comp_eq (hC : IsStable C) {a x b w z : C _⦋0⦌}
    {f : Edge a x} {g : Edge x b} (hfg : HasFiberSequence f g) (φ : mk x ⟶ mk w) (hz : IsZero C z)
    (p : mk a ⟶ mk z) (q : mk z ⟶ mk w) (h : homMk f ≫ φ = p ≫ q) :
    ∃ ψ : mk b ⟶ mk w, homMk g ≫ ψ = φ := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  obtain ⟨e, rfl⟩ : ∃ e : Edge x w, homMk e = φ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨p, rfl⟩ : ∃ e : Edge a z, homMk e = p := exists_edge_of_homotopyCategory_hom p
  obtain ⟨q, rfl⟩ : ∃ e : Edge z w, homMk e = q := exists_edge_of_homotopyCategory_hom q
  obtain ⟨r, hr⟩ : ∃ r : Edge a w, homMk r = homMk f ≫ homMk e :=
    exists_edge_of_homotopyCategory_hom (homMk f ≫ homMk e)
  obtain ⟨σ, o, i, j, hσ, hs⟩ := hfg.op hC
  have ho : IsZero C.op o := hs.corners.2.2.1 ▸ hσ.1
  have hz' : IsZero C.op (SSet.opObjEquiv.symm z) := (isZero_op_iff z).2 hz
  obtain ⟨k⟩ := nonempty_iso_of_isZero hz' ho
  obtain ⟨χ, hχ, -⟩ := hσ.2.exists_hom hs.left hs.top hs.bottom hs.right (homMk (opEdge e))
    (homMk (opEdge q) ≫ k.hom) (by
      rw [homMk_opEdge_comp_iff.2 hr.symm, Category.assoc,
        hom_ext_of_isZero_left hz' (k.hom ≫ homMk j) (homMk (opEdge p)),
        homMk_opEdge_comp_iff.2 (h.symm.trans hr.symm)])
  obtain ⟨c, rfl⟩ : ∃ c : Edge (X := C.op) (SSet.opObjEquiv.symm w) (SSet.opObjEquiv.symm b),
      homMk c = χ := exists_edge_of_homotopyCategory_hom χ
  obtain ⟨c, rfl⟩ := opEdge_surjective c
  exact ⟨homMk c, homMk_opEdge_comp_iff.1 hχ⟩

private theorem lift_leftSquareInclusion :
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
        leftSquareInclusion.{u} =
      CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        outerSquareInclusion := by
  rw [leftSquareInclusion, outerSquareInclusion, CartesianMonoidalCategory.lift_map,
    CartesianMonoidalCategory.lift_map, SSet.const_comp, SSet.const_comp]
  rfl

/-- Let `l : x ⟶ y` and `k : y ⟶ z` be edges with composition `e`. The fibers `b` of `e` and `d` of
`k` and the cofiber `c` of `l` form a fiber sequence `b ⟶ d ⟶ c`. -/
private theorem HasFiberSequence.exists_of_comp (hC : IsStable C) {x y z c d : C _⦋0⦌}
    {l : Edge x y} {m : Edge y c} {j : Edge d y} {k : Edge y z} {e : Edge x z}
    (hl : HasFiberSequence l m) (hk : HasFiberSequence j k) (he : homMk l ≫ homMk k = homMk e) :
    ∃ (b : C _⦋0⦌) (i : Edge b x) (r : Edge b d) (s : Edge d c),
      HasFiberSequence i e ∧ HasFiberSequence r s := by
  obtain ⟨R, o, p, q, hR, hRs⟩ := hk
  have ho : IsZero C o := hRs.corners.2.2.1 ▸ hR.1
  obtain ⟨b, i', i, O, hO, hOs⟩ :=
    HasFiber.exists_isPullbackSquare (hC.hasFiber (SSet.yonedaEquiv.symm e.edge)) ho q
  obtain ⟨T, -, hTO, hT, h₁, h₂⟩ :=
    exists_prism_of_isPullbackSquare hOs hRs.swap ((isPullbackSquare_swap R).2 hR.2) he
  obtain ⟨b', r, i'', hTs⟩ := exists_isSquareWithSides_of_cospan h₁.symm h₂.symm
  obtain ⟨τ, o', p', q', hτ, hτs⟩ := hl
  obtain ⟨s, hs⟩ : ∃ s : Edge d c, homMk s = homMk j ≫ homMk m :=
    exists_edge_of_homotopyCategory_hom (homMk j ≫ homMk m)
  obtain ⟨U, p'', hU, hUs⟩ := (hT.2 hO).exists_paste hτ.2 hTs hτs hs.symm
  have hi : i''.edge = i.edge := SSet.yonedaEquiv.symm.injective <| by
    rw [hTs.top, hOs.top, ← hTO, ← Category.assoc, ← Category.assoc, lift_leftSquareInclusion]
  obtain rfl : b' = b := (i''.src_eq.symm.trans (congrArg _ hi)).trans i.src_eq
  refine ⟨b', i, r, s, ⟨_, o, i', q, ⟨?_, (isPullbackSquare_swap O).2 hO⟩, hOs.swap⟩,
    ⟨U, o', p'', q', ⟨?_, hU⟩, hUs⟩⟩
  · exact hOs.swap.corners.2.2.1.symm ▸ ho
  · rw [hUs.corners.2.2.1, ← hτs.corners.2.2.1]
    exact hτ.1

/-- The diagram `n ↦ x (n - 1)`. -/
private noncomputable abbrev delay (C : SSet.{u}) :
    (ihom intNerve).obj C ⟶ (ihom intNerve).obj C :=
  reindexDiagram C (fun n ↦ n - 1) fun _ _ h ↦ sub_le_sub_right h 1

/-- The maps `x (n - 1) ⟶ x n` form a natural transformation. The value at `n` of its cofiber is
the cofiber of `x (n - 1) ⟶ x n`. -/
private theorem exists_delay_homotopy (hC : IsStable C) :
    ∃ η : SSet.Homotopy (delay C) (𝟙 _), ∀ {x c : ((ihom intNerve).obj C) _⦋0⦌} (g : Edge _ c),
      HasFiberSequence (homEdge η x) g → ∀ n : ℤ, Nonempty (mk (towerValue c n) ≅
        mk ((hC.stepCofiber (sub_one_lt n).le).app (op ⦋0⦌) x)) := by
  have := hC.exists_homotopy_stepCofiber (fun n ↦ n - 1) id
    (fun _ _ h ↦ sub_le_sub_right h 1) monotone_id fun n ↦ (sub_one_lt n).le
  rwa [reindexDiagram_id] at this

/-- The maps from a diagram whose maps have cofibers in `P[2-n]` to a diagram `y` with `y n` in
`P[1-n]` and in `Q[1-n]` are zero. -/
private theorem subsingleton_hom_of_cofiberShift (hC : IsStable C) (h : IsTStructure P Q)
    {x y : ((ihom intNerve).obj C) _⦋0⦌} (hx : cofiberShift hC P 2 (mk x))
    (hy : diagonalShift P 1 (mk y)) (hy' : diagonalShift Q 1 (mk y)) :
    Subsingleton (mk x ⟶ mk y) := by
  have hE := hC.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hp := h.isTruncationPair_diagonalShift hC 1
  obtain ⟨z, hz⟩ := hE.1
  obtain ⟨η, hη⟩ := exists_delay_homotopy hC
  obtain ⟨c, g, hg⟩ := hE.exists_hasFiberSequence_right (homEdge η x)
  have hc : Subsingleton (mk c ⟶ mk y) := by
    refine hp.subsingleton_hom (diagonalShift_iff.2 fun n ↦ ?_) hy'
    exact (isClosedUnderIsomorphisms_shift hC h.1 _).of_iso (hη g hg n).some.symm (hx _ n _)
  have hd : Subsingleton (mk ((delay C).app (op ⦋0⦌) y) ⟶ mk y) := by
    refine hp.subsingleton_hom (diagonalShift_iff.2 fun n ↦ ?_) hy'
    refine Eq.mpr (congrArg (fun t ↦ shift P (1 + 1 - n) (mk t))
      (towerValue_reindexDiagram (fun n ↦ n - 1) _ y n)) ?_
    rw [show (1 + 1 - n : ℤ) = 1 - (n - 1) by ring]
    exact diagonalShift_iff.1 hy (n - 1)
  obtain ⟨p⟩ := nonempty_edge_of_isZero_right hz ((delay C).app (op ⦋0⦌) y)
  obtain ⟨q⟩ := nonempty_edge_of_isZero_left hz y
  have key (φ : mk x ⟶ mk y) : ∃ ψ : mk c ⟶ mk y, homMk g ≫ ψ = φ := by
    obtain ⟨e, rfl⟩ : ∃ e : Edge x y, homMk e = φ := exists_edge_of_homotopyCategory_hom φ
    refine hg.exists_homMk_comp_eq hE _ hz (homMk (e.map (delay C)) ≫ homMk p) (homMk q) ?_
    refine (homEdge_naturality η e).symm.trans ?_
    rw [Category.assoc]
    exact congrArg _ (hd.elim _ _)
  refine ⟨fun φ ψ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := key φ
  obtain ⟨ψ, rfl⟩ := key ψ
  rw [Subsingleton.elim φ ψ]

/-- The class `cofiberShift hC P c` is closed under finite colimits. -/
private theorem isStableUnderFiniteLimits_cofiberShift (hC : IsStable C) (h : IsTStructure P Q)
    (c : ℤ) : IsStableUnderFiniteLimits (oppositeObjectProperty (cofiberShift hC P c)) := by
  have hE := hC.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : ((ihom intNerve.{u}).obj C).op.Quasicategory := HigherToposTheory.quasicategory_op
  intro K _ q hq hK
  obtain ⟨x, hx⟩ := SSet.opObjEquiv.symm.surjective
    (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))
  rw [← hx, oppositeObjectProperty_mk]
  intro m n hmn
  have hF := (isExact_op_iff hE hC).2 (hC.isExact_stepCofiber hmn)
  have hq' := (preservesFiniteLimits_iff_isExact (isStable_op_iff.2 hE)
    (isStable_op_iff.2 hC)).2 hF K q hq
  have key := ((h.isTruncationPair hC (c - n)).opposite hC).isStableUnderFiniteLimits
    (isStable_op_iff.2 hC) _ hq' fun k ↦ ?_
  · have hx' : (q ≫ SSet.opFunctor.map (hC.stepCofiber hmn)).app (op ⦋0⦌)
        (simplicialLeftConeVertex K) =
          SSet.opObjEquiv.symm ((hC.stepCofiber hmn).app (op ⦋0⦌) x) :=
      congrArg ((SSet.opFunctor.map (hC.stepCofiber hmn)).app (op ⦋0⦌)) hx.symm
    exact (oppositeObjectProperty_mk _ _).1 (Eq.mp
      (congrArg (fun t ↦ oppositeObjectProperty (shift P (c - n)) (mk t)) hx') key)
  · obtain ⟨y, hy⟩ := SSet.opObjEquiv.symm.surjective
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)
    have hk := hK k
    rw [← hy, oppositeObjectProperty_mk] at hk
    have hy' : (simplicialLeftConeDiagram.app K ≫ q ≫
        SSet.opFunctor.map (hC.stepCofiber hmn)).app (op ⦋0⦌) k =
          SSet.opObjEquiv.symm ((hC.stepCofiber hmn).app (op ⦋0⦌) y) :=
      congrArg ((SSet.opFunctor.map (hC.stepCofiber hmn)).app (op ⦋0⦌)) hy.symm
    exact Eq.mpr (congrArg (fun t ↦ oppositeObjectProperty (shift P (c - n)) (mk t)) hy')
      ((oppositeObjectProperty_mk _ _).2 (hk m n hmn))

/-- The mapping spaces from a diagram whose maps have cofibers in `P[2-n]` to a diagram `y` with
`y n` in `P[1-n]` and in `Q[1-n]` are contractible. -/
private theorem isWeaklyContractible_of_cofiberShift (hC : IsStable C) (h : IsTStructure P Q)
    {x y : ((ihom intNerve).obj C) _⦋0⦌} (hx : cofiberShift hC P 2 (mk x))
    (hy : diagonalShift P 1 (mk y)) (hy' : diagonalShift Q 1 (mk y)) :
    IsWeaklyContractible (leftMappingSpace x y) := by
  have hE := hC.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom intNerve.{u}).obj C).op.Quasicategory := HigherToposTheory.quasicategory_op
  have hE' := isStable_op_iff.2 hE
  refine (isWeaklyContractible_leftMappingSpace_op_iff x y).1
    (isWeaklyContractible_leftMappingSpace_of_isStableUnderFiniteLimits hE'.exists_isInfinityLimit
      (isStableUnderFiniteLimits_cofiberShift hC h 2) (fun w hw ↦ ?_)
      ((oppositeObjectProperty_mk _ _).2 hx))
  obtain ⟨w, rfl⟩ := SSet.opObjEquiv.symm.surjective w
  rw [oppositeObjectProperty_mk] at hw
  have := subsingleton_hom_op_iff.2 (subsingleton_hom_of_cofiberShift hC h hw hy hy')
  obtain ⟨z, hz⟩ := hE'.1
  obtain ⟨e⟩ := nonempty_edge_of_isZero_right hz (SSet.opObjEquiv.symm y)
  obtain ⟨e'⟩ := nonempty_edge_of_isZero_left hz (SSet.opObjEquiv.symm w)
  exact ⟨⟨⟨homMk e ≫ homMk e'⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩

section Diagonal

variable {x y z : ((ihom intNerve).obj C) _⦋0⦌} {f : Edge x y} {g : Edge y z}

private theorem diagonalShift_middle (hC : IsStable C) (h : IsTStructure P Q) {c : ℤ}
    (hfg : HasFiberSequence f g) (hx : diagonalShift P c (mk x)) (hz : diagonalShift P c (mk z)) :
    diagonalShift P c (mk y) :=
  diagonalShift_iff.2 fun n ↦ by
    obtain ⟨f', g', hn⟩ := hfg.exists_towerValue hC n
    exact h.shift_middle hC hn (diagonalShift_iff.1 hx _) (diagonalShift_iff.1 hz _)

private theorem diagonalShift_right_last (hC : IsStable C) (h : IsTStructure P Q) {c : ℤ}
    (hfg : HasFiberSequence f g) (hx : diagonalShift Q c (mk x))
    (hy : diagonalShift Q (c + 1) (mk y)) : diagonalShift Q (c + 1) (mk z) :=
  diagonalShift_iff.2 fun n ↦ by
    obtain ⟨f', g', hn⟩ := hfg.exists_towerValue hC n
    have hy' := diagonalShift_iff.1 hy n
    rw [add_sub_right_comm] at hy' ⊢
    exact h.shift_right_last hC hn (diagonalShift_iff.1 hx _) hy'

private theorem diagonalShift_right_first (hC : IsStable C) (h : IsTStructure P Q) {c : ℤ}
    (hfg : HasFiberSequence f g) (hy : diagonalShift Q c (mk y))
    (hz : diagonalShift Q (c + 1) (mk z)) : diagonalShift Q c (mk x) :=
  diagonalShift_iff.2 fun n ↦ by
    obtain ⟨f', g', hn⟩ := hfg.exists_towerValue hC n
    have hz' := diagonalShift_iff.1 hz n
    rw [add_sub_right_comm] at hz'
    exact h.shift_right_first hC hn (diagonalShift_iff.1 hy _) hz'

private theorem diagonalShift_iff_of_isSuspension (hC : IsStable C) (h : IsTStructure P Q)
    {c : ℤ} (hxy : IsSuspension x y) :
    diagonalShift P (c + 1) (mk y) ↔ diagonalShift P c (mk x) := by
  have hE := hC.functorCategory intNerve.{u}
  rw [diagonalShift_iff, diagonalShift_iff]
  refine forall_congr' fun n ↦ ?_
  have hn := hxy.map hE hC (isExact_evalAtVertex hC (intVertex n))
  rw [evalAtVertex_app_eq_towerValue, evalAtVertex_app_eq_towerValue] at hn
  rw [add_sub_right_comm, ← shift_shift hC h.1]
  exact hn.shift_one_iff hC (isClosedUnderIsomorphisms_shift hC h.1 _)

private theorem diagonalShift_right_mono (hC : IsStable C) (h : IsTStructure P Q) {c d : ℤ}
    (hcd : c ≤ d) (hx : diagonalShift Q c (mk x)) : diagonalShift Q d (mk x) := fun n ↦
  h.shift_right_mono hC (sub_le_sub_right hcd _) _ (hx n)

private theorem diagonalShift_anti (hC : IsStable C) (h : IsTStructure P Q) {c d : ℤ}
    (hcd : c ≤ d) (hx : diagonalShift P d (mk x)) : diagonalShift P c (mk x) := fun n ↦
  h.shift_le_shift hC (sub_le_sub_right hcd _) _ (hx n)

private theorem cofiberShift_anti (hC : IsStable C) (h : IsTStructure P Q) {c d : ℤ}
    (hcd : c ≤ d) (hx : cofiberShift hC P d (mk x)) : cofiberShift hC P c (mk x) :=
  fun m n hmn ↦ h.shift_le_shift hC (sub_le_sub_right hcd _) _ (hx m n hmn)

end Diagonal

/-- The cofiber `w` of a map of towers has a fiber sequence `a ⟶ w ⟶ w'` in which `w'` is a tower
and `a n` lies in `C≥1-n` and in `C≤1-n` for each `n`. -/
theorem exists_tower_of_cofiber (hC : IsStable C) (h : IsTStructure P Q)
    {x y w : ((ihom intNerve).obj C) _⦋0⦌} {f : Edge x y} {g : Edge y w}
    (hfg : HasFiberSequence f g) (hx : x ∈ (leftCompletion Q).obj (op ⦋0⦌))
    (hy : y ∈ (leftCompletion Q).obj (op ⦋0⦌)) :
    ∃ (n w' : ((ihom intNerve).obj C) _⦋0⦌) (k : Edge n w) (r : Edge w w'),
      HasFiberSequence k r ∧ (diagonalShift P 1 (mk n) ∧ diagonalShift Q 1 (mk n)) ∧
        w' ∈ (leftCompletion Q).obj (op ⦋0⦌) := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [mem_leftCompletion_iff hC h] at hx hy
  obtain ⟨n, w', k, r, hkr, hn, hw'⟩ :=
    (h.isTruncationPair_diagonalShift hC 0).exists_hasFiberSequence w
  have hw : cofiberShift hC P 2 (mk w) :=
    h.cofiberShift_last hC hfg (cofiberShift_anti hC h one_le_two hx.2) hy.2
  have hwQ : diagonalShift Q 1 (mk w) := diagonalShift_right_last hC h hfg hx.1
    (diagonalShift_right_mono hC h zero_le_one hy.1)
  exact ⟨n, w', k, r, hkr, ⟨hn, diagonalShift_right_first hC h hkr hwQ
    (diagonalShift_right_mono hC h zero_le_two hw')⟩,
      h.mem_leftCompletion_of_hasFiberSequence hC hkr hn hw hw'⟩

/-- The fiber `x` of a map of towers has a fiber sequence `x' ⟶ x ⟶ n` in which `x'` is a tower
and `n` satisfies the two conditions of `isWeaklyContractible_of_cofiberShift`. -/
private theorem exists_tower_of_fiber (hC : IsStable C) (h : IsTStructure P Q)
    {x y z : ((ihom intNerve).obj C) _⦋0⦌} {f : Edge x y} {g : Edge y z}
    (hfg : HasFiberSequence f g) (hy : y ∈ (leftCompletion Q).obj (op ⦋0⦌))
    (hz : z ∈ (leftCompletion Q).obj (op ⦋0⦌)) :
    ∃ (x' n : ((ihom intNerve).obj C) _⦋0⦌) (k : Edge x' x) (r : Edge x n),
      HasFiberSequence k r ∧ (diagonalShift P 1 (mk n) ∧ diagonalShift Q 1 (mk n)) ∧
        x' ∈ (leftCompletion Q).obj (op ⦋0⦌) := by
  have hE := hC.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hp := h.isTruncationPair_diagonalShift hC 0
  rw [mem_leftCompletion_iff hC h] at hy hz
  have hx : diagonalShift Q 0 (mk x) :=
    diagonalShift_right_first hC h hfg hy.1 (diagonalShift_right_mono hC h zero_le_one hz.1)
  have hxP : cofiberShift hC P 1 (mk x) :=
    h.cofiberShift_first hC hfg (cofiberShift_anti hC h one_le_two hy.2) hz.2
  -- The cofibers of the maps of the diagram `n ↦ x (n - 1)` lie in `P[2-n]`.
  have hs : cofiberShift hC P 2 (mk ((delay C).app (op ⦋0⦌) x)) := by
    refine (cofiberShift_iff hC).2 fun m n hmn ↦ ?_
    obtain ⟨i⟩ := hC.nonempty_iso_stepCofiber_reindexDiagram (fun n ↦ n - 1)
      (fun _ _ h ↦ sub_le_sub_right h 1) x hmn
    refine (isClosedUnderIsomorphisms_shift hC h.1 _).of_iso i.symm ?_
    have := (cofiberShift_iff hC).1 hxP (m - 1) (n - 1) (sub_le_sub_right hmn 1)
    rwa [show (1 - (n - 1) : ℤ) = 2 - n by ring] at this
  obtain ⟨a, x', l₀, l, hl, ha, hx'⟩ := hp.exists_hasFiberSequence ((delay C).app (op ⦋0⦌) x)
  -- The map from this diagram to `x` factors through its truncation `x'`.
  obtain ⟨η, hη⟩ := exists_delay_homotopy hC
  obtain ⟨φ, hφ⟩ := (hp.bijective_homMk_comp hE hl ha hx' hx).2 (homMk (homEdge η x))
  obtain ⟨k, rfl⟩ : ∃ k : Edge x' x, homMk k = φ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨n, r, hr⟩ := hE.exists_hasFiberSequence_right k
  refine ⟨x', n, k, r, hr, ⟨?_, diagonalShift_right_last hC h hr hx'
    (diagonalShift_right_mono hC h zero_le_one hx)⟩,
      h.mem_leftCompletion_of_hasFiberSequence hC hl ha hs hx'⟩
  obtain ⟨d, j, hj, hd⟩ := hr.exists_rotate_back hE
  obtain ⟨c, t, ht, hc⟩ := hl.exists_rotate hE
  obtain ⟨b, i, r', s', hi, hrs⟩ := ht.exists_of_comp hE hj hφ
  obtain ⟨e, v, hv⟩ := hE.exists_hasFiberSequence_right (homEdge η x)
  have he : diagonalShift P (0 + 1) (mk e) := diagonalShift_iff.2 fun n ↦
    (isClosedUnderIsomorphisms_shift hC h.1 _).of_iso (hη v hv n).some.symm
      (hxP _ n (sub_one_lt n).le)
  have hb := (diagonalShift_iff_of_isSuspension hC h (hi.isSuspension hE hv)).1 he
  have hc' := (diagonalShift_iff_of_isSuspension hC h hc).2 ha
  exact (diagonalShift_iff_of_isSuspension hC h hd).2
    (diagonalShift_middle hC h hrs hb (diagonalShift_anti hC h (by decide) hc'))

/-- A zero object of the quasicategory of diagrams is a tower. -/
theorem IsTStructure.mem_leftCompletion_of_isZero (hC : IsStable C) (h : IsTStructure P Q)
    {z : ((ihom intNerve).obj C) _⦋0⦌} (hz : IsZero ((ihom intNerve).obj C) z) :
    z ∈ (leftCompletion Q).obj (op ⦋0⦌) := by
  have hE := hC.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine (mem_leftCompletion_iff hC h z).2
    ⟨(h.isTruncationPair_diagonalShift hC 0).right_of_isFinal hE hz.2,
      h.cofiberShift_of_diagonalShift hC ?_⟩
  exact ((h.isTruncationPair_diagonalShift hC 1).left_iff hE).2 fun b _ ↦
    ⟨hom_ext_of_isZero_left hz⟩

/-- **The left completion of a stable quasicategory with a t-structure is stable.** -/
theorem IsTStructure.isStable_leftCompletion (hC : IsStable C) (h : IsTStructure P Q) :
    IsStable (leftCompletion Q : SSet.{u}) := by
  have hE := hC.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hT (x : ((ihom intNerve.{u}).obj C) _⦋0⦌) : x ∈ (leftCompletion Q).obj (op ⦋0⦌) ↔
      IsTower Q ((SSet.functionSpaceVertexEquiv intNerve C).symm x) :=
    mem_fullSubcategory_obj_zero _ x
  refine hE.fullSubcategory_of_localizedCofibers
    (N := fun X ↦ diagonalShift P 1 X ∧ diagonalShift Q 1 X) (fun z hz ↦ (hT z).1 ?_)
    (fun n z hn hz ↦ ?_) (fun n z hn hz ↦ ?_) (fun σ hσ h₀ h₁ ↦ ?_) (fun σ hσ h₀ h₁ ↦ ?_)
  · exact h.mem_leftCompletion_of_isZero hC hz
  · exact (h.isTruncationPair_diagonalShift hC 0).isWeaklyContractible_leftMappingSpace hE hn.1
      ((mem_leftCompletion_iff hC h z).1 ((hT z).2 hz)).1
  · exact isWeaklyContractible_of_cofiberShift hC h
      ((mem_leftCompletion_iff hC h z).1 ((hT z).2 hz)).2 hn.1 hn.2
  · obtain ⟨f, g, hfg⟩ :=
      ((hE.isFiberSequence_iff_isCofiberSequence σ).2 hσ).exists_hasFiberSequence
    obtain ⟨n, w, k, r, hkr, hn, hw⟩ :=
      exists_tower_of_cofiber hC h hfg ((hT _).2 h₀) ((hT _).2 h₁)
    exact ⟨n, w, k, r, hkr, hn, (hT w).1 hw⟩
  · obtain ⟨f, g, hfg⟩ := hσ.exists_hasFiberSequence
    obtain ⟨x, n, k, r, hkr, hn, hx⟩ :=
      exists_tower_of_fiber hC h hfg ((hT _).2 h₀) ((hT _).2 h₁)
    exact ⟨x, n, k, r, hkr, hn, (hT x).1 hx⟩

end HigherAlgebra.Stable
