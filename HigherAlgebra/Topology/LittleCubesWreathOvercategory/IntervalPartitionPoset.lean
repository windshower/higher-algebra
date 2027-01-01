module

public import HigherAlgebra.Nerve.PosetContractibility
public import HigherToposTheory.Chapter1.WeakContractibility
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.QuillenTheoremA

/-!
# The interval partition poset `P` and cover contractibility

This module implements Lurie's poset `P` of finite unions of open intervals `I ⊆ (-1, 1)` equipped
with convex equivalence relations on `π₀(I)` (Higher Algebra, Construction 5.1.2.15), together with
weak contractibility of the cover posets `P_K` arising in Propositions 5.1.2.16 and 5.1.2.17.
-/

@[expose] public section

open CategoryTheory HigherToposTheory Limits MorphismProperty Opposite SSet
open HigherAlgebra.Nerve
open scoped Simplicial

universe u

namespace HigherAlgebra.Topology

noncomputable section

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.ContainsIdentities := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.RespectsIso := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- A subset `I ⊆ (-1, 1)` is a finite union of open intervals. -/
def IsFiniteOpenIntervalUnion (I : Set ℝ) : Prop :=
  I ⊆ Set.Ioo (-1 : ℝ) 1 ∧ ∃ s : Finset (ℝ × ℝ), I = ⋃ ab ∈ s, Set.Ioo ab.1 ab.2

/-- The type of subsets `I ⊆ (-1, 1)` that are finite unions of open intervals. -/
abbrev OpenIntervalUnion : Type :=
  { I : Set ℝ // IsFiniteOpenIntervalUnion I }

namespace OpenIntervalUnion

theorem isOpen (I : OpenIntervalUnion) : IsOpen I.1 := by
  obtain ⟨_, s, hI⟩ := I.2
  rw [hI]
  exact isOpen_biUnion fun _ _ ↦ isOpen_Ioo

theorem subset_Ioo (I : OpenIntervalUnion) : I.1 ⊆ Set.Ioo (-1 : ℝ) 1 :=
  I.2.1

/-- Intersection of two finite open-interval unions in `(-1, 1)`. -/
def inter (I J : OpenIntervalUnion) : OpenIntervalUnion :=
  ⟨I.1 ∩ J.1, by
    refine ⟨Set.inter_subset_left.trans I.2.1, ?_⟩
    obtain ⟨_, s, hs⟩ := I.2
    obtain ⟨_, t, ht⟩ := J.2
    classical
    refine ⟨(s ×ˢ t).image fun p ↦ (max p.1.1 p.2.1, min p.1.2 p.2.2), ?_⟩
    ext x
    rw [hs, ht]
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Finset.mem_image,
      Finset.mem_product, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨a, ha, hax₁, hax₂⟩, ⟨b, hb, hbx₁, hbx₂⟩⟩
      exact ⟨(max a.1 b.1, min a.2 b.2), ⟨(a, b), ⟨ha, hb⟩, rfl⟩,
        max_lt_iff.2 ⟨hax₁, hbx₁⟩, lt_min_iff.2 ⟨hax₂, hbx₂⟩⟩
    · rintro ⟨_, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, h₁, h₂⟩
      rw [max_lt_iff] at h₁
      rw [lt_min_iff] at h₂
      exact ⟨⟨a, ha, h₁.1, h₂.1⟩, ⟨b, hb, h₁.2, h₂.2⟩⟩⟩

/-- Two points of `I` lie in the same connected component of `I` iff the closed segment between
them is contained in `I`. -/
theorem connectedComponents_mk_eq_iff (I : OpenIntervalUnion) (x y : ↥I.1) :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      Set.uIcc x.1 y.1 ⊆ I.1 := by
  rw [ConnectedComponents.coe_eq_coe]
  constructor
  · intro h z hz
    have hconn : _root_.IsConnected (Subtype.val '' connectedComponent x) :=
      isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
    have hxmem : x.1 ∈ Subtype.val '' connectedComponent x :=
      ⟨x, mem_connectedComponent, rfl⟩
    have hymem : y.1 ∈ Subtype.val '' connectedComponent x :=
      ⟨y, h.symm ▸ mem_connectedComponent, rfl⟩
    have hzmem : z ∈ Subtype.val '' connectedComponent x :=
      hconn.isPreconnected.ordConnected.uIcc_subset hxmem hymem hz
    rcases hzmem with ⟨w, _, rfl⟩
    exact w.2
  · intro hsub
    let S : Set ↥I.1 := Subtype.val ⁻¹' Set.uIcc x.1 y.1
    have hSconn : _root_.IsPreconnected S := by
      have h1 : _root_.IsPreconnected (Set.uIcc x.1 y.1) := isPreconnected_uIcc
      have heq : S = (fun z : Set.uIcc x.1 y.1 ↦ (⟨z.1, hsub z.2⟩ : ↥I.1)) '' Set.univ := by
        ext ⟨w, hw⟩
        simp only [S, Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and, Subtype.mk.injEq]
        exact ⟨fun h ↦ ⟨⟨w, h⟩, rfl⟩, fun ⟨⟨_, h⟩, he⟩ ↦ he ▸ h⟩
      rw [heq]
      have : PreconnectedSpace (Set.uIcc x.1 y.1) := isPreconnected_iff_preconnectedSpace.1 h1
      exact isPreconnected_univ.image _ (Continuous.subtype_mk continuous_subtype_val _).continuousOn
    have hxS : x ∈ S := Set.left_mem_uIcc
    have hyS : y ∈ S := Set.right_mem_uIcc
    have hsubC : S ⊆ connectedComponent x := hSconn.subset_connectedComponent hxS
    exact connectedComponent_eq (hsubC hyS)

/-- Every connected component of `I` is an open interval `Set.Ioo a b` with `-1 ≤ a < b ≤ 1`. -/
theorem exists_Ioo_of_connectedComponent (I : OpenIntervalUnion) (c : ConnectedComponents ↥I.1) :
    ∃ a b : ℝ, -1 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}) : Set ℝ) = Set.Ioo a b := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  let U : Set ℝ := Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
  have hU_eq : U = Subtype.val '' connectedComponent x := by
    ext z
    simp only [U, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff,
      ConnectedComponents.coe_eq_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw ▸ mem_connectedComponent, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, (connectedComponent_eq hw).symm, rfl⟩
  have hU_nonempty : U.Nonempty := ⟨x.1, x, rfl, rfl⟩
  have hU_sub : U ⊆ Set.Ioo (-1 : ℝ) 1 := by
    rintro z ⟨w, _, rfl⟩; exact I.subset_Ioo w.2
  have hU_bddBelow : BddBelow U := ⟨-1, fun z hz ↦ le_of_lt (hU_sub hz).1⟩
  have hU_bddAbove : BddAbove U := ⟨1, fun z hz ↦ le_of_lt (hU_sub hz).2⟩
  have hU_conn : _root_.IsPreconnected U := by
    rw [hU_eq]
    exact isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro z ⟨w, hw, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 I.isOpen w.1 w.2
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    have hyI : y ∈ I.1 := hball hy
    refine ⟨⟨y, hyI⟩, ?_, rfl⟩
    have hwx : ConnectedComponents.mk w = ConnectedComponents.mk x := hw
    refine Eq.trans ?_ hwx
    apply (I.connectedComponents_mk_eq_iff _ _).2
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at hy ⊢ <;> constructor <;> linarith
  let a : ℝ := sInf U
  let b : ℝ := sSup U
  have ha_ge : -1 ≤ a := le_csInf hU_nonempty fun z hz ↦ le_of_lt (hU_sub hz).1
  have hb_le : b ≤ 1 := csSup_le hU_nonempty fun z hz ↦ le_of_lt (hU_sub hz).2
  have ha_not_mem : a ∉ U := by
    intro ha
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU_open a ha
    have hmem : a - ε / 2 ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show a - ε / 2 - a = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
      linarith)
    have hle : a ≤ a - ε / 2 := csInf_le hU_bddBelow hmem
    linarith
  have hb_not_mem : b ∉ U := by
    intro hb
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU_open b hb
    have hmem : b + ε / 2 ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show b + ε / 2 - b = ε / 2 by ring, abs_of_pos (half_pos hε)]
      linarith)
    have hle : b + ε / 2 ≤ b := le_csSup hU_bddAbove hmem
    linarith
  have hU_Ioo : U = Set.Ioo a b := by
    ext z
    constructor
    · intro hz
      refine ⟨lt_of_le_of_ne (csInf_le hU_bddBelow hz) fun h ↦ ha_not_mem (h ▸ hz),
        lt_of_le_of_ne (le_csSup hU_bddAbove hz) fun h ↦ hb_not_mem (h ▸ hz)⟩
    · rintro ⟨hz₁, hz₂⟩
      obtain ⟨u, hu, huz⟩ := exists_lt_of_csInf_lt hU_nonempty hz₁
      obtain ⟨v, hv, hzv⟩ := exists_lt_of_lt_csSup hU_nonempty hz₂
      exact hU_conn.ordConnected.out hu hv ⟨le_of_lt huz, le_of_lt hzv⟩
  have hab : a < b := by
    have hxIoo : x.1 ∈ Set.Ioo a b := hU_Ioo ▸ ⟨x, rfl, rfl⟩
    exact hxIoo.1.trans hxIoo.2
  exact ⟨a, b, ha_ge, hab, hb_le, hU_Ioo⟩

/-- Every finite union of open intervals has finitely many connected components. -/
instance finite_connectedComponents (I : OpenIntervalUnion) :
    Finite (ConnectedComponents ↥I.1) := by
  classical
  obtain ⟨_, s, hs⟩ := I.2
  let t : Finset (ℝ × ℝ) := s.filter fun ab ↦ ab.1 < ab.2
  let φ : ↥t → ConnectedComponents ↥I.1 := fun p ↦
    have hp : p.1 ∈ s ∧ p.1.1 < p.1.2 := Finset.mem_filter.1 p.2
    ConnectedComponents.mk ⟨(p.1.1 + p.1.2) / 2, by
      rw [hs]
      exact Set.mem_biUnion hp.1 ⟨by linarith, by linarith⟩⟩
  refine Finite.of_surjective φ fun c ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  have hx' : x ∈ ⋃ ab ∈ s, Set.Ioo ab.1 ab.2 := hs ▸ hx
  rw [Set.mem_iUnion₂] at hx'
  obtain ⟨ab, hab, hx1, hx2⟩ := hx'
  have hlt : ab.1 < ab.2 := hx1.trans hx2
  refine ⟨⟨ab, Finset.mem_filter.2 ⟨hab, hlt⟩⟩, ?_⟩
  apply (I.connectedComponents_mk_eq_iff _ _).2
  intro z hz
  rw [hs]
  refine Set.mem_biUnion hab ?_
  have hmid1 : ab.1 < (ab.1 + ab.2) / 2 := by linarith
  have hmid2 : (ab.1 + ab.2) / 2 < ab.2 := by linarith
  exact Set.ordConnected_Ioo.uIcc_subset ⟨hmid1, hmid2⟩ ⟨hx1, hx2⟩ hz

/-- Restrict a finite open-interval union `I` to the union of those connected components of `I`
that intersect a given subset `K ⊆ I`. -/
def restrictToMeeting (I : OpenIntervalUnion) (K : Set ℝ) : OpenIntervalUnion :=
  ⟨Set.ofPred fun x : ℝ ↦ ∃ hx : x ∈ I.1, ∃ y : ↥I.1, y.1 ∈ K ∧
      ConnectedComponents.mk ⟨x, hx⟩ = ConnectedComponents.mk y, by
    classical
    obtain ⟨hsub, s, hs⟩ := I.2
    refine ⟨fun x hx ↦ hsub hx.1, ?_⟩
    let t : Finset (ℝ × ℝ) := s.filter fun ab ↦
      ∃ z ∈ Set.Ioo ab.1 ab.2, ∃ hz : z ∈ I.1, ∃ y : ↥I.1, y.1 ∈ K ∧
        ConnectedComponents.mk ⟨z, hz⟩ = ConnectedComponents.mk y
    refine ⟨t, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, y, hyK, hxy⟩
      have hx' : x ∈ ⋃ ab ∈ s, Set.Ioo ab.1 ab.2 := hs ▸ hx
      rw [Set.mem_iUnion₂] at hx'
      obtain ⟨ab, hab, hxab⟩ := hx'
      refine Set.mem_biUnion (Finset.mem_filter.2 ⟨hab, x, hxab, hx, y, hyK, hxy⟩) hxab
    · intro hx
      rw [Set.mem_iUnion₂] at hx
      obtain ⟨ab, hab, hxab⟩ := hx
      obtain ⟨hab_s, z, hzab, hzI, y, hyK, hzy⟩ := Finset.mem_filter.1 hab
      have hxI : x ∈ I.1 := hs ▸ Set.mem_biUnion hab_s hxab
      refine ⟨hxI, y, hyK, ?_⟩
      refine Eq.trans ?_ hzy
      apply (I.connectedComponents_mk_eq_iff _ _).2
      intro w hw
      rw [hs]
      exact Set.mem_biUnion hab_s (Set.ordConnected_Ioo.uIcc_subset hxab hzab hw)⟩

theorem restrictToMeeting_subset (I : OpenIntervalUnion) (K : Set ℝ) :
    (I.restrictToMeeting K).1 ⊆ I.1 :=
  fun _ hx ↦ hx.1

theorem subset_restrictToMeeting (I : OpenIntervalUnion) {K : Set ℝ} (hK : K ⊆ I.1) :
    K ⊆ (I.restrictToMeeting K).1 :=
  fun x hx ↦ ⟨hK hx, ⟨x, hK hx⟩, hx, rfl⟩

theorem restrictToMeeting_connectedComponents_eq (I : OpenIntervalUnion) (K : Set ℝ)
    (x y : ↥(I.restrictToMeeting K).1) :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      ConnectedComponents.mk (⟨x.1, I.restrictToMeeting_subset K x.2⟩ : ↥I.1) =
        ConnectedComponents.mk (⟨y.1, I.restrictToMeeting_subset K y.2⟩ : ↥I.1) := by
  rw [connectedComponents_mk_eq_iff, connectedComponents_mk_eq_iff]
  constructor
  · exact fun h ↦ h.trans (I.restrictToMeeting_subset K)
  · intro h z hz
    obtain ⟨_, w, hwK, hxw⟩ := x.2
    refine ⟨h hz, w, hwK, ?_⟩
    refine Eq.trans ?_ hxw
    apply (I.connectedComponents_mk_eq_iff _ _).2
    intro u hu
    exact h (Set.ordConnected_uIcc.uIcc_subset hz Set.left_mem_uIcc hu)

end OpenIntervalUnion

/-- An element of Lurie's poset `P` (Higher Algebra, Construction 5.1.2.15): a finite union of open
intervals `I ⊆ (-1, 1)` equipped with a convex equivalence relation `rel` on `π₀(I)`. -/
@[ext]
structure IntervalPartition where
  carrier : OpenIntervalUnion
  rel : ConnectedComponents ↥carrier.1 → ConnectedComponents ↥carrier.1 → Prop
  equiv : Equivalence rel
  convex : ∀ (x y z : ↥carrier.1), x.1 < y.1 → y.1 < z.1 →
    rel (ConnectedComponents.mk x) (ConnectedComponents.mk z) →
    rel (ConnectedComponents.mk x) (ConnectedComponents.mk y)

instance : PartialOrder IntervalPartition where
  le p q := ∃ h : p.carrier.1 ⊆ q.carrier.1,
    ∀ (x y : ↥p.carrier.1),
      q.rel (ConnectedComponents.mk ⟨x.1, h x.2⟩) (ConnectedComponents.mk ⟨y.1, h y.2⟩) →
      p.rel (ConnectedComponents.mk x) (ConnectedComponents.mk y)
  le_refl p := ⟨Set.Subset.rfl, fun _ _ h ↦ h⟩
  le_trans p q r hpq hqr := ⟨hpq.1.trans hqr.1, fun x y h ↦ hpq.2 x y (hqr.2 ⟨x.1, hpq.1 x.2⟩ ⟨y.1, hpq.1 y.2⟩ h)⟩
  le_antisymm p q hpq hqp := by
    have hcar : p.carrier = q.carrier := Subtype.ext (Set.Subset.antisymm hpq.1 hqp.1)
    rcases p with ⟨c₁, r₁, e₁, cv₁⟩
    rcases q with ⟨c₂, r₂, e₂, cv₂⟩
    dsimp only at hcar hpq hqp
    subst hcar
    congr 1
    funext a b
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    exact propext ⟨fun h ↦ hqp.2 x y h, fun h ↦ hpq.2 x y h⟩

/-- Universe-lifted copy of `IntervalPartition` in `Type u`. -/
abbrev IntervalPartitionPoset : Type u :=
  ULift.{u} IntervalPartition

instance : PartialOrder IntervalPartitionPoset.{u} :=
  PartialOrder.lift ULift.down fun _ _ h ↦ ULift.ext h

section PosetContractibility

/-- Helper: a nonempty downward-directed (cofiltered) preorder has weakly contractible nerve. -/
theorem isWeaklyContractible_nerve_of_cofiltered {A : Type u} [Preorder A]
    (hne : Nonempty A) (hdir : ∀ a b : A, ∃ c : A, c ≤ a ∧ c ≤ b) :
    IsWeaklyContractible (nerve A) := by
  have : CategoryTheory.IsFiltered Aᵒᵖ :=
    { nonempty := ⟨op (Classical.arbitrary A)⟩
      cocone_objs := fun a b ↦ by
        obtain ⟨c, hca, hcb⟩ := hdir a.unop b.unop
        exact ⟨op c, (homOfLE hca).op, (homOfLE hcb).op, trivial⟩
      cocone_maps := fun a b f g ↦ ⟨b, 𝟙 b, Subsingleton.elim _ _⟩ }
  have hOp : IsWeaklyContractible (nerve Aᵒᵖ) :=
    isWeaklyContractible_nerve_of_isFiltered
  have hOp' : IsWeaklyContractible ((nerve A).op) :=
    (isWeaklyContractible_iff_of_iso (nerveOpIso A)).1 hOp
  have hPt : IsWeaklyContractible (Δ[0] : SSet.{u}) :=
    (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map (Δ[0] : SSet.{u})).2 (by
      have : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [this, CategoryTheory.Functor.map_id]; infer_instance)
  have hOpWe : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from ((nerve A).op)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1 hOp')
  have hSub0 : ∀ (m : SimplexCategoryᵒᵖ), Subsingleton ((Δ[0] : SSet.{u}).obj m) := fun m ↦
    ⟨fun x y ↦ stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun t ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm)))⟩
  let pt0 (m : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj m :=
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (OrderHom.const _ (0 : Fin 1)))
  let e : SSet.opFunctor.obj (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
    NatIso.ofComponents (fun n ↦
      { hom := TypeCat.ofHom fun _ ↦ pt0 n
        inv := TypeCat.ofHom fun _ ↦ pt0 (op (SimplexCategory.rev.obj n.unop))
        hom_inv_id := by ext x; exact (hSub0 _).elim _ _
        inv_hom_id := by ext x; exact (hSub0 _).elim _ _ })
      (fun _ ↦ by ext x; exact (hSub0 _).elim _ _)
  have hcomp : SSet.opFunctor.map (stdSimplex.isTerminalObj₀.from (nerve A)) ≫ e.hom =
      stdSimplex.isTerminalObj₀.from ((nerve A).op) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hwe : simplicialGeometricWeakEquivalences
      (SSet.opFunctor.map (stdSimplex.isTerminalObj₀.from (nerve A))) :=
    simplicialGeometricWeakEquivalences.of_postcomp _ e.hom
      (simplicialGeometricWeakEquivalences.of_isIso e.hom) (hcomp.symm ▸ hOpWe)
  have hwe' : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from (nerve A)) :=
    (simplicialGeometricWeakEquivalences_opFunctor_map_iff
      (stdSimplex.isTerminalObj₀.from (nerve A))).1 hwe
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hwe').2 hPt

/-- Helper: given a finite family of compact intervals `[lo s, hi s] ⊆ (-1, 1)`, there exists an
open-interval union containing `⋃ s, [lo s, hi s]` that separates distinct connected components. -/
private lemma exists_separating_openIntervalUnion {S : Type u} [Finite S]
    (lo hi : S → ℝ) (hlo : ∀ s, -1 < lo s) (hle : ∀ s, lo s ≤ hi s) (hhi : ∀ s, hi s < 1) :
    ∃ (I : OpenIntervalUnion) (hI : ∀ s, Set.Icc (lo s) (hi s) ⊆ I.1),
      (∀ x : ↥I.1, ∃ s, ∃ (y : ℝ) (hy : y ∈ Set.Icc (lo s) (hi s)),
        ConnectedComponents.mk x = ConnectedComponents.mk ⟨y, hI s hy⟩) ∧
      ∀ (s₁ s₂ : S) (h₁ : lo s₁ ∈ I.1) (h₂ : lo s₂ ∈ I.1),
        ConnectedComponents.mk (⟨lo s₁, h₁⟩ : ↥I.1) = ConnectedComponents.mk ⟨lo s₂, h₂⟩ →
        connectedComponentIn (⋃ s, Set.Icc (lo s) (hi s)) (lo s₁) =
          connectedComponentIn (⋃ s, Set.Icc (lo s) (hi s)) (lo s₂) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let K : Set ℝ := ⋃ s : S, Set.Icc (lo s) (hi s)
  have hK_sub : K ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro x hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨s, hs1, hs2⟩ := hx
    exact ⟨lt_of_lt_of_le (hlo s) hs1, lt_of_le_of_lt hs2 (hhi s)⟩
  have hgap : ∀ s₁ s₂ : S,
      connectedComponentIn K (lo s₁) ≠ connectedComponentIn K (lo s₂) →
      ∃ g ∈ Set.Ioo (-1 : ℝ) 1, g ∉ K ∧
        (lo s₁ < g ∧ g < lo s₂ ∨ lo s₂ < g ∧ g < lo s₁) := by
    intro s₁ s₂ hne
    have h1 : lo s₁ ∈ K := Set.mem_iUnion.2 ⟨s₁, Set.left_mem_Icc.2 (hle s₁)⟩
    have h2 : lo s₂ ∈ K := Set.mem_iUnion.2 ⟨s₂, Set.left_mem_Icc.2 (hle s₂)⟩
    have hnot : ¬ Set.uIcc (lo s₁) (lo s₂) ⊆ K := by
      intro hsub
      have hconn : _root_.IsPreconnected (Set.uIcc (lo s₁) (lo s₂)) := isPreconnected_uIcc
      have hmem : lo s₂ ∈ connectedComponentIn K (lo s₁) :=
        hconn.subset_connectedComponentIn Set.left_mem_uIcc hsub Set.right_mem_uIcc
      exact hne (connectedComponentIn_eq hmem)
    rw [Set.not_subset] at hnot
    obtain ⟨g, hg_uIcc, hg_notK⟩ := hnot
    have hg_ne1 : g ≠ lo s₁ := fun h ↦ hg_notK (h ▸ h1)
    have hg_ne2 : g ≠ lo s₂ := fun h ↦ hg_notK (h ▸ h2)
    have hg_Ioo : g ∈ Set.Ioo (-1 : ℝ) 1 :=
      Set.ordConnected_Ioo.uIcc_subset (hK_sub h1) (hK_sub h2) hg_uIcc
    refine ⟨g, hg_Ioo, hg_notK, ?_⟩
    rcases le_total (lo s₁) (lo s₂) with hle12 | hle21
    · rw [Set.uIcc_of_le hle12] at hg_uIcc
      exact Or.inl ⟨lt_of_le_of_ne hg_uIcc.1 hg_ne1.symm, lt_of_le_of_ne hg_uIcc.2 hg_ne2⟩
    · rw [Set.uIcc_of_ge hle21] at hg_uIcc
      exact Or.inr ⟨lt_of_le_of_ne hg_uIcc.1 hg_ne2.symm, lt_of_le_of_ne hg_uIcc.2 hg_ne1⟩
  let badPairs : Finset (S × S) :=
    Finset.univ.filter fun p ↦ connectedComponentIn K (lo p.1) ≠ connectedComponentIn K (lo p.2)
  let gapPt (p : S × S) : ℝ :=
    if h : connectedComponentIn K (lo p.1) ≠ connectedComponentIn K (lo p.2) then
      (hgap p.1 p.2 h).choose
    else 1
  let B : Finset ℝ := insert (-1) (insert 1 (badPairs.image gapPt))
  have hB_disj : ∀ b ∈ B, b ∉ K := by
    intro b hb
    simp only [B, Finset.mem_insert, Finset.mem_image] at hb
    rcases hb with rfl | rfl | ⟨p, hp, rfl⟩
    · intro h; exact absurd (hK_sub h).1 (lt_irrefl _)
    · intro h; exact absurd (hK_sub h).2 (lt_irrefl _)
    · have hp' : connectedComponentIn K (lo p.1) ≠ connectedComponentIn K (lo p.2) :=
        (Finset.mem_filter.1 hp).2
      dsimp only [gapPt]
      split_ifs
      exact (hgap p.1 p.2 hp').choose_spec.2.1
  have hε_exists : ∃ ε > (0 : ℝ), ∀ s : S, ∀ b ∈ B, b ∉ Set.Ioo (lo s - ε) (hi s + ε) := by
    have hpos : ∀ (s : S) (b : ℝ), b ∈ B → ∃ δ > (0 : ℝ), b ∉ Set.Ioo (lo s - δ) (hi s + δ) := by
      intro s b hb
      have hb_not : b ∉ Set.Icc (lo s) (hi s) := fun h ↦ hB_disj b hb (Set.mem_iUnion.2 ⟨s, h⟩)
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb_not
      rcases hb_not with hlt | hgt
      · refine ⟨(lo s - b) / 2, by linarith, fun h ↦ by linarith [h.1]⟩
      · refine ⟨(b - hi s) / 2, by linarith, fun h ↦ by linarith [h.2]⟩
    let pairs : Finset (S × ↥B) := Finset.univ
    by_cases hne : pairs.Nonempty
    · let δf (q : S × ↥B) : ℝ := (hpos q.1 q.2.1 q.2.2).choose
      refine ⟨pairs.inf' hne δf, (Finset.lt_inf'_iff hne).2 fun q _ ↦ (hpos q.1 q.2.1 q.2.2).choose_spec.1,
        fun s b hb hmem ↦ ?_⟩
      have hleδ : pairs.inf' hne δf ≤ δf (s, ⟨b, hb⟩) := Finset.inf'_le δf (Finset.mem_univ _)
      exact (hpos s b hb).choose_spec.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    · refine ⟨1, zero_lt_one, fun s b hb _ ↦ hne ⟨(s, ⟨b, hb⟩), Finset.mem_univ _⟩⟩
  obtain ⟨ε, hε, hε_avoid⟩ := hε_exists
  let I : OpenIntervalUnion :=
    ⟨⋃ s : S, Set.Ioo (lo s - ε) (hi s + ε), by
      refine ⟨?_, Finset.univ.image fun s ↦ (lo s - ε, hi s + ε), ?_⟩
      · intro x hx
        rw [Set.mem_iUnion] at hx
        obtain ⟨s, hx1, hx2⟩ := hx
        have h1 : (-1 : ℝ) ∉ Set.Ioo (lo s - ε) (hi s + ε) :=
          hε_avoid s (-1) (Finset.mem_insert_self _ _)
        have h2 : (1 : ℝ) ∉ Set.Ioo (lo s - ε) (hi s + ε) :=
          hε_avoid s 1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hlo_ge : -1 ≤ lo s - ε := by
          by_contra hlt; push Not at hlt
          exact h1 ⟨hlt, by linarith [hlo s, hle s]⟩
        have hhi_le : hi s + ε ≤ 1 := by
          by_contra hlt; push Not at hlt
          exact h2 ⟨by linarith [hhi s, hle s], hlt⟩
        exact ⟨by linarith, by linarith⟩
      · ext x
        simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop]
        exact ⟨fun ⟨s, h⟩ ↦ ⟨(lo s - ε, hi s + ε), ⟨s, rfl⟩, h⟩,
          fun ⟨_, ⟨s, rfl⟩, h⟩ ↦ ⟨s, h⟩⟩⟩
  have hK_sub_I : ∀ s, Set.Icc (lo s) (hi s) ⊆ I.1 := fun s x hx ↦
    Set.mem_iUnion.2 ⟨s, by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨I, hK_sub_I, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    have hx' : x ∈ ⋃ s : S, Set.Ioo (lo s - ε) (hi s + ε) := hx
    rw [Set.mem_iUnion] at hx'
    obtain ⟨s, hx1, hx2⟩ := hx'
    refine ⟨s, lo s, Set.left_mem_Icc.2 (hle s), ?_⟩
    apply (I.connectedComponents_mk_eq_iff _ _).2
    intro z hz
    refine Set.mem_iUnion.2 ⟨s, ?_⟩
    exact Set.ordConnected_Ioo.uIcc_subset ⟨hx1, hx2⟩ ⟨by linarith, by linarith [hle s]⟩ hz
  · intro s₁ s₂ h₁ h₂ hcc
    by_contra hne
    have hsub : Set.uIcc (lo s₁) (lo s₂) ⊆ I.1 := (I.connectedComponents_mk_eq_iff _ _).1 hcc
    have hg_memB : gapPt (s₁, s₂) ∈ B :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨(s₁, s₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, rfl⟩))
    have hg_spec := (hgap s₁ s₂ hne).choose_spec
    have hg_eq : gapPt (s₁, s₂) = (hgap s₁ s₂ hne).choose := by
      dsimp only [gapPt]
      split_ifs with h'
      · rfl
      · exact absurd hne h'
    have hg_uIcc : gapPt (s₁, s₂) ∈ Set.uIcc (lo s₁) (lo s₂) := by
      rw [hg_eq]
      rcases hg_spec.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.Icc_subset_uIcc ⟨le_of_lt h1, le_of_lt h2⟩
      · exact Set.Icc_subset_uIcc' ⟨le_of_lt h1, le_of_lt h2⟩
    have hg_in_I : gapPt (s₁, s₂) ∈ I.1 := hsub hg_uIcc
    rw [Set.mem_iUnion] at hg_in_I
    obtain ⟨s, hs⟩ := hg_in_I
    exact hε_avoid s (gapPt (s₁, s₂)) hg_memB hs

/-- Core contractibility theorem for Propositions 5.1.2.16 and 5.1.2.17:
Given a finite index type `S`, compact intervals `[lo s, hi s] ⊆ (-1, 1)`, and a conflict relation
`Conflict : S → S → Prop`, the subposet `P_K ⊆ IntervalPartitionPoset` of pairs `(I, ∼)` containing
every `[lo s, hi s]` and never relating conflicting indices has weakly contractible nerve whenever
it is nonempty. -/
theorem isWeaklyContractible_nerve_intervalPartitionCover {S : Type u} [Finite S]
    (lo hi : S → ℝ) (hlo : ∀ s, -1 < lo s) (hle : ∀ s, lo s ≤ hi s) (hhi : ∀ s, hi s < 1)
    (Conflict : S → S → Prop)
    (hne : Nonempty { p : IntervalPartitionPoset.{u} //
      (∀ s, Set.Icc (lo s) (hi s) ⊆ p.down.carrier.1) ∧
      ∀ (s₁ s₂ : S) (h₁ : lo s₁ ∈ p.down.carrier.1) (h₂ : lo s₂ ∈ p.down.carrier.1),
        p.down.rel (ConnectedComponents.mk ⟨lo s₁, h₁⟩) (ConnectedComponents.mk ⟨lo s₂, h₂⟩) →
        ¬ Conflict s₁ s₂ }) :
    IsWeaklyContractible (nerve { p : IntervalPartitionPoset.{u} //
      (∀ s, Set.Icc (lo s) (hi s) ⊆ p.down.carrier.1) ∧
      ∀ (s₁ s₂ : S) (h₁ : lo s₁ ∈ p.down.carrier.1) (h₂ : lo s₂ ∈ p.down.carrier.1),
        p.down.rel (ConnectedComponents.mk ⟨lo s₁, h₁⟩) (ConnectedComponents.mk ⟨lo s₂, h₂⟩) →
        ¬ Conflict s₁ s₂ }) := by
  classical
  let K : Set ℝ := ⋃ s : S, Set.Icc (lo s) (hi s)
  let PK : Set IntervalPartitionPoset.{u} :=
    { p | (∀ s, Set.Icc (lo s) (hi s) ⊆ p.down.carrier.1) ∧
      ∀ (s₁ s₂ : S) (h₁ : lo s₁ ∈ p.down.carrier.1) (h₂ : lo s₂ ∈ p.down.carrier.1),
        p.down.rel (ConnectedComponents.mk ⟨lo s₁, h₁⟩) (ConnectedComponents.mk ⟨lo s₂, h₂⟩) →
        ¬ Conflict s₁ s₂ }
  let PK0 : Set IntervalPartitionPoset.{u} :=
    { p | p ∈ PK ∧ ∀ x : ↥p.down.carrier.1, ∃ y : ↥p.down.carrier.1, y.1 ∈ K ∧
      ConnectedComponents.mk x = ConnectedComponents.mk y }
  have hPK0_sub : PK0 ⊆ PK := fun _ h ↦ h.1
  have hPK0_iff : IsWeaklyContractible (nerve PK0) ↔ IsWeaklyContractible (nerve PK) := by
    refine isWeaklyContractible_nerve_iff_of_forall_le hPK0_sub fun p hp ↦ ?_
    let I₀ := p.down.carrier.restrictToMeeting K
    have hK_sub_p : K ⊆ p.down.carrier.1 := by
      intro x hx; rw [Set.mem_iUnion] at hx; obtain ⟨s, hs⟩ := hx; exact hp.1 s hs
    have hI₀_sub : I₀.1 ⊆ p.down.carrier.1 := p.down.carrier.restrictToMeeting_subset K
    have hK_sub_I₀ : K ⊆ I₀.1 := p.down.carrier.subset_restrictToMeeting hK_sub_p
    let r₀ : ConnectedComponents ↥I₀.1 → ConnectedComponents ↥I₀.1 → Prop := fun a b ↦
      ∃ x y : ↥I₀.1, ConnectedComponents.mk x = a ∧ ConnectedComponents.mk y = b ∧
        p.down.rel (ConnectedComponents.mk ⟨x.1, hI₀_sub x.2⟩)
          (ConnectedComponents.mk ⟨y.1, hI₀_sub y.2⟩)
    have hr₀_mk (x y : ↥I₀.1) :
        r₀ (ConnectedComponents.mk x) (ConnectedComponents.mk y) ↔
          p.down.rel (ConnectedComponents.mk ⟨x.1, hI₀_sub x.2⟩)
            (ConnectedComponents.mk ⟨y.1, hI₀_sub y.2⟩) := by
      constructor
      · rintro ⟨x', y', hx', hy', hrel⟩
        have h1 := (p.down.carrier.restrictToMeeting_connectedComponents_eq K x' x).1 hx'
        have h2 := (p.down.carrier.restrictToMeeting_connectedComponents_eq K y' y).1 hy'
        rwa [← h1, ← h2]
      · exact fun h ↦ ⟨x, y, rfl, rfl, h⟩
    let q₀ : IntervalPartitionPoset.{u} := ULift.up
      { carrier := I₀
        rel := r₀
        equiv :=
          { refl := fun a ↦ by
              obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
              exact (hr₀_mk x x).2 (p.down.equiv.refl _)
            symm := fun {a b} h ↦ by
              obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
              obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
              exact (hr₀_mk y x).2 (p.down.equiv.symm ((hr₀_mk x y).1 h))
            trans := fun {a b c} h₁ h₂ ↦ by
              obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
              obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
              obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
              exact (hr₀_mk x z).2 (p.down.equiv.trans ((hr₀_mk x y).1 h₁) ((hr₀_mk y z).1 h₂)) }
        convex := fun x y z hxy hyz hxz ↦
          (hr₀_mk x y).2 (p.down.convex ⟨x.1, hI₀_sub x.2⟩ ⟨y.1, hI₀_sub y.2⟩
            ⟨z.1, hI₀_sub z.2⟩ hxy hyz ((hr₀_mk x z).1 hxz)) }
    have hq₀_le : q₀ ≤ p := ⟨hI₀_sub, fun x y h ↦ (hr₀_mk x y).2 h⟩
    have hq₀_mem : q₀ ∈ PK0 := by
      refine ⟨⟨fun s x hx ↦ hK_sub_I₀ (Set.mem_iUnion.2 ⟨s, hx⟩), fun s₁ s₂ h₁ h₂ hrel ↦ ?_⟩, ?_⟩
      · exact hp.2 s₁ s₂ (hI₀_sub h₁) (hI₀_sub h₂) ((hr₀_mk ⟨lo s₁, h₁⟩ ⟨lo s₂, h₂⟩).1 hrel)
      · intro x
        obtain ⟨_, y, hyK, hxy⟩ := x.2
        refine ⟨⟨y.1, hK_sub_I₀ hyK⟩, hyK, ?_⟩
        exact (p.down.carrier.restrictToMeeting_connectedComponents_eq K x ⟨y.1, hK_sub_I₀ hyK⟩).2 hxy
    refine isWeaklyContractible_nerve_of_isGreatest (p := q₀) ⟨⟨hq₀_mem, hq₀_le⟩, ?_⟩
    rintro q ⟨hq_mem, hq_le⟩
    have hq_sub_I₀ : q.down.carrier.1 ⊆ I₀.1 := by
      intro x hx
      obtain ⟨y, hyK, hxy⟩ := hq_mem.2 ⟨x, hx⟩
      refine ⟨hq_le.1 hx, ⟨y.1, hq_le.1 y.2⟩, hyK, ?_⟩
      exact (p.down.carrier.connectedComponents_mk_eq_iff _ _).2
        (((q.down.carrier.connectedComponents_mk_eq_iff _ _).1 hxy).trans hq_le.1)
    exact ⟨hq_sub_I₀, fun x y hrel ↦ hq_le.2 x y ((hr₀_mk ⟨x.1, hq_sub_I₀ x.2⟩ ⟨y.1, hq_sub_I₀ y.2⟩).1 hrel)⟩
  change IsWeaklyContractible (nerve PK)
  rw [← hPK0_iff]
  let Q : Type u :=
    { r : S → S → Prop //
      Equivalence r ∧
      (∀ s₁ s₂, connectedComponentIn K (lo s₁) = connectedComponentIn K (lo s₂) → r s₁ s₂) ∧
      (∀ s₁ s₂ s₃ x₁ x₂ x₃, x₁ ∈ Set.Icc (lo s₁) (hi s₁) → x₂ ∈ Set.Icc (lo s₂) (hi s₂) →
        x₃ ∈ Set.Icc (lo s₃) (hi s₃) → x₁ ≤ x₂ → x₂ ≤ x₃ → r s₁ s₃ → r s₁ s₂) ∧
      (∀ s₁ s₂, r s₁ s₂ → ¬ Conflict s₁ s₂) }
  let : PartialOrder Q :=
    { le := fun r₁ r₂ ↦ ∀ s₁ s₂, r₁.1 s₁ s₂ → r₂.1 s₁ s₂
      le_refl := fun _ _ _ h ↦ h
      le_trans := fun _ _ _ h₁ h₂ s₁ s₂ h ↦ h₂ s₁ s₂ (h₁ s₁ s₂ h)
      le_antisymm := fun r₁ r₂ h₁ h₂ ↦ Subtype.ext (funext fun s₁ ↦ funext fun s₂ ↦
        propext ⟨h₁ s₁ s₂, h₂ s₁ s₂⟩) }
  obtain ⟨⟨pStar, hpStar⟩⟩ := hne
  let rBot : Q :=
    ⟨fun s₁ s₂ ↦ connectedComponentIn K (lo s₁) = connectedComponentIn K (lo s₂),
      ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩,
      fun _ _ h ↦ h,
      fun s₁ s₂ s₃ x₁ x₂ x₃ hx₁ hx₂ hx₃ h12 h23 h13 ↦ by
        have hx1_cc : x₁ ∈ connectedComponentIn K (lo s₁) :=
          isPreconnected_Icc.subset_connectedComponentIn (Set.left_mem_Icc.2 (hle s₁))
            (Set.subset_iUnion (fun s ↦ Set.Icc (lo s) (hi s)) s₁) hx₁
        have hx3_cc : x₃ ∈ connectedComponentIn K (lo s₁) := by
          rw [h13]
          exact isPreconnected_Icc.subset_connectedComponentIn (Set.left_mem_Icc.2 (hle s₃))
            (Set.subset_iUnion (fun s ↦ Set.Icc (lo s) (hi s)) s₃) hx₃
        have hx2_cc : x₂ ∈ connectedComponentIn K (lo s₁) :=
          (isPreconnected_connectedComponentIn (F := K) (x := lo s₁)).ordConnected.out
            hx1_cc hx3_cc ⟨h12, h23⟩
        have hcc_eq : connectedComponentIn K (lo s₁) = connectedComponentIn K x₂ :=
          connectedComponentIn_eq hx2_cc
        have hx2_s2 : x₂ ∈ connectedComponentIn K (lo s₂) :=
          isPreconnected_Icc.subset_connectedComponentIn (Set.left_mem_Icc.2 (hle s₂))
            (Set.subset_iUnion (fun s ↦ Set.Icc (lo s) (hi s)) s₂) hx₂
        exact hcc_eq.trans (connectedComponentIn_eq hx2_s2).symm,
      fun s₁ s₂ hcc ↦ by
        have h1 : lo s₁ ∈ pStar.down.carrier.1 := hpStar.1 s₁ (Set.left_mem_Icc.2 (hle s₁))
        have h2 : lo s₂ ∈ pStar.down.carrier.1 := hpStar.1 s₂ (Set.left_mem_Icc.2 (hle s₂))
        have hK_sub : K ⊆ pStar.down.carrier.1 := by
          intro x hx; rw [Set.mem_iUnion] at hx; obtain ⟨s, hs⟩ := hx; exact hpStar.1 s hs
        have hlo2_in : lo s₂ ∈ connectedComponentIn K (lo s₁) :=
          hcc ▸ mem_connectedComponentIn (Set.mem_iUnion.2 ⟨s₂, Set.left_mem_Icc.2 (hle s₂)⟩)
        have hmk : ConnectedComponents.mk (⟨lo s₁, h1⟩ : ↥pStar.down.carrier.1) =
            ConnectedComponents.mk ⟨lo s₂, h2⟩ := by
          apply (pStar.down.carrier.connectedComponents_mk_eq_iff _ _).2
          intro z hz
          exact hK_sub (connectedComponentIn_subset K (lo s₁)
            ((isPreconnected_connectedComponentIn (F := K) (x := lo s₁)).ordConnected.uIcc_subset
              (mem_connectedComponentIn (Set.mem_iUnion.2 ⟨s₁, Set.left_mem_Icc.2 (hle s₁)⟩)) hlo2_in hz))
        exact hpStar.2 s₁ s₂ h1 h2 (hmk ▸ pStar.down.equiv.refl _)⟩
  have hlo_mem : ∀ p : ↥PK0, ∀ s : S, lo s ∈ p.1.down.carrier.1 :=
    fun p s ↦ p.2.1.1 s (Set.left_mem_Icc.2 (hle s))
  let μObj (p : ↥PK0) : Qᵒᵖ := op
    ⟨fun s₁ s₂ ↦ p.1.down.rel (ConnectedComponents.mk ⟨lo s₁, hlo_mem p s₁⟩)
        (ConnectedComponents.mk ⟨lo s₂, hlo_mem p s₂⟩),
      ⟨fun _ ↦ p.1.down.equiv.refl _,
       fun h ↦ p.1.down.equiv.symm h,
       fun h₁ h₂ ↦ p.1.down.equiv.trans h₁ h₂⟩,
      fun s₁ s₂ hcc ↦ by
        have hK_sub : K ⊆ p.1.down.carrier.1 := by
          intro x hx; rw [Set.mem_iUnion] at hx; obtain ⟨s, hs⟩ := hx; exact p.2.1.1 s hs
        have hlo2_in : lo s₂ ∈ connectedComponentIn K (lo s₁) :=
          hcc ▸ mem_connectedComponentIn (Set.mem_iUnion.2 ⟨s₂, Set.left_mem_Icc.2 (hle s₂)⟩)
        have hmk : ConnectedComponents.mk (⟨lo s₁, hlo_mem p s₁⟩ : ↥p.1.down.carrier.1) =
            ConnectedComponents.mk ⟨lo s₂, hlo_mem p s₂⟩ := by
          apply (p.1.down.carrier.connectedComponents_mk_eq_iff _ _).2
          intro z hz
          exact hK_sub (connectedComponentIn_subset K (lo s₁)
            ((isPreconnected_connectedComponentIn (F := K) (x := lo s₁)).ordConnected.uIcc_subset
              (mem_connectedComponentIn (Set.mem_iUnion.2 ⟨s₁, Set.left_mem_Icc.2 (hle s₁)⟩)) hlo2_in hz))
        dsimp only
        rw [hmk]
        exact p.1.down.equiv.refl _,
      fun s₁ s₂ s₃ x₁ x₂ x₃ hx₁ hx₂ hx₃ h12 h23 h13 ↦ by
        have hmk_eq : ∀ s x (hx : x ∈ Set.Icc (lo s) (hi s)),
            ConnectedComponents.mk (⟨x, p.2.1.1 s hx⟩ : ↥p.1.down.carrier.1) =
              ConnectedComponents.mk ⟨lo s, hlo_mem p s⟩ := by
          intro s x hx
          apply (p.1.down.carrier.connectedComponents_mk_eq_iff _ _).2
          intro z hz
          exact p.2.1.1 s (Set.ordConnected_Icc.uIcc_subset hx (Set.left_mem_Icc.2 (hle s)) hz)
        dsimp only at h13 ⊢
        rw [← hmk_eq s₁ x₁ hx₁, ← hmk_eq s₃ x₃ hx₃] at h13
        rw [← hmk_eq s₁ x₁ hx₁, ← hmk_eq s₂ x₂ hx₂]
        rcases eq_or_lt_of_le h12 with rfl | h12'
        · exact p.1.down.equiv.refl _
        · rcases eq_or_lt_of_le h23 with rfl | h23'
          · exact h13
          · exact p.1.down.convex ⟨x₁, p.2.1.1 s₁ hx₁⟩ ⟨x₂, p.2.1.1 s₂ hx₂⟩
              ⟨x₃, p.2.1.1 s₃ hx₃⟩ h12' h23' h13,
      fun s₁ s₂ hrel ↦ p.2.1.2 s₁ s₂ (hlo_mem p s₁) (hlo_mem p s₂) hrel⟩
  let μ : ↥PK0 ⥤ Qᵒᵖ :=
    { obj := μObj
      map := fun {p₁ p₂} f ↦
        have hle' : p₁.1 ≤ p₂.1 := leOfHom f
        (homOfLE fun s₁ s₂ hrel ↦ hle'.2 ⟨lo s₁, hlo_mem p₁ s₁⟩ ⟨lo s₂, hlo_mem p₁ s₂⟩ hrel).op }
  have hQ_contr : IsWeaklyContractible (nerve Qᵒᵖ) :=
    isWeaklyContractible_nerve_of_isTerminal (c := op rBot)
      (Limits.IsTerminal.ofUniqueHom
        (fun q ↦ (homOfLE fun s₁ s₂ hcc ↦ q.unop.2.2.1 s₁ s₂ hcc).op)
        fun _ _ ↦ Subsingleton.elim _ _)
  refine (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow μ
      fun q ↦ ?_)).2 hQ_contr
  let Fq : Set IntervalPartitionPoset.{u} :=
    { p | ∃ hp : p ∈ PK0, (μObj ⟨p, hp⟩).unop ≤ q.unop }
  let E : StructuredArrow q μ ⥤ ↥Fq :=
    { obj := fun x ↦ ⟨x.right.1, x.right.2, leOfHom x.hom.unop⟩
      map := fun f ↦ homOfLE (leOfHom f.right) }
  have : E.Faithful := ⟨fun _ ↦ StructuredArrow.ext _ _ (Subsingleton.elim _ _)⟩
  have : E.Full := ⟨fun f ↦ ⟨StructuredArrow.homMk (homOfLE (leOfHom f))
    (Subsingleton.elim _ _), Subsingleton.elim _ _⟩⟩
  have : E.EssSurj := ⟨fun p ↦
    ⟨StructuredArrow.mk (Y := (⟨p.1, p.2.1⟩ : ↥PK0)) (homOfLE p.2.2).op, ⟨Iso.refl _⟩⟩⟩
  have : E.IsEquivalence := {}
  rw [isWeaklyContractible_nerve_iff_of_isEquivalence E]
  refine isWeaklyContractible_nerve_of_cofiltered ?_ ?_
  · obtain ⟨I, hI_sub, hI_meet, hI_sep⟩ := exists_separating_openIntervalUnion lo hi hlo hle hhi
    let rI : ConnectedComponents ↥I.1 → ConnectedComponents ↥I.1 → Prop := fun a b ↦
      ∃ s₁ s₂ : S,
        ConnectedComponents.mk ⟨lo s₁, hI_sub s₁ (Set.left_mem_Icc.2 (hle s₁))⟩ = a ∧
        ConnectedComponents.mk ⟨lo s₂, hI_sub s₂ (Set.left_mem_Icc.2 (hle s₂))⟩ = b ∧
        q.unop.1 s₁ s₂
    have hloI : ∀ s : S, lo s ∈ I.1 := fun s ↦ hI_sub s (Set.left_mem_Icc.2 (hle s))
    have hrI_mk (s₁ s₂ : S) :
        rI (ConnectedComponents.mk ⟨lo s₁, hloI s₁⟩) (ConnectedComponents.mk ⟨lo s₂, hloI s₂⟩) ↔
          q.unop.1 s₁ s₂ := by
      constructor
      · rintro ⟨t₁, t₂, ht₁, ht₂, hq⟩
        have h1 : q.unop.1 s₁ t₁ := q.unop.2.2.1 s₁ t₁ (hI_sep s₁ t₁ (hloI s₁) (hloI t₁) ht₁.symm)
        have h2 : q.unop.1 t₂ s₂ := q.unop.2.2.1 t₂ s₂ (hI_sep t₂ s₂ (hloI t₂) (hloI s₂) ht₂)
        exact q.unop.2.1.trans (q.unop.2.1.trans h1 hq) h2
      · exact fun h ↦ ⟨s₁, s₂, rfl, rfl, h⟩
    have hsurj : ∀ a : ConnectedComponents ↥I.1, ∃ s : S,
        ConnectedComponents.mk ⟨lo s, hloI s⟩ = a := by
      intro a
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨s, y, hy, hxy⟩ := hI_meet x
      refine ⟨s, Eq.trans ?_ hxy.symm⟩
      apply (I.connectedComponents_mk_eq_iff _ _).2
      intro z hz
      exact hI_sub s (Set.ordConnected_Icc.uIcc_subset (Set.left_mem_Icc.2 (hle s)) hy hz)
    let p₀ : IntervalPartitionPoset.{u} := ULift.up
      { carrier := I
        rel := rI
        equiv :=
          { refl := fun a ↦ by
              obtain ⟨s, rfl⟩ := hsurj a
              exact (hrI_mk s s).2 (q.unop.2.1.refl s)
            symm := fun {a b} h ↦ by
              obtain ⟨s₁, rfl⟩ := hsurj a
              obtain ⟨s₂, rfl⟩ := hsurj b
              exact (hrI_mk s₂ s₁).2 (q.unop.2.1.symm ((hrI_mk s₁ s₂).1 h))
            trans := fun {a b c} h₁ h₂ ↦ by
              obtain ⟨s₁, rfl⟩ := hsurj a
              obtain ⟨s₂, rfl⟩ := hsurj b
              obtain ⟨s₃, rfl⟩ := hsurj c
              exact (hrI_mk s₁ s₃).2 (q.unop.2.1.trans ((hrI_mk s₁ s₂).1 h₁) ((hrI_mk s₂ s₃).1 h₂)) }
        convex := fun x y z hxy hyz hxz ↦ by
          obtain ⟨s₁, hs₁⟩ := hsurj (ConnectedComponents.mk x)
          obtain ⟨s₂, hs₂⟩ := hsurj (ConnectedComponents.mk y)
          obtain ⟨s₃, hs₃⟩ := hsurj (ConnectedComponents.mk z)
          rw [← hs₁, ← hs₃] at hxz
          rw [← hs₁, ← hs₂]
          by_cases h12 : ConnectedComponents.mk x = ConnectedComponents.mk y
          · rw [← hs₁, ← hs₂] at h12; rw [h12]; exact (hrI_mk s₂ s₂).2 (q.unop.2.1.refl s₂)
          by_cases h23 : ConnectedComponents.mk y = ConnectedComponents.mk z
          · rw [← hs₂, ← hs₃] at h23; rw [h23]; exact hxz
          have hord : ∀ (u v : ↥I.1) (t₁ t₂ : S),
              u.1 < v.1 →
              ConnectedComponents.mk u ≠ ConnectedComponents.mk v →
              ConnectedComponents.mk ⟨lo t₁, hloI t₁⟩ = ConnectedComponents.mk u →
              ConnectedComponents.mk ⟨lo t₂, hloI t₂⟩ = ConnectedComponents.mk v →
              lo t₁ ≤ lo t₂ := by
            intro u v t₁ t₂ huv hne_uv ht₁ ht₂
            by_contra hlt; push Not at hlt
            obtain ⟨a₁, b₁, _, _, _, hI₁⟩ := I.exists_Ioo_of_connectedComponent (ConnectedComponents.mk u)
            obtain ⟨a₂, b₂, _, _, _, hI₂⟩ := I.exists_Ioo_of_connectedComponent (ConnectedComponents.mk v)
            have hu1 : u.1 ∈ Set.Ioo a₁ b₁ := hI₁ ▸ ⟨u, rfl, rfl⟩
            have hv2 : v.1 ∈ Set.Ioo a₂ b₂ := hI₂ ▸ ⟨v, rfl, rfl⟩
            have ht1_mem : lo t₁ ∈ Set.Ioo a₁ b₁ := hI₁ ▸ ⟨⟨lo t₁, hloI t₁⟩, ht₁, rfl⟩
            have ht2_mem : lo t₂ ∈ Set.Ioo a₂ b₂ := hI₂ ▸ ⟨⟨lo t₂, hloI t₂⟩, ht₂, rfl⟩
            have hdisj : Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) := by
              rw [← hI₁, ← hI₂, Set.disjoint_left]
              rintro w ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hweq⟩
              have hw12 : w₁ = w₂ := Subtype.ext hweq.symm
              exact hne_uv (hw₁.symm.trans (hw12 ▸ hw₂))
            rcases lt_or_ge v.1 (lo t₁) with hlt' | hge'
            · exact Set.disjoint_left.1 hdisj ⟨hu1.1.trans huv, hlt'.trans ht1_mem.2⟩ hv2
            · exact Set.disjoint_left.1 hdisj ht1_mem ⟨ht2_mem.1.trans hlt, hge'.trans_lt hv2.2⟩
          have h12_le : lo s₁ ≤ lo s₂ := hord x y s₁ s₂ hxy h12 hs₁ hs₂
          have h23_le : lo s₂ ≤ lo s₃ := hord y z s₂ s₃ hyz h23 hs₂ hs₃
          exact (hrI_mk s₁ s₂).2 (q.unop.2.2.2.1 s₁ s₂ s₃ (lo s₁) (lo s₂) (lo s₃)
            (Set.left_mem_Icc.2 (hle s₁)) (Set.left_mem_Icc.2 (hle s₂))
            (Set.left_mem_Icc.2 (hle s₃)) h12_le h23_le ((hrI_mk s₁ s₃).1 hxz)) }
    have hp₀_PK0 : p₀ ∈ PK0 := by
      refine ⟨⟨hI_sub, fun s₁ s₂ h₁ h₂ hrel ↦
        q.unop.2.2.2.2 s₁ s₂ ((hrI_mk s₁ s₂).1 hrel)⟩, fun x ↦ ?_⟩
      obtain ⟨s, y, hy, hxy⟩ := hI_meet x
      exact ⟨⟨y, hI_sub s hy⟩, Set.mem_iUnion.2 ⟨s, hy⟩, hxy⟩
    exact ⟨⟨p₀, hp₀_PK0, fun s₁ s₂ hrel ↦ (hrI_mk s₁ s₂).1 hrel⟩⟩
  · rintro ⟨p₁, hp₁_PK0, hp₁_le⟩ ⟨p₂, hp₂_PK0, hp₂_le⟩
    let I12 := p₁.down.carrier.inter p₂.down.carrier
    have hK_sub_I12 : K ⊆ I12.1 := by
      intro x hx; rw [Set.mem_iUnion] at hx; obtain ⟨s, hs⟩ := hx
      exact ⟨hp₁_PK0.1.1 s hs, hp₂_PK0.1.1 s hs⟩
    let I₃ := I12.restrictToMeeting K
    have hI₃_sub_1 : I₃.1 ⊆ p₁.down.carrier.1 :=
      (I12.restrictToMeeting_subset K).trans Set.inter_subset_left
    have hI₃_sub_2 : I₃.1 ⊆ p₂.down.carrier.1 :=
      (I12.restrictToMeeting_subset K).trans Set.inter_subset_right
    have hK_sub_I₃ : K ⊆ I₃.1 := I12.subset_restrictToMeeting hK_sub_I12
    have hlo3 : ∀ s : S, lo s ∈ I₃.1 := fun s ↦ hK_sub_I₃ (Set.mem_iUnion.2 ⟨s, Set.left_mem_Icc.2 (hle s)⟩)
    have hsurj3 : ∀ a : ConnectedComponents ↥I₃.1, ∃ s : S,
        ConnectedComponents.mk ⟨lo s, hlo3 s⟩ = a := by
      intro a
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨_, y, hyK, hxy⟩ := x.2
      rw [Set.mem_iUnion] at hyK
      obtain ⟨s, hys⟩ := hyK
      have hxy' : ConnectedComponents.mk x = ConnectedComponents.mk ⟨y.1, hK_sub_I₃ (Set.mem_iUnion.2 ⟨s, hys⟩)⟩ :=
        (I12.restrictToMeeting_connectedComponents_eq K x ⟨y.1, hK_sub_I₃ (Set.mem_iUnion.2 ⟨s, hys⟩)⟩).2 hxy
      refine ⟨s, Eq.trans ?_ hxy'.symm⟩
      apply (I₃.connectedComponents_mk_eq_iff _ _).2
      intro z hz
      exact hK_sub_I₃ (Set.mem_iUnion.2 ⟨s, Set.ordConnected_Icc.uIcc_subset (Set.left_mem_Icc.2 (hle s)) hys hz⟩)
    have hsep3 : ∀ s₁ s₂ : S,
        ConnectedComponents.mk (⟨lo s₁, hlo3 s₁⟩ : ↥I₃.1) = ConnectedComponents.mk ⟨lo s₂, hlo3 s₂⟩ →
        q.unop.1 s₁ s₂ := by
      intro s₁ s₂ hcc
      have hcc1 : ConnectedComponents.mk (⟨lo s₁, hI₃_sub_1 (hlo3 s₁)⟩ : ↥p₁.down.carrier.1) =
          ConnectedComponents.mk ⟨lo s₂, hI₃_sub_1 (hlo3 s₂)⟩ :=
        (p₁.down.carrier.connectedComponents_mk_eq_iff _ _).2
          (((I₃.connectedComponents_mk_eq_iff _ _).1 hcc).trans hI₃_sub_1)
      apply hp₁_le s₁ s₂
      dsimp only [μObj]
      rw [hcc1]
      exact p₁.down.equiv.refl _
    let r₃ : ConnectedComponents ↥I₃.1 → ConnectedComponents ↥I₃.1 → Prop := fun a b ↦
      ∃ s₁ s₂ : S,
        ConnectedComponents.mk ⟨lo s₁, hlo3 s₁⟩ = a ∧
        ConnectedComponents.mk ⟨lo s₂, hlo3 s₂⟩ = b ∧
        q.unop.1 s₁ s₂
    have hr₃_mk (s₁ s₂ : S) :
        r₃ (ConnectedComponents.mk ⟨lo s₁, hlo3 s₁⟩) (ConnectedComponents.mk ⟨lo s₂, hlo3 s₂⟩) ↔
          q.unop.1 s₁ s₂ := by
      constructor
      · rintro ⟨t₁, t₂, ht₁, ht₂, hq⟩
        exact q.unop.2.1.trans (q.unop.2.1.trans (hsep3 s₁ t₁ ht₁.symm) hq) (hsep3 t₂ s₂ ht₂)
      · exact fun h ↦ ⟨s₁, s₂, rfl, rfl, h⟩
    let p₃ : IntervalPartitionPoset.{u} := ULift.up
      { carrier := I₃
        rel := r₃
        equiv :=
          { refl := fun a ↦ by
              obtain ⟨s, rfl⟩ := hsurj3 a
              exact (hr₃_mk s s).2 (q.unop.2.1.refl s)
            symm := fun {a b} h ↦ by
              obtain ⟨s₁, rfl⟩ := hsurj3 a
              obtain ⟨s₂, rfl⟩ := hsurj3 b
              exact (hr₃_mk s₂ s₁).2 (q.unop.2.1.symm ((hr₃_mk s₁ s₂).1 h))
            trans := fun {a b c} h₁ h₂ ↦ by
              obtain ⟨s₁, rfl⟩ := hsurj3 a
              obtain ⟨s₂, rfl⟩ := hsurj3 b
              obtain ⟨s₃, rfl⟩ := hsurj3 c
              exact (hr₃_mk s₁ s₃).2 (q.unop.2.1.trans ((hr₃_mk s₁ s₂).1 h₁) ((hr₃_mk s₂ s₃).1 h₂)) }
        convex := fun x y z hxy hyz hxz ↦ by
          obtain ⟨s₁, hs₁⟩ := hsurj3 (ConnectedComponents.mk x)
          obtain ⟨s₂, hs₂⟩ := hsurj3 (ConnectedComponents.mk y)
          obtain ⟨s₃, hs₃⟩ := hsurj3 (ConnectedComponents.mk z)
          rw [← hs₁, ← hs₃] at hxz
          rw [← hs₁, ← hs₂]
          by_cases h12 : ConnectedComponents.mk x = ConnectedComponents.mk y
          · rw [← hs₁, ← hs₂] at h12; rw [h12]; exact (hr₃_mk s₂ s₂).2 (q.unop.2.1.refl s₂)
          by_cases h23 : ConnectedComponents.mk y = ConnectedComponents.mk z
          · rw [← hs₂, ← hs₃] at h23; rw [h23]; exact hxz
          have hord : ∀ (u v : ↥I₃.1) (t₁ t₂ : S),
              u.1 < v.1 →
              ConnectedComponents.mk u ≠ ConnectedComponents.mk v →
              ConnectedComponents.mk ⟨lo t₁, hlo3 t₁⟩ = ConnectedComponents.mk u →
              ConnectedComponents.mk ⟨lo t₂, hlo3 t₂⟩ = ConnectedComponents.mk v →
              lo t₁ ≤ lo t₂ := by
            intro u v t₁ t₂ huv hne_uv ht₁ ht₂
            by_contra hlt; push Not at hlt
            obtain ⟨a₁, b₁, _, _, _, hI₁⟩ := I₃.exists_Ioo_of_connectedComponent (ConnectedComponents.mk u)
            obtain ⟨a₂, b₂, _, _, _, hI₂⟩ := I₃.exists_Ioo_of_connectedComponent (ConnectedComponents.mk v)
            have hu1 : u.1 ∈ Set.Ioo a₁ b₁ := hI₁ ▸ ⟨u, rfl, rfl⟩
            have hv2 : v.1 ∈ Set.Ioo a₂ b₂ := hI₂ ▸ ⟨v, rfl, rfl⟩
            have ht1_mem : lo t₁ ∈ Set.Ioo a₁ b₁ := hI₁ ▸ ⟨⟨lo t₁, hlo3 t₁⟩, ht₁, rfl⟩
            have ht2_mem : lo t₂ ∈ Set.Ioo a₂ b₂ := hI₂ ▸ ⟨⟨lo t₂, hlo3 t₂⟩, ht₂, rfl⟩
            have hdisj : Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) := by
              rw [← hI₁, ← hI₂, Set.disjoint_left]
              rintro w ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hweq⟩
              exact hne_uv (hw₁.symm.trans ((Subtype.ext hweq.symm : w₁ = w₂) ▸ hw₂))
            rcases lt_or_ge v.1 (lo t₁) with hlt' | hge'
            · exact Set.disjoint_left.1 hdisj ⟨hu1.1.trans huv, hlt'.trans ht1_mem.2⟩ hv2
            · exact Set.disjoint_left.1 hdisj ht1_mem ⟨ht2_mem.1.trans hlt, hge'.trans_lt hv2.2⟩
          exact (hr₃_mk s₁ s₂).2 (q.unop.2.2.2.1 s₁ s₂ s₃ (lo s₁) (lo s₂) (lo s₃)
            (Set.left_mem_Icc.2 (hle s₁)) (Set.left_mem_Icc.2 (hle s₂))
            (Set.left_mem_Icc.2 (hle s₃)) (hord x y s₁ s₂ hxy h12 hs₁ hs₂)
            (hord y z s₂ s₃ hyz h23 hs₂ hs₃) ((hr₃_mk s₁ s₃).1 hxz)) }
    have hp₃_PK0 : p₃ ∈ PK0 := by
      refine ⟨⟨fun s x hx ↦ hK_sub_I₃ (Set.mem_iUnion.2 ⟨s, hx⟩), fun s₁ s₂ h₁ h₂ hrel ↦
        q.unop.2.2.2.2 s₁ s₂ ((hr₃_mk s₁ s₂).1 hrel)⟩, fun x ↦ ?_⟩
      obtain ⟨s, hs⟩ := hsurj3 (ConnectedComponents.mk x)
      exact ⟨⟨lo s, hlo3 s⟩, Set.mem_iUnion.2 ⟨s, Set.left_mem_Icc.2 (hle s)⟩, hs.symm⟩
    refine ⟨⟨p₃, hp₃_PK0, fun s₁ s₂ hrel ↦ (hr₃_mk s₁ s₂).1 hrel⟩, ?_, ?_⟩
    · refine ⟨hI₃_sub_1, fun x y hrel ↦ ?_⟩
      obtain ⟨s₁, hs₁⟩ := hsurj3 (ConnectedComponents.mk x)
      obtain ⟨s₂, hs₂⟩ := hsurj3 (ConnectedComponents.mk y)
      rw [← hs₁, ← hs₂]
      apply (hr₃_mk s₁ s₂).2
      apply hp₁_le s₁ s₂
      have h1 : ConnectedComponents.mk (⟨lo s₁, hI₃_sub_1 (hlo3 s₁)⟩ : ↥p₁.down.carrier.1) =
          ConnectedComponents.mk ⟨x.1, hI₃_sub_1 x.2⟩ :=
        (p₁.down.carrier.connectedComponents_mk_eq_iff _ _).2
          (((I₃.connectedComponents_mk_eq_iff _ _).1 hs₁).trans hI₃_sub_1)
      have h2 : ConnectedComponents.mk (⟨lo s₂, hI₃_sub_1 (hlo3 s₂)⟩ : ↥p₁.down.carrier.1) =
          ConnectedComponents.mk ⟨y.1, hI₃_sub_1 y.2⟩ :=
        (p₁.down.carrier.connectedComponents_mk_eq_iff _ _).2
          (((I₃.connectedComponents_mk_eq_iff _ _).1 hs₂).trans hI₃_sub_1)
      dsimp only [μObj]
      rw [h1, h2]
      exact hrel
    · refine ⟨hI₃_sub_2, fun x y hrel ↦ ?_⟩
      obtain ⟨s₁, hs₁⟩ := hsurj3 (ConnectedComponents.mk x)
      obtain ⟨s₂, hs₂⟩ := hsurj3 (ConnectedComponents.mk y)
      rw [← hs₁, ← hs₂]
      apply (hr₃_mk s₁ s₂).2
      apply hp₂_le s₁ s₂
      have h1 : ConnectedComponents.mk (⟨lo s₁, hI₃_sub_2 (hlo3 s₁)⟩ : ↥p₂.down.carrier.1) =
          ConnectedComponents.mk ⟨x.1, hI₃_sub_2 x.2⟩ :=
        (p₂.down.carrier.connectedComponents_mk_eq_iff _ _).2
          (((I₃.connectedComponents_mk_eq_iff _ _).1 hs₁).trans hI₃_sub_2)
      have h2 : ConnectedComponents.mk (⟨lo s₂, hI₃_sub_2 (hlo3 s₂)⟩ : ↥p₂.down.carrier.1) =
          ConnectedComponents.mk ⟨y.1, hI₃_sub_2 y.2⟩ :=
        (p₂.down.carrier.connectedComponents_mk_eq_iff _ _).2
          (((I₃.connectedComponents_mk_eq_iff _ _).1 hs₂).trans hI₃_sub_2)
      dsimp only [μObj]
      rw [h1, h2]
      exact hrel

end PosetContractibility

end

end HigherAlgebra.Topology
