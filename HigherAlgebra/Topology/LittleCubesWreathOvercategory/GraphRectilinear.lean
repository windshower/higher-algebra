module

public import HigherAlgebra.Topology.RectilinearEmbeddings
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Graph-constrained rectilinear embeddings and configuration spaces

This module establishes a unified homotopy equivalence between graph-constrained rectilinear
embeddings into prescribed open boxes and the corresponding configuration spaces, generalizing
Higher Algebra, Lemma 5.1.1.3 to open subsets `I ⊆ (-1, 1)` and arbitrary compatibility relations.
-/

@[expose] public section

universe u

namespace HigherAlgebra.Topology

noncomputable section

private lemma continuous_finset_inf' {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (hs : s.Nonempty) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.inf' hs (fun a ↦ f a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x ↦ (insert a t).inf' hs (fun b ↦ f b x)) =
          (fun x ↦ min (f a x) (t.inf' ht (fun b ↦ f b x))) := by
        funext x; exact Finset.inf'_insert ht (fun b ↦ f b x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      simpa using hf a (Finset.mem_singleton_self a)

private lemma continuous_finset_sup' {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (hs : s.Nonempty) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.sup' hs (fun a ↦ f a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x ↦ (insert a t).sup' hs (fun b ↦ f b x)) =
          (fun x ↦ max (f a x) (t.sup' ht (fun b ↦ f b x))) := by
        funext x; exact Finset.sup'_insert ht (fun b ↦ f b x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      simpa using hf a (Finset.mem_singleton_self a)

/-- Two open boxes in `ℝ^k` with positive half-widths are disjoint iff they are separated along
at least one coordinate `r : Fin k`. -/
theorem disjoint_openBoxes_iff {k : ℕ} (c₁ c₂ : Fin k → ℝ × ℝ)
    (h₁ : ∀ r, 0 < (c₁ r).1) (h₂ : ∀ r, 0 < (c₂ r).1) :
    (∀ x₁ x₂ : OpenCube k,
      (fun r : Fin k ↦ (c₁ r).1 * (x₁ r).1 + (c₁ r).2) ≠
        (fun r : Fin k ↦ (c₂ r).1 * (x₂ r).1 + (c₂ r).2)) ↔
    ∃ r : Fin k, (c₁ r).2 + (c₁ r).1 ≤ (c₂ r).2 - (c₂ r).1 ∨
      (c₂ r).2 + (c₂ r).1 ≤ (c₁ r).2 - (c₁ r).1 := by
  constructor
  · intro hdisj
    by_contra h
    push Not at h
    let y : Fin k → ℝ := fun r ↦
      (max ((c₁ r).2 - (c₁ r).1) ((c₂ r).2 - (c₂ r).1) +
        min ((c₁ r).2 + (c₁ r).1) ((c₂ r).2 + (c₂ r).1)) / 2
    have hy : ∀ r, (c₁ r).2 - (c₁ r).1 < y r ∧ y r < (c₁ r).2 + (c₁ r).1 ∧
        (c₂ r).2 - (c₂ r).1 < y r ∧ y r < (c₂ r).2 + (c₂ r).1 := by
      intro r
      have hr := h r
      have ha1 := h₁ r
      have ha2 := h₂ r
      have hlt : max ((c₁ r).2 - (c₁ r).1) ((c₂ r).2 - (c₂ r).1) <
          min ((c₁ r).2 + (c₁ r).1) ((c₂ r).2 + (c₂ r).1) := by
        simp only [max_lt_iff, lt_min_iff]
        exact ⟨⟨by linarith, hr.1⟩, ⟨hr.2, by linarith⟩⟩
      dsimp only [y]
      refine ⟨by linarith [le_max_left ((c₁ r).2 - (c₁ r).1) ((c₂ r).2 - (c₂ r).1)],
        by linarith [min_le_left ((c₁ r).2 + (c₁ r).1) ((c₂ r).2 + (c₂ r).1)],
        by linarith [le_max_right ((c₁ r).2 - (c₁ r).1) ((c₂ r).2 - (c₂ r).1)],
        by linarith [min_le_right ((c₁ r).2 + (c₁ r).1) ((c₂ r).2 + (c₂ r).1)]⟩
    let x₁ : OpenCube k := fun r ↦ ⟨(y r - (c₁ r).2) / (c₁ r).1, by
      have ha := h₁ r; have ⟨h1, h2, _, _⟩ := hy r
      exact ⟨(lt_div_iff₀ ha).2 (by linarith), (div_lt_iff₀ ha).2 (by linarith)⟩⟩
    let x₂ : OpenCube k := fun r ↦ ⟨(y r - (c₂ r).2) / (c₂ r).1, by
      have ha := h₂ r; have ⟨_, _, h1, h2⟩ := hy r
      exact ⟨(lt_div_iff₀ ha).2 (by linarith), (div_lt_iff₀ ha).2 (by linarith)⟩⟩
    refine hdisj x₁ x₂ (funext fun r ↦ ?_)
    have ha1 : (c₁ r).1 ≠ 0 := ne_of_gt (h₁ r)
    have ha2 : (c₂ r).1 ≠ 0 := ne_of_gt (h₂ r)
    dsimp only [x₁, x₂]
    rw [mul_div_cancel₀ _ ha1, mul_div_cancel₀ _ ha2]
    ring
  · rintro ⟨r, hr⟩ x₁ x₂ heq
    have hEq := congrFun heq r
    have ha1 := h₁ r
    have ha2 := h₂ r
    have ⟨hx1l, hx1u⟩ := (x₁ r).2
    have ⟨hx2l, hx2u⟩ := (x₂ r).2
    rcases hr with hle | hle <;> nlinarith

/-- Space of `S`-indexed open `k`-boxes inside prescribed target open boxes
`∏ r, (lo s r, hi s r)` whose `R`-related pairs are disjoint. -/
abbrev GraphRect (k : ℕ) {S : Type u} (lo hi : S → Fin k → ℝ) (R : S → S → Prop) : Type u :=
  { c : S → Fin k → ℝ × ℝ //
    (∀ s r, 0 < (c s r).1 ∧ lo s r ≤ (c s r).2 - (c s r).1 ∧ (c s r).2 + (c s r).1 ≤ hi s r) ∧
    (∀ s₁ s₂, R s₁ s₂ → ∃ r : Fin k,
      (c s₁ r).2 + (c s₁ r).1 ≤ (c s₂ r).2 - (c s₂ r).1 ∨
      (c s₂ r).2 + (c s₂ r).1 ≤ (c s₁ r).2 - (c s₁ r).1) }

/-- Space of `S`-indexed point configurations in `∏ r, (lo s r, hi s r)` whose `R`-related pairs
are distinct. -/
abbrev GraphConf (k : ℕ) {S : Type u} (lo hi : S → Fin k → ℝ) (R : S → S → Prop) : Type u :=
  { x : S → Fin k → ℝ //
    (∀ s r, lo s r < x s r ∧ x s r < hi s r) ∧
    (∀ s₁ s₂, R s₁ s₂ → x s₁ ≠ x s₂) }

/-- Center evaluation from `GraphRect` to `GraphConf`. -/
def graphRectCenter {k : ℕ} {S : Type u} (lo hi : S → Fin k → ℝ) (R : S → S → Prop) :
    C(GraphRect k lo hi R, GraphConf k lo hi R) where
  toFun c :=
    ⟨fun s r ↦ (c.1 s r).2,
      fun s r ↦ by have h := c.2.1 s r; exact ⟨by linarith, by linarith⟩,
      fun s₁ s₂ hR heq ↦ by
        obtain ⟨r, hr⟩ := c.2.2 s₁ s₂ hR
        have h1 := (c.2.1 s₁ r).1
        have h2 := (c.2.1 s₂ r).1
        have hEq := congrFun heq r
        rcases hr with h | h <;> linarith⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun s ↦ continuous_pi fun r ↦
      continuous_snd.comp ((continuous_apply r).comp ((continuous_apply s).comp continuous_subtype_val))) _

/-- Unified homotopy equivalence (generalizing Higher Algebra, Lemma 5.1.1.3): for finite `S` and
open target boxes `lo s r < hi s r`, center evaluation `GraphRect k lo hi R → GraphConf k lo hi R`
is a homotopy equivalence. -/
theorem graphRectCenter_homotopyEquiv {k : ℕ} {S : Type u} [Finite S]
    (lo hi : S → Fin k → ℝ) (_hlohi : ∀ s r, lo s r < hi s r) (R : S → S → Prop) :
    ∃ e : ContinuousMap.HomotopyEquiv (GraphRect k lo hi R) (GraphConf k lo hi R),
      e.toFun = graphRectCenter lo hi R := by
  classical
  let X := GraphRect k lo hi R
  let Y := GraphConf k lo hi R
  let ev : C(X, Y) := graphRectCenter lo hi R
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Subsingleton X := ⟨fun a b ↦ Subtype.ext (funext fun s ↦ funext fun r ↦ Fin.elim0 r)⟩
    have : Subsingleton Y := ⟨fun a b ↦ Subtype.ext (funext fun s ↦ funext fun r ↦ Fin.elim0 r)⟩
    by_cases hY : Nonempty Y
    · obtain ⟨y₀⟩ := hY
      let x₀ : X := ⟨fun _ r ↦ Fin.elim0 r, fun _ r ↦ Fin.elim0 r,
        fun s₁ s₂ hR ↦ (y₀.2.2 s₁ s₂ hR (funext fun r ↦ Fin.elim0 r)).elim⟩
      refine ⟨⟨ev, ContinuousMap.const Y x₀, ?_, ?_⟩, rfl⟩
      · rw [show (ContinuousMap.const Y x₀).comp ev = ContinuousMap.id X from
          ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _]
      · rw [show ev.comp (ContinuousMap.const Y x₀) = ContinuousMap.id Y from
          ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _]
    · have : IsEmpty Y := not_nonempty_iff.1 hY
      have : IsEmpty X := ⟨fun x ↦ IsEmpty.false (ev x)⟩
      let inv : C(Y, X) := ⟨isEmptyElim, continuous_iff_continuousAt.2 fun y ↦ isEmptyElim y⟩
      refine ⟨⟨ev, inv, ?_, ?_⟩, rfl⟩
      · rw [show inv.comp ev = ContinuousMap.id X from ContinuousMap.ext fun x ↦ isEmptyElim x]
      · rw [show ev.comp inv = ContinuousMap.id Y from ContinuousMap.ext fun y ↦ isEmptyElim y]
  · have : Fintype S := Fintype.ofFinite S
    have hFin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    let coord (y : Y) (s : S) (r : Fin k) : ℝ := y.1 s r
    have hcoord_cont (s : S) (r : Fin k) : Continuous (fun y : Y ↦ coord y s r) :=
      (continuous_apply r).comp ((continuous_apply s).comp continuous_subtype_val)
    let distInf (y : Y) (s₁ s₂ : S) : ℝ :=
      Finset.univ.sup' hFin fun r : Fin k ↦ |coord y s₁ r - coord y s₂ r|
    have hdistInf_cont (s₁ s₂ : S) : Continuous (fun y : Y ↦ distInf y s₁ s₂) :=
      continuous_finset_sup' Finset.univ hFin
        (fun r y ↦ |coord y s₁ r - coord y s₂ r|)
        (fun r _ ↦ ((hcoord_cont s₁ r).sub (hcoord_cont s₂ r)).abs)
    let T₁ : Finset (Option (S × Fin k)) := Finset.univ
    have hT₁ : T₁.Nonempty := ⟨none, Finset.mem_univ none⟩
    let δ₁ (y : Y) : ℝ :=
      T₁.inf' hT₁ (Option.elim' (1 : ℝ) fun sr ↦ min (coord y sr.1 sr.2 - lo sr.1 sr.2) (hi sr.1 sr.2 - coord y sr.1 sr.2))
    let relPairs : Finset (S × S) := Finset.univ.filter fun p ↦ R p.1 p.2
    let T₂ : Finset (Option (S × S)) := insert none (relPairs.image Option.some)
    have hT₂ : T₂.Nonempty := Finset.insert_nonempty _ _
    let δ₂ (y : Y) : ℝ :=
      T₂.inf' hT₂ (Option.elim' (1 : ℝ) fun p ↦ distInf y p.1 p.2 / 2)
    let δ (y : Y) : ℝ := min (δ₁ y) (δ₂ y)
    have hδ_cont : Continuous δ := by
      refine Continuous.min ?_ ?_
      · refine continuous_finset_inf' T₁ hT₁ _ ?_
        rintro (_ | ⟨s, r⟩) _
        · exact continuous_const
        · exact ((hcoord_cont s r).sub continuous_const).min (continuous_const.sub (hcoord_cont s r))
      · refine continuous_finset_inf' T₂ hT₂ _ ?_
        rintro (_ | ⟨s₁, s₂⟩) _
        · exact continuous_const
        · exact (hdistInf_cont s₁ s₂).div_const 2
    have hδ_pos (y : Y) : 0 < δ y := by
      refine lt_min ?_ ?_
      · refine (Finset.lt_inf'_iff hT₁).2 ?_
        rintro (_ | ⟨s, r⟩) _
        · norm_num
        · have ⟨h1, h2⟩ := y.2.1 s r
          exact lt_min (by linarith) (by linarith)
      · refine (Finset.lt_inf'_iff hT₂).2 ?_
        rintro (_ | ⟨s₁, s₂⟩) hmem
        · norm_num
        · simp only [T₂, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq,
            false_or] at hmem
          obtain ⟨⟨t₁, t₂⟩, ht, hEq⟩ := hmem
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          have hR : R t₁ t₂ := (Finset.mem_filter.1 ht).2
          have hne : y.1 t₁ ≠ y.1 t₂ := y.2.2 t₁ t₂ hR
          have hex : ∃ r : Fin k, y.1 t₁ r ≠ y.1 t₂ r := by
            by_contra h; push Not at h; exact hne (funext h)
          obtain ⟨r, hr⟩ := hex
          exact half_pos (lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 hr))
            (Finset.le_sup' (fun r : Fin k ↦ |coord y t₁ r - coord y t₂ r|) (Finset.mem_univ r)))
    have hδ_bdry (y : Y) (s : S) (r : Fin k) :
        lo s r ≤ y.1 s r - δ y ∧ y.1 s r + δ y ≤ hi s r := by
      have hle : δ y ≤ min (y.1 s r - lo s r) (hi s r - y.1 s r) :=
        (min_le_left _ _).trans (Finset.inf'_le
          (Option.elim' (1 : ℝ) fun sr : S × Fin k ↦ min (coord y sr.1 sr.2 - lo sr.1 sr.2) (hi sr.1 sr.2 - coord y sr.1 sr.2))
          (Finset.mem_univ (some (s, r))))
      exact ⟨by linarith [min_le_left (y.1 s r - lo s r) (hi s r - y.1 s r)],
        by linarith [min_le_right (y.1 s r - lo s r) (hi s r - y.1 s r)]⟩
    have hδ_sep (y : Y) {s₁ s₂ : S} (hR : R s₁ s₂) :
        ∃ r : Fin k, y.1 s₁ r + δ y ≤ y.1 s₂ r - δ y ∨ y.1 s₂ r + δ y ≤ y.1 s₁ r - δ y := by
      have hmem : some (s₁, s₂) ∈ T₂ :=
        Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(s₁, s₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, hR⟩, rfl⟩)
      have hle : δ y ≤ distInf y s₁ s₂ / 2 :=
        (min_le_right _ _).trans (Finset.inf'_le (Option.elim' (1 : ℝ) fun p : S × S ↦ distInf y p.1 p.2 / 2) hmem)
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' hFin (fun r : Fin k ↦ |coord y s₁ r - coord y s₂ r|)
      refine ⟨r, ?_⟩
      rcases le_total (y.1 s₁ r) (y.1 s₂ r) with h12 | h21
      · left; rw [abs_of_nonpos (sub_nonpos.2 h12)] at hr; linarith
      · right; rw [abs_of_nonneg (sub_nonneg.2 h21)] at hr; linarith
    let sec : C(Y, X) :=
      ⟨fun y ↦ ⟨fun s r ↦ (δ y, y.1 s r),
        fun s r ↦ ⟨hδ_pos y, (hδ_bdry y s r).1, (hδ_bdry y s r).2⟩,
        fun s₁ s₂ hR ↦ hδ_sep y hR⟩,
        Continuous.subtype_mk (continuous_pi fun s ↦ continuous_pi fun r ↦
          hδ_cont.prodMk (hcoord_cont s r)) _⟩
    let midMap : C(X, X) :=
      ⟨fun c ↦ ⟨fun s r ↦ (min (c.1 s r).1 (δ (ev c)), (c.1 s r).2),
        fun s r ↦ ⟨lt_min (c.2.1 s r).1 (hδ_pos (ev c)),
          by linarith [(c.2.1 s r).2.1, min_le_left (c.1 s r).1 (δ (ev c))],
          by linarith [(c.2.1 s r).2.2, min_le_left (c.1 s r).1 (δ (ev c))]⟩,
        fun s₁ s₂ hR ↦ by
          obtain ⟨r, hr⟩ := c.2.2 s₁ s₂ hR
          exact ⟨r, by rcases hr with h | h
                       · left; linarith [min_le_left (c.1 s₁ r).1 (δ (ev c)), min_le_left (c.1 s₂ r).1 (δ (ev c))]
                       · right; linarith [min_le_left (c.1 s₁ r).1 (δ (ev c)), min_le_left (c.1 s₂ r).1 (δ (ev c))]⟩⟩,
        Continuous.subtype_mk (continuous_pi fun s ↦ continuous_pi fun r ↦
          ((continuous_fst.comp ((continuous_apply r).comp ((continuous_apply s).comp continuous_subtype_val))).min
            (hδ_cont.comp ev.continuous)).prodMk
            (continuous_snd.comp ((continuous_apply r).comp ((continuous_apply s).comp continuous_subtype_val)))) _⟩
    have hH1 : ContinuousMap.Homotopy (ContinuousMap.id X) midMap :=
      { toFun := fun ⟨t, c⟩ ↦
          ⟨fun s r ↦ ((1 - (t : ℝ)) * (c.1 s r).1 + (t : ℝ) * min (c.1 s r).1 (δ (ev c)), (c.1 s r).2),
            fun s r ↦ by
              have ht0 : 0 ≤ (t : ℝ) := t.2.1
              have ht1 : (t : ℝ) ≤ 1 := t.2.2
              have ha := (c.2.1 s r).1
              have hm := lt_min ha (hδ_pos (ev c))
              have hle : (1 - (t : ℝ)) * (c.1 s r).1 + (t : ℝ) * min (c.1 s r).1 (δ (ev c)) ≤ (c.1 s r).1 := by
                nlinarith [min_le_left (c.1 s r).1 (δ (ev c))]
              have hpos : 0 < (1 - (t : ℝ)) * (c.1 s r).1 + (t : ℝ) * min (c.1 s r).1 (δ (ev c)) := by
                rcases eq_or_lt_of_le ht0 with h0 | h0
                · rw [← h0]; linarith
                · nlinarith
              exact ⟨hpos, by linarith [(c.2.1 s r).2.1], by linarith [(c.2.1 s r).2.2]⟩,
            fun s₁ s₂ hR ↦ by
              obtain ⟨r, hr⟩ := c.2.2 s₁ s₂ hR
              have ht0 : 0 ≤ (t : ℝ) := t.2.1
              have hle1 : (1 - (t : ℝ)) * (c.1 s₁ r).1 + (t : ℝ) * min (c.1 s₁ r).1 (δ (ev c)) ≤ (c.1 s₁ r).1 := by
                nlinarith [min_le_left (c.1 s₁ r).1 (δ (ev c))]
              have hle2 : (1 - (t : ℝ)) * (c.1 s₂ r).1 + (t : ℝ) * min (c.1 s₂ r).1 (δ (ev c)) ≤ (c.1 s₂ r).1 := by
                nlinarith [min_le_left (c.1 s₂ r).1 (δ (ev c))]
              exact ⟨r, by rcases hr with h | h <;> [left; right] <;> linarith⟩⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_pi fun s ↦ continuous_pi fun r ↦ ?_) _
          have ht : Continuous (fun p : unitInterval × X ↦ (p.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have ha : Continuous (fun p : unitInterval × X ↦ (p.2.1 s r).1) :=
            continuous_fst.comp ((continuous_apply r).comp ((continuous_apply s).comp
              (continuous_subtype_val.comp continuous_snd)))
          have hb : Continuous (fun p : unitInterval × X ↦ (p.2.1 s r).2) :=
            continuous_snd.comp ((continuous_apply r).comp ((continuous_apply s).comp
              (continuous_subtype_val.comp continuous_snd)))
          have hδ' : Continuous (fun p : unitInterval × X ↦ δ (ev p.2)) :=
            hδ_cont.comp (ev.continuous.comp continuous_snd)
          exact (((continuous_const.sub ht).mul ha).add (ht.mul (ha.min hδ'))).prodMk hb
        map_zero_left := fun c ↦ by apply Subtype.ext; funext s r; apply Prod.ext <;> simp
        map_one_left := fun c ↦ by apply Subtype.ext; funext s r; apply Prod.ext <;> simp [midMap] }
    have hH2 : ContinuousMap.Homotopy midMap (sec.comp ev) :=
      { toFun := fun ⟨t, c⟩ ↦
          ⟨fun s r ↦ ((1 - (t : ℝ)) * min (c.1 s r).1 (δ (ev c)) + (t : ℝ) * δ (ev c), (c.1 s r).2),
            fun s r ↦ by
              have ht0 : 0 ≤ (t : ℝ) := t.2.1
              have ht1 : (t : ℝ) ≤ 1 := t.2.2
              have hd := hδ_pos (ev c)
              have hm := lt_min (c.2.1 s r).1 hd
              have hle : (1 - (t : ℝ)) * min (c.1 s r).1 (δ (ev c)) + (t : ℝ) * δ (ev c) ≤ δ (ev c) := by
                nlinarith [min_le_right (c.1 s r).1 (δ (ev c))]
              have hpos : 0 < (1 - (t : ℝ)) * min (c.1 s r).1 (δ (ev c)) + (t : ℝ) * δ (ev c) := by
                rcases eq_or_lt_of_le ht0 with h0 | h0
                · rw [← h0]; linarith
                · nlinarith
              have hb := hδ_bdry (ev c) s r
              have hEV : (ev c).1 s r = (c.1 s r).2 := rfl
              rw [hEV] at hb
              exact ⟨hpos, by linarith [hb.1], by linarith [hb.2]⟩,
            fun s₁ s₂ hR ↦ by
              obtain ⟨r, hr⟩ := hδ_sep (ev c) hR
              have hEV₁ : (ev c).1 s₁ r = (c.1 s₁ r).2 := rfl
              have hEV₂ : (ev c).1 s₂ r = (c.1 s₂ r).2 := rfl
              rw [hEV₁, hEV₂] at hr
              have ht1 : (t : ℝ) ≤ 1 := t.2.2
              have hle1 : (1 - (t : ℝ)) * min (c.1 s₁ r).1 (δ (ev c)) + (t : ℝ) * δ (ev c) ≤ δ (ev c) := by
                nlinarith [min_le_right (c.1 s₁ r).1 (δ (ev c))]
              have hle2 : (1 - (t : ℝ)) * min (c.1 s₂ r).1 (δ (ev c)) + (t : ℝ) * δ (ev c) ≤ δ (ev c) := by
                nlinarith [min_le_right (c.1 s₂ r).1 (δ (ev c))]
              exact ⟨r, by rcases hr with h | h <;> [left; right] <;> linarith⟩⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_pi fun s ↦ continuous_pi fun r ↦ ?_) _
          have ht : Continuous (fun p : unitInterval × X ↦ (p.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have ha : Continuous (fun p : unitInterval × X ↦ (p.2.1 s r).1) :=
            continuous_fst.comp ((continuous_apply r).comp ((continuous_apply s).comp
              (continuous_subtype_val.comp continuous_snd)))
          have hb : Continuous (fun p : unitInterval × X ↦ (p.2.1 s r).2) :=
            continuous_snd.comp ((continuous_apply r).comp ((continuous_apply s).comp
              (continuous_subtype_val.comp continuous_snd)))
          have hδ' : Continuous (fun p : unitInterval × X ↦ δ (ev p.2)) :=
            hδ_cont.comp (ev.continuous.comp continuous_snd)
          exact (((continuous_const.sub ht).mul (ha.min hδ')).add (ht.mul hδ')).prodMk hb
        map_zero_left := fun c ↦ by apply Subtype.ext; funext s r; apply Prod.ext <;> simp [midMap]
        map_one_left := fun c ↦ by apply Subtype.ext; funext s r; apply Prod.ext <;> simp [sec, ev, graphRectCenter] }
    refine ⟨⟨ev, sec, ?_, ?_⟩, rfl⟩
    · exact ⟨(hH1.trans hH2).symm⟩
    · rw [show ev.comp sec = ContinuousMap.id Y from ContinuousMap.ext fun y ↦ Subtype.ext rfl]

/-- The space of single-interval rectilinear embeddings `(-1, 1) → (a, b)` for `a < b` is
contractible (being nonempty and convex in `ℝ × ℝ`). -/
theorem contractibleSpace_singleIntervalRect {a b : ℝ} (hab : a < b) :
    ContractibleSpace { c : ℝ × ℝ // 0 < c.1 ∧ a ≤ c.2 - c.1 ∧ c.2 + c.1 ≤ b } := by
  let S : Set (ℝ × ℝ) := { c | 0 < c.1 ∧ a ≤ c.2 - c.1 ∧ c.2 + c.1 ≤ b }
  have hconv : Convex ℝ S := by
    rintro ⟨x₁, x₂⟩ ⟨hx1, hx2, hx3⟩ ⟨y₁, y₂⟩ ⟨hy1, hy2, hy3⟩ r s hr hs hrs
    dsimp only at hx1 hx2 hx3 hy1 hy2 hy3
    refine ⟨?_, ?_, ?_⟩
    · change 0 < r * x₁ + s * y₁
      rcases eq_or_lt_of_le hr with rfl | hr'
      · have hs1 : s = 1 := by linarith
        subst hs1; linarith
      · nlinarith
    · change a ≤ (r * x₂ + s * y₂) - (r * x₁ + s * y₁)
      have h1 : r * a ≤ r * (x₂ - x₁) := mul_le_mul_of_nonneg_left hx2 hr
      have h2 : s * a ≤ s * (y₂ - y₁) := mul_le_mul_of_nonneg_left hy2 hs
      have h3 : r * a + s * a = a := by rw [← add_mul, hrs, one_mul]
      linarith
    · change (r * x₂ + s * y₂) + (r * x₁ + s * y₁) ≤ b
      have h1 : r * (x₂ + x₁) ≤ r * b := mul_le_mul_of_nonneg_left hx3 hr
      have h2 : s * (y₂ + y₁) ≤ s * b := mul_le_mul_of_nonneg_left hy3 hs
      have h3 : r * b + s * b = b := by rw [← add_mul, hrs, one_mul]
      linarith
  exact hconv.contractibleSpace ⟨((b - a) / 2, (a + b) / 2), by linarith, by linarith, by linarith⟩

/-- For any subsingleton index type `S`, `RectilinearEmbedding k S` is contractible. -/
theorem contractibleSpace_rectilinearEmbedding_subsingleton (k : ℕ) (S : Type u) [Subsingleton S] :
    ContractibleSpace (RectilinearEmbedding k S) := by
  let U : Set (S → Fin k → ℝ × ℝ) :=
    { c | ∀ s r, 0 < (c s r).1 ∧ -1 ≤ (c s r).2 - (c s r).1 ∧ (c s r).2 + (c s r).1 ≤ 1 }
  have hU_eq : ∀ c : S → Fin k → ℝ × ℝ,
      c ∈ U → Function.Injective (fun q : OpenCube k × S ↦
        fun i : Fin k ↦ (c q.2 i).1 * (q.1 i).1 + (c q.2 i).2) := by
    intro c hc ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ h
    have hs : s₁ = s₂ := Subsingleton.elim s₁ s₂
    subst hs
    refine Prod.ext (funext fun r ↦ Subtype.ext ?_) rfl
    have hpos := (hc s₁ r).1
    have hEq := congrFun h r
    nlinarith
  let e : RectilinearEmbedding k S ≃ₜ U :=
    { toFun := fun f ↦ ⟨f.1, f.2.1⟩
      invFun := fun f ↦ ⟨f.1, f.2, hU_eq f.1 f.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have hconv : Convex ℝ U := by
    intro c₁ hc₁ c₂ hc₂ r s hr hs hrs s' i
    have h1 := hc₁ s' i
    have h2 := hc₂ s' i
    refine ⟨?_, ?_, ?_⟩
    · change 0 < r * (c₁ s' i).1 + s * (c₂ s' i).1
      rcases eq_or_lt_of_le hr with rfl | hr'
      · have hs1 : s = 1 := by linarith
        subst hs1; linarith
      · nlinarith
    · change -1 ≤ (r * (c₁ s' i).2 + s * (c₂ s' i).2) - (r * (c₁ s' i).1 + s * (c₂ s' i).1)
      nlinarith
    · change (r * (c₁ s' i).2 + s * (c₂ s' i).2) + (r * (c₁ s' i).1 + s * (c₂ s' i).1) ≤ 1
      nlinarith
  exact @Homeomorph.contractibleSpace (RectilinearEmbedding k S) U _ _
    (hconv.contractibleSpace ⟨fun _ _ ↦ (1, 0), fun _ _ ↦ by norm_num⟩) e

end

end HigherAlgebra.Topology
