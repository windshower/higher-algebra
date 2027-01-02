module

public import HASpec.Ch05.S01.S01.I005
-- We use the private lemmas on the inert maps of `tE k`: `IsInertMap`, `idInertRect`,
-- `isDegreewiseCocartesian_idInertRect`, `projCoord`, `continuous_projCoord` and
-- `exists_path_to_idInertRect`.
import all HABook.Ch05.S01.S02.I001
-- We use the private lemma `littleCubes_boundary_lifts` on the connectivity of `proj k`.
import all HABook.Ch05.S01.S01.I007
import HigherAlgebra.Operad.CommutativeAlgebraCoproducts.AlgebraOperad
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.SequentialColimitFunctor
import HigherAlgebra.Operad.SimplicialNerveCriterion
import HigherAlgebra.SimplicialCategory.NerveInjective

/-!
# The colimit of the little cubes ∞-operads

The stabilization maps `E k ⟶ E (k + 1)` are monomorphisms, and the projections `E k ⟶ N(Fin∗)`
reflect inert edges. The spaces of little cubes are highly connected, so the projection of `E k`
lifts against `∂Δᵐ ⟶ Δᵐ` if `2 ≤ k` and `m ≤ k`. Hence the commutative ∞-operad is the colimit by
the theorem `HigherAlgebra.Operad.exists_isInfinityColimit_of_mono`.

The file also shows that `E k` is an ∞-operad, and that an edge of `E k` is inert if and only if its
image in `N(Fin∗)` is given by an inert map.
-/

open CategoryTheory HigherAlgebra HigherAlgebra.CoherentNerve HigherAlgebra.Operad
open HigherAlgebra.SimplicialCategory HigherToposTheory MonoidalCategory Opposite SSet
open HASpec.LittleCubesBifunctorSpec HABook.LittleCubesBifunctorAux
open HigherAlgebra.FinitePointed (IsInert ρ isInert_ρ)
open scoped Simplicial

universe u

namespace HABook.LittleCubesColimit

/-! ### The little cubes form ∞-operads -/

private theorem ρ_toFun_self (N : FinitePointed.{u}) (j : ULift.{u} (Fin N.arity)) :
    (ρ N j).toFun (some j) = some ⟨0⟩ := by simp [ρ]

private theorem eq_of_ρ_toFun (N : FinitePointed.{u}) (j : ULift.{u} (Fin N.arity))
    {x : Option (ULift.{u} (Fin N.arity))} {c} (h : (ρ N j).toFun x = some c) : x = some j := by
  by_contra hx
  simp [ρ, hx] at h

set_option backward.isDefEq.respectTransparency false in
/-- The simplices of the spaces of operations decompose along the inert projections. -/
private theorem isDegreewiseProduct_idInertRect (k : ℕ) (N : FinitePointed.{u}) :
    IsDegreewiseProduct (singularToDiscrete (tForget.{u} k)) (B := N)
      (D := fun _ : ULift.{u} (Fin N.arity) ↦ FinitePointed.obj.{u} 1)
      fun j ↦ singMk (X := HomSpace k N (FinitePointed.obj 1)) (n := op ⦋0⦌)
        (ContinuousMap.const _ (idInertRect k (ρ N j) (isInert_ρ N j))) := by
  intro A n f g hg
  have hm (j) : baseMap (singularToDiscrete (tForget.{u} k)) (A := N) (B := FinitePointed.obj 1)
      (singMk (X := HomSpace k N (FinitePointed.obj 1)) (n := op ⦋0⦌)
        (ContinuousMap.const _ (idInertRect k (ρ N j) (isInert_ρ N j)))) = ρ N j := by
    rw [← singularToDiscrete_baseMap_apply (tForget.{u} k) _ (simplexBasepoint ⦋0⦌),
      singEval_singMk]
    rfl
  have hg' (j) (t : SimplexCategory.toTop.{u}.obj n.unop) : (singEval (g j) t).1 = f ≫ ρ N j :=
    (singularToDiscrete_baseMap_apply (tForget.{u} k) (x := A) (y := FinitePointed.obj 1) (g j)
      t).trans ((hg j).trans (congrArg (f ≫ ·) (hm j)))
  let up (j) (x : fiber f j) : fiber (f ≫ ρ N j) ⟨0⟩ :=
    ⟨x.1, (congrArg (ρ N j).toFun x.2).trans (ρ_toFun_self N j)⟩
  let F (t : SimplexCategory.toTop.{u}.obj n.unop) : HomType k A N :=
    ⟨f, fun j ↦ ⟨fun x d ↦ projCoord (f ≫ ρ N j) ⟨0⟩ (up j x) d (singEval (g j) t), by
      refine ⟨fun x d ↦ ?_, fun p₁ p₂ hp ↦ ?_⟩
      · simp only [projCoord, hg' j t, ↓reduceDIte]
        exact ((singEval (g j) t).2 ⟨0⟩).2.1 _ d
      · have := ((singEval (g j) t).2 ⟨0⟩).2.2
          (a₁ := (p₁.1, ⟨p₁.2.1, (hg' j t).symm ▸ (up j p₁.2).2⟩))
          (a₂ := (p₂.1, ⟨p₂.2.1, (hg' j t).symm ▸ (up j p₂.2).2⟩)) (by
            funext d
            have hd := congrFun hp d
            simp only [projCoord, hg' j t, ↓reduceDIte] at hd
            exact hd)
        have h₁ := congrArg Prod.fst this
        have h₂ := congrArg (fun z ↦ z.2.1) this
        exact Prod.ext h₁ (Subtype.ext h₂)⟩⟩
  have hF : Continuous F := continuous_sigmaMk.comp (continuous_pi fun j ↦ Continuous.subtype_mk
    (continuous_pi fun x ↦ continuous_pi fun d ↦
      (continuous_projCoord (f ≫ ρ N j) ⟨0⟩ (up j x) d).comp (singEval_continuous (g j))) _)
  have hFval (t) (j) (x : fiber f j) (d) :
      ((F t).2 j).1 x d = ((singEval (g j) t).2 ⟨0⟩).1 ⟨x.1, (hg' j t).symm ▸ (up j x).2⟩ d := by
    simp only [F, projCoord, hg' j t, ↓reduceDIte]
    rfl
  let s : (cgSingular.obj (HomSpace k A N)).obj n := singMk ⟨F, hF⟩
  have hs (t) : singEval s t = F t := singEval_singMk _ t
  have coord {x y : HomType k A (FinitePointed.obj 1)} (hxy : x = y) {a : ULift.{u} (Fin A.arity)}
      (hx : x.1.toFun (some a) = some ⟨0⟩) (hy : y.1.toFun (some a) = some ⟨0⟩) (d : Fin k) :
      (x.2 ⟨0⟩).1 ⟨a, hx⟩ d = (y.2 ⟨0⟩).1 ⟨a, hy⟩ d := by subst hxy; rfl
  -- the composite with the projection to `j` has the coordinates of the cubes that go to `j`
  have hcomp (p : HomType k A N) (j) (c) (x : fiber (p.1 ≫ ρ N j) c) (h : p.1.toFun (some x.1) =
      some j) (d : Fin k) : ((compRect k (p, idInertRect k (ρ N j) (isInert_ρ N j))).2 c).1 x d =
        (p.2 j).1 ⟨x.1, h⟩ d := by
    dsimp only [compRect, idInertRect]
    rw [mid_eq p.1 (ρ N j) x j h]
    exact Prod.ext (one_mul _) ((congrArg (· + (0 : ℝ)) (one_mul _)).trans (add_zero _))
  refine ⟨s, ⟨?_, fun j ↦ ?_⟩, fun s' ⟨hs'f, hs'⟩ ↦ ?_⟩
  · refine (singularToDiscrete_baseMap_apply (tForget.{u} k) (x := A) (y := N) s
      (simplexBasepoint n.unop)).symm.trans ?_
    change (singEval s (simplexBasepoint n.unop)).1 = f
    rw [hs]
  · apply singEval_ext
    intro t
    rw [singEval_comp (C := tE.{u} k), singEval_constSimplex, hs, singEval_singMk]
    refine homType_ext (hg' j t).symm fun c x d ↦ ?_
    obtain rfl : c = ⟨0⟩ := Subsingleton.elim _ _
    have hx : (f ≫ ρ N j).toFun (some x.1) = some ⟨0⟩ :=
      (congrFun (congrArg Pointed.Hom.toFun (hg' j t)) (some x.1)).symm.trans x.2
    refine (hcomp (F t) j ⟨0⟩ ⟨x.1, hx⟩ (eq_of_ρ_toFun N j hx) d).trans ?_
    exact hFval t j ⟨x.1, eq_of_ρ_toFun N j hx⟩ d
  · apply singEval_ext
    intro t
    have h₁ : (singEval s' t).1 = f :=
      (singularToDiscrete_baseMap_apply (tForget.{u} k) (x := A) (y := N) s' t).trans hs'f
    rw [hs]
    refine homType_ext h₁ fun j x d ↦ ?_
    have hj : compRect k (singEval s' t, idInertRect k (ρ N j) (isInert_ρ N j)) =
        singEval (g j) t := by
      have h := congrArg (fun z ↦ singEval z t) (hs' j)
      rwa [singEval_comp (C := tE.{u} k), singEval_constSimplex, singEval_singMk] at h
    have hx : ((singEval s' t).1 ≫ ρ N j).toFun (some x.1) = some ⟨0⟩ := by
      rw [h₁]; exact (up j x).2
    refine (hcomp (singEval s' t) j ⟨0⟩ ⟨x.1, hx⟩ (h₁ ▸ x.2) d).symm.trans
      ((coord hj hx ((hg' j t).symm ▸ (up j x).2) d).trans (hFval t j x d).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The nerve of the topological category of little cubes is an ∞-operad. -/
private theorem isInfinityOperad_proj (k : ℕ) [(E.{u} k).Quasicategory] :
    Operad.IsInfinityOperad (proj.{u} k) := by
  have hp : proj.{u} k = toNerve (singularToDiscrete (tForget.{u} k)) :=
    topologicalToNerve_eq_toNerve _
  rw [hp]
  have : (simplicialNerveFunctor.obj
      (cgSingularEnrichmentFunctor.{u}.obj (tE.{u} k))).Quasicategory :=
    ‹(E.{u} k).Quasicategory›
  have hbase {M N : FinitePointed.{u}} (f : M ⟶ N) (hf : IsInert f) :
      baseMap (singularToDiscrete (tForget.{u} k)) (A := M) (B := N)
        (singMk (X := HomSpace k M N) (n := op ⦋0⦌)
          (ContinuousMap.const _ (idInertRect k f hf))) = f := by
    refine (singularToDiscrete_baseMap_apply (tForget.{u} k) (x := M) (y := N) _
      (simplexBasepoint ⦋0⦌)).symm.trans ?_
    change (singEval (X := HomSpace k M N) (n := op ⦋0⦌) _ (simplexBasepoint ⦋0⦌)).1 = f
    rw [singEval_singMk]
    rfl
  refine Operad.isInfinityOperad_toNerve _
    (fun A B ↦ singularEnrichmentHom_kanComplex (tE.{u} k) A B)
    (fun A N f hf ↦ ⟨N, _, congrArg _ (hbase f hf), isDegreewiseCocartesian_idInertRect k f hf⟩)
    (fun N ↦ ⟨_, _, fun j ↦ ⟨congrArg _ (hbase _ (isInert_ρ N j)),
      isDegreewiseCocartesian_idInertRect k _ _⟩, isDegreewiseProduct_idInertRect k N⟩)
    fun N D hD ↦ ?_
  obtain rfl : D = fun _ ↦ FinitePointed.obj.{u} 1 := funext hD
  exact ⟨N, _, rfl, fun j ↦ ⟨congrArg _ (hbase _ (isInert_ρ N j)),
    isDegreewiseCocartesian_idInertRect k _ _⟩⟩

private theorem quasicategory_E (k : ℕ) : (E.{u} k).Quasicategory :=
  topologicalNerve_quasicategory (tE k)

private theorem isInertEdge_proj_iff (k : ℕ) (e : (Δ[1] : SSet.{u}) ⟶ E.{u} k) :
    IsInertEdge (proj k) e ↔
      ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ proj k = nerveEdge f ∧ IsInert f :=
  ⟨And.left, fun h ↦ ⟨h, by
    obtain ⟨M, N, f, he, hf⟩ := h
    exact isCocartesianEdge_topologicalNerve_of_path (tForget.{u} k) _
      (exists_path_to_idInertRect k _ he hf)⟩⟩

/-! ### The stabilization maps -/

private theorem injective_stab {k l : ℕ} (h : k ≤ l) {S : Type u} (f : Rect k S) :
    Function.Injective fun q : Cube l × S ↦ fun i : Fin l ↦
      (if hi : i.val < k then f.1 q.2 ⟨i.val, hi⟩ else (1, 0)).1 * (q.1 i).1 +
        (if hi : i.val < k then f.1 q.2 ⟨i.val, hi⟩ else (1, 0)).2 := by
  intro q₁ q₂ hq
  have := @f.2.2 (fun r ↦ q₁.1 ⟨r, r.isLt.trans_le h⟩, q₁.2)
    (fun r ↦ q₂.1 ⟨r, r.isLt.trans_le h⟩, q₂.2) (funext fun r ↦ by
      simpa only [r.isLt, dite_true] using congrFun hq ⟨r, r.isLt.trans_le h⟩)
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext_iff.1 this).2
  by_cases hi : i.val < k
  · exact congrFun (Prod.ext_iff.1 this).1 ⟨i, hi⟩
  · exact Subtype.ext (by simpa only [hi, dite_false, one_mul, add_zero] using congrFun hq i)

/-- The product of little cubes of dimension `k` with the cube of dimension `l - k`. -/
private def stabRect {k l : ℕ} (h : k ≤ l) {M N : FinitePointed.{u}} (f : HomType k M N) :
    HomType l M N :=
  ⟨f.1, fun j ↦ ⟨fun s i ↦ if hi : i.val < k then (f.2 j).1 s ⟨i.val, hi⟩ else (1, 0),
    fun s i ↦ by
      by_cases hi : i.val < k
      · simpa only [hi, dite_true] using (f.2 j).2.1 s ⟨i.val, hi⟩
      · simp only [hi, dite_false]; norm_num, injective_stab h (f.2 j)⟩⟩

private theorem continuous_stabRect {k l : ℕ} (h : k ≤ l) (M N : FinitePointed.{u}) :
    Continuous (stabRect h (M := M) (N := N)) := by
  refine continuous_sigma fun α ↦ ?_
  dsimp only [stabRect]
  refine continuous_sigmaMk.comp (continuous_pi fun j ↦ ?_)
  refine Continuous.subtype_mk (continuous_pi fun s ↦ continuous_pi fun i ↦ ?_) _
  by_cases hi : i.val < k
  · simp only [hi, dite_true]
    exact (continuous_apply (⟨i.val, hi⟩ : Fin k)).comp ((continuous_apply s).comp
      (continuous_subtype_val.comp (continuous_apply j)))
  · simp only [hi, dite_false]
    exact continuous_const

private theorem stabRect_comp {k l : ℕ} (h : k ≤ l) {L M N : FinitePointed.{u}}
    (p : HomType k L M × HomType k M N) :
    stabRect h (compRect k p) = compRect l (stabRect h p.1, stabRect h p.2) := by
  refine homType_ext rfl fun c a i ↦ ?_
  dsimp only [stabRect, compRect]
  split_ifs with hi
  · rfl
  · norm_num

/-- The stabilization functor `tE k ⟶ tE l`. -/
private def stab {k l : ℕ} (h : k ≤ l) : tE.{u} k ⟶ tE.{u} l :=
  @EnrichedFunctor.mk CompactlyGeneratedWeakHausdorff.{u} _ _
    (tE.{u} k).Obj (tE.{u} k).enrichment (tE.{u} l).Obj (tE.{u} l).enrichment
    (fun M ↦ M)
    (fun M N ↦ cgHom (X := HomSpace k M N) (Y := HomSpace l M N)
      ⟨stabRect h, continuous_stabRect h M N⟩)
    (fun M ↦ by
      apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro _
      refine homType_ext rfl fun j s i ↦ ?_
      change (if hi : i.val < k then ((idRect k M).2 j).1 s ⟨i.val, hi⟩ else (1, 0)) =
        ((idRect l M).2 j).1 s i
      split_ifs <;> rfl)
    (fun L M N ↦ by
      apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro x
      let m₁ := cgHom (X := HomSpace k L M) (Y := HomSpace l L M) ⟨_, continuous_stabRect h L M⟩
      let m₂ := cgHom (X := HomSpace k M N) (Y := HomSpace l M N) ⟨_, continuous_stabRect h M N⟩
      have hp : ConcreteCategory.hom (m₁ ⊗ₘ m₂).hom x = (stabRect h x.1, stabRect h x.2) := by
        change (ConcreteCategory.hom ((m₁ ⊗ₘ m₂) ≫ CartesianMonoidalCategory.fst _ _).hom x,
          ConcreteCategory.hom ((m₁ ⊗ₘ m₂) ≫ CartesianMonoidalCategory.snd _ _).hom x) = _
        rw [CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.tensorHom_snd]
        rfl
      exact (stabRect_comp h (L := L) (M := M) (N := N) x).trans
        (congrArg (compRect l (L := L) (M := M) (N := N)) hp).symm)

private theorem hom_ext {k : ℕ} {M N : FinitePointed.{u}}
    {X : CompactlyGeneratedWeakHausdorff.{u}} {f g : X ⟶ HomSpace k M N}
    (h : ∀ x, ConcreteCategory.hom f.hom x = ConcreteCategory.hom g.hom x) : f = g :=
  ObjectProperty.hom_ext _ (ConcreteCategory.hom_ext _ _ h)

private theorem stab_refl (k : ℕ) : stab.{u} (le_refl k) = 𝟙 _ :=
  EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u} (fun _ ↦ rfl) fun _ _ ↦
    (Category.comp_id _).trans (hom_ext fun _ ↦ homType_ext rfl fun _ _ i ↦ dite_eq_left i.isLt)

private theorem stab_comp {k l m : ℕ} (h : k ≤ l) (h' : l ≤ m) :
    stab.{u} h ≫ stab h' = stab (h.trans h') :=
  EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u} (fun _ ↦ rfl) fun _ _ ↦
    (Category.comp_id _).trans (hom_ext fun x ↦ homType_ext rfl fun j s i ↦ by
      change (if hi : i.val < l then (if hi' : i.val < k then _ else _) else _) =
        if hi : i.val < k then _ else _
      by_cases hi : i.val < k
      · simp only [hi, hi.trans_le h, dite_true]
        rfl
      · simp only [hi, dite_false, dite_eq_ite, ite_self])

private theorem stab_tForget {k l : ℕ} (h : k ≤ l) : stab.{u} h ≫ tForget l = tForget k :=
  EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u} (fun _ ↦ rfl) fun _ _ ↦
    (Category.comp_id _).trans rfl

private theorem injective_stabRect {k l : ℕ} (h : k ≤ l) (M N : FinitePointed.{u}) :
    Function.Injective (stabRect h (M := M) (N := N)) := by
  rintro ⟨α, F⟩ ⟨β, G⟩ hFG
  obtain rfl : α = β := congrArg Sigma.fst hFG
  have h' := eq_of_heq (Sigma.mk.inj_iff.1 hFG).2
  refine homType_ext rfl fun j s i ↦ ?_
  have := congrFun (congrFun (congrArg Subtype.val (congrFun h' j)) s) ⟨i, i.isLt.trans_le h⟩
  simpa only [i.isLt, dite_true] using this

/-- The stabilization map `E k ⟶ E l`. -/
private noncomputable def stabMap {k l : ℕ} (h : k ≤ l) : E.{u} k ⟶ E.{u} l :=
  topologicalNerveMap (stab h)

private theorem stabMap_refl (k : ℕ) : stabMap.{u} (le_refl k) = 𝟙 _ :=
  (congrArg topologicalNerveMap (stab_refl k)).trans (topologicalNerveFunctor.map_id _)

private theorem stabMap_comp {k l m : ℕ} (h : k ≤ l) (h' : l ≤ m) :
    stabMap.{u} h ≫ stabMap h' = stabMap (h.trans h') :=
  (topologicalNerveFunctor.map_comp _ _).symm.trans
    (congrArg topologicalNerveMap (stab_comp h h'))

private theorem mono_stabMap {k l : ℕ} (h : k ≤ l) : Mono (stabMap.{u} h) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((stabMap.{u} h).app n) := by
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n
    refine (mono_iff_injective _).2 (injective_map_app
      (cgSingularEnrichmentFunctor.{u}.map (stab.{u} h)) (fun _ _ h ↦ h) (fun M N d ↦ ?_) n)
    intro x y hxy
    refine singEval_ext (X := HomSpace k M N) fun t ↦ injective_stabRect h M N ?_
    have := congrArg (fun z ↦ singEval (X := HomSpace l M N) z t) hxy
    exact (singEval_map _ x t).symm.trans (this.trans (singEval_map _ y t))
  exact NatTrans.mono_of_mono_app _

private theorem stabMap_proj {k l : ℕ} (h : k ≤ l) : stabMap.{u} h ≫ proj l = proj k := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (topologicalNerveFunctor.map_comp _ _).symm.trans
    (congrArg topologicalNerveMap (stab_tForget h))

private theorem isOperadMap_stabMap {k l : ℕ} (h : k ≤ l) :
    IsOperadMap (proj.{u} k) (proj l) (stabMap.{u} h) := by
  refine ⟨stabMap_proj h, fun e he ↦ (isInertEdge_proj_iff l _).2 ?_⟩
  rw [Category.assoc, stabMap_proj]
  exact he.1

private theorem isOperadMap_proj (k : ℕ) : IsOperadMap (proj.{u} k) (𝟙 _) (proj k) :=
  ⟨Category.comp_id _, fun e he ↦ by
    obtain ⟨M, N, f, h, hf⟩ := he.1
    exact ⟨⟨M, N, f, (Category.comp_id _).trans h, hf⟩,
      CommutativeAlgebraCoproducts.isCocartesianEdge_id _⟩⟩

private theorem isInertEdge_of_comp_proj (k : ℕ) (e : (Δ[1] : SSet.{u}) ⟶ E.{u} k)
    (he : IsInertEdge (𝟙 _) (e ≫ proj k)) : IsInertEdge (proj k) e := by
  refine (isInertEdge_proj_iff k e).2 ?_
  have := he.1
  rwa [Category.comp_id] at this

private theorem exists_hasLiftingProperty (m : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, HasLiftingProperty (boundary.{u} m).ι (proj.{u} k) :=
  ⟨max 2 m, fun k hk ↦ littleCubes_boundary_lifts (n := k - 1) (by omega) (by omega) m (by omega)⟩

end HABook.LittleCubesColimit

open HABook.LittleCubesColimit

set_option backward.isDefEq.respectTransparency false in
/-- Higher Algebra, Corollary 5.1.1.5. The commutative ∞-operad is the colimit of the sequence
`E_0 ⟶ E_1 ⟶ E_2 ⟶ ⋯` of the little cubes ∞-operads and the stabilization maps. -/
public theorem HABook.littleCubesColimit : HASpec.littleCubesColimit.{u} := by
  have hQ (k : ℕ) := quasicategory_E.{u} k
  have hE (k : ℕ) := isInfinityOperad_proj.{u} k
  have hC := isInfinityOperad_id.{u}
  refine ⟨fun k ↦ ⟨hQ k, hE k⟩, ⟨inferInstance, hC⟩, ?_⟩
  intro operadE operadComm inst e j hid hcomp
  exact @exists_isInfinityColimit_of_mono _ inst (fun P ↦ P.1.1) (fun P ↦ P.2.choose)
    (fun P ↦ P.1.2) e (fun P ↦ P.2.choose_spec) hid hcomp operadE operadComm stabMap proj
      isOperadMap_stabMap isOperadMap_proj stabMap_refl stabMap_comp stabMap_proj
        (fun k ↦ mono_stabMap _) isInertEdge_of_comp_proj exists_hasLiftingProperty _
