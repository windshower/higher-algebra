module

public import HigherAlgebra.Pointed.SuspensionFunctor
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Limits.SquareInvariance
import HigherAlgebra.Pointed.CofiberChoices
import HigherAlgebra.Pointed.CofiberRotation
import HigherAlgebra.Pointed.FiberUniqueness
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.Quasicategories.RepresentedMorphisms
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.ShiftFunctors
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.EtalePropositionComplete
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Stability and the suspension functor

Let `C` be a pointed quasicategory in which all arrows have cofibers. We show that `C` is stable if
and only if its suspension functor is an equivalence.

Suppose that suspension is an equivalence. Then a cofiber sequence is determined by its second
arrow, see `HigherAlgebra.Pointed.categoricalEquivalences_rightEdge`. Let `σ` be a cofiber sequence.
We write `σ` as the square of second targets of a square of cofiber sequences whose first arrows
form a pullback square. Since the passage from the first to the second arrow is an equivalence, it
preserves this pullback square. We apply it twice and evaluate at the source to see that `σ` is a
pullback square. All arrows have fibers, since each arrow is the second arrow of a cofiber sequence.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge isPushoutSquare_braiding_iff)
open LeanFormalizations.Quasicategories (IsPointed IsZero stdSimplex_hom_ext_on_vertices)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-! ### Cofiber sequences are pullback squares -/

/-- The map `((a, b), (i, j)) ↦ ((min i a, min j b), max j a)`. -/
private def unfold : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶
    ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ fst _ _) ≫ intervalMin)
    (lift (snd _ _ ≫ snd _ _) (fst _ _ ≫ snd _ _) ≫ intervalMin))
    (lift (snd _ _ ≫ snd _ _) (fst _ _ ≫ fst _ _) ≫ intervalMax)

omit [C.Quasicategory] in
private theorem forall_vertex {p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ → Prop}
    (h : ∀ i j, p (squareShapeVertex i j)) (v) : p v := by
  have := h (SSet.stdSimplex.obj₀Equiv v.1) (SSet.stdSimplex.obj₀Equiv v.2)
  exact (congrArg p (Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _))).mp this

private theorem hom_ext_square {f g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]}
    (h : ∀ i j, f.app (op ⦋0⦌) (squareShapeVertex i j) = g.app (op ⦋0⦌) (squareShapeVertex i j)) :
    f = g := by
  have h' := forall_vertex (p := fun v => f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v) h
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
  all_goals refine stdSimplex_hom_ext_on_vertices fun v => ?_
  · exact congrArg (fun x => x.1.1) (h' v)
  · exact congrArg (fun x => x.1.2) (h' v)
  · exact congrArg (fun x => x.2) (h' v)

omit [C.Quasicategory] in
/-- The fibers of `unfold` over the second factor. -/
private theorem const_unfold (F : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (i j : Fin 2) :
    (∃ e, lift (𝟙 _) (SSet.const (squareShapeVertex i j)) ≫ unfold ≫ F = fst _ _ ≫ e) ∨
      (∃ e, lift (𝟙 _) (SSet.const (squareShapeVertex i j)) ≫ unfold ≫ F = snd _ _ ≫ e) ∨
      lift (𝟙 _) (SSet.const (squareShapeVertex i j)) ≫ unfold ≫ F = SSet.ι₁ ≫ F := by
  fin_cases j
  · refine .inl ⟨lift (lift (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
      intervalMin) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫ F, ?_⟩
    simp only [← Category.assoc]
    refine congrArg (· ≫ F) (hom_ext_square fun a b => ?_)
    fin_cases i <;> fin_cases a <;> fin_cases b <;> rfl
  · fin_cases i
    · refine .inr (.inl ⟨lift (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ F, ?_⟩)
      simp only [← Category.assoc]
      refine congrArg (· ≫ F) (hom_ext_square fun a b => ?_)
      fin_cases a <;> fin_cases b <;> rfl
    · refine .inr (.inr ?_)
      rw [← Category.assoc]
      refine congrArg (· ≫ F) (hom_ext_square fun a b => ?_)
      fin_cases a <;> fin_cases b <;> rfl

omit [C.Quasicategory] in
/-- The restrictions of `unfold` to vertices of the first factor on the lower edge. -/
private theorem unfold_const (F : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (i : Fin 2) :
    (∃ e, lift (SSet.const (squareShapeVertex i 0)) (𝟙 _) ≫ unfold ≫ F = fst _ _ ≫ e) ∨
      (∃ e, lift (SSet.const (squareShapeVertex i 0)) (𝟙 _) ≫ unfold ≫ F = snd _ _ ≫ e) := by
  fin_cases i
  · refine .inr ⟨lift (SSet.const (squareShapeVertex 0 0)) (𝟙 _) ≫ F, ?_⟩
    simp only [← Category.assoc]
    refine congrArg (· ≫ F) (hom_ext_square fun a b => ?_)
    fin_cases a <;> fin_cases b <;> rfl
  · refine .inl ⟨lift (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ F, ?_⟩
    simp only [← Category.assoc]
    refine congrArg (· ≫ F) (hom_ext_square fun a b => ?_)
    fin_cases a <;> fin_cases b <;> rfl

omit [C.Quasicategory] in
/-- The restriction of `unfold` to the vertex 11 of the first factor. -/
private theorem unfold_one_one (F : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ unfold ≫ F = SSet.ι₁ ≫ F := by
  rw [← Category.assoc]
  refine congrArg (· ≫ F) (hom_ext_square fun a b => ?_)
  fin_cases a <;> fin_cases b <;> rfl

/-- A square extends to a cube whose opposite face consists of zero objects. -/
private theorem exists_cone (hC : IsPointed C) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    ∃ F : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, SSet.ι₁ ≫ F = σ ∧
      ∀ v, IsZero C ((SSet.ι₀ ≫ F).app (op ⦋0⦌) v) := by
  obtain ⟨z, hz⟩ := hC
  have := functorSimplicialSet_quasicategory ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C
  obtain ⟨a, ha⟩ := exists_arrow_represents
    ((isZero_homotopyCategory (isZero_functionSpaceVertexEquiv_const _ hz)).to_
      (mk (SSet.functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C σ)))
  have h (i : Fin 2) : SSet.functionSpaceVertexEquiv _ C
      (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ uncurry a) =
        a.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) := by
    rw [← curry_vertex, curry_uncurry, Equiv.apply_symm_apply]
  refine ⟨uncurry a, (SSet.functionSpaceVertexEquiv _ C).injective ((h 1).trans ha.app_one),
    fun v => ?_⟩
  have h₀ : SSet.ι₀ ≫ uncurry a = SSet.const z :=
    (SSet.functionSpaceVertexEquiv _ C).injective ((h 0).trans ha.app_zero)
  rw [h₀]
  exact (congrArg (IsZero C) (represents_const z).app_zero).mpr hz

/-- If suspension is an equivalence, then cofiber sequences are pullback squares. -/
private theorem isPullbackSquare_of_isCofiberSequence (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f)
    (hR : SSet.categoricalEquivalences ((cofiberSequences C).ι ≫ rightEdge C))
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsCofiberSequence σ) : IsPullbackSquare σ := by
  obtain ⟨F, rfl, hF⟩ := exists_cone hC σ
  have hG (v) : (SSet.functionSpaceVertexEquiv _ C).symm ((curry (unfold ≫ F)).app (op ⦋0⦌) v) =
      lift (𝟙 _) (SSet.const v) ≫ unfold ≫ F := curry_vertex _ v
  have hG' (v) : curry (unfold ≫ F) ≫ evalAtVertex v C =
      lift (SSet.const v) (𝟙 _) ≫ unfold ≫ F := by
    rw [comp_evalAtVertex, uncurry_curry]
  -- The square of cofiber sequences.
  have hc (v) : IsCofiberSequence
      ((SSet.functionSpaceVertexEquiv _ C).symm ((curry (unfold ≫ F)).app (op ⦋0⦌) v)) := by
    rw [hG]
    revert v
    refine forall_vertex fun i j => ⟨?_, ?_⟩
    · have e (w : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) _⦋0⦌)
          (h : (lift (𝟙 _) (SSet.const (squareShapeVertex i j)) ≫ unfold).app (op ⦋0⦌)
            (squareShapeVertex 0 1) = w) (hw : IsZero C (F.app (op ⦋0⦌) w)) :
          IsZero C ((lift (𝟙 _) (SSet.const (squareShapeVertex i j)) ≫ unfold ≫ F).app (op ⦋0⦌)
            (squareShapeVertex 0 1)) :=
        (congrArg (fun w => IsZero C (F.app (op ⦋0⦌) w)) h).mpr hw
      fin_cases j
      · exact e _ (by fin_cases i <;> rfl) (hF (squareShapeVertex 0 0))
      · exact e _ (by fin_cases i <;> rfl) hσ.1
    · obtain ⟨e, h⟩ | ⟨e, h⟩ | h := const_unfold F i j
      · exact h ▸ (isPushoutSquare_braiding_iff _).1 (GiraudDisjointness.isPushoutSquare_snd_comp e)
      · exact h ▸ GiraudDisjointness.isPushoutSquare_snd_comp e
      · exact h ▸ hσ.2
  let G : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (cofiberSequences C : SSet.{u}) :=
    SSet.Subcomplex.lift (curry (unfold ≫ F)) (range_le_fullSubcategory_of_vertices _ _ hc)
  have hι : G ≫ (cofiberSequences C).ι = curry (unfold ≫ F) := SSet.Subcomplex.lift_ι _ _
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) C
  have := functorSimplicialSet_quasicategory ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C
  have : (cofiberSequences C : SSet.{u}).Quasicategory := by
    unfold cofiberSequences
    infer_instance
  -- The first arrows form a pullback square.
  have h₁ : IsPullbackSquare (G ≫ topEdge C) := by
    refine SliceClassification.isPullbackSquare_functor_of_pointwise
      (SSet.stdSimplex.obj₀Equiv.symm.surjective.forall.2 fun i => ?_)
    have e : (G ≫ topEdge C) ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm i) C =
        lift (SSet.const (squareShapeVertex i 0)) (𝟙 _) ≫ unfold ≫ F := by
      rw [← hG', ← hι, topEdge, Category.assoc, Category.assoc, Category.assoc,
        SliceClassification.pre_evaluation]
      rfl
    rw [e]
    obtain ⟨e, h⟩ | ⟨e, h⟩ := unfold_const F i
    · exact h ▸ (isPullbackSquare_swap _).1 (GiraudDisjointness.isPullbackSquare_snd_comp e)
    · exact h ▸ GiraudDisjointness.isPullbackSquare_snd_comp e
  have hT := trivialKanFibrations_topEdge hC h
  obtain ⟨r, hr⟩ := exists_section_of_trivialKanFibrations hT
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hT
  have hT' := SSet.categoricalEquivalence_of_rlp_monomorphisms hT
  have hr' : SSet.categoricalEquivalences r :=
    SSet.categoricalEquivalences.of_postcomp r _ hT' (hr ▸ SSet.categoricalEquivalences.of_isIso _)
  -- Pass to the second arrows twice.
  have h₂ := (isPullbackSquare_comp_iff_of_categoricalEquivalences hR G).2
    ((isPullbackSquare_comp_iff_of_categoricalEquivalences hT' G).1 h₁)
  have h₃ := (isPullbackSquare_comp_iff_of_categoricalEquivalences hR _).2
    ((isPullbackSquare_comp_iff_of_categoricalEquivalences hr' _).2 h₂)
  have h₄ := (congrArg IsLimitDiagram (Category.assoc _ _ _)).mp
    (isLimitDiagram_arrowEndpoint_zero h₃)
  have hR' (i : Fin 2) : rightEdge C ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm i) C =
      evalAtVertex (squareShapeVertex 1 i) C := by
    rw [rightEdge, SliceClassification.pre_evaluation]
    rfl
  have e : r ≫ (cofiberSequences C).ι ≫ evalAtVertex (squareShapeVertex 1 0) C =
      evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C := by
    rw [← Category.id_comp (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C), ← hr, topEdge,
      Category.assoc, Category.assoc, SliceClassification.pre_evaluation]
    rfl
  have h₅ : (((G ≫ (cofiberSequences C).ι ≫ rightEdge C) ≫ r) ≫
      (cofiberSequences C).ι ≫ rightEdge C) ≫
        LeanFormalizations.Quasicategories.arrowEndpoint C 0 = SSet.ι₁ ≫ F := by
    have h₀ : LeanFormalizations.Quasicategories.arrowEndpoint C 0 =
      evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) C := rfl
    simp only [Category.assoc]
    rw [h₀, hR', e, hR', reassoc_of% hι, hG', unfold_one_one]
  exact h₅ ▸ h₄

/-! ### The criterion -/

/-- If the second arrow determines a cofiber sequence, then every arrow is a second arrow. -/
private theorem exists_isCofiberSequence_squareRightEdge_eq
    (hR : SSet.categoricalEquivalences ((cofiberSequences C).ι ≫ rightEdge C))
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    ∃ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberSequence τ ∧ squareRightEdge τ = f := by
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) C
  have : (cofiberSequences C : SSet.{u}).Quasicategory := by
    unfold cofiberSequences
    infer_instance
  have := ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
    _).2 hR).isEquivalence_mapHomotopyCategory
  obtain ⟨x, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage
    (F := SSet.mapHomotopyCategory ((cofiberSequences C).ι ≫ rightEdge C))
    (mk (SSet.functionSpaceVertexEquiv _ C f))
  obtain ⟨x, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨σ, hσ⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective x.1
  have hc : IsCofiberSequence σ := by
    have := (mem_fullSubcategory_obj_zero _ _).1 x.2
    rw [← hσ] at this
    exact (congrArg IsCofiberSequence (Equiv.symm_apply_apply _ _)).mp this
  have e : SSet.functionSpaceVertexEquiv _ C (squareRightEdge σ) =
      ((cofiberSequences C).ι ≫ rightEdge C).app (op ⦋0⦌) x := by
    refine (SSet.functionSpaceVertexEquiv_pre _ _).symm.trans ?_
    rw [hσ]
    rfl
  have hf : AreHomotopic (squareRightEdge σ) f := ⟨eqToIso (congrArg mk e) ≪≫ i⟩
  let j : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)
  have : IsSplitMono j := ⟨⟨snd _ _, CartesianMonoidalCategory.lift_snd _ _⟩⟩
  obtain ⟨τ, h₁, h₂⟩ := exists_areHomotopic_extension j σ hf
  exact ⟨τ, (isCofiberSequence_iff_of_areHomotopic h₂).1 hc, h₁⟩

/-- The suspension functor of a stable quasicategory is an equivalence. -/
theorem IsStable.categoricalEquivalences_suspension (hC : IsStable C)
    {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ) :
    SSet.categoricalEquivalences (suspension σ) := by
  have key {X Y : SSet.{u}} {p : X ⟶ Y} (hp : trivialKanFibrations p) :
      SSet.categoricalEquivalences p := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
    exact SSet.categoricalEquivalence_of_rlp_monomorphisms hp
  let s : C ⟶ (suspensionSquares C : SSet.{u}) := SSet.Subcomplex.lift σ
    (range_le_suspensionSquares σ fun x => ⟨_, _, hσ.isSuspensionSquare x⟩)
  have hs : s ≫ (suspensionSquares C).ι = σ := SSet.Subcomplex.lift_ι _ _
  have h₀ : SSet.categoricalEquivalences s :=
    SSet.categoricalEquivalences.of_postcomp s _
      (key (trivialKanFibrations_suspensionSquares hC.1 hC.hasCofiber)) (by
        rw [reassoc_of% hs, hσ.comp_evalAtVertex_zero_zero]
        exact SSet.categoricalEquivalences.of_isIso _)
  rw [suspension, ← hs, Category.assoc]
  exact SSet.categoricalEquivalences.comp_mem _ _ h₀
    (key hC.trivialKanFibrations_suspensionSquares_one_one)

/-- Let `C` be a pointed quasicategory in which all arrows have cofibers. If the suspension functor
of `C` is an equivalence, then `C` is stable. -/
theorem isStable_of_categoricalEquivalences_suspension (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f)
    {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ)
    (he : SSet.categoricalEquivalences (suspension σ)) : IsStable C := by
  have hR := categoricalEquivalences_rightEdge hC h hσ he
  have hp {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsCofiberSequence σ) : IsFiberSequence σ :=
    ⟨hσ.1, isPullbackSquare_of_isCofiberSequence hC h hR hσ⟩
  refine ⟨hC, fun f => ⟨?_, h f⟩, fun σ _ => ⟨fun hσ => ⟨hσ.1, ?_⟩, hp⟩⟩
  · obtain ⟨τ, hτ, e⟩ := exists_isCofiberSequence_squareRightEdge_eq hR f
    exact ⟨τ, hp hτ, e⟩
  · obtain ⟨τ, hτ, e⟩ := exists_isCofiberSequence_squareRightEdge_eq hR (squareRightEdge σ)
    have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    have H := ((isCofiberSequence_oppositeSquare_iff τ).2 (hp hτ)).areHomotopic
      ((isCofiberSequence_oppositeSquare_iff σ).2 hσ) (by
        rw [squareTopEdge_oppositeSquare, squareTopEdge_oppositeSquare, e])
    rw [← isPullbackSquare_oppositeSquare_iff, ← isPullbackSquare_iff_of_areHomotopic H,
      isPullbackSquare_oppositeSquare_iff]
    exact hτ.2

/-- A pointed quasicategory in which all arrows have cofibers is stable if and only if its
suspension functor is an equivalence. -/
theorem isStable_iff_categoricalEquivalences_suspension (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f)
    {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ) :
    IsStable C ↔ SSet.categoricalEquivalences (suspension σ) :=
  ⟨fun hs => hs.categoricalEquivalences_suspension hσ,
    isStable_of_categoricalEquivalences_suspension hC h hσ⟩

end HigherAlgebra.Stable
