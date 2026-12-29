module

public import HigherAlgebra.DGCategory.CycleWhiskering
public import HigherAlgebra.DGCategory.Nerve.Comparison
public import HigherAlgebra.DGCategory.Nerve.UnderlyingCategory
public import HigherAlgebra.DGCategory.UniverseLift
public import HigherToposTheory.Chapter1.DiscreteSpaces

/-!
# Strict diagrams in the differential graded nerve

Let `D` be a differential graded category with an underlying category `C`. For a diagram in `C`, the
map `NerveModel.ofDiagram` to the differential graded nerve factors through the homotopy coherent
nerve of the simplicial category of `D`. This allows us to use criteria for simplicial categories
in the differential graded nerve.

In the homotopy coherent nerve a chain of morphisms of `C` gives constant simplices of the mapping
spaces. The normalized families of constant simplices are zero in positive degrees. So the signed
sums over permutations in the comparison map vanish, except at the pairs.

The simplicial category uses the universe lift of `D`, because the criteria need the objects and
the simplices of the mapping spaces in the same universe.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.DoldKan HigherAlgebra.DGNerve HigherAlgebra.SimplicialCategory
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C}

/-- The same differential graded category, with objects in the category underlying its simplicial
category. -/
abbrev onCycleCategory (D : DGCategory.{w, v} k C) : DGCategory.{w, v} k D.CycleCategory := D

/-- The simplicial category of `D` is a simplicial model of `D`. -/
def cycleModel (D : DGCategory.{w, v} k C) : D.onCycleCategory.SimplicialModel where
  iso _ _ := Iso.refl _
  iso_id _ _ _ := rfl
  iso_comp _ _ _ _ _ _ := rfl

variable [Category.{v} C] (U : D.UnderlyingCategory)

/-- The functor from the underlying category to the category underlying the simplicial category of
the universe lift. -/
noncomputable def UnderlyingCategory.toCycleCategory : C ⥤ D.ulift.CycleCategory where
  obj X := D.ulift.cycleObj X
  map f := D.ulift.cycleHom (u := liftEquiv (U.equiv f).1)
    (congrArg liftEquiv (U.equiv f).2)
  map_id X := by
    have h : liftEquiv (U.equiv (𝟙 X)).1 = D.ulift.one X := congrArg _ (U.equiv_id X)
    simp only [h]
    exact D.ulift.cycleHom_one X
  map_comp f g := by
    have h : liftEquiv (U.equiv (f ≫ g)).1 = D.ulift.comp (add_zero 0)
      (liftEquiv (U.equiv g).1) (liftEquiv (U.equiv f).1) := congrArg _ (U.equiv_comp f g)
    simp only [h]
    exact D.ulift.cycleHom_comp _ _ _

private theorem sum_sign_smul_unit {K : ChainComplex (ModuleCat.{v} k) ℤ} (e : K.X 0) (m : ℕ) :
    ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • SimplexFamily.unit (M := K) m e m (𝟙 _) =
      SimplexFamily.unit (M := K) m e m (𝟙 _) := by
  cases m with
  | zero => simp
  | succ m => exact Finset.sum_eq_zero fun σ _ => smul_zero _

/-- The chain of a constant simplex. -/
private theorem chain_const {X Y : C} (f : X ⟶ Y) {K : SSet.{max w v}} {m : ℕ} (t : K _⦋m⦌) :
    D.ulift.cycleModel.chain ((SemiCartesianMonoidalCategory.toUnit K ≫
      eHomEquiv SSet.{max w v} (U.toCycleCategory.map f)).app (op ⦋m⦌) t) =
      SimplexFamily.unit (M := D.ulift.Map X Y) m (liftEquiv (U.equiv f).1) m (𝟙 _) := by
  rw [show eHomEquiv SSet.{max w v} (U.toCycleCategory.map f) = _ from
    D.ulift.eHomEquiv_cycleHom _]
  rfl

private theorem coherentFamily_ordinaryChainSimplex {n : ℕ} (c : ComposableArrows C n) :
    (D.ulift.cycleModel.coherentFamily
      (ordinaryChainSimplex (c ⋙ U.toCycleCategory))).1 =
      familyLift n (ofComposableArrows U.equiv c) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext I a b z hI
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hI.nonneg
  obtain ⟨e, he⟩ := hI.exists_enumerates
  have h (σ : Equiv.Perm (Fin m)) := (congrArg (fun φ => D.ulift.cycleModel.chain
    (φ.app (op ⦋m⦌) (flagSimplex (fun l => e (σ l)) hI.2.2.1.le fun l => he.between (σ l))))
    (ordinaryChainSimplex_map (c ⋙ U.toCycleCategory) (vertex a) (vertex b) hI.2.2.1.le)).trans
      (chain_const U (c.map (homOfLE hI.2.2.1.le)) _)
  refine (D.ulift.cycleModel.coherentFamily_apply _ hI he).trans
    ((Finset.sum_congr rfl fun σ _ => congrArg _ (h σ)).trans ((sum_sign_smul_unit _ _).trans ?_))
  cases m with
  | zero => exact (congrArg liftEquiv (ofComposableArrows_pair U.equiv c hI)).symm
  | succ m =>
    exact (congrArg liftEquiv (ofComposableArrows_eq_zero U.equiv c hI (by lia))).symm

/-- The map to the differential graded nerve that is given by a diagram in the underlying category
factors through the homotopy coherent nerve. -/
theorem NerveModel.ofDiagram_eq_comp_comparison {C : Type (max w v)}
    {D : DGCategory.{max w v, v} k C} [Category.{v} C] (U : D.UnderlyingCategory)
    (M : D.NerveModel) {J : Type (max w v)} [SmallCategory J] (G : J ⥤ C) :
    M.ofDiagram U G = nerveMap (G ⋙ U.toCycleCategory) ≫
      ordinaryToSimplicialNerve D.ulift.CycleCategory ≫ D.ulift.cycleModel.comparison M.ulift := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun c => ?_
  refine (M.ulift.equiv Δ.unop.len).injective (Subtype.ext ?_)
  refine (congrArg (familyLift _) (M.equiv_ofDiagram U G c)).trans ?_
  refine (coherentFamily_ordinaryChainSimplex U (c ⋙ G)).symm.trans ?_
  refine (congrArg Subtype.val (D.ulift.cycleModel.equiv_comparison M.ulift _)).symm.trans ?_
  exact congrArg (fun F => (M.ulift.equiv Δ.unop.len
    ((D.ulift.cycleModel.comparison M.ulift).app Δ F)).1)
    (ordinaryToSimplicialNerve_app Δ (c ⋙ G ⋙ U.toCycleCategory)).symm

end HigherAlgebra.DGCategory
