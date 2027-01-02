module

public import HigherAlgebra.Operad.MultimorphismSpace
public import HigherAlgebra.Operad.TensorFunctor
-- Reuse the morphisms of finite pointed sets that separate one element from the others.
import all HigherAlgebra.Operad.SymmetricCompatibleLocalization
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.SymmetricMonoidalSubcategory
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter7.CoproductHomotopyDimension
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Tensor functors of higher arity in one variable

Let `q : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category with binary tensor functor `G`, and
let `K` be a tensor functor of arity `n`. Fix all variables of `K` except the variable `j`.
The resulting functor is homotopic to the tensor product with one fixed object
(`IsTensorFunctor.exists_areHomotopic_oneVariable`). The proof constructs this object as the
tensor product of the fixed variables.

For the proof, the operation of arity `n` is divided through the morphism `⟨n⟩ ⟶ ⟨2⟩` that
sends `j` to the first element and all others to the second one.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.FinitePointed (allToOne ρ)
open HigherToposTheory (AreHomotopic IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.PresheafToposCotensors (exists_homotopyInverse)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

local notation "one" => ComposableArrows.mk₀ (FinitePointed.obj 1)

/-- Let `E` be a homotopy section of a functor to a product with components `F i`. The component
`i` of the image of a family `k` under `E` is homotopic to `k i`. -/
private theorem areHomotopic_component {J : Type u} {A : J → SSet.{u}} {B W : SSet.{u}}
    {E : (∏ᶜ A) ⟶ B} {F : ∀ i, B ⟶ A i} (hE : AreHomotopic (E ≫ Pi.lift F) (𝟙 _))
    (k : ∀ i, W ⟶ A i) (i : J) {F' : B ⟶ A i} (hF' : AreHomotopic F' (F i)) :
    AreHomotopic ((Pi.lift k ≫ E) ≫ F') (k i) := by
  have h₁ := hE.comp_right (Pi.π A i)
  rw [Category.assoc, Limits.Pi.lift_comp_π, Category.id_comp] at h₁
  have h := ((hF'.comp_left E).trans h₁).comp_left (Pi.lift k)
  rwa [Limits.Pi.lift_comp_π, ← Category.assoc] at h

/-- Let the maps `F i` be the components of an equivalence from `A` to a product. A map to `A` is
homotopic to a constant map if its composite with each `F i` is. -/
private theorem exists_areHomotopic_const {J : Type u} {A W : SSet.{u}} {B : J → SSet.{u}}
    [A.Quasicategory] [∀ i, (B i).Quasicategory] {F : ∀ i, A ⟶ B i}
    (hF : categoricalEquivalences (Pi.lift F)) {f : W ⟶ A} {c : ∀ i, (B i) _⦋0⦌}
    (h : ∀ i, AreHomotopic (f ≫ F i) (SSet.const (c i))) :
    ∃ a, AreHomotopic f (SSet.const a) := by
  have : (∏ᶜ B).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  obtain ⟨E, hE, -⟩ := exists_homotopyInverse hF
  let b : (Δ[0] : SSet.{u}) ⟶ ∏ᶜ B := Pi.lift fun i ↦ SSet.const (c i)
  let t : W ⟶ Δ[0] := SSet.const (SSet.yonedaEquiv (𝟙 Δ[0]))
  have h₁ : AreHomotopic (f ≫ Pi.lift F) (t ≫ b) :=
    (HigherToposTheory.areHomotopic_pi_iff inferInstance).2 fun i ↦ by
      rw [Category.assoc, Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π,
        SSet.comp_const]
      exact h i
  refine ⟨(b ≫ E).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])), ?_⟩
  have h₂ := (hE.comp_left f).symm.trans (Category.assoc f _ E ▸ h₁.comp_right E)
  rwa [Category.comp_id, Category.assoc, SSet.const_comp] at h₂

variable {X : SSet.{u}} [X.Quasicategory] {q : X ⟶ FinitePointed.nerve.{u}}

/-- Let `G` be the binary tensor functor of a symmetric monoidal ∞-category and let `K` be a
tensor functor of arity `n`. If all components of a family `k` of functors except `k j` are
constant, then the composite of `k` with `K` is homotopic to the tensor product of `k j` with
a fixed object. -/
theorem IsTensorFunctor.exists_areHomotopic_oneVariable (hq : IsCocartesianFibration q)
    (hq' : IsInfinityOperad q)
    {G : (strictFiber q one ⊗ strictFiber q one : SSet.{u}) ⟶ strictFiber q one}
    (hG : IsTensorFunctor q (T' := fun _ : ULift.{u} (Fin 2) ↦ one)
      (fun i ↦ nerve.edgeMk (ρ (FinitePointed.obj 2) i))
      (nerve.edgeMk (allToOne (FinitePointed.obj 2)))
      (lift (Pi.π (fun _ ↦ strictFiber q one) ⟨0⟩) (Pi.π (fun _ ↦ strictFiber q one) ⟨1⟩) ≫ G))
    {N : FinitePointed.{u}}
    {K : (∏ᶜ fun _ : ULift.{u} (Fin N.arity) ↦ strictFiber q one) ⟶ strictFiber q one}
    (hK : IsTensorFunctor q (T' := fun _ ↦ one) (fun i ↦ nerve.edgeMk (ρ N i))
      (nerve.edgeMk (allToOne N)) K) (j : ULift.{u} (Fin N.arity)) {W : SSet.{u}}
    (k : ULift.{u} (Fin N.arity) → (W ⟶ strictFiber q one))
    (hk : ∀ i, i ≠ j → ∃ c, k i = SSet.const c) :
    ∃ z, AreHomotopic (Pi.lift k ≫ K) (lift (k j) (SSet.const z) ≫ G) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have qf := quasicategory_strictFiber (p := q)
  have hq₁ : IsInfinityOperad (q ≫ 𝟙 _) := by rwa [Category.comp_id]
  have qp (M : FinitePointed.{u}) :
      (∏ᶜ fun _ : ULift.{u} (Fin M.arity) ↦ strictFiber q one).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  have comp {L M M' : FinitePointed.{u}} (a : L ⟶ M) (b : M ⟶ M') {A B H H'}
      (hA : IsEdgeTransport q (nerve.edgeMk a) A H) (hB : IsEdgeTransport q (nerve.edgeMk b) B H')
      {D H''} (hD : IsEdgeTransport q (nerve.edgeMk (a ≫ b)) D H'')
      (w : W ⟶ strictFiber q (nerveEquiv.symm L)) : AreHomotopic ((w ≫ A) ≫ B) (w ≫ D) := by
    obtain ⟨_, h⟩ := hA.exists_comp ((nerve.nonempty_compStruct_iff a b _).2 rfl).some hB
    exact Category.assoc w A B ▸ (h.areHomotopic hq hD).comp_left w
  -- Represent the family `k` by a functor `w` to the fiber over `N`.
  obtain ⟨F, B, hF, ⟨_, hB⟩, hFB⟩ := hK
  obtain ⟨E, -, hE⟩ := exists_homotopyInverse
    (isInfinityOperad_id.categoricalEquivalences_lift hq hq₁ (isDirectSum_edgeMk_ρ N) hF)
  let w := Pi.lift k ≫ E
  have hw (i) {F' H} (hF' : IsEdgeTransport q (nerve.edgeMk (ρ N i)) F' H) :
      AreHomotopic (w ≫ F') (k i) :=
    areHomotopic_component hE k i (hF'.areHomotopic hq (hF i).choose_spec)
  have hwB : AreHomotopic (Pi.lift k ≫ K) (w ≫ B) := by
    have h := (hE.comp_right K).symm.trans (Category.assoc E _ K ▸ hFB.comp_left E)
    rw [Category.id_comp] at h
    exact Category.assoc (Pi.lift k) E B ▸ h.comp_left (Pi.lift k)
  -- The image of `w` in the fiber over the other elements is constant.
  obtain ⟨D, _, hD⟩ := exists_isEdgeTransport hq (nerve.edgeMk (forget j))
  choose F' hF' using fun i ↦ exists_isEdgeTransport hq (nerve.edgeMk (ρ (others j) i))
  choose c hc using fun i : ULift.{u} (Fin (others j).arity) ↦
    hk ((othersEquiv j).symm i.down).1 ((othersEquiv j).symm i.down).2
  obtain ⟨y, hy⟩ := exists_areHomotopic_const (isInfinityOperad_id.categoricalEquivalences_lift
    hq hq₁ (isDirectSum_edgeMk_ρ (others j)) hF') (f := w ≫ D) (c := c) fun i ↦ by
      obtain ⟨_, _, hi⟩ := exists_isEdgeTransport hq (nerve.edgeMk (forget j ≫ ρ (others j) i))
      have h := comp _ _ hD (hF' i).choose_spec hi w
      rw [forget_ρ] at hi
      exact hc i ▸ h.trans (hw _ hi)
  -- Divide the operation through the fiber over `⟨2⟩`.
  obtain ⟨F₂, B₂, hF₂, ⟨_, hB₂⟩, hFB₂⟩ := hG
  obtain ⟨A, _, hA⟩ := exists_isEdgeTransport hq (nerve.edgeMk (splitAt j))
  obtain ⟨M, _, hM⟩ := exists_isEdgeTransport hq (nerve.edgeMk (allToOne (others j)))
  have h₀ : AreHomotopic ((w ≫ A) ≫ F₂ ⟨0⟩) (k j) := by
    obtain ⟨_, _, h⟩ := exists_isEdgeTransport hq
      (nerve.edgeMk (splitAt j ≫ ρ (FinitePointed.obj 2) ⟨0⟩))
    have h' := comp _ _ hA (hF₂ ⟨0⟩).choose_spec h w
    rw [splitAt_ρ_zero] at h
    exact h'.trans (hw j h)
  have h₁ : AreHomotopic ((w ≫ A) ≫ F₂ ⟨1⟩) (SSet.const (M.app (op ⦋0⦌) y)) := by
    obtain ⟨_, _, h⟩ := exists_isEdgeTransport hq
      (nerve.edgeMk (splitAt j ≫ ρ (FinitePointed.obj 2) ⟨1⟩))
    have h' := comp _ _ hA (hF₂ ⟨1⟩).choose_spec h w
    rw [splitAt_ρ_one] at h
    exact (h'.trans (comp _ _ hD hM h w).symm).trans (SSet.const_comp y M ▸ hy.comp_right M)
  have h₂ : AreHomotopic ((w ≫ A) ≫ B₂) (w ≫ B) := by
    obtain ⟨_, _, h⟩ := exists_isEdgeTransport hq
      (nerve.edgeMk (splitAt j ≫ allToOne (FinitePointed.obj 2)))
    have h' := comp _ _ hA hB₂ h w
    rw [splitAt_allToOne] at h
    exact h'.trans ((h.areHomotopic hq hB).comp_left w)
  have e : Pi.lift (fun i ↦ (w ≫ A) ≫ F₂ i) = (w ≫ A) ≫ Pi.lift F₂ :=
    Limits.Pi.hom_ext _ _ fun i ↦ by
      rw [Category.assoc _ (Pi.lift F₂), Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π]
  have h₃ : AreHomotopic ((w ≫ A) ≫ B₂) (lift ((w ≫ A) ≫ F₂ ⟨0⟩) ((w ≫ A) ≫ F₂ ⟨1⟩) ≫ G) :=
    (hFB₂.symm.comp_left (w ≫ A)).trans (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) e.symm)).trans (piLift_comp_two _ G) ▸ .refl _)
  exact ⟨M.app (op ⦋0⦌) y,
    hwB.trans ((h₂.symm.trans h₃).trans ((h₀.lift h₁).comp_right G))⟩

end HigherAlgebra.Operad
