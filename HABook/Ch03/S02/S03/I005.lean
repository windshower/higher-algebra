module

public import HASpec.Ch03.S02.S03.I005
import HABook.Ch03.S02.S02.I005
import HABook.Ch03.S02.S03.I004
import HigherAlgebra.FinitePointed.EssentiallySmallNerve
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.RelativeAlgebraClosure
import HigherAlgebra.Operad.TensorFunctorOneVariable
import HigherAlgebra.Presentable.AccessibleLimits
import HigherToposTheory.Chapter5.AccessibleFunctorCategories
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Limits (PreservesColimitsOfShape)
open HigherAlgebra.Presentable (isPresentableQuasicategory_iff_admitsSmallLimits)
open HigherToposTheory (IsCocartesianFibration IsEssentiallySmallQuasicategory
  IsPresentableQuasicategory)
open HigherToposTheory.EssentiallySmallInfinityCategories (
  isEssentiallySmall_iff_isEssentiallySmallQuasicategory)
open HigherToposTheory.AccessibleFunctors (quasicategory_of_isAccessible)
open HigherToposTheory.ElementaryToposCartesianClosed (admitsSmallLimits_of_isPresentable)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HABook

local notation "one" => ComposableArrows.mk₀ (FinitePointed.obj 1)
local notation "two" => FinitePointed.obj 2

private theorem piLift_pair {A B D : SSet.{u}} (k : ULift.{u} (Fin 2) → (A ⟶ B)) (G : B ⊗ B ⟶ D) :
    Pi.lift k ≫ lift (Pi.π _ ⟨0⟩) (Pi.π _ ⟨1⟩) ≫ G = lift (k ⟨0⟩) (k ⟨1⟩) ≫ G := by
  simp only [← Category.assoc, CartesianMonoidalCategory.comp_lift, Limits.Pi.lift_comp_π]

/-- If the tensor product of a symmetric monoidal ∞-category preserves colimits in the first
variable, then every tensor functor preserves colimits in each variable. -/
private theorem preservesColimits_slice {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p)
    (hp' : IsInfinityOperad (p ≫ 𝟙 _))
    {B : (strictFiber p one ⊗ strictFiber p one : SSet.{u}) ⟶ strictFiber p one}
    {F₀ F₁ L : strictFiber p (ComposableArrows.mk₀ two) ⟶ strictFiber p one}
    (hF₀ : ∃ H, IsEdgeTransport p (nerve.edgeMk (FinitePointed.ρ two ⟨0⟩)) F₀ H)
    (hF₁ : ∃ H, IsEdgeTransport p (nerve.edgeMk (FinitePointed.ρ two ⟨1⟩)) F₁ H)
    (hL : ∃ H, IsEdgeTransport p (nerve.edgeMk (FinitePointed.allToOne two)) L H)
    (hB : HigherToposTheory.AreHomotopic (lift F₀ F₁ ≫ B) L) {K : SSet.{u}}
    (hK : ∀ c, PreservesColimitsOfShape K (lift (𝟙 _) (SSet.const c) ≫ B)) {N : FinitePointed.{u}}
    {T' : ULift.{u} (Fin N.arity) → FinitePointed.nerve.{u} _⦋0⦌}
    {T U : FinitePointed.nerve.{u} _⦋0⦌} {g : ∀ i, Edge T (T' i)} {f : Edge T U}
    {G : (∏ᶜ fun i ↦ strictFiber p (T' i)) ⟶ strictFiber p U} (hT : IsDirectSum (𝟙 _) T' T g)
    (hf : EdgeOver (𝟙 _) f (FinitePointed.allToOne N)) (hG : IsTensorFunctor p g f G)
    (i : ULift.{u} (Fin N.arity)) (x : ∀ j, (strictFiber p (T' j)) _⦋0⦌) :
    PreservesColimitsOfShape K ((Pi.lift fun j ↦
      if h : j = i then eqToHom (congrArg (fun k ↦ strictFiber p (T' k)) h.symm)
      else SSet.const (x j)) ≫ G) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : (strictFiber p one).Quasicategory := quasicategory_strictFiber _
  obtain rfl : T = ComposableArrows.mk₀ N := hT.1
  obtain rfl : T' = fun _ ↦ one := funext fun i ↦ (hT.2 i).1.target
  obtain rfl : U = one := hf.target
  obtain rfl : g = fun i ↦ nerve.edgeMk (FinitePointed.ρ N i) := funext fun i ↦ Edge.ext (hT.2 i).1
  obtain rfl : f = nerve.edgeMk (FinitePointed.allToOne N) := Edge.ext hf
  have hB' : IsTensorFunctor p (T' := fun _ : ULift.{u} (Fin 2) ↦ one)
      (fun i ↦ nerve.edgeMk (FinitePointed.ρ two i)) (nerve.edgeMk (FinitePointed.allToOne two))
      (lift (Pi.π (fun _ ↦ strictFiber p one) ⟨0⟩) (Pi.π (fun _ ↦ strictFiber p one) ⟨1⟩) ≫ B) := by
    refine ⟨fun i ↦ if i.down = 0 then F₀ else F₁, L, ?_, hL, ?_⟩
    · rintro ⟨i⟩
      fin_cases i
      · exact hF₀
      · exact hF₁
    · exact (piLift_pair _ B).symm ▸ hB
  obtain ⟨z, hz⟩ := hB'.exists_areHomotopic_oneVariable hp (by rwa [Category.comp_id] at hp') hG i
    (fun j ↦ if h : j = i then eqToHom (congrArg (fun _ ↦ strictFiber p one) h.symm)
      else SSet.const (x j)) fun j hj ↦ ⟨x j, dite_eq_right hj⟩
  refine (hK z).of_areHomotopic ?_
  rw [dite_eq_left rfl, eqToHom_refl] at hz
  exact hz.symm

/-- Higher Algebra, Corollary 3.2.3.5. The ∞-category of algebras is accessible by the
description of algebras as a limit-closed class of sections. It has small limits, which are
computed in the fibers. Hence it is presentable. -/
public theorem presentableAlgebras : HASpec.presentableAlgebras.{u} := by
  refine (and_iff_left_of_imp ?_).2 fun O C _ _ r p hr hO hp ↦ ?_
  · intro hmain C _ p hp _ _ _ _ _ _ _ hpres hT
    obtain ⟨B, ⟨F₀, F₁, L, ⟨H₀, h₀⟩, ⟨H₁, h₁⟩, ⟨H, h⟩, hB⟩, hK⟩ := hT
    have hfib (X : FinitePointed.nerve.{u + 1} _⦋0⦌)
        (hX : (𝟙 FinitePointed.nerve.{u + 1} : _ ⟶ _).app (op ⦋0⦌) X = one) :
        IsPresentableQuasicategory.{u, u + 1} (strictFiber p X) := by
      obtain rfl : X = one := hX
      exact hpres
    have h := ((hmain _ C (𝟙 _) p isInfinityOperad_id FinitePointed.isEssentiallySmall_nerve hp)
      fun X hX ↦ (hfib X hX).1).2 hfib fun K _ ↦ ⟨fun X hX ↦ (hfib X hX).2, ?_⟩
    · simp only [Category.comp_id] at h
      exact h
    · intro N T' T U g f G hsum hf hG i x
      obtain ⟨F, M, hF, ⟨H', hM⟩, hFM⟩ := hG
      refine preservesColimits_slice hp.1 hp.2 ⟨H₀, h₀.1, h₀.2.1, h₀.2.2.1, h₀.2.2.2⟩
        ⟨H₁, h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2⟩ ⟨H, h.1, h.2.1, h.2.2.1, h.2.2.2⟩ hB
        (fun c ↦ (hK K c).2) hsum hf ⟨F, M, fun i ↦ ?_, ⟨H', hM.1, hM.2.1, hM.2.2.1, hM.2.2.2⟩, hFM⟩
        i x
      obtain ⟨H'', h''⟩ := hF i
      exact ⟨H'', h''.1, h''.2.1, h''.2.2.1, h''.2.2.2⟩
  · have h4 := HABook.accessibleOperadFibration.{u} O C r p hr hO hp
    obtain ⟨_, -, hlim⟩ := HABook.relativeAlgebraLimits.{u + 1} O C r p hr hp
    intro _ _ _ _ _ _ _ _ _ _ hacc
    refine (and_iff_left_of_imp ?_).2 fun hc ↦ ?_
    · intro hacc' hpres hcomp
      have ha := hacc' ⟨_, Cardinal.isRegular_aleph0, fun _ _ _ K _ _ ↦ hcomp K⟩
      have := quasicategory_of_isAccessible ha
      refine (isPresentableQuasicategory_iff_admitsSmallLimits ha).2 fun {K} _ ↦
        ((hlim K).2 fun X hX ↦ ?_).1
      have := quasicategory_of_isAccessible (hpres X hX).1
      exact admitsSmallLimits_of_isPresentable (hpres X hX)
    · obtain ⟨h₁, h₂⟩ := h4.1 ⟨hacc, hc⟩
      have hr' : IsInfinityOperad r := hr
      have := hr'.1.isAccessibleQuasicategory_relativeAlgebraSubcomplex
        ((isEssentiallySmall_iff_isEssentiallySmallQuasicategory O).1 hO) hp.1 h₁
        (fun f _ H h ↦ h₂ _ _ f _ ⟨H, h.1, h.2, h.3, h.4⟩)
      simp only [relativeAlgebraSubcomplex, Category.id_comp] at this
      exact this

end HABook
