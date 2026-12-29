module

public import HigherAlgebra.Quasicategories.CoherentIdempotents
public import HigherAlgebra.Stable.StableQuasicategory
public import Mathlib.CategoryTheory.Idempotents.Basic
import HigherAlgebra.Quasicategories.IdempotentComplete
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.IndObjects
import HigherAlgebra.Stable.SplitIdempotents
import HigherToposTheory.Chapter5.IndSmallColimitCocompletion
import HigherToposTheory.Chapter6.FiniteLimitColimitRelations

/-!
# Idempotents in a stable quasicategory

Let `C` be a stable quasicategory. Every loop of `C` that is idempotent in the homotopy category is
the restriction of a diagram `Idem ⟶ C`. The Ind-objects of `C` form a stable quasicategory with
small coproducts, so the image of the loop splits there. The Yoneda embedding is fully faithful and
reflects coherently idempotent loops. As a consequence, `C` is idempotent complete exactly when its
homotopy category is idempotent complete.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- The nerve of a countable discrete category is small in every universe. -/
private theorem small_nerve_discrete {A : Type (u + 1)} [Countable A] :
    FunctorToTypes.Small.{u} (nerve (Discrete A)) := fun d =>
  small_of_injective (f := fun s : (nerve (Discrete A)).obj d => (s.obj 0).as) fun s t h => by
    refine CategoryTheory.Functor.ext (fun i => ?_) (fun _ _ _ => Subsingleton.elim _ _)
    exact Discrete.ext ((Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le i)))).symm.trans
      (h.trans (Discrete.eq_of_hom (t.map (homOfLE (Fin.zero_le i))))))

/-- In a stable quasicategory every loop that is idempotent in the homotopy category is coherently
idempotent. -/
theorem IsStable.isCoherentIdempotent (hC : IsStable C) {x : C _⦋0⦌} {e : Edge x x}
    (he : homMk e ≫ homMk e = homMk e) : IsCoherentIdempotent e := by
  have : (SSet.uliftFunctor.{u + 1, u}.obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  have hκ := Cardinal.isRegular_aleph0.{u}
  have hI := hC.indObjects hκ
  let J := indYonedaEmbedding C Cardinal.aleph0.{u} hκ
  let e' := (idempotentEdgeULift.{u, u + 1} e).map J
  have he' : homMk e' ≫ homMk e' = homMk e' :=
    ((SSet.mapHomotopyCategory J).map_comp _ _).symm.trans
      (congrArg (SSet.mapHomotopyCategory J).map (homMk_comp_self_ulift_iff.2 he))
  obtain ⟨q, hq, hq'⟩ := admitsColimitsIndexedBy_smallShapes_indObjects
    ((FiniteLimitColimit.isKappaClosed_aleph0_iff_admitsFiniteColimits C).2 hC.admitsFiniteColimits)
    (small_nerve_discrete (A := ULift.{u + 1} ℕ)) (discreteDiagram fun _ => J.app _ (ULift.up x))
  obtain ⟨y, i, r, h₁, h₂⟩ := hI.exists_splitting_of_coproduct Equiv.ulift hq hq' (homMk e') he'
  exact isCoherentIdempotent_ulift_iff.{u, u + 1}.1 ((isCoherentIdempotent_map_iff
    (indYonedaEmbedding_isFullyFaithful C _ hκ)).1 (isCoherentIdempotent_of_splitting h₁ h₂))

/-- A stable quasicategory is idempotent complete exactly when its homotopy category is idempotent
complete. -/
theorem IsStable.isIdempotentComplete_iff (hC : IsStable C) :
    HigherToposTheory.IsIdempotentComplete C ↔
      CategoryTheory.IsIdempotentComplete C.HomotopyCategory :=
  isIdempotentComplete_iff_homotopyCategory fun _ _ => hC.isCoherentIdempotent

end HigherAlgebra.Stable
