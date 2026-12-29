module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension

/-!
# Replacing the vertices of a diagram

Let `q : K ⟶ C` be a diagram in a quasicategory. Suppose that for every vertex `k` of `K` an
equivalence with source `q k` is given. Then there is a homotopy that starts at `q` and restricts to
the given equivalences at the vertices. It ends in an equivalent diagram with the new vertices.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories (exists_equivalenceCylinder_extension_of_mono)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {K C : SSet.{u}}

/-- The set of vertices of `K` as a constant simplicial set. -/
private abbrev vertexSet (K : SSet.{u}) : SSet.{u} :=
  (Functor.const _).obj (K _⦋0⦌)

/-- The inclusion of the vertices, as degenerate simplices. -/
private def vertexInclusion (K : SSet.{u}) : vertexSet K ⟶ K where
  app n := K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
  naturality m n f := by
    ext v
    change K.map _ v = K.map f (K.map _ v)
    rw [← Functor.map_comp_apply]
    rfl

private instance : Mono (vertexInclusion K) := by
  have h (n) : Mono ((vertexInclusion K).app n) := by
    rw [CategoryTheory.mono_iff_injective]
    intro v w h
    have h' := congrArg (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op) h
    have e (v : K _⦋0⦌) : K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op
        (K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v) = v := by
      rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.hom_zero_zero (_ ≫ _), op_id,
        K.map_id]
      rfl
    exact (e v).symm.trans (h'.trans (e w))
  exact NatTrans.mono_of_mono_app _

/-- Every family of equivalences at the vertices of a diagram extends to a homotopy of the diagram.
The other end of the homotopy is an equivalent diagram. -/
theorem exists_homotopy_of_equivalences [C.Quasicategory] (q : K ⟶ C)
    (a : K _⦋0⦌ → ((Δ[1] : SSet.{u}) ⟶ C))
    (h₀ : ∀ k, (a k).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = q.app (op ⦋0⦌) k)
    (ha : ∀ k, IsEquivalenceEdge (a k)) :
    ∃ N : K ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ N = q ∧ (∀ k, lift (SSet.const k) (𝟙 _) ≫ N = a k) ∧
      AreHomotopic q (SSet.ι₁ ≫ N) := by
  let h : vertexSet K ⊗ (Δ[1] : SSet.{u}) ⟶ C :=
    { app := fun n => ↾fun x => (a x.1).app n x.2
      naturality := fun m n f => by
        ext ⟨k, t⟩
        exact ConcreteCategory.congr_hom ((a k).naturality f) t }
  have hs : SSet.ι₀ ≫ h = vertexInclusion K ≫ q := by
    ext n k
    have h₁ : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]) ≫ a k =
        SSet.const (q.app (op ⦋0⦌) k) := by rw [SSet.const_comp, h₀]
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) ((vertexInclusion K).app n k)
    refine h₂.trans ?_
    exact (NatTrans.naturality_apply q (SimplexCategory.const n.unop ⦋0⦌ 0).op k).symm
  have he : Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv (curry h))).InvStruct := by
    refine (isIso_homMk_iff_nonempty_invStruct _).1
      ((isEquivalenceEdge_iff_pointwise (curry h)).2 fun k => ?_)
    rw [uncurry_curry]
    exact ha k
  obtain ⟨N, h₁, h₂, -⟩ := exists_equivalenceCylinder_extension_of_mono _ q h hs he
  have hN' (k : K _⦋0⦌) : lift (SSet.const k) (𝟙 _) ≫ N = a k := by
    have hk : lift (SSet.const (X := (Δ[1] : SSet.{u})) (Y := vertexSet K) k) (𝟙 _) ≫ h = a k :=
      rfl
    rw [← hk, ← h₂, CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
    refine congrArg (fun v => lift (SSet.const v) (𝟙 _) ≫ N) ?_
    change k = K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op k
    rw [SimplexCategory.hom_zero_zero (SimplexCategory.const _ _ _), op_id, K.map_id]
    rfl
  refine ⟨N, h₁, hN', areHomotopic_of_pointwise_isIso N h₁ rfl fun k => ?_⟩
  rw [hN' k]
  exact ha k

end HigherAlgebra.Quasicategories
