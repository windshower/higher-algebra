module

public import HigherAlgebra.MarkedSimplicialSet.TensorEnrichment
public import HigherAlgebra.SimplicialCategory.LocalEquivalences

/-!
# Mapping spaces of marked simplicial sets as simplicial sets of maps

Let `T` be a set of edges of `S`. The mapping space of two objects `X` and `Y` of `MarkedOver T` is
contained in the simplicial set of all maps from `X` to `Y`. This file describes the inclusion
`MarkedOver.homInclusion X Y`.

A map from `K` to the simplicial set of all maps is a map `h : X × K ⟶ Y`. By
`exists_uncurry_comp_homInclusion_iff` it comes from a map to the mapping space if and only if `h`
lies over `S` and sends each pair of a marked edge of `X` and an arbitrary edge of `K` to a marked
edge of `Y`. The inclusion is compatible with restriction along maps `X ⟶ X'`, with identities and
with composition. So questions about mapping spaces become questions about maps of simplicial sets.

The library `HigherToposTheory` has the same inclusion for marked simplicial sets without a base. It
is `MarkedSSet.sharpMapIncl`.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.SimplicialCategory MonoidalCategory
open MonoidalClosed
open HigherToposTheory (MarkedSSet)
open HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

/-- The inclusion of the mapping space of `X` and `Y` into the simplicial set of all maps of
simplicial sets from `X` to `Y`. -/
noncomputable def homInclusion (X Y : MarkedOver T) :
    (X ⟶[SSet.{u}] Y) ⟶ (ihom X.obj.left.obj).obj Y.obj.left.obj :=
  (sharpMapOver X.obj Y.obj).ι ≫ (flatMapOver X.obj Y.obj).ι ≫
    (ihomSubcomplex X.obj.left Y.obj.left).ι

instance (X Y : MarkedOver T) : Mono (homInclusion X Y) :=
  @mono_comp _ _ _ _ _ _ (SSet.Subcomplex.instMonoι _) _
    (@mono_comp _ _ _ _ _ _ (SSet.Subcomplex.instMonoι _) _ (SSet.Subcomplex.instMonoι _))

/-- The map `X × K ⟶ Y` of a map from `K` to the mapping space underlies the morphism from the
tensor of `X` with `K` to `Y`. -/
theorem uncurry_comp_homInclusion {K : SSet.{u}} {X Y : MarkedOver T}
    (g : K ⟶ (X ⟶[SSet.{u}] Y)) :
    uncurry (g ≫ homInclusion X Y) = (tensorHomEquiv K X Y g).hom.left.hom :=
  rfl

/-- The map `X × K ⟶ Y` of a map from `K` to the mapping space lies over `S`. -/
theorem uncurry_comp_homInclusion_comp {K : SSet.{u}} {X Y : MarkedOver T}
    (g : K ⟶ (X ⟶[SSet.{u}] Y)) :
    uncurry (g ≫ homInclusion X Y) ≫ Y.obj.hom.hom = fst _ _ ≫ X.obj.hom.hom :=
  congrArg (·.hom) (Over.w (tensorHomEquiv K X Y g).hom)

/-- The map `X × K ⟶ Y` of a map from `K` to the mapping space sends the pair of a marked edge and
an arbitrary edge to a marked edge. -/
theorem lift_comp_uncurry_mem_marked {K : SSet.{u}} {X Y : MarkedOver T}
    (g : K ⟶ (X ⟶[SSet.{u}] Y)) {a : (Δ[1] : SSet.{u}) ⟶ X.obj.left.obj}
    (ha : a ∈ X.obj.left.marked) (f : (Δ[1] : SSet.{u}) ⟶ K) :
    lift a f ≫ uncurry (g ≫ homInclusion X Y) ∈ Y.obj.left.marked :=
  (tensorHomEquiv K X Y g).hom.left.map_mem (e := lift a f)
    ⟨(congrArg (· ∈ X.obj.left.marked) (lift_fst a f)).mpr ha, trivial⟩

/-- A map `h : X × K ⟶ Y` comes from a map from `K` to the mapping space if and only if it lies over
`S` and sends the pairs of a marked edge and an arbitrary edge to marked edges. -/
theorem exists_uncurry_comp_homInclusion_iff {K : SSet.{u}} {X Y : MarkedOver T}
    (h : X.obj.left.obj ⊗ K ⟶ Y.obj.left.obj) :
    (∃ g : K ⟶ (X ⟶[SSet.{u}] Y), uncurry (g ≫ homInclusion X Y) = h) ↔
      h ≫ Y.obj.hom.hom = fst _ _ ≫ X.obj.hom.hom ∧
        ∀ a ∈ X.obj.left.marked, ∀ f : (Δ[1] : SSet.{u}) ⟶ K, lift a f ≫ h ∈ Y.obj.left.marked := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨uncurry_comp_homInclusion_comp g, fun a ha f ↦ lift_comp_uncurry_mem_marked g ha f⟩
  · rintro ⟨hw, hm⟩
    let φ : ((tensor T).obj X).obj K ⟶ Y := ObjectProperty.homMk (Over.homMk ⟨h, fun {b} hb ↦ by
      rw [← lift_comp_fst_snd b]
      exact hm _ hb.1 _⟩ (MarkedSSet.hom_ext hw))
    exact ⟨(tensorHomEquiv K X Y).symm φ,
      congrArg (fun k ↦ k.hom.left.hom) ((tensorHomEquiv K X Y).apply_symm_apply φ)⟩

/-- The point of the mapping space given by a morphism `f` is the point given by its map of
simplicial sets. -/
theorem eHomEquiv_comp_homInclusion {X Y : MarkedOver T} (f : X ⟶ Y) :
    eHomEquiv SSet.{u} f ≫ homInclusion X Y = curry' f.hom.left.hom := by
  apply uncurry_injective
  have h := congrArg (fun k ↦ k.hom.left.hom) (tensorHomEquiv_eHomEquiv (K := 𝟙_ SSet.{u}) f)
  rw [toUnit_unit, Category.id_comp] at h
  rw [curry', uncurry_curry, uncurry_comp_homInclusion, h, rightUnitor_hom]
  rfl

/-- The identity in the mapping space is the identity map. -/
theorem eId_comp_homInclusion (X : MarkedOver T) :
    eId SSet.{u} X ≫ homInclusion X X = MonoidalClosed.id X.obj.left.obj := by
  rw [← eHomEquiv_id, eHomEquiv_comp_homInclusion, ← curry'_id]
  rfl

/-- Composition in the mapping spaces is composition of maps. -/
theorem eComp_comp_homInclusion (X Y Z : MarkedOver T) :
    eComp SSet.{u} X Y Z ≫ homInclusion X Z =
      (homInclusion X Y ⊗ₘ homInclusion Y Z) ≫ MonoidalClosed.comp _ _ _ := by
  apply uncurry_injective
  have h := congrArg (fun k ↦ k.hom.left.hom) (tensorHomEquiv_lift_comp X Y Z
    (fst (X ⟶[SSet.{u}] Y) (Y ⟶[SSet.{u}] Z)) (snd (X ⟶[SSet.{u}] Y) (Y ⟶[SSet.{u}] Z)))
  rw [lift_fst_snd, Category.id_comp, ← uncurry_comp_homInclusion] at h
  refine h.trans ?_
  change lift (𝟙 _) (snd _ _) ≫ uncurry (fst _ _ ≫ homInclusion X Y) ▷ _ ≫
    uncurry (snd _ _ ≫ homInclusion Y Z) = _
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left, comp_eq, uncurry_curry,
    compTranspose_eq]
  rfl

/-- Restriction along `i : X ⟶ X'` is composition with the map of simplicial sets. -/
theorem precomp_comp_homInclusion {X X' : MarkedOver T} (i : X ⟶ X') (Y : MarkedOver T) :
    precomp i Y ≫ homInclusion X Y =
      homInclusion X' Y ≫ (pre i.hom.left.hom).app Y.obj.left.obj := by
  rw [precomp, eHomWhiskerRight, Category.assoc, Category.assoc, eComp_comp_homInclusion,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, eHomEquiv_comp_homInclusion, Category.id_comp,
    tensorHom_def', Category.assoc, curry'_whiskerRight_comp, leftUnitor_naturality_assoc,
    Iso.inv_hom_id_assoc]

end HigherAlgebra.MarkedOver
