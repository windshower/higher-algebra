module

public import HigherAlgebra.Pointed.SuspensionGroup
public import HigherAlgebra.Quasicategories.MappingSpaceFamilies
public import HigherAlgebra.Stable.StableQuasicategory
public import Mathlib.CategoryTheory.Preadditive.Biproducts
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Stable.ShiftFunctors
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter5.CylinderCompositionSquares
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.NormalizedUnitCylinder
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Loop classes of morphisms from a suspension

Let `C` be a stable quasicategory and let `S` be a suspension of `X`. A morphism from `S` to `Y`
classifies a zero square from `X` to `Y`, and the zero square has a loop class. This is the class of
a loop in the mapping space from `X` to `Y`, based at any null map, that is, at any arrow which
factors through a zero object. The homotopy category of `C` is additive, so the groups of loop
classes are commutative, and the loop class does not depend on the chosen factorization.

The loop class is natural for functors that preserve zero objects and the suspension square.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits (HasSquareMap)
open HigherAlgebra.Pointed HigherAlgebra.Pointed.nullTriangles HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero cylinderMappingFiber cylinderMappingFiberMap
  cylinderMappingFiberVertexEquiv cylinderMappingFiber_kanComplex cylinderMappingFiberInclusion
  cylinderMappingFiberHomEquiv_uncurry homMk_eq_iff_nonempty_cylinderMappingFiberEdge
  exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
  (uncurry_const_functionSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

attribute [local instance] cylinderMappingFiber_kanComplex

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {X S Y : C _⦋0⦌}

/-! ### The additive structure -/

/-- The homotopy category of a stable quasicategory has finite products and a preadditive
structure. -/
theorem IsStable.hasFiniteProducts_and_nonempty_preadditive (hC : IsStable C) :
    HasFiniteProducts C.HomotopyCategory ∧ Nonempty (Preadditive C.HomotopyCategory) := by
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  have := hC.isEquivalence_mapHomotopyCategory_shiftFunctor hσ hτ 1
  rw [shiftFunctor, functorZPow_one] at this
  exact hσ.hasFiniteProducts_and_nonempty_preadditive hC.1 hC.hasCofiber

/-- In every preadditive structure on the homotopy category of a stable quasicategory, the
composition of loops is the sum of morphisms from a suspension. -/
theorem IsStable.mul_eq_add (hC : IsStable C) [Preadditive C.HomotopyCategory] {s}
    (hs : IsSuspensionSquare X S s)
    (θ θ' : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) :
    (hs.group Y).mul θ θ' = θ + θ' := by
  have := hC.hasFiniteProducts_and_nonempty_preadditive.1
  have := HasBinaryBiproducts.of_hasBinaryProducts (C := C.HomotopyCategory)
  exact hs.mul_eq_add θ θ'

private theorem autMulEquivOfIso_eq (hC : IsStable C) {s} (hs : IsSuspensionSquare X S s)
    (t : (nullTriangles X Y) _⦋0⦌) {b : (cylinderMappingFiber X Y).HomotopyCategory}
    (i j : SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t) ≅ b) (g) :
    Aut.autMulEquivOfIso i g = Aut.autMulEquivOfIso j g := by
  obtain ⟨p⟩ := hC.hasFiniteProducts_and_nonempty_preadditive.2
  have comm (g g' : Aut (SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t))) :
      g * g' = g' * g := by
    let := hs.group Y
    obtain ⟨θ, rfl⟩ := (hs.loopMulEquiv t).surjective g
    obtain ⟨θ', rfl⟩ := (hs.loopMulEquiv t).surjective g'
    rw [← map_mul, ← map_mul]
    exact congrArg _ ((hC.mul_eq_add hs θ θ').trans
      ((add_comm θ θ').trans (hC.mul_eq_add hs θ' θ).symm))
  have h : i.hom ≫ j.inv ≫ g.asIso.hom = g.asIso.hom ≫ i.hom ≫ j.inv := by
    simpa using congrArg (fun k => k.asIso.hom) (comm g (.of (i ≪≫ j.symm)))
  refine Aut.ext (Iso.ext ?_)
  change i.inv ≫ g.asIso.hom ≫ i.hom = j.inv ≫ g.asIso.hom ≫ j.hom
  rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, ← Iso.comp_inv_eq]
  simpa using h.symm

/-! ### Null maps -/

/-- An arrow from `X` to `Y` is null if it is the long edge of a triangle whose middle vertex is a
zero object. -/
@[expose] def IsNullMap (o : (cylinderMappingFiber X Y) _⦋0⦌) : Prop :=
  ∃ t : (nullTriangles X Y) _⦋0⦌, longEdge.app (op ⦋0⦌) t = o

namespace IsNullMap

variable {o o' : (cylinderMappingFiber X Y) _⦋0⦌}

/-- An arrow which is homotopic to a null map is a null map. -/
theorem of_edge (h : IsNullMap o) (e : SSet.Edge o o') : IsNullMap o' := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨t', h, -⟩ := exists_edge_of_edge t e
  exact ⟨t', h⟩

/-- Any two null maps are joined by an edge. -/
theorem nonempty_edge (h : IsNullMap o) (h' : IsNullMap o') : Nonempty (SSet.Edge o o') := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨t', rfl⟩ := h'
  exact ⟨(exists_edge_of_homotopyCategory_hom
    (path t t')).choose⟩

omit [C.Quasicategory] [D.Quasicategory] in
/-- A functor that preserves zero objects preserves null maps. -/
theorem map (h : IsNullMap o) (F : C ⟶ D) (hF : ∀ z, IsZero C z → IsZero D (F.app (op ⦋0⦌) z))
    {X' Y' : D _⦋0⦌} (hX : F.app _ X = X') (hY : F.app _ Y = Y') :
    IsNullMap ((mappingFiberMap F hX hY).app _ o) := by
  subst hX hY
  obtain ⟨t, rfl⟩ := h
  obtain ⟨μ, -, h⟩ := nullTriangles.exists_map (X := X) (Y := Y) F hF
  rw [mappingFiberMap_rfl]
  exact ⟨μ.app _ t, ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) t⟩

end IsNullMap

/-- If there is a zero object, there are null maps between any two objects. -/
theorem exists_isNullMap (hC : IsStable C) (X Y : C _⦋0⦌) :
    ∃ o : (cylinderMappingFiber X Y) _⦋0⦌, IsNullMap o :=
  have ⟨_, hz⟩ := hC.1
  ⟨_, (nullTriangles.nonempty hz X Y).some, rfl⟩

omit [C.Quasicategory] in
/-- The long edge of a triangle whose middle vertex is a zero object is a null map. -/
theorem isNullMap_of_compStruct {z : C _⦋0⦌} (hz : IsZero C z) {a : SSet.Edge X z}
    {b : SSet.Edge z Y} {c : SSet.Edge X Y} (T : SSet.Edge.CompStruct a b c) :
    IsNullMap ((cylinderMappingFiberVertexEquiv X Y).symm c) := by
  obtain ⟨t, ht⟩ := exists_of_triangle _ (triangle_app_zero T) (triangle_app_two T)
    (by rw [triangle_app_one T]; exact hz)
  refine ⟨t, (CategoryTheory.mono_iff_injective _).1
    (inferInstance : Mono ((cylinderMappingFiberInclusion X Y).app (op ⦋0⦌))) ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app triangle_pre_δ (op ⦋0⦌)) t).symm.trans ?_
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ht, SSet.functionSpaceVertexEquiv_pre,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, T.d₁]
  have h : (SSet.const (SSet.functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm c.edge)) :
      (Δ[0] : SSet.{u}) ⟶ _) = edgeFamily Δ[0] c ≫ cylinderMappingFiberInclusion X Y := by
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_const_functionSpaceVertexEquiv, ← edgeFamily_val]
    exact cylinderMappingFiberHomEquiv_uncurry X Y _
  rw [edgeFamily, SSet.const_comp] at h
  simpa [SSet.const_app] using
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- An arrow is null exactly when it represents the zero morphism. -/
theorem isNullMap_iff (hC : IsStable C) [HasZeroMorphisms C.HomotopyCategory]
    {o : (cylinderMappingFiber X Y) _⦋0⦌} : IsNullMap o ↔
      SSet.HomotopyCategory.homMk (cylinderMappingFiberVertexEquiv X Y o) = 0 := by
  have key : ∃ c : SSet.Edge X Y, IsNullMap ((cylinderMappingFiberVertexEquiv X Y).symm c) ∧
      SSet.HomotopyCategory.homMk c = 0 := by
    obtain ⟨z, hz⟩ := hC.1
    have hz' := isZero_homotopyCategory hz
    have he {x y : C _⦋0⦌} (f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
        ∃ e : SSet.Edge x y, SSet.HomotopyCategory.homMk e = f :=
      exists_edge_of_homotopyCategory_hom f
    obtain ⟨a, -⟩ := he (0 : _ ⟶ SSet.HomotopyCategory.mk z)
    obtain ⟨b, -⟩ := he (0 : SSet.HomotopyCategory.mk z ⟶ _)
    obtain ⟨c, hc⟩ := he (SSet.HomotopyCategory.homMk a ≫ SSet.HomotopyCategory.homMk b)
    obtain ⟨T⟩ := compStruct_of_homMk_comp_eq hc.symm
    exact ⟨c, isNullMap_of_compStruct hz T, hc.trans (by
      rw [hz'.eq_zero_of_tgt (SSet.HomotopyCategory.homMk a), zero_comp])⟩
  obtain ⟨c, hc, h₀⟩ := key
  obtain ⟨d, rfl⟩ := (cylinderMappingFiberVertexEquiv X Y).symm.surjective o
  rw [← h₀, Equiv.apply_symm_apply]
  refine ⟨fun h => (homMk_eq_iff_nonempty_cylinderMappingFiberEdge _ _).2 (h.nonempty_edge hc),
    fun h => ?_⟩
  obtain ⟨e⟩ := (homMk_eq_iff_nonempty_cylinderMappingFiberEdge _ _).1 h.symm
  exact hc.of_edge e

/-! ### Loop classes -/

section LoopClass

variable {s : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌} (hs : IsSuspensionSquare X S s)
  {o : (cylinderMappingFiber X Y) _⦋0⦌}

/-- The morphisms from the suspension `S` to `Y` correspond to the classes of loops at the null map
`o`: a morphism corresponds to the loop class of the zero squares which it classifies. -/
noncomputable def loopClass (ho : IsNullMap o) :
    letI := hs.group Y
    (SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) ≃* Aut (SSet.HomotopyCategory.mk o) :=
  letI := hs.group Y
  (hs.loopMulEquiv ho.choose).trans
    (Aut.autMulEquivOfIso (eqToIso (congrArg SSet.HomotopyCategory.mk ho.choose_spec)))

/-- The loop class can be computed with any null triangle and any path from its long edge to
`o`. -/
theorem loopClass_eq (hC : IsStable C) (ho : IsNullMap o) (t : (nullTriangles X Y) _⦋0⦌)
    (i : SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t) ≅ SSet.HomotopyCategory.mk o)
    (θ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) :
    loopClass hs ho θ = Aut.autMulEquivOfIso i (hs.loopMulEquiv t θ) := by
  obtain ⟨q, hq, h⟩ := hs.exists_hasSquareMap θ
  rw [(hs.loopMulEquiv_eq_loop_iff t hq).2 h, ← autMulEquivOfIso_pathIso_loop ho.choose t,
    ← (hs.loopMulEquiv_eq_loop_iff _ hq).2 h]
  refine (autMulEquivOfIso_eq hC hs _ _ (pathIso _ _ ≪≫ i) _).trans (Aut.ext (Iso.ext ?_))
  simp [Aut.autMulEquivOfIso]

/-- The loop class of the arrow `e` from `S` to `Y` is represented by the loop `γ`. -/
@[expose] def IsLoopOf (ho : IsNullMap o) (e : SSet.Edge S Y) (γ : SSet.Edge o o) : Prop :=
  (loopClass hs ho (SSet.HomotopyCategory.homMk e)).asIso.hom = SSet.HomotopyCategory.homMk γ

namespace IsLoopOf

variable {hs} {ho : IsNullMap o}

/-- Two arrows with the same loop represent the same morphism. -/
theorem homMk_eq {e e' : SSet.Edge S Y} {γ : SSet.Edge o o} (h : IsLoopOf hs ho e γ)
    (h' : IsLoopOf hs ho e' γ) : SSet.HomotopyCategory.homMk e = SSet.HomotopyCategory.homMk e' :=
  letI := hs.group Y
  (loopClass hs ho).injective (Aut.ext (Iso.ext (h.trans h'.symm)))

variable (hs ho)

/-- Every arrow has a loop. -/
theorem exists_right (e : SSet.Edge S Y) : ∃ γ, IsLoopOf hs ho e γ :=
  have ⟨γ, h⟩ := exists_edge_of_homotopyCategory_hom
    (loopClass hs ho (SSet.HomotopyCategory.homMk e)).asIso.hom
  ⟨γ, h.symm⟩

/-- Every loop at `o` is the loop of an arrow. -/
theorem exists_left (γ : SSet.Edge o o) : ∃ e, IsLoopOf hs ho e γ := by
  let := hs.group Y
  have := homotopyCategory_isGroupoid_of_kanComplex (X := cylinderMappingFiber X Y)
  have : IsIso (SSet.HomotopyCategory.homMk γ) := IsGroupoid.all_isIso _
  obtain ⟨θ, hθ⟩ := (loopClass hs ho).surjective (.of (asIso (SSet.HomotopyCategory.homMk γ)))
  obtain ⟨e, rfl⟩ : ∃ e : SSet.Edge S Y, SSet.HomotopyCategory.homMk e = θ :=
    exists_edge_of_homotopyCategory_hom θ
  refine ⟨e, ?_⟩
  unfold IsLoopOf
  rw [hθ]
  rfl

end IsLoopOf

end LoopClass

/-- The constant loop is a loop of every null map. -/
theorem isLoopOf_id (hC : IsStable C) {s} (hs : IsSuspensionSquare X S s)
    {o : (cylinderMappingFiber X Y) _⦋0⦌} (ho : IsNullMap o)
    {o' : (cylinderMappingFiber S Y) _⦋0⦌} (ho' : IsNullMap o') :
    IsLoopOf hs ho (cylinderMappingFiberVertexEquiv S Y o') (SSet.Edge.id o) := by
  obtain ⟨p⟩ := hC.hasFiniteProducts_and_nonempty_preadditive.2
  let := hs.group Y
  have h₁ : (0 : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) = 1 := by
    have h : (1 : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) * 0 = 1 :=
      (hC.mul_eq_add hs 1 0).trans (add_zero _)
    rwa [one_mul] at h
  unfold IsLoopOf
  rw [(isNullMap_iff hC).1 ho', h₁, map_one, SSet.HomotopyCategory.homMk_id]
  rfl

private theorem conjugate_natIso {H K : Type*} [Category* H] [Category* K] {G G' : H ⥤ K}
    (α : G ≅ G') {a : H} {b : K} (w : G.obj a = b) (f : a ⟶ a) :
    (eqToIso w.symm ≪≫ α.app a).inv ≫ ((eqToIso w).inv ≫ G.map f ≫ (eqToIso w).hom) ≫
      (eqToIso w.symm ≪≫ α.app a).hom = G'.map f := by
  subst w
  simp

/-- Loop classes are natural. Let `F` be a functor that preserves zero objects and sends the
suspension square `s` to `s'`. Let `U` be a map of mapping spaces which is homotopic to the one
induced by `F`. If `e` has the loop `γ`, then the image of `e` under `F` has as loop the image of
`γ` under `U`. -/
theorem IsLoopOf.map (hC : IsStable C) (hD : IsStable D)
    {s} {hs : IsSuspensionSquare X S s} {o : (cylinderMappingFiber X Y) _⦋0⦌} {ho : IsNullMap o}
    {e : SSet.Edge S Y} {γ : SSet.Edge o o} (h : IsLoopOf hs ho e γ) (F : C ⟶ D)
    (hF : ∀ z, IsZero C z → IsZero D (F.app (op ⦋0⦌) z)) {X' S' Y' : D _⦋0⦌}
    {s'} (hs' : IsSuspensionSquare X' S' s') (hss' : ((ihom _).map F).app _ s = s')
    (hX : F.app _ X = X') (hS : F.app _ S = S') (hY : F.app _ Y = Y')
    {U : cylinderMappingFiber X Y ⟶ cylinderMappingFiber X' Y'}
    (hU : AreHomotopic (mappingFiberMap F hX hY) U) {o' : (cylinderMappingFiber X' Y') _⦋0⦌}
    (hUo : U.app _ o = o') (ho' : IsNullMap o') {e' : SSet.Edge S' Y'}
    (he : e'.edge = F.app _ e.edge) {γ' : SSet.Edge o' o'} (hγ : γ'.edge = U.app _ γ.edge) :
    IsLoopOf hs' ho' e' γ' := by
  subst hX hS hY hss' hUo
  rw [mappingFiberMap_rfl] at hU
  obtain rfl : e' = e.map F := SSet.Edge.ext he
  obtain rfl : γ' = γ.map U := SSet.Edge.ext hγ
  obtain ⟨t, rfl⟩ := ho
  obtain ⟨q, hq, h₁⟩ := hs.exists_hasSquareMap (SSet.HomotopyCategory.homMk e)
  obtain ⟨t', w, ht'⟩ := exists_loop_map (Y := Y) F hF t
  obtain ⟨α⟩ := hU.nonempty_mapHomotopyCategory_iso
  have h₂ : HasSquareMap (((ihom _).map F).app _ s) (((ihom _).map F).app _ q)
      (𝟙 (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) X)))
      (SSet.HomotopyCategory.homMk (e.map F)) := by
    have h := h₁.map F
    rwa [(SSet.mapHomotopyCategory F).map_id] at h
  have h₃ : (loop t hq).asIso.hom = SSet.HomotopyCategory.homMk γ := by
    have h' := loopClass_eq hs hC ⟨t, rfl⟩ t (Iso.refl _) (SSet.HomotopyCategory.homMk e)
    rw [(hs.loopMulEquiv_eq_loop_iff t hq).2 h₁] at h'
    have h₀ : (loopClass hs ⟨t, rfl⟩ (SSet.HomotopyCategory.homMk e)).asIso.hom =
      SSet.HomotopyCategory.homMk γ := h
    rw [h'] at h₀
    simpa [Aut.autMulEquivOfIso] using h₀
  have h' := loopClass_eq hs' hD ho' t' (eqToIso w.symm ≪≫ α.app _)
    (SSet.HomotopyCategory.homMk (e.map F))
  rw [(hs'.loopMulEquiv_eq_loop_iff t' (hq.map F hF)).2 h₂, ← ht' hq] at h'
  refine (congrArg (·.asIso.hom) h').trans ?_
  exact (conjugate_natIso α w (loop t hq).asIso.hom).trans (congrArg _ h₃)

end HigherAlgebra.Stable
