module

public import HigherAlgebra.Quasicategories.MappingSpaceFamilies
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter5.CylinderCompositionSquares
import HigherToposTheory.Foundations.SimplicialHomotopyExactSequence
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.FixedSourceArrows

/-!
# Homotopy groups of path spaces

Let `M` be a Kan complex and let `e` be a path from `o` to `o'`. The homotopy groups of `M` at `o'`
are those of the space of paths from `o` to `o'` at `e`, with a shift of the degree by one. The
isomorphism is the boundary map of the fibration of paths with source `o`, and it is natural. If `e`
is the constant loop at `o`, there is an explicit formula for the class of a pointed simplex.

Homotopic maps to a space of paths induce the same map to the homotopy groups of `M`, even if the
homotopy moves the base point.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory HomotopicalAlgebra
open SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.WeakExponentialLimit (constantDiagrams)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

open SimplicialHomotopyGroup

attribute [local instance] cylinderMappingFiber_kanComplex

variable {M : SSet.{u}} {o o' : M _⦋0⦌}

/-- The family of paths `K`, indexed by `Δ[n + 1]`, starts at `o` and ends at `β`. It is `γ` on the
face opposite to the vertex `0`, and constant at the path `e` on all other faces. -/
structure IsPathLift (e : (cylinderMappingFiber o o') _⦋0⦌) {n : ℕ} (β : M.PtSimplex (n + 1) o')
    (γ : (cylinderMappingFiber o o').PtSimplex n e) (K : (Δ[1] : SSet.{u}) ⊗ Δ[n + 1] ⟶ M) :
    Prop where
  source : leftCylinderEndpoint 0 _ ≫ K = SSet.const o
  target : leftCylinderEndpoint 1 _ ≫ K = β.map
  zero : Δ[1] ◁ SSet.stdSimplex.δ 0 ≫ K = (cylinderMappingFiberHomEquiv o o' γ.map).val
  succ (j : Fin (n + 1)) : Δ[1] ◁ SSet.stdSimplex.δ j.succ ≫ K =
    (cylinderMappingFiberHomEquiv o o' (SSet.const e : (Δ[n] : SSet.{u}) ⟶ _)).val

private noncomputable def toPaths : cylinderMappingFiber o o' ⟶ fixedSourceArrows o :=
  (fixedSourceArrowsHomEquiv o).symm ⟨(cylinderMappingFiberHomEquiv o o' (𝟙 _)).val,
    (cylinderMappingFiberHomEquiv o o' (𝟙 _)).property.1⟩

private theorem comp_toPaths {T : SSet.{u}} (f : T ⟶ cylinderMappingFiber o o') :
    (fixedSourceArrowsHomEquiv o (f ≫ toPaths)).val =
      (cylinderMappingFiberHomEquiv o o' f).val := by
  rw [fixedSourceArrowsHomEquiv_naturality, toPaths, Equiv.apply_symm_apply,
    ← cylinderMappingFiberHomEquiv_naturality, Category.comp_id]

private theorem paths_hom_ext {T : SSet.{u}} {f g : T ⟶ fixedSourceArrows o}
    (h : (fixedSourceArrowsHomEquiv o f).val = (fixedSourceArrowsHomEquiv o g).val) : f = g :=
  (fixedSourceArrowsHomEquiv o).injective (Subtype.ext h)

private theorem toPaths_target :
    toPaths (o' := o') ≫ fixedSourceArrowsTarget o = SSet.const o' := by
  rw [← fixedSourceArrowsHomEquiv_target, ← Category.id_comp toPaths, comp_toPaths]
  exact (cylinderMappingFiberHomEquiv o o' (𝟙 _)).property.2

private noncomputable def ofFiber : (fiber (fixedSourceArrowsTarget o) o' : SSet.{u}) ⟶
    cylinderMappingFiber o o' :=
  (cylinderMappingFiberHomEquiv o o').symm
    ⟨(fixedSourceArrowsHomEquiv o (fiber (fixedSourceArrowsTarget o) o').ι).val,
      (fixedSourceArrowsHomEquiv o _).property, by
      rw [fixedSourceArrowsHomEquiv_target, fiber_ι_comp]⟩

private theorem ofFiber_toPaths : ofFiber ≫ toPaths (o' := o') =
    (fiber (fixedSourceArrowsTarget o) o').ι :=
  paths_hom_ext (by rw [comp_toPaths, ofFiber, Equiv.apply_symm_apply])

private noncomputable abbrev toFiber : cylinderMappingFiber o o' ⟶
    (fiber (fixedSourceArrowsTarget o) o' : SSet.{u}) :=
  liftFiber _ _ toPaths toPaths_target

private theorem toFiber_ofFiber : toFiber ≫ ofFiber = 𝟙 (cylinderMappingFiber o o') := by
  apply mappingFiber_hom_ext
  rw [← comp_toPaths, Category.assoc, ofFiber_toPaths, liftFiber_ι, ← comp_toPaths,
    Category.id_comp]

private theorem ofFiber_toFiber : ofFiber ≫ toFiber (o' := o') =
    𝟙 (fiber (fixedSourceArrowsTarget o) o' : SSet.{u}) := by
  rw [← cancel_mono (fiber (fixedSourceArrowsTarget o) o').ι, Category.assoc, liftFiber_ι,
    ofFiber_toPaths, Category.id_comp]

variable [M.KanComplex] (e : (cylinderMappingFiber o o') _⦋0⦌)

omit [M.KanComplex] in
private theorem toPaths_app : (fixedSourceArrowsTarget o).app _ (toPaths.app _ e) = o' := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, toPaths_target]
  simp [SSet.const_app]

omit [M.KanComplex] in
private theorem ofFiber_app : ofFiber.app _ (fiberPt (toPaths_app e)) = e := by
  have h : fiberPt (toPaths_app e) = toFiber.app _ e := Subtype.ext rfl
  rw [h, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, toFiber_ofFiber]
  rfl

private instance : Fibration (fixedSourceArrowsTarget o) :=
  pullback_fibration_of_fixedSourceTarget o

private instance : (fixedSourceArrows o).KanComplex :=
  kanComplex_of_fibration (fixedSourceArrowsTarget o)

omit [M.KanComplex] in
private theorem bijective_map_ofFiber (n : ℕ) :
    Function.Bijective (map (n := n) ofFiber e (ofFiber_app e)) := by
  have h : toFiber.app _ e = fiberPt (toPaths_app e) := Subtype.ext rfl
  refine Function.bijective_iff_has_inverse.2 ⟨map toFiber _ h, fun a => ?_, fun a => ?_⟩
  · rw [← map_comp]
    simp only [ofFiber_toFiber, map_id]
  · rw [← map_comp]
    simp only [toFiber_ofFiber, map_id]

/-- The homotopy groups of the space of paths from a fixed point are trivial. -/
private theorem eq_one (x : (fixedSourceArrows o) _⦋0⦌) (n : ℕ)
    (a : SimplicialHomotopyGroup (fixedSourceArrows o) (n + 1) x) : a = 1 := by
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let p : fixedSourceArrows o ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from _
  have hp : trivialKanFibrations p := by
    rintro _ _ _ ⟨m⟩
    have := rlp_monomorphisms_fixedSourceArrows_terminal o _
      (inferInstance : Mono (SSet.boundary.{u} m).ι)
    refine ⟨fun {f g} sq => ?_⟩
    have sq' : CommSq f (SSet.boundary.{u} m).ι
        (Limits.terminal.from (fixedSourceArrows o)) (Limits.terminal.from _) :=
      ⟨Limits.terminal.hom_ext _ _⟩
    exact ⟨⟨⟨sq'.lift, sq'.fac_left, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
  refine (map_bijective_of_trivialKanFibrations hp _ rfl).1 ?_
  induction a using induction_on with | h q => ?_
  rw [map_mk, one_def, map_mk]
  congr 1

/-- Let `e` be a path from `o` to `o'` in the Kan complex `M`. The homotopy groups of `M` at `o'`
are those of the space of paths from `o` to `o'` at `e`, with a shift of the degree by one. -/
noncomputable def pathGroupEquiv (n : ℕ) : SimplicialHomotopyGroup M (n + 2) o' ≃*
    SimplicialHomotopyGroup (cylinderMappingFiber o o') (n + 1) e :=
  .ofBijective ((mapMonoidHom ofFiber e (ofFiber_app e)).comp
    (boundaryMonoidHom (toPaths_app e))) <| by
    refine (bijective_map_ofFiber e (n + 1)).comp ⟨?_, fun s => ?_⟩
    · refine (injective_iff_map_eq_one (boundaryMonoidHom (toPaths_app e))).2 fun g hg => ?_
      obtain ⟨g', rfl⟩ := (boundaryMap_eq_one_iff (toPaths_app e) g).1 hg
      exact (congrArg _ (eq_one _ _ g')).trans (SimplicialHomotopyGroup.map_one _ _ _)
    · exact (map_fiber_ι_eq_one_iff (toPaths_app e) s).1 (eq_one _ _ _)

/-- The value of `pathGroupEquiv` on the class of a simplex. -/
theorem pathGroupEquiv_mk {n : ℕ} {β : M.PtSimplex (n + 2) o'}
    {γ : (cylinderMappingFiber o o').PtSimplex (n + 1) e} {K : (Δ[1] : SSet.{u}) ⊗ Δ[n + 2] ⟶ M}
    (h : IsPathLift e β γ K) : pathGroupEquiv e n (mk β) = mk γ := by
  have he : (SSet.const (toPaths.app _ e) : (Δ[n + 1] : SSet.{u}) ⟶ _) = SSet.const e ≫ toPaths :=
    (SSet.const_comp _ _).symm
  let φ : BoundaryLift (fixedSourceArrowsTarget o) (toPaths.app _ e) β :=
    { map := (fixedSourceArrowsHomEquiv o).symm ⟨K, h.source⟩
      comp := by rw [← fixedSourceArrowsHomEquiv_target, Equiv.apply_symm_apply, h.target]
      δ_map := fun j hj => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
        apply paths_hom_ext
        rw [he, fixedSourceArrowsHomEquiv_naturality, Equiv.apply_symm_apply, h.succ,
          comp_toPaths] }
  change map ofFiber e _ (boundaryMap _ (mk β)) = _
  rw [boundaryMap_mk _ φ, map_mk]
  congr 1
  ext : 1
  apply mappingFiber_hom_ext
  rw [SSet.PtSimplex.pushforward'_map, ← comp_toPaths, Category.assoc, ofFiber_toPaths,
    BoundaryLift.face_map_ι, fixedSourceArrowsHomEquiv_naturality, Equiv.apply_symm_apply, h.zero]

/-- Every pointed simplex has a path lift. -/
theorem exists_isPathLift {n : ℕ} (β : M.PtSimplex (n + 1) o') : ∃ γ K, IsPathLift e β γ K := by
  obtain ⟨φ⟩ := BoundaryLift.nonempty (toPaths_app e) β
  refine ⟨(φ.face (toPaths_app e)).pushforward' ofFiber e (ofFiber_app e),
    (fixedSourceArrowsHomEquiv o φ.map).val, (fixedSourceArrowsHomEquiv o φ.map).property,
    (fixedSourceArrowsHomEquiv_target _ _).trans φ.comp, ?_, fun j => ?_⟩
  · rw [← fixedSourceArrowsHomEquiv_naturality, ← comp_toPaths, SSet.PtSimplex.pushforward'_map,
      Category.assoc, ofFiber_toPaths, BoundaryLift.face_map_ι]
  · rw [← fixedSourceArrowsHomEquiv_naturality, ← comp_toPaths, φ.δ_map _ (Fin.succ_ne_zero j),
      SSet.const_comp]

omit [M.KanComplex] in
/-- The image of a path lift under a map is a path lift. -/
theorem IsPathLift.map {e : (cylinderMappingFiber o o') _⦋0⦌} {n : ℕ}
    {β : M.PtSimplex (n + 1) o'} {γ : (cylinderMappingFiber o o').PtSimplex n e}
    {K : (Δ[1] : SSet.{u}) ⊗ Δ[n + 1] ⟶ M} (h : IsPathLift e β γ K) {N : SSet.{u}} (m : M ⟶ N)
    {p p' : N _⦋0⦌} (hp : m.app _ o = p) (hp' : m.app _ o' = p')
    {d : (cylinderMappingFiber p p') _⦋0⦌} (hd : (mappingFiberMap m hp hp').app _ e = d) :
    IsPathLift d (β.pushforward' m p' hp') (γ.pushforward' (mappingFiberMap m hp hp') d hd)
      (K ≫ m) where
  source := by rw [← Category.assoc, h.source, SSet.const_comp, hp]
  target := by rw [← Category.assoc, h.target, SSet.PtSimplex.pushforward'_map]
  zero := by
    rw [← Category.assoc, h.zero, SSet.PtSimplex.pushforward'_map, homEquiv_comp_mappingFiberMap]
  succ j := by
    rw [← Category.assoc, h.succ, ← hd, ← SSet.const_comp, homEquiv_comp_mappingFiberMap]

/-- `pathGroupEquiv` is natural. -/
theorem map_pathGroupEquiv {N : SSet.{u}} [N.KanComplex] (m : M ⟶ N) {p p' : N _⦋0⦌}
    (hp : m.app _ o = p) (hp' : m.app _ o' = p') {d : (cylinderMappingFiber p p') _⦋0⦌}
    (hd : (mappingFiberMap m hp hp').app _ e = d) (n : ℕ)
    (a : SimplicialHomotopyGroup M (n + 2) o') :
    map (mappingFiberMap m hp hp') d hd (pathGroupEquiv e n a) =
      pathGroupEquiv d n (map m p' hp' a) := by
  induction a using induction_on with | h β => ?_
  obtain ⟨γ, K, h⟩ := exists_isPathLift e β
  rw [pathGroupEquiv_mk e h, map_mk, map_mk, pathGroupEquiv_mk d (h.map m hp hp' hd)]

/-! ### Loops -/

section Loops

variable (o) in
omit [M.KanComplex] in
/-- The constant loop at `o`. -/
@[expose] noncomputable def constLoop : (cylinderMappingFiber o o) _⦋0⦌ :=
  (cylinderMappingFiberVertexEquiv o o).symm (SSet.Edge.id o)

omit [M.KanComplex] in
private theorem constLoop_val (T : SSet.{u}) : (cylinderMappingFiberHomEquiv o o
    (SSet.const (constLoop o) : T ⟶ _)).val = SSet.const o := by
  refine (edgeFamily_val T (SSet.Edge.id o)).trans ?_
  rw [yonedaEquiv_symm_id_edge, SSet.comp_const]

omit [M.KanComplex] in
/-- The constant loop at `o` is the degenerate edge at `o`. -/
theorem vertexEquiv_constLoop (o : M _⦋0⦌) :
    cylinderMappingFiberVertexEquiv o o (constLoop o) = SSet.Edge.id o :=
  Equiv.apply_symm_apply _ _

omit [M.KanComplex] in
/-- The image of the constant loop is the constant loop. -/
theorem mappingFiberMap_app_constLoop {N : SSet.{u}} (m : M ⟶ N) {p : N _⦋0⦌}
    (h : m.app _ o = p) : (mappingFiberMap m h h).app _ (constLoop o) = constLoop p := by
  subst h
  apply (cylinderMappingFiberVertexEquiv _ _).injective
  apply SSet.Edge.ext
  rw [vertexEquiv_mappingFiberMap, vertexEquiv_constLoop, vertexEquiv_constLoop]
  exact congrArg SSet.Edge.edge (SSet.Edge.map_id o m)

/-- The map from the cylinder on the `d`-simplex to the `d + 1`-simplex which sends the bottom to
the vertex `0` and the top to the opposite face. -/
@[expose] noncomputable def coneMap (d : ℕ) : (Δ[1] : SSet.{u}) ⊗ Δ[d] ⟶ Δ[d + 1] :=
  ordinalProductMap
    { toFun p := if p.1 = 0 then 0 else p.2.succ
      monotone' := by
        rintro ⟨i, a⟩ ⟨j, b⟩ ⟨hij, hab⟩
        dsimp only at hij hab ⊢
        split_ifs with hi hj
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (Fin.le_zero_iff.1 (‹j = 0› ▸ hij)) hi
        · exact Fin.succ_le_succ_iff.2 hab }

/-- The contraction of the `d`-simplex to the vertex `0`. -/
private noncomputable def contraction (d : ℕ) : (Δ[1] : SSet.{u}) ⊗ Δ[d] ⟶ Δ[d] :=
  ordinalProductMap
    { toFun p := if p.1 = 0 then 0 else p.2
      monotone' := by
        rintro ⟨i, a⟩ ⟨j, b⟩ ⟨hij, hab⟩
        dsimp only at hij hab ⊢
        split_ifs with hi hj
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (Fin.le_zero_iff.1 (‹j = 0› ▸ hij)) hi
        · exact hab }

private theorem hom_ext_stdSimplex {d : ℕ} {T : SSet.{u}} {f g : T ⟶ Δ[d]}
    (h : ∀ (n) (z : T.obj n) (i), (SSet.stdSimplex.objEquiv (f.app n z)).toOrderHom i =
      (SSet.stdSimplex.objEquiv (g.app n z)).toOrderHom i) : f = g := by
  ext n z
  apply SSet.stdSimplex.objEquiv.injective
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (h n z)))

private theorem endpoint_zero_contraction (d : ℕ) :
    leftCylinderEndpoint 0 Δ[d + 1] ≫ contraction.{u} (d + 1) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ SSet.stdSimplex.δ (Fin.succ 0) :=
  hom_ext_stdSimplex fun _ _ _ => (Fin.succ_succAbove_zero (0 : Fin (d + 1))).symm

private theorem endpoint_one_contraction (d : ℕ) :
    leftCylinderEndpoint 1 Δ[d] ≫ contraction.{u} d = 𝟙 _ :=
  hom_ext_stdSimplex fun _ _ _ => rfl

private theorem δ_zero_contraction (d : ℕ) :
    (Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ 0 ≫ contraction (d + 1) = coneMap d :=
  hom_ext_stdSimplex fun _ _ _ => rfl

private theorem δ_succ_contraction {d : ℕ} (j : Fin (d + 1)) :
    (Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ j.succ ≫ contraction (d + 1) =
      contraction d ≫ SSet.stdSimplex.δ j.succ :=
  hom_ext_stdSimplex fun n z i => by
    change (if (SSet.stdSimplex.objEquiv z.1).toOrderHom i = 0 then 0 else
        j.succ.succAbove ((SSet.stdSimplex.objEquiv z.2).toOrderHom i)) =
      j.succ.succAbove (if (SSet.stdSimplex.objEquiv z.1).toOrderHom i = 0 then 0 else
        (SSet.stdSimplex.objEquiv z.2).toOrderHom i)
    split_ifs
    · exact (Fin.succ_succAbove_zero j).symm
    · rfl

/-- The image under `pathGroupEquiv` of the class of a pointed simplex `β` of `M` is the class of
the pointed simplex of the loop space given by the composite of `β` with `coneMap`. -/
theorem pathGroupEquiv_constLoop_mk {n : ℕ} {β : M.PtSimplex (n + 2) o}
    {γ : (cylinderMappingFiber o o).PtSimplex (n + 1) (constLoop o)}
    (h : (cylinderMappingFiberHomEquiv o o γ.map).val = coneMap (n + 1) ≫ β.map) :
    pathGroupEquiv (constLoop o) n (mk β) = mk γ :=
  pathGroupEquiv_mk _ (K := contraction (n + 2) ≫ β.map)
    { source := by
        rw [← Category.assoc, endpoint_zero_contraction, Category.assoc, SSet.PtSimplex.δ_map,
          SSet.comp_const]
      target := by rw [← Category.assoc, endpoint_one_contraction, Category.id_comp]
      zero := by rw [h, ← Category.assoc, δ_zero_contraction]
      succ j := by
        rw [← Category.assoc, δ_succ_contraction, Category.assoc, SSet.PtSimplex.δ_map,
          constLoop_val, SSet.comp_const] }

end Loops

/-! ### Homotopic maps to a loop space -/

private theorem trivialKanFibrations_eval (M : SSet.{u}) [M.KanComplex] :
    trivialKanFibrations (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) M) := by
  rintro _ _ _ ⟨m⟩
  exact rlp_monomorphisms_sourceEndpoint M _ (inferInstance : Mono (SSet.boundary.{u} m).ι)

private theorem map_evalAtVertex_eq (i : (Δ[1] : SSet.{u}) _⦋0⦌) (x : M _⦋0⦌) (n : ℕ)
    (b : SimplicialHomotopyGroup ((ihom (Δ[1] : SSet.{u})).obj M) (n + 1) (constVertex Δ[1] x)) :
    map (evalAtVertex i M) x (evalAtVertex_app_constVertex i x) b =
      map (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) M) x
        (evalAtVertex_app_constVertex _ x) b := by
  have w (i : (Δ[1] : SSet.{u}) _⦋0⦌) (a : SimplicialHomotopyGroup M (n + 1) x) :
      map (evalAtVertex i M) x (evalAtVertex_app_constVertex i x)
        (map (constantDiagrams Δ[1] M) _ (constantDiagrams_app _ x) a) = a := by
    rw [← map_comp]
    simp only [constantDiagrams_comp_evalAtVertex, map_id]
  obtain ⟨a, rfl⟩ : ∃ a, map (constantDiagrams Δ[1] M) _ (constantDiagrams_app _ x) a = b :=
    ⟨_, (map_bijective_of_trivialKanFibrations (trivialKanFibrations_eval M) x
      (evalAtVertex_app_constVertex _ x)).1 (w _ _)⟩
  rw [w, w]

/-- Homotopic maps to a space of paths induce the same map to the homotopy groups of `M` of degree
at least two. The homotopy may move the base point, and this can change the path `e`. -/
theorem pathGroupEquiv_symm_map_eq_of_homotopy {A : SSet.{u}}
    {f g : A ⟶ cylinderMappingFiber o o'} (H : SSet.Homotopy f g) {a : A _⦋0⦌}
    {e e' : (cylinderMappingFiber o o') _⦋0⦌} (hf : f.app _ a = e) (hg : g.app _ a = e') {n : ℕ}
    (x : SimplicialHomotopyGroup A (n + 1) a) :
    (pathGroupEquiv e n).symm (map f e hf x) = (pathGroupEquiv e' n).symm (map g e' hg x) := by
  let v (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm i
  let F : A ⟶ cylinderMappingFiber (constVertex Δ[1] o) (constVertex Δ[1] o') :=
    MonoidalClosed.curry ((β_ _ _).hom ≫ H.h) ≫ (familyIso Δ[1] o o').hom
  have hF (i : Fin 2) : F ≫ mappingFiberMap (evalAtVertex (v i) M)
      (evalAtVertex_app_constVertex _ o) (evalAtVertex_app_constVertex _ o') =
        leftCylinderEndpoint i A ≫ (β_ _ _).hom ≫ H.h := by
    rw [Category.assoc, familyIso_hom_comp_evalAtVertex, comp_evalAtVertex,
      MonoidalClosed.uncurry_curry]
    rfl
  have h₀ : F ≫ mappingFiberMap (evalAtVertex (v 0) M)
      (evalAtVertex_app_constVertex _ o) (evalAtVertex_app_constVertex _ o') = f := by
    rw [hF, ← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry_assoc,
      H.h₀]
  have h₁ : F ≫ mappingFiberMap (evalAtVertex (v 1) M)
      (evalAtVertex_app_constVertex _ o) (evalAtVertex_app_constVertex _ o') = g := by
    rw [hF, ← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry_assoc,
      H.h₁]
  obtain ⟨b, hb⟩ := (pathGroupEquiv (F.app _ a) n).surjective (map F _ rfl x)
  have key (i : Fin 2) (k : A ⟶ cylinderMappingFiber o o') (d) (hk : k.app _ a = d)
      (h : F ≫ mappingFiberMap (evalAtVertex (v i) M) (evalAtVertex_app_constVertex _ o)
        (evalAtVertex_app_constVertex _ o') = k) :
      (pathGroupEquiv d n).symm (map k d hk x) = map (evalAtVertex (v i) M) o'
        (evalAtVertex_app_constVertex _ o') b := by
    subst h
    rw [map_comp _ _ rfl _ _ hk, ← hb, map_pathGroupEquiv, MulEquiv.symm_apply_apply]
  rw [key 0 f e hf h₀, key 1 g e' hg h₁, map_evalAtVertex_eq (v 1)]

end HigherAlgebra.Quasicategories
