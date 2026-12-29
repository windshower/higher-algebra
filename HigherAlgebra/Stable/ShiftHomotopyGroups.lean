module

public import HigherAlgebra.Quasicategories.FunctorPowers
public import HigherAlgebra.Stable.MappingSpaceHomotopyGroups
public import HigherAlgebra.Stable.ShiftFunctors
public import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import HigherAlgebra.Stable.FunctorCategory
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.CompactArrowObjects

/-!
# Shifts and homotopy groups of mapping spaces

Let `X` and `Y` be objects of a stable quasicategory. The group of morphisms from the suspension of
`X` of order `n + 1` to `Y` in the homotopy category is isomorphic to the homotopy group of degree
`n + 1` of the mapping space from `X` to `Y`, based at a null map. The isomorphism is natural in
both variables. This is expressed with arrows of the quasicategory, whose mapping spaces restrict to
the mapping spaces of the sources and of the targets.

For the other shifts, the mapping space from `X` to `Y` is replaced by a sequence of spaces. The
space with index `m` is the mapping space from `X[-m]` to `Y`, and it is equivalent to the loop
space of the next one. The morphisms from `X[-n]` to `Y` are the homotopy groups of these spaces in
degree `m - n`, and the isomorphisms for different `m` are compatible.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero arrowEndpoint cylinderMappingFiber
  cylinderMappingFiberMap cylinderMappingFiber_kanComplex)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge evaluatedEdge_edge
  evaluatedEdge_naturality intervalEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

open SimplicialHomotopyGroup

attribute [local instance] cylinderMappingFiber_kanComplex

variable {C : SSet.{u}}

/-! ### Powers of the suspension functor -/

private theorem functorPow_succ (G : C ⟶ C) (n : ℕ) :
    functorPow G (n + 1) = functorPow G n ≫ G :=
  Function.iterate_succ_apply' _ _ _

private theorem functorPow_comp {A : SSet.{u}} {G' : A ⟶ A} {G : C ⟶ C} {H : A ⟶ C}
    (h : G' ≫ H = H ≫ G) (n : ℕ) : functorPow G' n ≫ H = H ≫ functorPow G n := by
  induction n with
  | zero => exact (Category.id_comp H).trans (Category.comp_id H).symm
  | succ n ih =>
    rw [functorPow_succ, functorPow_succ, Category.assoc, h, ← Category.assoc, ih, Category.assoc]

private theorem functorPow_ihom_map (K : SSet.{u}) (G : C ⟶ C) (n : ℕ) :
    functorPow ((ihom K).map G) n = (ihom K).map (functorPow G n) := by
  induction n with
  | zero => exact ((ihom K).map_id C).symm
  | succ n ih => rw [functorPow_succ, functorPow_succ, ih, (ihom K).map_comp]

private theorem app_eq {A B : SSet.{u}} {f g : A ⟶ B} (h : f = g) {n} (x : A _⦋n⦌) :
    f.app _ x = g.app _ x :=
  h ▸ rfl

/-- The iterated suspensions of `X`. -/
private noncomputable def suspensions (σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (X : C _⦋0⦌) (n : ℕ) : C _⦋0⦌ :=
  match n with
  | 0 => X
  | n + 1 => (functorPow (suspension σ) (n + 1)).app _ X

private theorem suspensions_eq (σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) (X : C _⦋0⦌)
    (n : ℕ) : suspensions σ X n = (functorPow (suspension σ) n).app _ X := by
  cases n <;> rfl

private theorem isSuspensionSquare_suspensions {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    (hσ : IsSuspensionSection σ) (X : C _⦋0⦌) (i : ℕ) :
    IsSuspensionSquare (suspensions σ X i) (suspensions σ X (i + 1))
      (σ.app _ (suspensions σ X i)) := by
  rw [suspensions_eq σ X (i + 1), functorPow_succ, suspensions_eq σ X i]
  exact hσ.isSuspensionSquare _

variable [C.Quasicategory]

/-- The morphisms from the suspension of `X` of order `n + 1` to `Y` are the elements of the
homotopy group of degree `n + 1` of the mapping space from `X` to `Y`, based at a null map. -/
noncomputable def suspensionPowEquiv [Preadditive C.HomotopyCategory] (hC : IsStable C)
    {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ) (n : ℕ)
    {X Y : C _⦋0⦌} {o : (cylinderMappingFiber X Y) _⦋0⦌} (ho : IsNullMap o) :
    Multiplicative (SSet.HomotopyCategory.mk ((functorPow (suspension σ) (n + 1)).app _ X) ⟶
        SSet.HomotopyCategory.mk Y) ≃*
      SimplicialHomotopyGroup (cylinderMappingFiber X Y) (n + 1) o :=
  let e : (SSet.HomotopyCategory.mk ((functorPow (suspension σ) (n + 1)).app _ X) ⟶
      SSet.HomotopyCategory.mk Y) ≃ SimplicialHomotopyGroup (cylinderMappingFiber X Y) (n + 1) o :=
    homotopyGroupEquiv hC n (x := suspensions σ X) (isSuspensionSquare_suspensions hσ X) ho
  MulEquiv.mk' (Multiplicative.toAdd.trans e) fun θ θ' =>
    homotopyGroupEquiv_add hC n (x := suspensions σ X) (isSuspensionSquare_suspensions hσ X) ho
      θ.toAdd θ'.toAdd

/-! ### Naturality -/

omit [C.Quasicategory] in
private theorem homMk_comp_eq_of_edge_eq {a b c d a' b' c' d' : C _⦋0⦌} {f : SSet.Edge a b}
    {g : SSet.Edge b d} {h : SSet.Edge a c} {k : SSet.Edge c d} {f' : SSet.Edge a' b'}
    {g' : SSet.Edge b' d'} {h' : SSet.Edge a' c'} {k' : SSet.Edge c' d'} (hf : f'.edge = f.edge)
    (hg : g'.edge = g.edge) (hh : h'.edge = h.edge) (hk : k'.edge = k.edge)
    (w : SSet.HomotopyCategory.homMk f ≫ SSet.HomotopyCategory.homMk g =
      SSet.HomotopyCategory.homMk h ≫ SSet.HomotopyCategory.homMk k) :
    SSet.HomotopyCategory.homMk f' ≫ SSet.HomotopyCategory.homMk g' =
      SSet.HomotopyCategory.homMk h' ≫ SSet.HomotopyCategory.homMk k' := by
  obtain rfl : a' = a := by rw [← f'.src_eq, hf, f.src_eq]
  obtain rfl : b' = b := by rw [← f'.tgt_eq, hf, f.tgt_eq]
  obtain rfl : c' = c := by rw [← h'.tgt_eq, hh, h.tgt_eq]
  obtain rfl : d' = d := by rw [← g'.tgt_eq, hg, g.tgt_eq]
  obtain rfl := SSet.Edge.ext hf
  obtain rfl := SSet.Edge.ext hg
  obtain rfl := SSet.Edge.ext hh
  obtain rfl := SSet.Edge.ext hk
  exact w

omit [C.Quasicategory] in
private theorem evaluatedEdge_ihom_map (H : C ⟶ C) (F : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    (evaluatedEdge (((ihom (Δ[1] : SSet.{u})).map H).app _ F)).edge =
      H.app _ (evaluatedEdge F).edge := by
  rw [evaluatedEdge_edge, evaluatedEdge_edge]
  have h : (Δ[1] : SSet.{u}) ◁ (ihom _).map H ≫ (ihom.ev _).app C = (ihom.ev _).app C ≫ H :=
    (ihom.ev (Δ[1] : SSet.{u})).naturality H
  let z : ((Δ[1] : SSet.{u}) ⊗ (ihom Δ[1]).obj C) _⦋1⦌ := (intervalEdge.edge, (SSet.Edge.id F).edge)
  have hF := (congrArg SSet.Edge.edge (SSet.Edge.map_id F ((ihom _).map H))).symm
  rw [hF]
  exact app_eq h z

private theorem map_congr {A B : SSet.{u}} {f g : A ⟶ B} (h : f = g) {a : A _⦋0⦌} {b : B _⦋0⦌}
    (hf : f.app _ a = b) (hg : g.app _ a = b) {n : ℕ} (x : SimplicialHomotopyGroup A n a) :
    map f b hf x = map g b hg x := by
  subst h
  rfl

private theorem exists_edge_suspensionPowEquiv [Preadditive C.HomotopyCategory] (hC : IsStable C)
    {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ) (n : ℕ)
    {F G : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {o : (cylinderMappingFiber F G) _⦋0⦌}
    (a : SimplicialHomotopyGroup (cylinderMappingFiber F G) (n + 1) o) :
    ∃ e : SSet.Edge (((ihom (Δ[1] : SSet.{u})).map (functorPow (suspension σ) (n + 1))).app _ F) G,
      ∀ (i : Fin 2) (h : IsNullMap ((cylinderMappingFiberMap (arrowEndpoint C i) F G).app _ o))
        (e' : SSet.Edge ((functorPow (suspension σ) (n + 1)).app _ ((arrowEndpoint C i).app _ F))
          ((arrowEndpoint C i).app _ G)), e'.edge = (arrowEndpoint C i).app _ e.edge →
        ((suspensionPowEquiv hC hσ n h).symm
          (map (cylinderMappingFiberMap (arrowEndpoint C i) F G) _ rfl a)).toAdd =
            SSet.HomotopyCategory.homMk e' := by
  have := HigherToposTheory.quasicategory_ihom Δ[1] C
  have hτ := isSuspensionSection_diagramSection (K := Δ[1]) hC hσ
  have hs : suspension (diagramSection Δ[1] σ) = (ihom Δ[1]).map (suspension σ) :=
    diagramSection_comp_evalAtVertex σ _
  obtain ⟨e, he⟩ := exists_edge_map_eq_homotopyGroupEquiv (IsStable.functorCategory Δ[1] hC) n
    (x := suspensions (diagramSection Δ[1] σ) F) (isSuspensionSquare_suspensions hτ F) a
  have w : (functorPow (suspension (diagramSection Δ[1] σ)) (n + 1)).app _ F =
      ((ihom (Δ[1] : SSet.{u})).map (functorPow (suspension σ) (n + 1))).app _ F :=
    app_eq (by rw [hs, functorPow_ihom_map]) F
  refine ⟨.mk e.edge (e.src_eq.trans w) e.tgt_eq, fun i h e' hee' => ?_⟩
  have hi := arrowEndpoint_eq_evalAtVertex C i
  have hx (m : ℕ) : (arrowEndpoint C i).app _ (suspensions (diagramSection Δ[1] σ) F m) =
      suspensions σ ((arrowEndpoint C i).app _ F) m := by
    rw [suspensions_eq, suspensions_eq]
    have h : suspension (diagramSection Δ[1] σ) ≫ arrowEndpoint C i =
        arrowEndpoint C i ≫ suspension σ := by rw [hs, hi, ihom_map_comp_evalAtVertex]
    exact app_eq (functorPow_comp h m) F
  have hm : mappingFiberMap (arrowEndpoint C i) (hx 0) rfl =
      cylinderMappingFiberMap (arrowEndpoint C i) F G := mappingFiberMap_rfl _ F G
  have key := he hC (arrowEndpoint C i)
    (fun _ => by rw [hi]; exact isZero_app_evalAtVertex hC _)
    (fun h => by rw [hi]; exact isSuspensionSquare_map_evalAtVertex hC _ h) rfl
    (isSuspensionSquare_suspensions hσ ((arrowEndpoint C i).app _ F)) hx
    (fun m => by
      rw [← hx m, hi]
      exact app_eq (diagramSection_comp_map_evalAtVertex σ _) _)
    (o' := (cylinderMappingFiberMap (arrowEndpoint C i) F G).app _ o) (app_eq hm o) h
    (e' := e') hee'
  have key' : map (cylinderMappingFiberMap (arrowEndpoint C i) F G) _ rfl a =
      suspensionPowEquiv hC hσ n h (.ofAdd (SSet.HomotopyCategory.homMk e')) :=
    (map_congr hm _ _ a).symm.trans key
  rw [key', MulEquiv.symm_apply_apply, toAdd_ofAdd]

/-- The isomorphisms `suspensionPowEquiv` are natural in both variables. Let `F` and `G` be arrows
of `C`. An element `a` of a homotopy group of the mapping space from `F` to `G` gives two morphisms,
one for the sources and one for the targets, and they form a commutative square with `G` and the
suspension of `F`. -/
theorem suspensionPowEquiv_symm_comp [Preadditive C.HomotopyCategory] (hC : IsStable C)
    {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ) (n : ℕ)
    {F G : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {o : (cylinderMappingFiber F G) _⦋0⦌}
    (h₀ : IsNullMap ((cylinderMappingFiberMap (arrowEndpoint C 0) F G).app _ o))
    (h₁ : IsNullMap ((cylinderMappingFiberMap (arrowEndpoint C 1) F G).app _ o))
    (a : SimplicialHomotopyGroup (cylinderMappingFiber F G) (n + 1) o) :
    ((suspensionPowEquiv hC hσ n h₀).symm
        (map (cylinderMappingFiberMap (arrowEndpoint C 0) F G) _ rfl a)).toAdd ≫
          SSet.HomotopyCategory.homMk (evaluatedEdge G) =
      (SSet.mapHomotopyCategory (functorPow (suspension σ) (n + 1))).map
        (SSet.HomotopyCategory.homMk (evaluatedEdge F)) ≫
        ((suspensionPowEquiv hC hσ n h₁).symm
          (map (cylinderMappingFiberMap (arrowEndpoint C 1) F G) _ rfl a)).toAdd := by
  have := HigherToposTheory.quasicategory_ihom Δ[1] C
  obtain ⟨e, he⟩ := exists_edge_suspensionPowEquiv hC hσ n a
  let P := functorPow (suspension σ) (n + 1)
  have hP (i : Fin 2) : (arrowEndpoint C i).app _ (((ihom (Δ[1] : SSet.{u})).map P).app _ F) =
      P.app _ ((arrowEndpoint C i).app _ F) := by
    rw [arrowEndpoint_eq_evalAtVertex]
    exact app_eq (ihom_map_comp_evalAtVertex _ P) F
  let e' (i : Fin 2) : SSet.Edge (P.app _ ((arrowEndpoint C i).app _ F))
      ((arrowEndpoint C i).app _ G) :=
    .mk (e.map (arrowEndpoint C i)).edge ((e.map _).src_eq.trans (hP i)) (e.map _).tgt_eq
  rw [he 0 h₀ (e' 0) rfl, he 1 h₁ (e' 1) rfl]
  exact homMk_comp_eq_of_edge_eq (h' := (evaluatedEdge F).map P) rfl rfl
    (evaluatedEdge_ihom_map P F).symm rfl
    (evaluatedEdge_naturality (SSet.HomotopyCategory.homMk e))

/-! ### Sequences of loop spaces -/

section Sequence

variable {E : ℕ → SSet.{u}} [∀ m, (E m).KanComplex] {o : ∀ m, (E m) _⦋0⦌} {G : Type*} [Group G]

private noncomputable def iterateDeloop
    {φ : ∀ m, E m ⟶ cylinderMappingFiber (o (m + 1)) (o (m + 1))}
    (hφ : ∀ m, SSet.categoricalEquivalences (φ m)) {m₀ k₀ : ℕ}
    (Ψ₀ : G ≃* SimplicialHomotopyGroup (E m₀) (k₀ + 1) (o m₀)) (j : ℕ) :
    G ≃* SimplicialHomotopyGroup (E (m₀ + j)) (k₀ + j + 1) (o (m₀ + j)) :=
  match j with
  | 0 => Ψ₀
  | j + 1 => (iterateDeloop hφ Ψ₀ j).trans (deloopEquiv (φ (m₀ + j)) (hφ _) (o (m₀ + j)) (k₀ + j))

/-- Let `E 0`, `E 1`, ... be Kan complexes with base points, and let `φ m` be a pointed equivalence
from `E m` to the loop space of `E (m + 1)`. An isomorphism from a group `G` to a homotopy group of
one of the spaces extends to isomorphisms to the homotopy groups of all later spaces, with the
degree increased accordingly, which are compatible with the maps `φ m`. -/
theorem exists_mulEquiv_of_loopSpaces
    {φ : ∀ m, E m ⟶ cylinderMappingFiber (o (m + 1)) (o (m + 1))}
    (hφ : ∀ m, SSet.categoricalEquivalences (φ m))
    (h : ∀ m, (φ m).app _ (o m) = constLoop (o (m + 1))) {m₀ k₀ : ℕ}
    (Ψ₀ : G ≃* SimplicialHomotopyGroup (E m₀) (k₀ + 1) (o m₀)) :
    ∃ Ψ : ∀ m k : ℕ, (∃ j, m = m₀ + j ∧ k = k₀ + j) →
        (G ≃* SimplicialHomotopyGroup (E m) (k + 1) (o m)),
      ∀ m k w w' g, pathGroupEquiv (constLoop (o (m + 1))) k (Ψ (m + 1) (k + 1) w' g) =
        map (φ m) _ (h m) (Ψ m k w g) := by
  have key (m k : ℕ) (w : ∃ j, m = m₀ + j ∧ k = k₀ + j) :
      ∃ e : G ≃* SimplicialHomotopyGroup (E m) (k + 1) (o m), ∀ j (hm : m = m₀ + j)
        (hk : k = k₀ + j) g, HEq (e g) (iterateDeloop hφ Ψ₀ j g) := by
    obtain ⟨j, rfl, rfl⟩ := w
    refine ⟨iterateDeloop hφ Ψ₀ j, fun j' hm _ g => ?_⟩
    obtain rfl : j = j' := by omega
    rfl
  choose Ψ hΨ using key
  refine ⟨Ψ, fun m k w w' g => ?_⟩
  obtain ⟨j, rfl, rfl⟩ := w
  have h₁ := eq_of_heq (hΨ _ _ ⟨j, rfl, rfl⟩ j rfl rfl g)
  have h₂ := eq_of_heq (hΨ _ _ w' (j + 1) rfl rfl g)
  rw [h₁, h₂]
  exact (congrArg _ (deloopEquiv_eq (hφ _) (h _) _)).trans (MulEquiv.apply_symm_apply _ _)

end Sequence

/-! ### Shifts -/

omit [C.Quasicategory] in
/-- The shifts by natural numbers are the powers of the suspension functor. -/
theorem shiftFunctor_natCast (σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (m : ℕ) : shiftFunctor σ τ (m : ℤ) = functorPow (suspension σ) m := by
  rw [shiftFunctor, functorZPow, ite_eq_left (by omega)]
  congr 1

omit [C.Quasicategory] in
private theorem shiftFunctor_neg_natCast (σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (m : ℕ) : shiftFunctor σ τ (-(m : ℤ)) = functorPow (loopFunctor τ) m := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [shiftFunctor, functorZPow, ite_eq_right (by omega)]
    congr 1

/-- Let `X[-m]` be the shifts of an object `X` of a stable quasicategory. The mapping spaces from
`X[-m]` to `Y`, with null maps as base points, form a sequence in which each space is equivalent to
the loop space of the next one. The morphisms from `X[-n]` to `Y` are identified with the homotopy
groups of these spaces in degree `m - n`, for all `m` with `n < m`, compatibly with these
equivalences. -/
theorem exists_mulEquiv_shiftFunctor [Preadditive C.HomotopyCategory] (hC : IsStable C)
    {σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ)
    (hτ : IsLoopSection τ) (X Y : C _⦋0⦌)
    {o : ∀ m : ℕ, (cylinderMappingFiber ((shiftFunctor σ τ (-m)).app _ X) Y) _⦋0⦌}
    (ho : ∀ m, IsNullMap (o m)) :
    ∃ (φ : ∀ m : ℕ, cylinderMappingFiber ((shiftFunctor σ τ (-m)).app _ X) Y ⟶
        cylinderMappingFiber (o (m + 1)) (o (m + 1)))
      (h : ∀ m, (φ m).app _ (o m) = constLoop (o (m + 1))),
      (∀ m, SSet.categoricalEquivalences (φ m)) ∧
      ∀ n : ℤ, ∃ Ψ : ∀ m k : ℕ, m - n = k + 1 →
        (Multiplicative ((SSet.mapHomotopyCategory (shiftFunctor σ τ (-n))).obj
            (SSet.HomotopyCategory.mk X) ⟶ SSet.HomotopyCategory.mk Y) ≃*
          SimplicialHomotopyGroup (cylinderMappingFiber ((shiftFunctor σ τ (-m)).app _ X) Y) (k + 1)
            (o m)),
        ∀ m k w w' g, pathGroupEquiv (constLoop (o (m + 1))) k (Ψ (m + 1) (k + 1) w' g) =
          map (φ m) _ (h m) (Ψ m k w g) := by
  have hq (m : ℕ) : IsSuspensionSquare ((shiftFunctor σ τ (-(m + 1 : ℕ))).app _ X)
      ((shiftFunctor σ τ (-m)).app _ X) (τ.app _ ((shiftFunctor σ τ (-m)).app _ X)) := by
    rw [shiftFunctor_neg_natCast, shiftFunctor_neg_natCast, functorPow_succ]
    exact hC.isSuspensionSquare_iff_isLoopSquare.2 (hτ.isLoopSquare _)
  choose φ h hφ _ using fun m => exists_suspensionLoopMap hC (hq m) (ho (m + 1)) (ho m)
  refine ⟨φ, h, hφ, fun n => ?_⟩
  have key {n : ℤ} {m₀ k₀ : ℕ} (hn : (m₀ : ℤ) - n = k₀ + 1)
      (Ψ₀ : Multiplicative ((SSet.mapHomotopyCategory (shiftFunctor σ τ (-n))).obj
          (SSet.HomotopyCategory.mk X) ⟶ SSet.HomotopyCategory.mk Y) ≃*
        SimplicialHomotopyGroup (cylinderMappingFiber ((shiftFunctor σ τ (-m₀)).app _ X) Y)
          (k₀ + 1) (o m₀)) (hm : m₀ = 0 ∨ k₀ = 0) :
      ∃ Ψ : ∀ m k : ℕ, m - n = k + 1 →
        (Multiplicative ((SSet.mapHomotopyCategory (shiftFunctor σ τ (-n))).obj
            (SSet.HomotopyCategory.mk X) ⟶ SSet.HomotopyCategory.mk Y) ≃*
          SimplicialHomotopyGroup (cylinderMappingFiber ((shiftFunctor σ τ (-m)).app _ X) Y) (k + 1)
            (o m)),
        ∀ m k w w' g, pathGroupEquiv (constLoop (o (m + 1))) k (Ψ (m + 1) (k + 1) w' g) =
          map (φ m) _ (h m) (Ψ m k w g) := by
    obtain ⟨Ψ, hΨ⟩ := exists_mulEquiv_of_loopSpaces hφ h Ψ₀
    have w {m k : ℕ} (hmk : (m : ℤ) - n = k + 1) : ∃ j, m = m₀ + j ∧ k = k₀ + j := by
      rcases hm with rfl | rfl
      · exact ⟨m, by omega, by omega⟩
      · exact ⟨k, by omega, by omega⟩
    exact ⟨fun m k hmk => Ψ m k (w hmk), fun m k _ _ g => hΨ m k _ _ g⟩
  obtain ⟨n, rfl | rfl⟩ : ∃ n' : ℕ, n = n' ∨ n = -((n' + 1 : ℕ) : ℤ) := by
    rcases n with n | n
    · exact ⟨n, .inl rfl⟩
    · exact ⟨n, .inr rfl⟩
  · exact key (m₀ := n + 1) (k₀ := 0) (by push_cast; ring)
      (MulEquiv.mk' (Multiplicative.toAdd.trans (fundamentalGroupEquiv (hq n) (ho (n + 1))))
        fun θ θ' => fundamentalGroupEquiv_add hC (hq n) (ho (n + 1)) θ.toAdd θ'.toAdd) (.inr rfl)
  · refine key (m₀ := 0) (k₀ := n) (by push_cast; ring) ?_ (.inl rfl)
    rw [neg_neg, shiftFunctor_natCast]
    exact suspensionPowEquiv hC hσ n (ho 0)

end HigherAlgebra.Stable
