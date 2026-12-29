module

public import HigherAlgebra.Stable.SuspensionMappingSpace
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.Stable.ShiftFunctors
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Foundations.FundamentalGroupHomotopyCategory
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Homotopy groups of mapping spaces in a stable quasicategory

Let `x 0`, `x 1`, ... be objects of a stable quasicategory such that each one is a suspension of the
one before. The morphisms from `x (n + 1)` to `Y` in the homotopy category correspond to the
elements of the homotopy group of degree `n + 1` of the mapping space from `x 0` to `Y`, based at a
null map. The sum of morphisms corresponds to the product of homotopy classes.

In degree one the bijection is given by the loop class of a morphism. The mapping space from `x 1`
to `Y` is equivalent to the loop space of the mapping space from `x 0` to `Y`, and this gives the
bijections in higher degrees. They do not depend on the chosen equivalences and null maps, and they
are natural for functors that preserve zero objects and the suspension squares.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero cylinderMappingFiber cylinderMappingFiberVertexEquiv
  cylinderMappingFiber_kanComplex exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

open SimplicialHomotopyGroup

attribute [local instance] cylinderMappingFiber_kanComplex

/-! ### Delooping of homotopy groups -/

section Deloop

variable {E M : SSet.{u}} [E.KanComplex] [M.KanComplex] {o' : E _⦋0⦌} {o : M _⦋0⦌}

/-- Let `φ` be an equivalence from `E` to the space of loops of `M` at `o`. Then the homotopy groups
of `E` at any vertex are those of `M` at `o`, with a shift of the degree by one. -/
noncomputable def deloopEquiv (φ : E ⟶ cylinderMappingFiber o o)
    (hφ : SSet.categoricalEquivalences φ) (a : E _⦋0⦌) (n : ℕ) :
    SimplicialHomotopyGroup E (n + 1) a ≃* SimplicialHomotopyGroup M (n + 2) o :=
  (MulEquiv.ofBijective (mapMonoidHom φ (φ.app _ a) rfl)
    (map_bijective_of_hasSimplicialHomotopyInverse
      ((SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hφ) _ rfl)).trans
        (pathGroupEquiv (φ.app _ a) n).symm

variable {φ : E ⟶ cylinderMappingFiber o o} (hφ : SSet.categoricalEquivalences φ)

/-- The formula for `deloopEquiv`, in terms of the loop `e` which is the image of the base point. -/
theorem deloopEquiv_eq {a : E _⦋0⦌} {e : (cylinderMappingFiber o o) _⦋0⦌} (h : φ.app _ a = e)
    {n : ℕ} (x : SimplicialHomotopyGroup E (n + 1) a) :
    deloopEquiv φ hφ a n x = (pathGroupEquiv e n).symm (map φ e h x) := by
  subst h
  rfl

/-- The isomorphisms `deloopEquiv` are natural. It is enough that the square of maps commutes up to
a homotopy, which may move the base points. -/
theorem map_deloopEquiv {E' M' : SSet.{u}} [E'.KanComplex] [M'.KanComplex] {p : M' _⦋0⦌}
    {φ' : E' ⟶ cylinderMappingFiber p p} (hφ' : SSet.categoricalEquivalences φ')
    {U : M ⟶ M'} (hU : U.app _ o = p) {V : E ⟶ E'} {a : E _⦋0⦌} {a' : E' _⦋0⦌}
    (hV : V.app _ a = a') (H : AreHomotopic (φ ≫ mappingFiberMap U hU hU) (V ≫ φ')) {n : ℕ}
    (x : SimplicialHomotopyGroup E (n + 1) a) :
    map U p hU (deloopEquiv φ hφ a n x) = deloopEquiv φ' hφ' a' n (map V a' hV x) := by
  obtain ⟨H, -⟩ := H.exists_homotopy
  rw [deloopEquiv_eq hφ rfl, deloopEquiv_eq hφ' rfl, ← map_comp]
  refine Eq.trans ?_ (pathGroupEquiv_symm_map_eq_of_homotopy H rfl _ x)
  rw [MulEquiv.eq_symm_apply]
  refine (map_pathGroupEquiv (φ.app _ a) U hU hU
    (d := (φ ≫ mappingFiberMap U hU hU).app _ a) rfl n _).symm.trans ?_
  rw [MulEquiv.apply_symm_apply, ← map_comp]

omit [E.KanComplex] in
/-- A map to a Kan complex can be changed by a homotopy such that a vertex `a` has a given value in
the same component. -/
private theorem exists_areHomotopic_app_eq (f : E ⟶ M) (a : E _⦋0⦌) {m : M _⦋0⦌}
    (e : SSet.Edge (f.app _ a) m) : ∃ g : E ⟶ M, g.app _ a = m ∧ AreHomotopic f g := by
  have := homotopyCategory_isGroupoid_of_kanComplex (X := M)
  have : IsIso (SSet.HomotopyCategory.homMk e) := IsGroupoid.all_isIso _
  obtain ⟨g, h, -, hg⟩ := exists_areHomotopic_replace_vertex (⊥ : E.Subcomplex).ι (v := a)
    (fun x => x.2.elim) f ⟨asIso (SSet.HomotopyCategory.homMk e)⟩
  exact ⟨g, h, hg⟩

end Deloop

/-! ### Morphisms from iterated suspensions -/

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {Y : C _⦋0⦌}

private noncomputable def loopEquiv {M : SSet.{u}} [M.KanComplex] (o : M _⦋0⦌) :
    SimplicialHomotopyGroup M 1 o ≃ Aut (SSet.HomotopyCategory.mk o) :=
  .ofBijective (fun a =>
    have := homotopyCategory_isGroupoid_of_kanComplex (X := M)
    have : IsIso (loopHom a) := IsGroupoid.all_isIso _
    .of (asIso (loopHom a))) <| by
  refine ⟨fun a b h => bijective_loopHom.1 (congrArg (·.asIso.hom) h), fun g => ?_⟩
  obtain ⟨a, h⟩ := bijective_loopHom.2 g.asIso.hom
  exact ⟨a, Aut.ext (Iso.ext h)⟩

private theorem loopHom_loopEquiv_symm {M : SSet.{u}} [M.KanComplex] {o : M _⦋0⦌}
    (g : Aut (SSet.HomotopyCategory.mk o)) : loopHom ((loopEquiv o).symm g) = g.asIso.hom :=
  congrArg (·.asIso.hom) ((loopEquiv o).apply_symm_apply g)

/-- Let `S` be a suspension of `X`. The morphisms from `S` to `Y` correspond to the elements of the
fundamental group of the mapping space from `X` to `Y`, based at a null map `o`. -/
noncomputable def fundamentalGroupEquiv {X S : C _⦋0⦌} {s} (hs : IsSuspensionSquare X S s)
    {o : (cylinderMappingFiber X Y) _⦋0⦌} (ho : IsNullMap o) :
    (SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) ≃
      SimplicialHomotopyGroup (cylinderMappingFiber X Y) 1 o :=
  letI := hs.group Y
  (loopClass hs ho).toEquiv.trans (loopEquiv o).symm

private theorem loopHom_fundamentalGroupEquiv {X S : C _⦋0⦌} {s} (hs : IsSuspensionSquare X S s)
    {o : (cylinderMappingFiber X Y) _⦋0⦌} (ho : IsNullMap o)
    (θ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) :
    loopHom (fundamentalGroupEquiv hs ho θ) = (loopClass hs ho θ).asIso.hom :=
  loopHom_loopEquiv_symm _

/-- The addition of morphisms corresponds to the product of the fundamental group. -/
theorem fundamentalGroupEquiv_add [Preadditive C.HomotopyCategory] (hC : IsStable C) {X S : C _⦋0⦌}
    {s} (hs : IsSuspensionSquare X S s) {o : (cylinderMappingFiber X Y) _⦋0⦌} (ho : IsNullMap o)
    (θ θ' : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) :
    fundamentalGroupEquiv hs ho (θ + θ') =
      fundamentalGroupEquiv hs ho θ * fundamentalGroupEquiv hs ho θ' := by
  apply bijective_loopHom.1
  let := hs.group Y
  have h : θ + θ' = θ' * θ := (add_comm _ _).trans (hC.mul_eq_add hs θ' θ).symm
  rw [loopHom_mul, loopHom_fundamentalGroupEquiv, loopHom_fundamentalGroupEquiv,
    loopHom_fundamentalGroupEquiv, h, _root_.map_mul]
  rfl

/-- Let `x 0`, `x 1`, ... be a sequence of objects of a stable quasicategory such that each object
is a suspension of the one before. The morphisms from `x (n + 1)` to `Y` correspond to the elements
of the homotopy group of degree `n + 1` of the mapping space from `x 0` to `Y`, based at a null map
`o`. -/
noncomputable def homotopyGroupEquiv (hC : IsStable C) (n : ℕ) {x : ℕ → C _⦋0⦌}
    {q : ℕ → ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hq : ∀ i, IsSuspensionSquare (x i) (x (i + 1)) (q i))
    {o : (cylinderMappingFiber (x 0) Y) _⦋0⦌} (ho : IsNullMap o) :
    (SSet.HomotopyCategory.mk (x (n + 1)) ⟶ SSet.HomotopyCategory.mk Y) ≃
      SimplicialHomotopyGroup (cylinderMappingFiber (x 0) Y) (n + 1) o :=
  match n with
  | 0 => fundamentalGroupEquiv (hq 0) ho
  | n + 1 =>
    have h := (exists_isNullMap hC (x 1) Y).choose_spec
    have hφ := (exists_suspensionLoopMap hC (hq 0) ho h).choose_spec.2.1
    (homotopyGroupEquiv hC n (x := fun i => x (i + 1)) (fun i => hq (i + 1)) h).trans
      (deloopEquiv _ hφ _ n).toEquiv

private theorem exists_homotopyGroupEquiv_succ (hC : IsStable C) (n : ℕ) {x : ℕ → C _⦋0⦌}
    {q : ℕ → ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hq : ∀ i, IsSuspensionSquare (x i) (x (i + 1)) (q i))
    {o : (cylinderMappingFiber (x 0) Y) _⦋0⦌} (ho : IsNullMap o) :
    ∃ (p : (cylinderMappingFiber (x 1) Y) _⦋0⦌) (hp : IsNullMap p)
      (φ : cylinderMappingFiber (x 1) Y ⟶ cylinderMappingFiber o o)
      (hφ : SSet.categoricalEquivalences φ), IsLoopFamily hC (hq 0) ho (𝟙 _) φ ∧
        ∀ θ, homotopyGroupEquiv hC (n + 1) hq ho θ = deloopEquiv φ hφ p n
          (homotopyGroupEquiv hC n (x := fun i => x (i + 1)) (fun i => hq (i + 1)) hp θ) :=
  have h := exists_suspensionLoopMap hC (hq 0) ho (exists_isNullMap hC (x 1) Y).choose_spec
  ⟨_, _, h.choose, h.choose_spec.2.1, h.choose_spec.2.2, fun _ => rfl⟩

/-- The addition of morphisms corresponds to the product of homotopy classes. -/
theorem homotopyGroupEquiv_add [Preadditive C.HomotopyCategory] (hC : IsStable C) (n : ℕ) :
    ∀ {x : ℕ → C _⦋0⦌} {q : ℕ → ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hq : ∀ i, IsSuspensionSquare (x i) (x (i + 1)) (q i))
    {o : (cylinderMappingFiber (x 0) Y) _⦋0⦌} (ho : IsNullMap o)
    (θ θ' : SSet.HomotopyCategory.mk (x (n + 1)) ⟶ SSet.HomotopyCategory.mk Y),
    homotopyGroupEquiv hC n hq ho (θ + θ') =
      homotopyGroupEquiv hC n hq ho θ * homotopyGroupEquiv hC n hq ho θ' := by
  induction n with
  | zero => exact fun hq _ ho θ θ' => fundamentalGroupEquiv_add hC (hq 0) ho θ θ'
  | succ n ih =>
    intro x q hq o ho θ θ'
    obtain ⟨p, hp, φ, hφ, -, w⟩ := exists_homotopyGroupEquiv_succ hC n hq ho
    rw [w, w, w, ← _root_.map_mul]
    exact congrArg (deloopEquiv φ hφ p n)
      (ih (x := fun i => x (i + 1)) (fun i => hq (i + 1)) hp θ θ')

/-- The bijections `homotopyGroupEquiv` are natural. Let `F` be a functor that preserves zero
objects and sends the suspension squares `q i` to the squares `q' i`. Let `U` be a map of mapping
spaces which is homotopic to the one induced by `F` and sends the null map `o` to the null map `o'`.
Then `U` sends the homotopy class of an arrow `e` to the homotopy class of its image under `F`. -/
theorem map_homotopyGroupEquiv (hC : IsStable C) (hD : IsStable D) (F : C ⟶ D)
    (hF : ∀ z, IsZero C z → IsZero D (F.app (op ⦋0⦌) z)) {Y' : D _⦋0⦌} (hY : F.app _ Y = Y')
    (n : ℕ) : ∀ {x : ℕ → C _⦋0⦌} {q : ℕ → ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hq : ∀ i, IsSuspensionSquare (x i) (x (i + 1)) (q i))
    {x' : ℕ → D _⦋0⦌} {q' : ℕ → ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D) _⦋0⦌}
    (hq' : ∀ i, IsSuspensionSquare (x' i) (x' (i + 1)) (q' i))
    (hx : ∀ i, F.app _ (x i) = x' i) (_ : ∀ i, ((ihom _).map F).app _ (q i) = q' i)
    {U : cylinderMappingFiber (x 0) Y ⟶ cylinderMappingFiber (x' 0) Y'}
    (_ : AreHomotopic (mappingFiberMap F (hx 0) hY) U)
    {o : (cylinderMappingFiber (x 0) Y) _⦋0⦌} (ho : IsNullMap o)
    {o' : (cylinderMappingFiber (x' 0) Y') _⦋0⦌} (ho' : IsNullMap o') (hUo : U.app _ o = o')
    {e : SSet.Edge (x (n + 1)) Y} {e' : SSet.Edge (x' (n + 1)) Y'}
    (_ : e'.edge = F.app _ e.edge),
    map U o' hUo (homotopyGroupEquiv hC n hq ho (SSet.HomotopyCategory.homMk e)) =
      homotopyGroupEquiv hD n hq' ho' (SSet.HomotopyCategory.homMk e') := by
  induction n with
  | zero =>
    intro x q hq x' q' hq' hx hqq U hU o ho o' ho' hUo e e' he
    apply bijective_loopHom.1
    subst hUo
    obtain ⟨γ, h⟩ := IsLoopOf.exists_right (hq 0) ho e
    have h' := h.map hC hD F hF (hq' 0) (hqq 0) (hx 0) (hx 1) hY hU rfl ho' he
      (γ' := γ.map U) rfl
    refine (loopHom_map U _).trans (((congrArg _ ((loopHom_fundamentalGroupEquiv _ _ _).trans
      h)).trans ?_).trans ((loopHom_fundamentalGroupEquiv _ _ _).trans h').symm)
    rfl
  | succ n ih =>
    intro x q hq x' q' hq' hx hqq U hU o ho o' ho' hUo e e' he
    obtain ⟨p, hp, φ, hφ, h, w⟩ := exists_homotopyGroupEquiv_succ (Y := Y) hC n hq ho
    obtain ⟨p', hp', φ', hφ', h', w'⟩ := exists_homotopyGroupEquiv_succ (Y := Y') hD n hq' ho'
    obtain ⟨d⟩ := (hp.map F hF (hx 1) hY).nonempty_edge hp'
    obtain ⟨V, hVp, hV⟩ := exists_areHomotopic_app_eq _ p d
    have h₁ := ih (fun i => hq (i + 1)) (fun i => hq' (i + 1)) (fun i => hx (i + 1))
      (fun i => hqq (i + 1)) hV hp hp' hVp he
    have h₂ := h.map hD F hF (hq' 0) (hqq 0) (hx 0) (hx 1) hY hU hUo ho'
    have h₃ := h'.comp_left V
    rw [Category.id_comp] at h₂
    rw [Category.comp_id] at h₃
    rw [w, w', ← h₁]
    exact map_deloopEquiv hφ hφ' hUo hVp (h₂.areHomotopic_right (h₃.of_areHomotopic_left hV.symm)) _

/-- The formula for `homotopyGroupEquiv` in degree at least two holds for all choices. -/
private theorem homotopyGroupEquiv_succ (hC : IsStable C) (n : ℕ) {x : ℕ → C _⦋0⦌}
    {q : ℕ → ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hq : ∀ i, IsSuspensionSquare (x i) (x (i + 1)) (q i))
    {o : (cylinderMappingFiber (x 0) Y) _⦋0⦌} (ho : IsNullMap o)
    {p : (cylinderMappingFiber (x 1) Y) _⦋0⦌} (hp : IsNullMap p)
    {φ : cylinderMappingFiber (x 1) Y ⟶ cylinderMappingFiber o o}
    (hφ : SSet.categoricalEquivalences φ) (h : IsLoopFamily hC (hq 0) ho (𝟙 _) φ)
    (e : SSet.Edge (x (n + 2)) Y) :
    homotopyGroupEquiv hC (n + 1) hq ho (SSet.HomotopyCategory.homMk e) = deloopEquiv φ hφ p n
      (homotopyGroupEquiv hC n (x := fun i => x (i + 1)) (fun i => hq (i + 1)) hp
        (SSet.HomotopyCategory.homMk e)) := by
  obtain ⟨p', hp', φ', hφ', h', w⟩ := exists_homotopyGroupEquiv_succ hC n hq ho
  obtain ⟨d⟩ := hp'.nonempty_edge hp
  obtain ⟨V, hVp, hV⟩ := exists_areHomotopic_app_eq (𝟙 _) p' d
  have h₁ := map_homotopyGroupEquiv hC hC (𝟙 C) (fun _ hz => hz) (Y := Y) rfl n
    (x := fun i => x (i + 1)) (fun i => hq (i + 1)) (fun i => hq (i + 1)) (fun _ => rfl)
    (fun i => by rw [(ihom _).map_id]; rfl) (U := V)
    (by rw [mappingFiberMap_id]; exact hV) hp' hp hVp (e := e) (e' := e) rfl
  have h₂ := h.comp_left V
  rw [Category.comp_id] at h₂
  rw [w, ← h₁, ← map_deloopEquiv hφ' hφ (U := 𝟙 _) rfl hVp ?_, SimplicialHomotopyGroup.map_id]
  rw [mappingFiberMap_id, Category.comp_id]
  exact h'.areHomotopic_right (h₂.of_areHomotopic_left hV.symm)

/-- The sequence with first term `a` followed by `x`. -/
private def cons {α : Type*} (a : α) (x : ℕ → α) (n : ℕ) : α :=
  match n with
  | 0 => a
  | n + 1 => x n

private theorem exists_edge_homMk_eq {x y : C _⦋0⦌}
    (f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    ∃ e : SSet.Edge x y, SSet.HomotopyCategory.homMk e = f :=
  exists_edge_of_homotopyCategory_hom f

/-- Let `a` be an element of a homotopy group of the mapping space from `x 0` to `Y` in a stable
quasicategory `C`, based at any arrow `o`. There is an arrow `e` with the following property. Let
`F` be a functor to a stable quasicategory that preserves suspension squares and sends `o` to a null
map. Then the image of `a` under `F` corresponds to the class of the image of `e`. -/
theorem exists_edge_map_eq_homotopyGroupEquiv (hC : IsStable C) (n : ℕ) {x : ℕ → C _⦋0⦌}
    {q : ℕ → ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hq : ∀ i, IsSuspensionSquare (x i) (x (i + 1)) (q i))
    {o : (cylinderMappingFiber (x 0) Y) _⦋0⦌}
    (a : SimplicialHomotopyGroup (cylinderMappingFiber (x 0) Y) (n + 1) o) :
    ∃ e : SSet.Edge (x (n + 1)) Y, ∀ {D : SSet.{u}} [D.Quasicategory] (hD : IsStable D) (F : C ⟶ D)
      (_ : ∀ z, IsZero C z → IsZero D (F.app (op ⦋0⦌) z))
      (_ : ∀ {X S s}, IsSuspensionSquare X S s → IsSuspensionSquare (F.app _ X) (F.app _ S)
        (((ihom _).map F).app _ s)) {Y' : D _⦋0⦌} (hY : F.app _ Y = Y')
      {x' : ℕ → D _⦋0⦌} {q' : ℕ → ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D) _⦋0⦌}
      (hq' : ∀ i, IsSuspensionSquare (x' i) (x' (i + 1)) (q' i))
      (hx : ∀ i, F.app _ (x i) = x' i) (_ : ∀ i, ((ihom _).map F).app _ (q i) = q' i)
      {o' : (cylinderMappingFiber (x' 0) Y') _⦋0⦌}
      (hoo' : (mappingFiberMap F (hx 0) hY).app _ o = o') (ho' : IsNullMap o')
      {e' : SSet.Edge (x' (n + 1)) Y'} (_ : e'.edge = F.app _ e.edge),
      map (mappingFiberMap F (hx 0) hY) o' hoo' a =
        homotopyGroupEquiv hD n hq' ho' (SSet.HomotopyCategory.homMk e') := by
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  let x₀ : ℕ → C _⦋0⦌ := cons ((loopFunctor τ).app _ (x 0)) x
  let q₀ : ℕ → ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌ := cons (τ.app _ (x 0)) q
  have hq₀ (i : ℕ) : IsSuspensionSquare (x₀ i) (x₀ (i + 1)) (q₀ i) := by
    cases i with
    | zero => exact hC.isSuspensionSquare_iff_isLoopSquare.2 (hτ.isLoopSquare (x 0))
    | succ i => exact hq i
  obtain ⟨p, hp⟩ := exists_isNullMap hC (x₀ 0) Y
  obtain ⟨φ, -, hφ, h⟩ := exists_suspensionLoopMap hC (hq₀ 0) hp
    (exists_isNullMap hC (x 0) Y).choose_spec
  let b : SimplicialHomotopyGroup (cylinderMappingFiber (x₀ 0) Y) (n + 2) p :=
    deloopEquiv (E := cylinderMappingFiber (x 0) Y) φ hφ o n a
  obtain ⟨e, he⟩ := exists_edge_homMk_eq (x := x (n + 1)) (y := Y)
    ((homotopyGroupEquiv hC (n + 1) hq₀ hp).symm b)
  refine ⟨e, fun {D} _ hD F hF hFs Y' hY x' q' hq' hx hqq o' hoo' ho' e' hee' => ?_⟩
  let x₁ : ℕ → D _⦋0⦌ := cons (F.app _ (x₀ 0)) x'
  let q₁ : ℕ → ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D) _⦋0⦌ :=
    cons (((ihom _).map F).app _ (q₀ 0)) q'
  have hx₁ (i : ℕ) : F.app _ (x₀ i) = x₁ i := by
    cases i with
    | zero => rfl
    | succ i => exact hx i
  have hq₁ (i : ℕ) : IsSuspensionSquare (x₁ i) (x₁ (i + 1)) (q₁ i) := by
    cases i with
    | zero => exact (congrArg (fun S => IsSuspensionSquare _ S _) (hx 0)).mp (hFs (hq₀ 0))
    | succ i => exact hq' i
  have hqq₁ (i : ℕ) : ((ihom _).map F).app _ (q₀ i) = q₁ i := by
    cases i with
    | zero => rfl
    | succ i => exact hqq i
  have hp' := hp.map F hF (hx₁ 0) hY
  obtain ⟨φ', -, hφ', h'⟩ := exists_suspensionLoopMap hD (hq₁ 0) hp' ho'
  have h₂ := h.map hD F hF (hq₁ 0) (hqq₁ 0) (hx₁ 0) (hx 0) hY (.refl _) rfl hp'
  have h₃ := h'.comp_left (mappingFiberMap F (hx 0) hY)
  rw [Category.id_comp] at h₂
  rw [Category.comp_id] at h₃
  have key := map_homotopyGroupEquiv hC hD F hF hY (n + 1) hq₀ hq₁ hx₁ hqq₁ (.refl _) hp hp' rfl
    (e := e) (e' := e') hee'
  have he' : homotopyGroupEquiv hC (n + 1) hq₀ hp (SSet.HomotopyCategory.homMk e) = b :=
    (congrArg _ he).trans (Equiv.apply_symm_apply _ _)
  apply (deloopEquiv (E := cylinderMappingFiber (x' 0) Y') φ' hφ' o' n).injective
  refine (map_deloopEquiv hφ hφ' rfl hoo' (h₂.areHomotopic_right h₃) a).symm.trans ?_
  exact ((congrArg (map _ _ rfl) he').symm.trans key).trans
    (homotopyGroupEquiv_succ hD n hq₁ hp' ho' hφ' h' e')

end HigherAlgebra.Stable
