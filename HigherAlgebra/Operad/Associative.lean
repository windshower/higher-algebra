module

public import HigherAlgebra.Operad.DirectSum
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import HigherAlgebra.Operad.NerveCriterion
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct

/-!
# The associative ∞-operad

The associative operad has one color, and its operations with a given finite set of inputs are the
linear orderings of this set. We describe its category of operators `AssociativeOperators`. The
objects are finite pointed sets. A morphism is a map `α` of pointed sets with a linear ordering of
each fiber of `α` over an ordinary element. The orderings are given by one relation `le` on the
ordinary elements of the source (`FinitePointed.IsFiberwiseOrder α le`). Composition uses the
lexicographic ordering.

The nerve of the projection to finite pointed sets is an ∞-operad (`isInfinityOperad_associative`).
Each fiber of an inert morphism has one element, so an inert morphism has exactly one lift for a
given target, and this lift is strongly coCartesian. An ordering of the fibers of `f` is the same as
an ordering of the fiber of `f ≫ ρ N i` for each `i`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory SSet
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace FinitePointed

variable {L M N : FinitePointed.{u}}

/-- The relation `le` consists of a linear ordering of each fiber of `α` over an ordinary element:
related elements have the same ordinary image, and `le` is a linear ordering of each fiber. -/
def IsFiberwiseOrder (α : M ⟶ N)
    (le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop) : Prop :=
  (∀ a b, le a b → ∃ j, α.toFun (some a) = some j ∧ α.toFun (some b) = some j) ∧
  (∀ a j, α.toFun (some a) = some j → le a a) ∧ (∀ a b c, le a b → le b c → le a c) ∧
  (∀ a b, le a b → le b a → a = b) ∧
  ∀ a b j, α.toFun (some a) = some j → α.toFun (some b) = some j → le a b ∨ le b a

/-- The equality of elements of an identity morphism is a fiberwise ordering. -/
theorem isFiberwiseOrder_id (M : FinitePointed.{u}) :
    IsFiberwiseOrder (𝟙 M) fun a b ↦ a = b :=
  ⟨fun a _ h ↦ ⟨a, rfl, h ▸ rfl⟩, fun _ _ _ ↦ rfl, fun _ _ _ h h' ↦ h.trans h', fun _ _ h _ ↦ h,
    fun _ _ _ ha hb ↦ .inl (Option.some.inj (ha.trans hb.symm))⟩

/-- An element with ordinary image is ordinary. -/
private theorem exists_eq_some (f : M ⟶ N) {x : Option (ULift.{u} (Fin M.arity))}
    {i : ULift.{u} (Fin N.arity)} (h : f.toFun x = some i) : ∃ j, x = some j := by
  cases x with
  | none => exact absurd (h.symm.trans f.map_point) (Option.some_ne_none i)
  | some j => exact ⟨j, rfl⟩

/-- The lexicographic ordering of the fibers of a composite. -/
theorem IsFiberwiseOrder.comp {α : L ⟶ M} {β : M ⟶ N}
    {le : ULift.{u} (Fin L.arity) → ULift.{u} (Fin L.arity) → Prop}
    {le' : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop}
    (h : IsFiberwiseOrder α le) (h' : IsFiberwiseOrder β le') :
    IsFiberwiseOrder (α ≫ β) fun a b ↦ ∃ i j, α.toFun (some a) = some i ∧
      α.toFun (some b) = some j ∧ le' i j ∧ (i = j → le a b) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  obtain ⟨h₁', h₂', h₃', h₄', h₅'⟩ := h'
  have lift (a k) (h : β.toFun (α.toFun (some a)) = some k) :
      ∃ i, α.toFun (some a) = some i ∧ β.toFun (some i) = some k := by
    obtain ⟨i, hi⟩ := exists_eq_some β h
    exact ⟨i, hi, hi ▸ h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro a b ⟨i, j, hi, hj, h, -⟩
    obtain ⟨k, hk, hk'⟩ := h₁' i j h
    exact ⟨k, (congrArg β.toFun hi).trans hk, (congrArg β.toFun hj).trans hk'⟩
  · intro a k h
    obtain ⟨i, hi, hk⟩ := lift a k h
    exact ⟨i, i, hi, hi, h₂' i k hk, fun _ ↦ h₂ a i hi⟩
  · rintro a b c ⟨i, j, hi, hj, h, h'⟩ ⟨j', l, hj', hl, k, k'⟩
    obtain rfl := Option.some.inj (hj.symm.trans hj')
    refine ⟨i, l, hi, hl, h₃' i j l h k, fun e ↦ ?_⟩
    subst e
    obtain rfl := h₄' _ _ h k
    exact h₃ a b c (h' rfl) (k' rfl)
  · rintro a b ⟨i, j, hi, hj, h, h'⟩ ⟨j', i', hj', hi', k, k'⟩
    obtain rfl := Option.some.inj (hj.symm.trans hj')
    obtain rfl := Option.some.inj (hi.symm.trans hi')
    obtain rfl := h₄' _ _ h k
    exact h₄ a b (h' rfl) (k' rfl)
  · intro a b k ha hb
    obtain ⟨i, hi, hk⟩ := lift a k ha
    obtain ⟨j, hj, hk'⟩ := lift b k hb
    by_cases e : i = j
    · subst e
      exact (h₅ a b i hi hj).imp (fun h ↦ ⟨i, i, hi, hj, h₂' i k hk, fun _ ↦ h⟩)
        fun h ↦ ⟨i, i, hj, hi, h₂' i k hk, fun _ ↦ h⟩
    · exact (h₅' i j k hk hk').imp (fun h ↦ ⟨i, j, hi, hj, h, fun h' ↦ (e h').elim⟩)
        fun h ↦ ⟨j, i, hj, hi, h, fun h' ↦ (e h'.symm).elim⟩

/-- An inert morphism is injective on the elements with ordinary image. -/
private theorem IsInert.eq_of_toFun_eq {f : M ⟶ N} (hf : IsInert f) {a b i}
    (ha : f.toFun (some a) = some i) (hb : f.toFun (some b) = some i) : a = b :=
  Option.some.inj ((hf i).unique ha hb)

private theorem IsInert.exists_toFun_eq {f : M ⟶ N} (hf : IsInert f) (i) :
    ∃ a, f.toFun (some a) = some i := by
  obtain ⟨x, hx, -⟩ := hf i
  obtain ⟨a, rfl⟩ := exists_eq_some f hx
  exact ⟨a, hx⟩

/-- The fiberwise ordering of an inert morphism is equality. -/
theorem IsFiberwiseOrder.iff_of_isInert {f : M ⟶ N}
    {le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop} (h : IsFiberwiseOrder f le)
    (hf : IsInert f) {a b i} (ha : f.toFun (some a) = some i) : le a b ↔ a = b := by
  refine ⟨fun hab ↦ ?_, fun hab ↦ hab ▸ h.2.1 a i ha⟩
  obtain ⟨j, h₁, h₂⟩ := h.1 a b hab
  exact hf.eq_of_toFun_eq h₁ h₂

/-- An inert morphism has a fiberwise ordering. -/
theorem IsInert.isFiberwiseOrder {f : M ⟶ N} (hf : IsInert f) :
    IsFiberwiseOrder f fun a b ↦ a = b ∧ ∃ i, f.toFun (some a) = some i :=
  ⟨fun _ _ ⟨h, i, hi⟩ ↦ ⟨i, hi, h ▸ hi⟩, fun _ i hi ↦ ⟨rfl, i, hi⟩,
    fun _ _ _ h h' ↦ ⟨h.1.trans h'.1, h.2⟩, fun _ _ h _ ↦ h.1,
    fun _ _ i ha hb ↦ .inl ⟨hf.eq_of_toFun_eq ha hb, i, ha⟩⟩

end FinitePointed

open FinitePointed

/-! ### The category of operators -/

/-- The objects of the category of operators of the associative operad: finite pointed sets with a
color for each ordinary element. There is only one color. -/
def AssociativeOperators : Type u :=
  Σ S : FinitePointed.{u}, ULift.{u} (Fin S.arity) → PUnit.{u + 1}

namespace AssociativeOperators

/-- A morphism is a map of finite pointed sets with an ordering of its fibers. -/
abbrev Hom (A B : AssociativeOperators.{u}) : Type u :=
  {f : (A.1 ⟶ B.1) × (ULift.{u} (Fin A.1.arity) → ULift.{u} (Fin A.1.arity) → Prop) //
    IsFiberwiseOrder f.1 f.2}

private theorem hom_ext {A B : AssociativeOperators.{u}} {f g : Hom A B} (h : f.1.1 = g.1.1)
    (h' : ∀ a b, f.1.2 a b ↔ g.1.2 a b) : f = g :=
  Subtype.ext (Prod.ext h (funext fun a ↦ funext fun b ↦ propext (h' a b)))

/-- The composite with the lexicographic ordering. -/
abbrev comp {A B C : AssociativeOperators.{u}} (f : Hom A B) (g : Hom B C) : Hom A C :=
  ⟨(f.1.1 ≫ g.1.1, fun a b ↦ ∃ i j, f.1.1.toFun (some a) = some i ∧
    f.1.1.toFun (some b) = some j ∧ g.1.2 i j ∧ (i = j → f.1.2 a b)), f.2.comp g.2⟩

/-- The identity with the only ordering of its fibers. -/
abbrev id (A : AssociativeOperators.{u}) : Hom A A :=
  ⟨(𝟙 A.1, fun a b ↦ a = b), isFiberwiseOrder_id A.1⟩

private theorem id_comp {A B : AssociativeOperators.{u}} (f : Hom A B) : comp (id A) f = f :=
  hom_ext rfl fun a b ↦
    ⟨fun ⟨_, _, hi, hj, h, _⟩ ↦ Option.some.inj hi ▸ Option.some.inj hj ▸ h,
      fun h ↦ ⟨a, b, rfl, rfl, h, fun e ↦ e⟩⟩

private theorem comp_id {A B : AssociativeOperators.{u}} (f : Hom A B) : comp f (id B) = f :=
  hom_ext rfl fun a b ↦ ⟨fun ⟨_, _, _, _, h, h'⟩ ↦ h' h, fun h ↦ by
    obtain ⟨j, ha, hb⟩ := f.2.1 a b h
    exact ⟨j, j, ha, hb, rfl, fun _ ↦ h⟩⟩

private theorem comp_assoc {A B C D : AssociativeOperators.{u}} (f : Hom A B) (g : Hom B C)
    (h : Hom C D) : comp (comp f g) h = comp f (comp g h) := by
  refine hom_ext rfl fun a b ↦ ⟨?_, ?_⟩
  · rintro ⟨k, l, hk, hl, hh, h'⟩
    obtain ⟨i, hi⟩ := exists_eq_some g.1.1 (x := f.1.1.toFun (some a)) hk
    obtain ⟨j, hj⟩ := exists_eq_some g.1.1 (x := f.1.1.toFun (some b)) hl
    have key (e : k = l) : g.1.2 i j ∧ (i = j → f.1.2 a b) := by
      obtain ⟨i', j', hi', hj', H⟩ := h' e
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      obtain rfl := Option.some.inj (hj.symm.trans hj')
      exact H
    refine ⟨i, j, hi, hj, ⟨k, l, (congrArg g.1.1.toFun hi).symm.trans hk,
      (congrArg g.1.1.toFun hj).symm.trans hl, hh, fun e ↦ (key e).1⟩, fun e ↦ ?_⟩
    subst e
    exact (key (Option.some.inj (hk.symm.trans
      ((congrArg g.1.1.toFun (hi.trans hj.symm)).trans hl)))).2 rfl
  · rintro ⟨i, j, hi, hj, ⟨k, l, hk, hl, hh, h'⟩, h''⟩
    exact ⟨k, l, (congrArg g.1.1.toFun hi).trans hk, (congrArg g.1.1.toFun hj).trans hl, hh,
      fun e ↦ ⟨i, j, hi, hj, h' e, h''⟩⟩

/-- The category of operators of the associative operad. -/
instance : SmallCategory AssociativeOperators.{u} where
  Hom := Hom
  id := id
  comp := comp
  id_comp := by exact id_comp
  comp_id := by exact comp_id
  assoc := by exact comp_assoc

/-- The projection to finite pointed sets. -/
def projection : AssociativeOperators.{u} ⥤ FinitePointed.{u} where
  obj A := A.1
  map f := f.1.1

/-- The object with underlying finite pointed set `S`. -/
abbrev of (S : FinitePointed.{u}) : AssociativeOperators.{u} := ⟨S, fun _ ↦ ⟨⟩⟩

private theorem eq_of {A : AssociativeOperators.{u}} {S : FinitePointed.{u}} (h : A.1 = S) :
    A = of S := by
  obtain ⟨_, _⟩ := A
  subst h
  rfl

private theorem isHomLift_iff {A B : AssociativeOperators.{u}} {f : A.1 ⟶ B.1} (φ : A ⟶ B) :
    projection.IsHomLift f φ ↔ φ.1.1 = f :=
  ⟨fun h ↦ (@IsHomLift.eq_of_isHomLift _ _ _ _ projection A B f φ h).symm,
    fun h ↦ h ▸ IsHomLift.map (p := projection) φ⟩

/-- Every morphism over an inert morphism is strongly coCartesian. -/
theorem isStronglyCocartesian_of_isInert {A B : AssociativeOperators.{u}} (φ : A ⟶ B)
    (hφ : IsInert (projection.map φ)) :
    projection.IsStronglyCocartesian (projection.map φ) φ where
  universal_property' {C} g ψ hψ := by
    have hψ : ψ.1.1 = φ.1.1 ≫ g := (isHomLift_iff ψ).1 hψ
    replace hφ : IsInert φ.1.1 := hφ
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ψ.2
    rw [hψ] at h₁ h₂ h₅
    -- `s i` is the unique element of the source over `i`.
    choose s hs using hφ.exists_toFun_eq
    have hs' {a i} (ha : φ.1.1.toFun (some a) = some i) : a = s i := hφ.eq_of_toFun_eq ha (hs i)
    have hg (i) : (φ.1.1 ≫ g).toFun (some (s i)) = g.toFun (some i) := congrArg g.toFun (hs i)
    have hsi {i j} (h : s i = s j) : i = j :=
      Option.some.inj ((hs i).symm.trans ((congrArg (fun t ↦ φ.1.1.toFun (some t)) h).trans (hs j)))
    let χ : B ⟶ C := ⟨(g, fun i j ↦ ψ.1.2 (s i) (s j)), fun i j hij ↦ by
        obtain ⟨k, hi, hj⟩ := h₁ _ _ hij
        exact ⟨k, (hg i).symm.trans hi, (hg j).symm.trans hj⟩,
      fun i j hi ↦ h₂ _ j ((hg i).trans hi), fun _ _ _ ↦ h₃ _ _ _, fun i j h h' ↦ hsi (h₄ _ _ h h'),
      fun i j k hi hj ↦ h₅ _ _ k ((hg i).trans hi) ((hg j).trans hj)⟩
    refine ⟨χ, ⟨(isHomLift_iff χ).2 rfl, hom_ext hψ.symm fun a b ↦ ⟨?_, fun hab ↦ ?_⟩⟩,
      fun χ' ⟨h, h'⟩ ↦ hom_ext ((isHomLift_iff χ').1 h) fun i j ↦ ?_⟩
    · rintro ⟨i, j, hi, hj, hij, -⟩
      rw [hs' hi, hs' hj]
      exact hij
    · obtain ⟨k, ha, hb⟩ := h₁ _ _ hab
      obtain ⟨i, hi⟩ := exists_eq_some g (x := φ.1.1.toFun (some a)) ha
      obtain ⟨j, hj⟩ := exists_eq_some g (x := φ.1.1.toFun (some b)) hb
      refine ⟨i, j, hi, hj, ?_, ?_⟩
      · change ψ.1.2 (s i) (s j)
        rwa [← hs' hi, ← hs' hj]
      · rintro rfl
        exact (φ.2.iff_of_isInert hφ hi).2 (hφ.eq_of_toFun_eq hi hj)
    · change χ'.1.2 i j ↔ ψ.1.2 (s i) (s j)
      rw [← h']
      refine ⟨fun hij ↦ ⟨i, j, hs i, hs j, hij, ?_⟩, ?_⟩
      · rintro rfl
        exact φ.2.2.1 _ _ (hs _)
      · rintro ⟨i', j', hi, hj, hij, -⟩
        obtain rfl := Option.some.inj ((hs i).symm.trans hi)
        obtain rfl := Option.some.inj ((hs j).symm.trans hj)
        exact hij

/-- The lift of an inert morphism. -/
def ofInert {M N : FinitePointed.{u}} (f : M ⟶ N) (hf : IsInert f) : of M ⟶ of N :=
  ⟨(f, _), hf.isFiberwiseOrder⟩

private theorem ρ_self {N : FinitePointed.{u}} (i : ULift.{u} (Fin N.arity)) (j) :
    (ρ N i).toFun (some i) = some j := (comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).2 rfl

/-- A family of orderings of the fibers of the morphisms `f ≫ ρ N i` is given by exactly one
ordering of the fibers of `f`. -/
private theorem existsUnique_comp_ofInert {A : AssociativeOperators.{u}} {N : FinitePointed.{u}}
    (f : A.1 ⟶ N) (g : ULift.{u} (Fin N.arity) → (A ⟶ of (FinitePointed.obj 1)))
    (hg : ∀ i, (g i).1.1 = f ≫ ρ N i) :
    ∃! h : A ⟶ of N, projection.IsHomLift f h ∧
      ∀ i, h ≫ ofInert (ρ N i) (isInert_ρ N i) = g i := by
  have hg' (i a j) : (g i).1.1.toFun (some a) = some j ↔ f.toFun (some a) = some i := by
    rw [hg]
    exact comp_ρ_toFun_eq_some_iff f i j _
  -- Related elements for `g i` have image `i`.
  have rel {i a b} (h : (g i).1.2 a b) : f.toFun (some a) = some i ∧ f.toFun (some b) = some i := by
    obtain ⟨j, ha, hb⟩ := (g i).2.1 a b h
    exact ⟨(hg' i a j).1 ha, (hg' i b j).1 hb⟩
  have uniq {i j a} (h : f.toFun (some a) = some i) (h' : f.toFun (some a) = some j) : i = j :=
    Option.some.inj (h.symm.trans h')
  let h : A ⟶ of N := ⟨(f, fun a b ↦ ∃ i, (g i).1.2 a b), fun a b ⟨i, hi⟩ ↦ ⟨i, rel hi⟩,
    fun a i ha ↦ ⟨i, (g i).2.2.1 a ⟨0⟩ ((hg' i a _).2 ha)⟩,
    fun a b c ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
      obtain rfl := uniq (rel hi).2 (rel hj).1
      exact ⟨i, (g i).2.2.2.1 _ _ _ hi hj⟩,
    fun a b ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
      obtain rfl := uniq (rel hi).2 (rel hj).1
      exact (g i).2.2.2.2.1 _ _ hi hj,
    fun a b i ha hb ↦ ((g i).2.2.2.2.2 a b ⟨0⟩ ((hg' i a _).2 ha) ((hg' i b _).2 hb)).imp
      (⟨i, ·⟩) (⟨i, ·⟩)⟩
  refine ⟨h, ⟨(isHomLift_iff h).2 rfl, fun i ↦ hom_ext (hg i).symm fun a b ↦ ⟨?_, fun hab ↦ ?_⟩⟩,
    fun h' ⟨h₁, h₂⟩ ↦ hom_ext ((isHomLift_iff h').1 h₁) fun a b ↦ ?_⟩
  · rintro ⟨i', j', hi, -, ⟨rfl, l, hl⟩, hh⟩
    obtain ⟨j, hj⟩ := hh rfl
    obtain rfl := uniq (rel hj).1 hi
    obtain rfl : j = i := Option.some.inj ((comp_ρ_toFun_eq_some_iff (𝟙 N) i l _).1 hl)
    exact hj
  · exact ⟨i, i, (rel hab).1, (rel hab).2, ⟨rfl, ⟨0⟩, ρ_self i _⟩, fun _ ↦ ⟨i, hab⟩⟩
  · have h₁ : h'.1.1 = f := (isHomLift_iff h').1 h₁
    change h'.1.2 a b ↔ ∃ i, (g i).1.2 a b
    refine ⟨fun hab ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · obtain ⟨i, ha, hb⟩ := h'.2.1 a b hab
      refine ⟨i, ?_⟩
      rw [← h₂]
      exact ⟨i, i, ha, hb, ⟨rfl, ⟨0⟩, ρ_self i _⟩, fun _ ↦ hab⟩
    · rw [← h₂] at hi
      obtain ⟨_, _, -, -, hij, hh⟩ := hi
      exact hh hij.1

end AssociativeOperators

open AssociativeOperators

/-- The associative ∞-operad: the nerve of the category of operators of the associative operad is an
∞-operad. -/
theorem Operad.isInfinityOperad_associative :
    IsInfinityOperad (nerveMap.{u, u} AssociativeOperators.projection) := by
  refine isInfinityOperad_nerveMap _ (fun A N f hf ↦ ?_) (fun B ↦ ?_) (fun N z hz ↦ ?_)
  · obtain ⟨M, _⟩ := A
    exact ⟨of N, ofInert f hf, isStronglyCocartesian_of_isInert (ofInert f hf) hf⟩
  · obtain ⟨M, _⟩ := B
    exact ⟨fun _ ↦ of (FinitePointed.obj 1), fun i ↦ ofInert (ρ M i) (isInert_ρ M i),
      fun i ↦ isStronglyCocartesian_of_isInert (ofInert (ρ M i) _) (isInert_ρ M i),
      fun A f g hg ↦ existsUnique_comp_ofInert f g fun i ↦ (isHomLift_iff (g i)).1 (hg i)⟩
  · obtain rfl : z = fun _ ↦ of (FinitePointed.obj 1) := funext fun i ↦ eq_of (hz i)
    exact ⟨of N, fun i ↦ ofInert (ρ N i) (isInert_ρ N i), rfl,
      fun i ↦ isStronglyCocartesian_of_isInert (ofInert (ρ N i) _) (isInert_ρ N i)⟩

/-- In the associative ∞-operad, the object with underlying finite pointed set `N` is a direct sum
of objects over `⟨1⟩` along all morphisms over the morphisms `ρ N i`. -/
theorem Operad.isDirectSum_associative {N : FinitePointed.{u}}
    (g : ∀ _ : ULift.{u} (Fin N.arity), of N ⟶ of (FinitePointed.obj 1))
    (hg : ∀ i, projection.map (g i) = ρ N i) :
    IsDirectSum (nerveMap.{u, u} projection)
      (fun _ ↦ ComposableArrows.mk₀ (of (FinitePointed.obj 1))) (ComposableArrows.mk₀ (of N))
      fun i ↦ nerve.edgeMk (g i) := by
  refine ⟨nerveMap_app_mk₀ projection (of N), fun i ↦ ?_⟩
  have hi : IsInert (projection.map (g i)) := (hg i).symm ▸ isInert_ρ N i
  rw [← hg i]
  exact isCocartesianLift_nerveMap (h := isStronglyCocartesian_of_isInert (g i) hi) (g i) _

end HigherAlgebra
