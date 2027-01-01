module

public import HigherToposTheory.Chapter3.MarkedLimits
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Simplicial and marked pushforward along a morphism

For a morphism `π : K ⟶ C` in `SSet` (respectively `MarkedSSet`), we construct the right adjoint
`ssetPushforward π : Over K ⥤ Over C` (respectively `markedPushforward π : Over K ⥤ Over C`) to
base change `Over.pullback π`.

In the marked case, a simplex of `markedPushforward π X` over `c : Δ[n] ⟶ C` is a section of
`X ⟶ K` over `Δ[n] ×_C K` whose restriction to each vertex fiber `K_{c(i)}` preserves marked
edges; an edge over `e : Δ[1] ⟶ C` is marked iff `e` is marked in `C` and the section sends every
marked edge of `Δ[1] ×_C K` to a marked edge of `X`.
-/

@[expose] public section

open CategoryTheory Limits HigherToposTheory SSet Opposite
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen

noncomputable section

/-! ### Basic simplicial helpers -/

theorem sset_map_comp_apply {X : SSet.{u}} {m₁ m₂ m₃ : SimplexCategoryᵒᵖ}
    (f : m₁ ⟶ m₂) (g : m₂ ⟶ m₃) (x : X.obj m₁) :
    X.map (f ≫ g) x = X.map g (X.map f x) :=
  ConcreteCategory.congr_hom (X.map_comp f g) x

theorem sset_map_id_apply {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    X.map (𝟙 m) x = x :=
  ConcreteCategory.congr_hom (X.map_id m) x

theorem sset_nat_apply {X Y : SSet.{u}} (φ : X ⟶ Y) {m₁ m₂ : SimplexCategoryᵒᵖ}
    (f : m₁ ⟶ m₂) (x : X.obj m₁) :
    φ.app m₂ (X.map f x) = Y.map f (φ.app m₁ x) :=
  ConcreteCategory.congr_hom (φ.naturality f) x

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every endomorphism of `Δ[1]` is either the identity or a constant map. -/
theorem endomorphism_stdSimplex_one (u : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    u = 𝟙 _ ∨ ∃ v : (Δ[1] : SSet.{u}) _⦋0⦌, u = SSet.const v := by
  let f : ⦋1⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv u)
  have h01 : f.toOrderHom 0 ≤ f.toOrderHom 1 := f.toOrderHom.monotone (by decide)
  rcases fin_two_cases (f.toOrderHom 0) with h0 | h0 <;>
  rcases fin_two_cases (f.toOrderHom 1) with h1 | h1
  · right
    refine ⟨stdSimplex.obj₀Equiv.symm 0, SSet.yonedaEquiv.injective ?_⟩
    apply stdSimplex.ext; intro k; fin_cases k
    · exact h0
    · exact h1
  · left
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k
    · exact h0
    · exact h1
  · rw [h0, h1] at h01; exact absurd h01 (by decide)
  · right
    refine ⟨stdSimplex.obj₀Equiv.symm 1, SSet.yonedaEquiv.injective ?_⟩
    apply stdSimplex.ext; intro k; fin_cases k
    · exact h0
    · exact h1

/-! ### Simplicial pushforward along a map -/

section SSetPushforward

variable {K C : SSet.{u}}

/-- An `n`-simplex of the simplicial pushforward `π_* X` along `π : K ⟶ C` for `X : Over K`:
a simplex `base` of `C` together with a compatible family of lifts to `X.left` for all
simplices of `K` lying over faces/degeneracies of `base`. -/
structure SSetPushforwardSimplex (π : K ⟶ C) (X : Over K) (n : SimplexCategory) where
  base : C.obj (Opposite.op n)
  app : ∀ (m : SimplexCategoryᵒᵖ) (α : m.unop ⟶ n) (k : K.obj m),
    C.map α.op base = π.app m k → X.left.obj m
  naturality : ∀ {m₁ m₂ : SimplexCategoryᵒᵖ} (f : m₁ ⟶ m₂) (α : m₁.unop ⟶ n)
    (k : K.obj m₁) (h : C.map α.op base = π.app m₁ k),
    X.left.map f (app m₁ α k h) =
      app m₂ (f.unop ≫ α) (K.map f k)
        (by
          rw [op_comp, sset_map_comp_apply, h]
          exact (sset_nat_apply π f k).symm)
  fac : ∀ (m : SimplexCategoryᵒᵖ) (α : m.unop ⟶ n) (k : K.obj m)
    (h : C.map α.op base = π.app m k),
    X.hom.app m (app m α k h) = k

theorem SSetPushforwardSimplex.ext {π : K ⟶ C} {X : Over K} {n : SimplexCategory}
    {s t : SSetPushforwardSimplex π X n} (hb : s.base = t.base)
    (ha : ∀ m α k (hs : C.map α.op s.base = π.app m k) (ht : C.map α.op t.base = π.app m k),
      s.app m α k hs = t.app m α k ht) : s = t := by
  cases s; cases t
  dsimp only at hb ha
  subst hb
  congr
  funext m α k h
  exact ha m α k h h

/-- Pullback along a simplex morphism `f : m ⟶ n` acts on `SSetPushforwardSimplex`. -/
def SSetPushforwardSimplex.restrict {π : K ⟶ C} {X : Over K} {m n : SimplexCategory}
    (f : m ⟶ n) (s : SSetPushforwardSimplex π X n) : SSetPushforwardSimplex π X m where
  base := C.map f.op s.base
  app l α k h := s.app l (α ≫ f) k (by rw [op_comp, sset_map_comp_apply]; exact h)
  naturality {l₁ l₂} g α k h := by
    have hnat := s.naturality g (α ≫ f) k (by rw [op_comp, sset_map_comp_apply]; exact h)
    simpa only [Category.assoc] using hnat
  fac l α k h := s.fac l (α ≫ f) k _

theorem SSetPushforwardSimplex.restrict_id {π : K ⟶ C} {X : Over K} {n : SimplexCategory}
    (s : SSetPushforwardSimplex π X n) : s.restrict (𝟙 n) = s := by
  apply SSetPushforwardSimplex.ext
  · exact sset_map_id_apply s.base
  · intro m α k hs ht
    change s.app m (α ≫ 𝟙 n) k _ = s.app m α k ht
    simp only [Category.comp_id]

theorem SSetPushforwardSimplex.restrict_comp {π : K ⟶ C} {X : Over K}
    {l m n : SimplexCategory} (f : l ⟶ m) (g : m ⟶ n) (s : SSetPushforwardSimplex π X n) :
    s.restrict (f ≫ g) = (s.restrict g).restrict f := by
  apply SSetPushforwardSimplex.ext
  · change C.map (f ≫ g).op s.base = C.map f.op (C.map g.op s.base)
    rw [op_comp, sset_map_comp_apply]
  · intro k α y hs ht
    change s.app k (α ≫ f ≫ g) y _ = s.app k ((α ≫ f) ≫ g) y _
    simp only [Category.assoc]

/-- The underlying simplicial set of `π_* X`. -/
def ssetPushforwardObj (π : K ⟶ C) (X : Over K) : SSet.{u} where
  obj m := SSetPushforwardSimplex π X m.unop
  map f := TypeCat.ofHom fun s ↦ s.restrict f.unop
  map_id m := by
    ext s
    exact SSetPushforwardSimplex.restrict_id s
  map_comp f g := by
    ext s
    exact SSetPushforwardSimplex.restrict_comp g.unop f.unop s

/-- The structure projection `π_* X ⟶ C`. -/
def ssetPushforwardProj (π : K ⟶ C) (X : Over K) : ssetPushforwardObj π X ⟶ C where
  app _ := TypeCat.ofHom fun s ↦ s.base
  naturality _ _ _ := rfl

/-- Functorial action of `ssetPushforward` on the underlying simplicial sets. -/
def ssetPushforwardMap (π : K ⟶ C) {X Y : Over K} (g : X ⟶ Y) :
    ssetPushforwardObj π X ⟶ ssetPushforwardObj π Y where
  app _ := TypeCat.ofHom fun s ↦
    { base := s.base
      app := fun l α k h ↦ g.left.app l (s.app l α k h)
      naturality := fun f α k h ↦ by
        rw [← sset_nat_apply g.left f, s.naturality]
      fac := fun l α k h ↦ by
        have hw := ConcreteCategory.congr_hom
          (congrArg (fun φ : X.left ⟶ K ↦ φ.app l) (Over.w g)) (s.app l α k h)
        exact hw.trans (s.fac l α k h) }
  naturality _ _ _ := rfl

/-- The simplicial pushforward functor `π_* : Over K ⥤ Over C`. -/
def ssetPushforward (π : K ⟶ C) : Over K ⥤ Over C where
  obj X := Over.mk (ssetPushforwardProj π X)
  map g := Over.homMk (ssetPushforwardMap π g) rfl
  map_id X := by
    apply Over.OverMorphism.ext
    ext m s
    apply SSetPushforwardSimplex.ext rfl
    intro l α k hs ht
    rfl
  map_comp f g := by
    apply Over.OverMorphism.ext
    ext m s
    apply SSetPushforwardSimplex.ext rfl
    intro l α k hs ht
    rfl

/-- Lift a compatible pair `(a, k)` at level `m` to the pullback `pullback f π`. -/
def pullbackSimplex {A : SSet.{u}} {f : A ⟶ C} {π : K ⟶ C} {m : SimplexCategoryᵒᵖ}
    (a : A.obj m) (k : K.obj m) (h : f.app m a = π.app m k) :
    (pullback f π).obj m :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm k) (by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]))

theorem pullbackSimplex_fst {A : SSet.{u}} {f : A ⟶ C} {π : K ⟶ C} {m : SimplexCategoryᵒᵖ}
    (a : A.obj m) (k : K.obj m) (h : f.app m a = π.app m k) :
    (pullback.fst f π).app m (pullbackSimplex (f := f) (π := π) a k h) = a := by
  dsimp only [pullbackSimplex]
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackSimplex_snd {A : SSet.{u}} {f : A ⟶ C} {π : K ⟶ C} {m : SimplexCategoryᵒᵖ}
    (a : A.obj m) (k : K.obj m) (h : f.app m a = π.app m k) :
    (pullback.snd f π).app m (pullbackSimplex (f := f) (π := π) a k h) = k := by
  dsimp only [pullbackSimplex]
  rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

theorem pullbackSimplex_ext {A : SSet.{u}} {f : A ⟶ C} {π : K ⟶ C} {m : SimplexCategoryᵒᵖ}
    {z₁ z₂ : (pullback f π).obj m}
    (h₁ : (pullback.fst f π).app m z₁ = (pullback.fst f π).app m z₂)
    (h₂ : (pullback.snd f π).app m z₁ = (pullback.snd f π).app m z₂) : z₁ = z₂ := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, h₁]
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, h₂]

theorem pullbackSimplex_map {A : SSet.{u}} {f : A ⟶ C} {π : K ⟶ C}
    {m₁ m₂ : SimplexCategoryᵒᵖ} (φ : m₁ ⟶ m₂) (a : A.obj m₁) (k : K.obj m₁)
    (h : f.app m₁ a = π.app m₁ k) :
    (pullback f π).map φ (pullbackSimplex (f := f) (π := π) a k h) =
      pullbackSimplex (f := f) (π := π) (A.map φ a) (K.map φ k) (by
        rw [sset_nat_apply f φ a, h, ← sset_nat_apply π φ k]) := by
  apply pullbackSimplex_ext
  · rw [pullbackSimplex_fst, sset_nat_apply (pullback.fst f π) φ, pullbackSimplex_fst]
  · rw [pullbackSimplex_snd, sset_nat_apply (pullback.snd f π) φ, pullbackSimplex_snd]

/-- The bijection `((Over.pullback π).obj A ⟶ X) ≃ (A ⟶ (ssetPushforward π).obj X)`. -/
def ssetPushforwardHomEquiv (π : K ⟶ C) (A : Over C) (X : Over K) :
    ((Over.pullback π).obj A ⟶ X) ≃ (A ⟶ (ssetPushforward π).obj X) where
  toFun g := Over.homMk
    { app m := TypeCat.ofHom fun a ↦
        { base := A.hom.app m a
          app := fun l α k h ↦
            g.left.app l (pullbackSimplex (A.left.map α.op a) k (by
              rw [sset_nat_apply A.hom α.op a]
              exact h))
          naturality := fun f α k h ↦ by
            rw [← sset_nat_apply g.left f]
            change g.left.app _ ((pullback A.hom π).map f _) = _
            rw [pullbackSimplex_map]
            congr 1
            apply pullbackSimplex_ext
            · rw [pullbackSimplex_fst, pullbackSimplex_fst, op_comp, sset_map_comp_apply]
              rfl
            · rw [pullbackSimplex_snd, pullbackSimplex_snd]
          fac := fun l α k h ↦ by
            have hw := ConcreteCategory.congr_hom
              (congrArg (fun φ : pullback A.hom π ⟶ K ↦ φ.app l) (Over.w g))
              (pullbackSimplex (A.left.map α.op a) k (by rw [sset_nat_apply A.hom α.op a]; exact h))
            exact hw.trans (pullbackSimplex_snd _ _ _) }
      naturality m₁ m₂ f := by
        ext a
        apply SSetPushforwardSimplex.ext
        · exact sset_nat_apply A.hom f a
        · intro l α k hs ht
          change g.left.app l _ = g.left.app l _
          congr 1
          apply pullbackSimplex_ext
          · rw [pullbackSimplex_fst, pullbackSimplex_fst, op_comp, sset_map_comp_apply]
            rfl
          · rw [pullbackSimplex_snd, pullbackSimplex_snd] }
    rfl
  invFun h := Over.homMk
    { app m := TypeCat.ofHom fun z ↦
        let s : SSetPushforwardSimplex π X m.unop := h.left.app m ((pullback.fst A.hom π).app m z)
        s.app m (𝟙 m.unop) ((pullback.snd A.hom π).app m z) (by
          change C.map (𝟙 m) s.base = _
          rw [sset_map_id_apply]
          have hw : s.base = A.hom.app m ((pullback.fst A.hom π).app m z) := by
            have h0 := ConcreteCategory.congr_hom
              (congrArg (fun φ : A.left ⟶ C ↦ φ.app m) (Over.w h))
              ((pullback.fst A.hom π).app m z)
            exact h0
          exact hw.trans (ConcreteCategory.congr_hom
            (congrArg (fun φ : pullback A.hom π ⟶ C ↦ φ.app m)
              (pullback.condition (f := A.hom) (g := π))) z))
      naturality m₁ m₂ f := by
        ext z
        dsimp only [types_comp_apply, TypeCat.Fun.coe_mk]
        let s₁ : SSetPushforwardSimplex π X m₁.unop :=
          h.left.app m₁ ((pullback.fst A.hom π).app m₁ z)
        have hnat_fst : (pullback.fst A.hom π).app m₂ ((pullback A.hom π).map f z) =
            A.left.map f ((pullback.fst A.hom π).app m₁ z) :=
          sset_nat_apply (pullback.fst A.hom π) f z
        have hnat_snd : (pullback.snd A.hom π).app m₂ ((pullback A.hom π).map f z) =
            K.map f ((pullback.snd A.hom π).app m₁ z) :=
          sset_nat_apply (pullback.snd A.hom π) f z
        have hnat_h : h.left.app m₂ ((pullback.fst A.hom π).app m₂ ((pullback A.hom π).map f z)) =
            s₁.restrict f.unop := by
          rw [hnat_fst]
          exact sset_nat_apply h.left f _
        change (h.left.app m₂ ((pullback.fst A.hom π).app m₂ ((pullback A.hom π).map f z))).app m₂
            (𝟙 m₂.unop) ((pullback.snd A.hom π).app m₂ ((pullback A.hom π).map f z)) _ =
          X.left.map f (s₁.app m₁ (𝟙 m₁.unop) ((pullback.snd A.hom π).app m₁ z) _)
        rw [s₁.naturality f (𝟙 m₁.unop) _ _]
        have hcmp : ∀ (s₂ : SSetPushforwardSimplex π X m₂.unop) (hs₂ : s₂ = s₁.restrict f.unop)
            (k₂ : K.obj m₂) (hk₂ : k₂ = K.map f ((pullback.snd A.hom π).app m₁ z))
            (h₁ : C.map (f.unop ≫ 𝟙 m₁.unop).op s₁.base =
              π.app m₂ (K.map f ((pullback.snd A.hom π).app m₁ z)))
            (h₂ : C.map (𝟙 m₂.unop).op s₂.base = π.app m₂ k₂),
            s₂.app m₂ (𝟙 m₂.unop) k₂ h₂ =
              s₁.app m₂ (f.unop ≫ 𝟙 m₁.unop) (K.map f ((pullback.snd A.hom π).app m₁ z)) h₁ := by
          rintro _ rfl _ rfl h₁ h₂
          change s₁.app m₂ (𝟙 m₂.unop ≫ f.unop) _ _ = s₁.app m₂ (f.unop ≫ 𝟙 m₁.unop) _ h₁
          simp only [Category.comp_id, Category.id_comp]
        exact hcmp _ hnat_h _ hnat_snd _ _ }
    (by
      ext m z
      exact SSetPushforwardSimplex.fac _ _ _ _ _)
  left_inv g := by
    apply Over.OverMorphism.ext
    ext m z
    change g.left.app m _ = g.left.app m z
    congr 1
    apply pullbackSimplex_ext
    · rw [pullbackSimplex_fst]
      exact sset_map_id_apply _
    · rw [pullbackSimplex_snd]
  right_inv h := by
    apply Over.OverMorphism.ext
    ext m a
    have hw : (h.left.app m a).base = A.hom.app m a := by
      have h0 := ConcreteCategory.congr_hom (congrArg (fun φ : A.left ⟶ C ↦ φ.app m) (Over.w h)) a
      exact h0
    apply SSetPushforwardSimplex.ext hw.symm
    intro l α k hs ht
    dsimp only [types_comp_apply, TypeCat.Fun.coe_mk]
    have hfst : (pullback.fst A.hom π).app l (pullbackSimplex (A.left.map α.op a) k
        (by rw [sset_nat_apply A.hom α.op a]; exact hs)) = A.left.map α.op a :=
      pullbackSimplex_fst _ _ _
    have hsnd : (pullback.snd A.hom π).app l (pullbackSimplex (A.left.map α.op a) k
        (by rw [sset_nat_apply A.hom α.op a]; exact hs)) = k :=
      pullbackSimplex_snd _ _ _
    have hnat : h.left.app l ((pullback.fst A.hom π).app l (pullbackSimplex (A.left.map α.op a) k
        (by rw [sset_nat_apply A.hom α.op a]; exact hs))) = (h.left.app m a).restrict α := by
      rw [hfst]
      exact sset_nat_apply h.left α.op a
    have hcmp : ∀ (s₂ : SSetPushforwardSimplex π X l.unop) (hs₂ : s₂ = (h.left.app m a).restrict α)
        (k₂ : K.obj l) (hk₂ : k₂ = k)
        (h₂ : C.map (𝟙 l.unop).op s₂.base = π.app l k₂),
        s₂.app l (𝟙 l.unop) k₂ h₂ = (h.left.app m a).app l α k ht := by
      intro s₂ hs₂ k₂ hk₂ h₂
      subst hs₂; subst hk₂
      change (h.left.app m a).app l (𝟙 l.unop ≫ α) k₂ _ = (h.left.app m a).app l α k₂ ht
      simp only [Category.id_comp]
    exact hcmp _ hnat _ hsnd _

/-- The adjunction `Over.pullback π ⊣ ssetPushforward π` in `SSet`. -/
def ssetPullbackPushforwardAdj (π : K ⟶ C) : Over.pullback π ⊣ ssetPushforward π :=
  Adjunction.mkOfHomEquiv
    { homEquiv := ssetPushforwardHomEquiv π
      homEquiv_naturality_left_symm := by
        intro A B X f h
        apply Over.OverMorphism.ext
        ext m z
        dsimp only [ssetPushforwardHomEquiv, Over.pullback_map_left, types_comp_apply,
          TypeCat.Fun.coe_mk]
        have h1 : (pullback.fst B.hom π).app m
            ((pullback.lift (pullback.fst A.hom π ≫ f.left) (pullback.snd A.hom π)
              (by rw [Category.assoc, Over.w f, pullback.condition])).app m z) =
            f.left.app m ((pullback.fst A.hom π).app m z) :=
          ConcreteCategory.congr_hom (congrArg (fun φ : pullback A.hom π ⟶ B.left ↦ φ.app m)
            (pullback.lift_fst _ _ _)) z
        have h2 : (pullback.snd B.hom π).app m
            ((pullback.lift (pullback.fst A.hom π ≫ f.left) (pullback.snd A.hom π)
              (by rw [Category.assoc, Over.w f, pullback.condition])).app m z) =
            (pullback.snd A.hom π).app m z :=
          ConcreteCategory.congr_hom (congrArg (fun φ : pullback A.hom π ⟶ K ↦ φ.app m)
            (pullback.lift_snd _ _ _)) z
        have hcmp : ∀ (b : B.left.obj m) (hb : b = f.left.app m ((pullback.fst A.hom π).app m z))
            (k : K.obj m) (hk : k = (pullback.snd A.hom π).app m z)
            (hc₁ : C.map (𝟙 m.unop).op (h.left.app m b).base = π.app m k)
            (hc₂ : C.map (𝟙 m.unop).op ((f ≫ h).left.app m ((pullback.fst A.hom π).app m z)).base =
              π.app m ((pullback.snd A.hom π).app m z)),
            (h.left.app m b).app m (𝟙 m.unop) k hc₁ =
              ((f ≫ h).left.app m ((pullback.fst A.hom π).app m z)).app m (𝟙 m.unop)
                ((pullback.snd A.hom π).app m z) hc₂ := by
          rintro _ rfl _ rfl hc₁ hc₂
          rfl
        exact (hcmp _ h1 _ h2 _ _).symm
      homEquiv_naturality_right := by
        intro A X Y g k
        apply Over.OverMorphism.ext
        ext m a
        apply SSetPushforwardSimplex.ext rfl
        intro l α y hs ht
        rfl }

end SSetPushforward

/-! ### Marked pushforward along a map of marked simplicial sets -/

section MarkedPushforward

variable {K C : MarkedSSet.{u}}

/-- The vertex-wise marked-edge preservation condition for a simplex of `ssetPushforward`. -/
def IsMarkedPushforwardSimplex (π : K ⟶ C) (X : Over K) {n : SimplexCategory}
    (s : SSetPushforwardSimplex π.hom (Over.mk X.hom.hom) n) : Prop :=
  ∀ (i : Fin (n.len + 1)) (e : (Δ[1] : SSet.{u}) ⟶ K.obj)
    (he : C.obj.map (SimplexCategory.const ⦋1⦌ n i).op s.base =
      π.hom.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv e)),
    e ∈ K.marked →
    SSet.yonedaEquiv.symm
      (s.app (Opposite.op ⦋1⦌) (SimplexCategory.const ⦋1⦌ n i) (SSet.yonedaEquiv e) he) ∈
      X.left.marked

theorem IsMarkedPushforwardSimplex.restrict {π : K ⟶ C} {X : Over K}
    {m n : SimplexCategory} (f : m ⟶ n) {s : SSetPushforwardSimplex π.hom (Over.mk X.hom.hom) n}
    (hs : IsMarkedPushforwardSimplex π X s) :
    IsMarkedPushforwardSimplex π X (s.restrict f) := by
  intro i e he hk
  have hconst : SimplexCategory.const ⦋1⦌ m i ≫ f = SimplexCategory.const ⦋1⦌ n (f.toOrderHom i) := by
    ext x; rfl
  have hval : (s.restrict f).app (Opposite.op ⦋1⦌) (SimplexCategory.const ⦋1⦌ m i)
      (SSet.yonedaEquiv e) he =
      s.app (Opposite.op ⦋1⦌) (SimplexCategory.const ⦋1⦌ n (f.toOrderHom i)) (SSet.yonedaEquiv e)
        (by rw [← hconst, op_comp, sset_map_comp_apply]; exact he) := by
    change s.app (Opposite.op ⦋1⦌) (SimplexCategory.const ⦋1⦌ m i ≫ f) (SSet.yonedaEquiv e) _ = _
    have hcmp : ∀ (α : ⦋1⦌ ⟶ n) (hα : α = SimplexCategory.const ⦋1⦌ n (f.toOrderHom i))
        (h₁ : C.obj.map α.op s.base = π.hom.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv e))
        (h₂ : C.obj.map (SimplexCategory.const ⦋1⦌ n (f.toOrderHom i)).op s.base =
          π.hom.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv e)),
        s.app (Opposite.op ⦋1⦌) α (SSet.yonedaEquiv e) h₁ =
          s.app (Opposite.op ⦋1⦌) (SimplexCategory.const ⦋1⦌ n (f.toOrderHom i))
            (SSet.yonedaEquiv e) h₂ := by
      rintro _ rfl _ _; rfl
    exact hcmp _ hconst _ _
  rw [hval]
  exact hs (f.toOrderHom i) e _ hk

/-- The full simplicial subset of `ssetPushforwardObj π.hom (Over.mk X.hom.hom)` spanned by
marked-preserving fiber sections. -/
def markedPushforwardSubcomplex (π : K ⟶ C) (X : Over K) :
    (ssetPushforwardObj π.hom (Over.mk X.hom.hom)).Subcomplex where
  obj _ := { s | IsMarkedPushforwardSimplex π X s }
  map f _ hs := hs.restrict f.unop

/-- An edge `e : Δ[1] ⟶ markedPushforwardSubcomplex π X` is marked if its image in `C` is marked
and every marked edge of `K` lying over `e` (or over an endomorphism of `Δ[1]` composed with `e`)
is sent to a marked edge of `X.left`. -/
def markedPushforwardMarked (π : K ⟶ C) (X : Over K) :
    Set ((Δ[1] : SSet.{u}) ⟶ (markedPushforwardSubcomplex π X : SSet.{u})) :=
  { e |
    let s : SSetPushforwardSimplex π.hom (Over.mk X.hom.hom) ⦋1⦌ := (SSet.yonedaEquiv e).val
    SSet.yonedaEquiv.symm s.base ∈ C.marked ∧
      ∀ (α : ⦋1⦌ ⟶ ⦋1⦌) (k : (Δ[1] : SSet.{u}) ⟶ K.obj)
        (hk : C.obj.map α.op s.base = π.hom.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv k)),
        k ∈ K.marked →
        SSet.yonedaEquiv.symm (s.app (Opposite.op ⦋1⦌) α (SSet.yonedaEquiv k) hk) ∈ X.left.marked }

/-- The marked simplicial set `π_* X` for `X : Over K`. -/
def markedPushforwardObj (π : K ⟶ C) (X : Over K) : MarkedSSet.{u} where
  obj := (markedPushforwardSubcomplex π X : SSet.{u})
  marked := markedPushforwardMarked π X
  const_mem y := by
    let s : SSetPushforwardSimplex π.hom (Over.mk X.hom.hom) ⦋1⦌ :=
      (SSet.yonedaEquiv (SSet.const y : (Δ[1] : SSet.{u}) ⟶ _)).val
    refine ⟨?_, fun α k hk hkm ↦ ?_⟩
    · have hb : SSet.yonedaEquiv.symm s.base = SSet.const y.val.base := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hb]
      exact C.const_mem y.val.base
    · have hα : α ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
        ext x
        exact congrArg Fin.val (Fin.fin_one_eq_zero _)
      have hval : s.app (Opposite.op ⦋1⦌) α (SSet.yonedaEquiv k) hk =
          y.val.app (Opposite.op ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SSet.yonedaEquiv k)
            (by rw [← hα, op_comp, sset_map_comp_apply]; exact hk) := by
        change y.val.app (Opposite.op ⦋1⦌) (α ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
          (SSet.yonedaEquiv k) _ = _
        have hcmp : ∀ (β : ⦋1⦌ ⟶ ⦋0⦌) (hβ : β = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
            (h₁ : C.obj.map β.op y.val.base = π.hom.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv k))
            (h₂ : C.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y.val.base =
              π.hom.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv k)),
            y.val.app (Opposite.op ⦋1⦌) β (SSet.yonedaEquiv k) h₁ =
              y.val.app (Opposite.op ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
                (SSet.yonedaEquiv k) h₂ := by
          rintro _ rfl _ _; rfl
        exact hcmp _ hα _ _
      rw [hval]
      exact y.property 0 k _ hkm

/-- The structure projection `markedPushforwardObj π X ⟶ C`. -/
def markedPushforwardProj (π : K ⟶ C) (X : Over K) : markedPushforwardObj π X ⟶ C where
  hom := (markedPushforwardSubcomplex π X).ι ≫ ssetPushforwardProj π.hom (Over.mk X.hom.hom)
  map_mem {e} he := by
    have hcomp : e ≫ (markedPushforwardSubcomplex π X).ι ≫
        ssetPushforwardProj π.hom (Over.mk X.hom.hom) =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv e).val.base := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hcomp]
    exact he.1

/-- Range of `ssetPushforwardMap` restricted to `markedPushforwardSubcomplex`. -/
theorem markedPushforwardMapHom_range (π : K ⟶ C) {X Y : Over K} (g : X ⟶ Y) :
    Subcomplex.range ((markedPushforwardSubcomplex π X).ι ≫
      ssetPushforwardMap π.hom (Over.homMk (U := Over.mk X.hom.hom) (V := Over.mk Y.hom.hom)
        g.left.hom (congrArg MarkedSSet.Hom.hom (Over.w g)))) ≤
      markedPushforwardSubcomplex π Y := by
  rintro m _ ⟨s, rfl⟩
  intro i e he hk
  let x := s.val.app (Opposite.op ⦋1⦌) (SimplexCategory.const ⦋1⦌ m.unop i)
    (SSet.yonedaEquiv e) he
  have hcomp : SSet.yonedaEquiv.symm (g.left.hom.app (Opposite.op ⦋1⦌) x) =
      SSet.yonedaEquiv.symm x ≫ g.left.hom := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change SSet.yonedaEquiv.symm (g.left.hom.app (Opposite.op ⦋1⦌) x) ∈ Y.left.marked
  rw [hcomp]
  exact g.left.map_mem (s.property i e he hk)

/-- Underlying simplicial map induced by `g : X ⟶ Y` on `markedPushforwardSubcomplex`. -/
def markedPushforwardMapHom (π : K ⟶ C) {X Y : Over K} (g : X ⟶ Y) :
    (markedPushforwardSubcomplex π X : SSet.{u}) ⟶ (markedPushforwardSubcomplex π Y : SSet.{u}) :=
  (markedPushforwardSubcomplex π Y).lift _ (markedPushforwardMapHom_range π g)

theorem markedPushforwardMapHom_ι (π : K ⟶ C) {X Y : Over K} (g : X ⟶ Y) :
    markedPushforwardMapHom π g ≫ (markedPushforwardSubcomplex π Y).ι =
      (markedPushforwardSubcomplex π X).ι ≫
        ssetPushforwardMap π.hom (Over.homMk (U := Over.mk X.hom.hom) (V := Over.mk Y.hom.hom)
          g.left.hom (congrArg MarkedSSet.Hom.hom (Over.w g))) :=
  Subcomplex.lift_ι _ _

/-- The marked pushforward functor `π_* : Over K ⥤ Over C`. -/
def markedPushforward (π : K ⟶ C) : Over K ⥤ Over C where
  obj X := Over.mk (markedPushforwardProj π X)
  map {X Y} g := Over.homMk
    { hom := markedPushforwardMapHom π g
      map_mem {e} he := by
        refine ⟨he.1, fun α k hk hkm ↦ ?_⟩
        let e' : (Δ[1] : SSet.{u}) ⟶ (markedPushforwardSubcomplex π X : SSet.{u}) := e
        have hval : (SSet.yonedaEquiv (e' ≫ markedPushforwardMapHom π g)).val =
            (ssetPushforwardMap π.hom (Over.homMk (U := Over.mk X.hom.hom) (V := Over.mk Y.hom.hom)
              g.left.hom (congrArg MarkedSSet.Hom.hom (Over.w g)))).app (Opposite.op ⦋1⦌)
              (SSet.yonedaEquiv e').val := by
          rw [SSet.yonedaEquiv_comp]
          rfl
        have hk' : C.obj.map α.op (SSet.yonedaEquiv e).val.base =
            π.hom.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv k) := hk
        let x := (SSet.yonedaEquiv e).val.app (Opposite.op ⦋1⦌) α (SSet.yonedaEquiv k) hk'
        have hcomp : SSet.yonedaEquiv.symm (g.left.hom.app (Opposite.op ⦋1⦌) x) =
            SSet.yonedaEquiv.symm x ≫ g.left.hom := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have happ : (SSet.yonedaEquiv ((e : (Δ[1] : SSet.{u}) ⟶
              (markedPushforwardSubcomplex π X : SSet.{u})) ≫
              markedPushforwardMapHom π g)).val.app
            (Opposite.op ⦋1⦌) α (SSet.yonedaEquiv k) hk =
            g.left.hom.app (Opposite.op ⦋1⦌) x := by
          have hcmp : ∀ (s' : SSetPushforwardSimplex π.hom (Over.mk Y.hom.hom) ⦋1⦌)
              (hs' : s' = (ssetPushforwardMap π.hom (Over.homMk (U := Over.mk X.hom.hom)
                (V := Over.mk Y.hom.hom) g.left.hom
                (congrArg MarkedSSet.Hom.hom (Over.w g)))).app (Opposite.op ⦋1⦌)
                (SSet.yonedaEquiv e).val)
              (h₁ : C.obj.map α.op s'.base = π.hom.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv k)),
              s'.app (Opposite.op ⦋1⦌) α (SSet.yonedaEquiv k) h₁ =
                g.left.hom.app (Opposite.op ⦋1⦌) x := by
            rintro _ rfl h₁; rfl
          exact hcmp _ hval hk
        change SSet.yonedaEquiv.symm ((SSet.yonedaEquiv ((e : (Δ[1] : SSet.{u}) ⟶
              (markedPushforwardSubcomplex π X : SSet.{u})) ≫
              markedPushforwardMapHom π g)).val.app
          (Opposite.op ⦋1⦌) α (SSet.yonedaEquiv k) hk) ∈ Y.left.marked
        rw [happ, hcomp]
        exact g.left.map_mem (he.2 α k hk' hkm) }
    (by
      apply MarkedSSet.hom_ext
      change markedPushforwardMapHom π g ≫ (markedPushforwardSubcomplex π Y).ι ≫
          ssetPushforwardProj π.hom (Over.mk Y.hom.hom) =
        (markedPushforwardSubcomplex π X).ι ≫ ssetPushforwardProj π.hom (Over.mk X.hom.hom)
      rw [← Category.assoc, markedPushforwardMapHom_ι]
      rfl)
  map_id X := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    apply (cancel_mono (markedPushforwardSubcomplex π X).ι).mp
    change markedPushforwardMapHom π (𝟙 X) ≫ (markedPushforwardSubcomplex π X).ι =
      𝟙 _ ≫ (markedPushforwardSubcomplex π X).ι
    rw [markedPushforwardMapHom_ι, Category.id_comp]
    ext m s
    apply SSetPushforwardSimplex.ext rfl
    intro l α k hs ht
    rfl
  map_comp f g := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    apply (cancel_mono (markedPushforwardSubcomplex π _).ι).mp
    change markedPushforwardMapHom π (f ≫ g) ≫ (markedPushforwardSubcomplex π _).ι =
      (markedPushforwardMapHom π f ≫ markedPushforwardMapHom π g) ≫
        (markedPushforwardSubcomplex π _).ι
    rw [markedPushforwardMapHom_ι, Category.assoc, markedPushforwardMapHom_ι,
      ← Category.assoc, markedPushforwardMapHom_ι]
    rfl

/-- Compatibility between a pullback in `MarkedSSet` and the underlying pullback in `SSet`. -/
def markedPullbackUnderlyingIso {A B D : MarkedSSet.{u}} (f : A ⟶ D) (g : B ⟶ D) :
    (pullback f g).obj ≅ pullback f.hom g.hom :=
  ((IsPullback.of_hasPullback f g).map MarkedSSet.forget).isoPullback

@[simp]
theorem markedPullbackUnderlyingIso_hom_fst {A B D : MarkedSSet.{u}} (f : A ⟶ D) (g : B ⟶ D) :
    (markedPullbackUnderlyingIso f g).hom ≫ pullback.fst f.hom g.hom = (pullback.fst f g).hom :=
  IsPullback.isoPullback_hom_fst _

@[simp]
theorem markedPullbackUnderlyingIso_hom_snd {A B D : MarkedSSet.{u}} (f : A ⟶ D) (g : B ⟶ D) :
    (markedPullbackUnderlyingIso f g).hom ≫ pullback.snd f.hom g.hom = (pullback.snd f g).hom :=
  IsPullback.isoPullback_hom_snd _

@[simp]
theorem markedPullbackUnderlyingIso_inv_fst {A B D : MarkedSSet.{u}} (f : A ⟶ D) (g : B ⟶ D) :
    (markedPullbackUnderlyingIso f g).inv ≫ (pullback.fst f g).hom = pullback.fst f.hom g.hom :=
  IsPullback.isoPullback_inv_fst _

@[simp]
theorem markedPullbackUnderlyingIso_inv_snd {A B D : MarkedSSet.{u}} (f : A ⟶ D) (g : B ⟶ D) :
    (markedPullbackUnderlyingIso f g).inv ≫ (pullback.snd f g).hom = pullback.snd f.hom g.hom :=
  IsPullback.isoPullback_inv_snd _

/-- Underlying `SSet` morphism corresponding to `g : (Over.pullback π).obj A ⟶ X` in `MarkedSSet`. -/
def forgetPullbackHom {π : K ⟶ C} {A : Over C} {X : Over K}
    (g : (Over.pullback π).obj A ⟶ X) :
    (Over.pullback π.hom).obj (Over.mk A.hom.hom) ⟶ Over.mk X.hom.hom :=
  Over.homMk ((markedPullbackUnderlyingIso A.hom π).inv ≫ g.left.hom) (by
    change ((markedPullbackUnderlyingIso A.hom π).inv ≫ g.left.hom) ≫ X.hom.hom =
      pullback.snd A.hom.hom π.hom
    rw [Category.assoc]
    have hw : g.left.hom ≫ X.hom.hom = (pullback.snd A.hom π).hom :=
      congrArg MarkedSSet.Hom.hom (Over.w g)
    rw [hw, markedPullbackUnderlyingIso_inv_snd])

/-- Underlying `SSet` morphism corresponding to `h : A ⟶ (markedPushforward π).obj X`. -/
def forgetPushforwardHom {π : K ⟶ C} {A : Over C} {X : Over K}
    (h : A ⟶ (markedPushforward π).obj X) :
    Over.mk A.hom.hom ⟶ (ssetPushforward π.hom).obj (Over.mk X.hom.hom) :=
  Over.homMk ((h.left.hom : A.left.obj ⟶ (markedPushforwardSubcomplex π X : SSet.{u})) ≫
    (markedPushforwardSubcomplex π X).ι) (by
    have hw : (h.left.hom : A.left.obj ⟶ (markedPushforwardSubcomplex π X : SSet.{u})) ≫
        (markedPushforwardSubcomplex π X).ι ≫ ssetPushforwardProj π.hom (Over.mk X.hom.hom) =
        A.hom.hom := congrArg MarkedSSet.Hom.hom (Over.w h)
    exact (Category.assoc _ _ _).trans hw)

/-- Underlying simplicial map `A.left.obj ⟶ ssetPushforwardObj π.hom (Over.mk X.hom.hom)` from
`g : (Over.pullback π).obj A ⟶ X`. -/
def markedPushforwardToSSet {π : K ⟶ C} {A : Over C} {X : Over K}
    (g : (Over.pullback π).obj A ⟶ X) :
    A.left.obj ⟶ ssetPushforwardObj π.hom (Over.mk X.hom.hom) :=
  (ssetPushforwardHomEquiv π.hom (Over.mk A.hom.hom) (Over.mk X.hom.hom) (forgetPullbackHom g)).left

theorem markedPushforwardToSSet_range {π : K ⟶ C} {A : Over C} {X : Over K}
    (g : (Over.pullback π).obj A ⟶ X) :
    Subcomplex.range (markedPushforwardToSSet g) ≤ markedPushforwardSubcomplex π X := by
  let g₀ := forgetPullbackHom g
  let h₀ := markedPushforwardToSSet g
  rintro m _ ⟨a, rfl⟩
  intro i e he hk
  let p : (Δ[1] : SSet.{u}) ⟶ (pullback A.hom π).obj :=
    SSet.yonedaEquiv.symm (pullbackSimplex (f := A.hom.hom) (π := π.hom)
      (A.left.obj.map (SimplexCategory.const ⦋1⦌ m.unop i).op a)
      (SSet.yonedaEquiv e) (by
        rw [sset_nat_apply A.hom.hom _ a]
        exact he)) ≫ (markedPullbackUnderlyingIso A.hom π).inv
  have hp_eq : SSet.yonedaEquiv.symm ((h₀.app m a).app (Opposite.op ⦋1⦌)
      (SimplexCategory.const ⦋1⦌ m.unop i) (SSet.yonedaEquiv e) he) = p ≫ g.left.hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change g₀.left.app (Opposite.op ⦋1⦌) _ =
      SSet.yonedaEquiv ((SSet.yonedaEquiv.symm _ ≫ (markedPullbackUnderlyingIso A.hom π).inv) ≫
        g.left.hom)
    rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [hp_eq]
  apply g.left.map_mem
  change p ∈ (pullback A.hom π).marked
  rw [MarkedSSet.mem_marked_iff_of_isPullback (IsPullback.of_hasPullback A.hom π)]
  constructor
  · have hfst : p ≫ (pullback.fst A.hom π).hom =
        SSet.const (A.left.obj.map (SimplexCategory.const ⦋0⦌ m.unop i).op a) := by
      apply SSet.yonedaEquiv.injective
      rw [Category.assoc, markedPullbackUnderlyingIso_inv_fst, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply, pullbackSimplex_fst]
      have hfac : SimplexCategory.const ⦋1⦌ m.unop i =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ m.unop i := by
        ext x; rfl
      rw [hfac, op_comp, sset_map_comp_apply]
      rfl
    rw [hfst]
    exact A.left.const_mem _
  · have hsnd : p ≫ (pullback.snd A.hom π).hom = e := by
      apply SSet.yonedaEquiv.injective
      rw [Category.assoc, markedPullbackUnderlyingIso_inv_snd, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply, pullbackSimplex_snd]
    rw [hsnd]
    exact hk

/-- Forward direction of the bijection `markedPushforwardHomEquiv`. -/
def markedPushforwardToFun (π : K ⟶ C) (A : Over C) (X : Over K)
    (g : (Over.pullback π).obj A ⟶ X) : A ⟶ (markedPushforward π).obj X :=
  let g₀ := forgetPullbackHom g
  let h₀ := markedPushforwardToSSet g
  let hsub := markedPushforwardToSSet_range g
  Over.homMk
    { hom := (markedPushforwardSubcomplex π X).lift h₀ hsub
      map_mem {e} he := by
        let liftMap : A.left.obj ⟶ (markedPushforwardSubcomplex π X : SSet.{u}) :=
          (markedPushforwardSubcomplex π X).lift h₀ hsub
        have hval : (SSet.yonedaEquiv (e ≫ liftMap)).val =
            h₀.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv e) := by
          rw [SSet.yonedaEquiv_comp]
          rfl
        change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e ≫ liftMap)).val.base ∈ C.marked ∧
          ∀ (α : ⦋1⦌ ⟶ ⦋1⦌) (k : (Δ[1] : SSet.{u}) ⟶ K.obj)
            (hk : C.obj.map α.op (SSet.yonedaEquiv (e ≫ liftMap)).val.base =
              π.hom.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv k)),
            k ∈ K.marked →
            SSet.yonedaEquiv.symm ((SSet.yonedaEquiv (e ≫ liftMap)).val.app (Opposite.op ⦋1⦌) α
              (SSet.yonedaEquiv k) hk) ∈ X.left.marked
        have hbase : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e ≫ liftMap)).val.base =
            e ≫ A.hom.hom := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, hval, SSet.yonedaEquiv_comp]
          rfl
        refine ⟨hbase.symm ▸ A.hom.map_mem he, fun α k hk hkm ↦ ?_⟩
        have hk' : C.obj.map α.op (A.hom.hom.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv e)) =
            π.hom.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv k) := by
          have hbase' : A.hom.hom.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv e) =
              (SSet.yonedaEquiv (e ≫ liftMap)).val.base :=
            congrArg SSetPushforwardSimplex.base hval.symm
          rw [hbase']
          exact hk
        let p : (Δ[1] : SSet.{u}) ⟶ (pullback A.hom π).obj :=
          SSet.yonedaEquiv.symm (pullbackSimplex (f := A.hom.hom) (π := π.hom)
            (A.left.obj.map α.op (SSet.yonedaEquiv e))
            (SSet.yonedaEquiv k) (by
              rw [sset_nat_apply A.hom.hom α.op]
              exact hk')) ≫ (markedPullbackUnderlyingIso A.hom π).inv
        have hp_eq : SSet.yonedaEquiv.symm
            ((SSet.yonedaEquiv (e ≫ liftMap)).val.app
              (Opposite.op ⦋1⦌) α (SSet.yonedaEquiv k) hk) = p ≫ g.left.hom := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          have hcmp : ∀ (s' : SSetPushforwardSimplex π.hom (Over.mk X.hom.hom) ⦋1⦌)
              (hs' : s' = h₀.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv e))
              (hk₁ : C.obj.map α.op s'.base = π.hom.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv k)),
              s'.app (Opposite.op ⦋1⦌) α (SSet.yonedaEquiv k) hk₁ =
                SSet.yonedaEquiv (p ≫ g.left.hom) := by
            rintro _ rfl hk₁
            change g₀.left.app (Opposite.op ⦋1⦌) _ =
              SSet.yonedaEquiv ((SSet.yonedaEquiv.symm _ ≫
                (markedPullbackUnderlyingIso A.hom π).inv) ≫ g.left.hom)
            rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            rfl
          exact hcmp _ hval hk
        rw [hp_eq]
        apply g.left.map_mem
        change p ∈ (pullback A.hom π).marked
        rw [MarkedSSet.mem_marked_iff_of_isPullback (IsPullback.of_hasPullback A.hom π)]
        constructor
        · have hfst : p ≫ (pullback.fst A.hom π).hom = stdSimplex.map α ≫ e := by
            apply SSet.yonedaEquiv.injective
            rw [Category.assoc, markedPullbackUnderlyingIso_inv_fst, SSet.yonedaEquiv_comp,
              Equiv.apply_symm_apply, pullbackSimplex_fst, ← SSet.yonedaEquiv_naturality]
          rw [hfst]
          rcases endomorphism_stdSimplex_one (stdSimplex.map α) with hα | ⟨v, hα⟩
          · rw [hα, Category.id_comp]; exact he
          · rw [hα, SSet.const_comp]; exact A.left.const_mem _
        · have hsnd : p ≫ (pullback.snd A.hom π).hom = k := by
            apply SSet.yonedaEquiv.injective
            rw [Category.assoc, markedPullbackUnderlyingIso_inv_snd, SSet.yonedaEquiv_comp,
              Equiv.apply_symm_apply, pullbackSimplex_snd]
          rw [hsnd]
          exact hkm }
    (by
      apply MarkedSSet.hom_ext
      change (markedPushforwardSubcomplex π X).lift h₀ hsub ≫
          (markedPushforwardSubcomplex π X).ι ≫
          ssetPushforwardProj π.hom (Over.mk X.hom.hom) = A.hom.hom
      rw [Subcomplex.lift_ι_assoc]
      exact Over.w (ssetPushforwardHomEquiv π.hom (Over.mk A.hom.hom) (Over.mk X.hom.hom) g₀))

/-- Inverse direction of the bijection `markedPushforwardHomEquiv`. -/
def markedPushforwardInvFun (π : K ⟶ C) (A : Over C) (X : Over K)
    (h : A ⟶ (markedPushforward π).obj X) : (Over.pullback π).obj A ⟶ X :=
  let h₀ := forgetPushforwardHom h
  let g₀ := (ssetPushforwardHomEquiv π.hom (Over.mk A.hom.hom) (Over.mk X.hom.hom)).symm h₀
  Over.homMk
    { hom := (markedPullbackUnderlyingIso A.hom π).hom ≫ g₀.left
      map_mem {e} he := by
        change e ∈ (pullback A.hom π).marked at he
        rw [MarkedSSet.mem_marked_iff_of_isPullback (IsPullback.of_hasPullback A.hom π)] at he
        have he₁ : e ≫ (pullback.fst A.hom π).hom ∈ A.left.marked := he.1
        have he₂ : e ≫ (pullback.snd A.hom π).hom ∈ K.marked := he.2
        have hme := h.left.map_mem he₁
        let eA := e ≫ (pullback.fst A.hom π).hom
        let eK := e ≫ (pullback.snd A.hom π).hom
        have hfst : (pullback.fst A.hom.hom π.hom).app (Opposite.op ⦋1⦌)
            (SSet.yonedaEquiv (e ≫ (markedPullbackUnderlyingIso A.hom π).hom)) =
            SSet.yonedaEquiv eA := by
          rw [← SSet.yonedaEquiv_comp, Category.assoc, markedPullbackUnderlyingIso_hom_fst]
        have hsnd : (pullback.snd A.hom.hom π.hom).app (Opposite.op ⦋1⦌)
            (SSet.yonedaEquiv (e ≫ (markedPullbackUnderlyingIso A.hom π).hom)) =
            SSet.yonedaEquiv eK := by
          rw [← SSet.yonedaEquiv_comp, Category.assoc, markedPullbackUnderlyingIso_hom_snd]
        have hcond : C.obj.map (𝟙 ⦋1⦌).op (SSet.yonedaEquiv (eA ≫ h.left.hom)).val.base =
            π.hom.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv eK) := by
          change C.obj.map (𝟙 (Opposite.op ⦋1⦌)) _ = _
          rw [sset_map_id_apply]
          have hw : SSet.yonedaEquiv ((eA ≫ h.left.hom) ≫
              (markedPushforwardProj π X).hom) = SSet.yonedaEquiv (eA ≫ A.hom.hom) := by
            rw [Category.assoc]
            exact congrArg (fun φ : A.left.obj ⟶ C.obj ↦ SSet.yonedaEquiv (eA ≫ φ))
              (congrArg MarkedSSet.Hom.hom (Over.w h))
          have hw' : (SSet.yonedaEquiv (eA ≫ h.left.hom)).val.base =
              SSet.yonedaEquiv (eA ≫ A.hom.hom) := hw
          rw [hw']
          change SSet.yonedaEquiv ((e ≫ (pullback.fst A.hom π).hom) ≫ A.hom.hom) =
            SSet.yonedaEquiv (eK ≫ π.hom)
          rw [Category.assoc]
          change SSet.yonedaEquiv (e ≫ (pullback.fst A.hom π ≫ A.hom).hom) =
            SSet.yonedaEquiv (e ≫ (pullback.snd A.hom π ≫ π).hom)
          rw [pullback.condition]
        have heq : e ≫ (markedPullbackUnderlyingIso A.hom π).hom ≫ g₀.left =
            SSet.yonedaEquiv.symm ((SSet.yonedaEquiv (eA ≫ h.left.hom)).val.app
              (Opposite.op ⦋1⦌) (𝟙 ⦋1⦌) (SSet.yonedaEquiv eK) hcond) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          change g₀.left.app (Opposite.op ⦋1⦌)
              (SSet.yonedaEquiv (e ≫ (markedPullbackUnderlyingIso A.hom π).hom)) = _
          dsimp only [g₀, ssetPushforwardHomEquiv]
          have hcmp : ∀ (a₁ : A.left.obj _⦋1⦌) (ha₁ : a₁ = SSet.yonedaEquiv eA)
              (k₁ : K.obj _⦋1⦌) (hk₁ : k₁ = SSet.yonedaEquiv eK)
              (hc₁ : C.obj.map (𝟙 ⦋1⦌).op (h₀.left.app (Opposite.op ⦋1⦌) a₁).base =
                π.hom.app (Opposite.op ⦋1⦌) k₁),
              (h₀.left.app (Opposite.op ⦋1⦌) a₁).app (Opposite.op ⦋1⦌) (𝟙 ⦋1⦌) k₁ hc₁ =
                (SSet.yonedaEquiv (eA ≫ h.left.hom)).val.app (Opposite.op ⦋1⦌) (𝟙 ⦋1⦌)
                  (SSet.yonedaEquiv eK) hcond := by
            rintro _ rfl _ rfl hc₁
            rfl
          exact hcmp _ hfst _ hsnd _
        rw [heq]
        exact hme.2 (𝟙 ⦋1⦌) eK hcond he₂ }
    (by
      apply MarkedSSet.hom_ext
      change ((markedPullbackUnderlyingIso A.hom π).hom ≫ g₀.left) ≫ X.hom.hom =
        (pullback.snd A.hom π).hom
      rw [Category.assoc]
      have hw : g₀.left ≫ X.hom.hom = pullback.snd A.hom.hom π.hom := Over.w g₀
      rw [hw, markedPullbackUnderlyingIso_hom_snd])

private theorem forgetPushforwardHom_toFun (π : K ⟶ C) (A : Over C) (X : Over K)
    (g : (Over.pullback π).obj A ⟶ X) :
    forgetPushforwardHom (markedPushforwardToFun π A X g) =
      ssetPushforwardHomEquiv π.hom (Over.mk A.hom.hom) (Over.mk X.hom.hom) (forgetPullbackHom g) := by
  apply Over.OverMorphism.ext
  exact Subcomplex.lift_ι (markedPushforwardToSSet g) (markedPushforwardToSSet_range g)

private theorem forgetPullbackHom_invFun (π : K ⟶ C) (A : Over C) (X : Over K)
    (h : A ⟶ (markedPushforward π).obj X) :
    forgetPullbackHom (markedPushforwardInvFun π A X h) =
      (ssetPushforwardHomEquiv π.hom (Over.mk A.hom.hom) (Over.mk X.hom.hom)).symm
        (forgetPushforwardHom h) := by
  apply Over.OverMorphism.ext
  exact Iso.inv_hom_id_assoc _ _

/-- The bijection `((Over.pullback π).obj A ⟶ X) ≃ (A ⟶ (markedPushforward π).obj X)`. -/
def markedPushforwardHomEquiv (π : K ⟶ C) (A : Over C) (X : Over K) :
    ((Over.pullback π).obj A ⟶ X) ≃ (A ⟶ (markedPushforward π).obj X) where
  toFun := markedPushforwardToFun π A X
  invFun := markedPushforwardInvFun π A X
  left_inv g := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    change (markedPullbackUnderlyingIso A.hom π).hom ≫
        ((ssetPushforwardHomEquiv π.hom (Over.mk A.hom.hom) (Over.mk X.hom.hom)).symm
          (forgetPushforwardHom (markedPushforwardToFun π A X g))).left = g.left.hom
    rw [forgetPushforwardHom_toFun, Equiv.symm_apply_apply]
    exact Iso.hom_inv_id_assoc _ _
  right_inv h := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    apply (cancel_mono (markedPushforwardSubcomplex π X).ι).mp
    have hlhs : ((markedPushforwardToFun π A X (markedPushforwardInvFun π A X h)).left.hom :
          A.left.obj ⟶ (markedPushforwardSubcomplex π X : SSet.{u})) ≫
        (markedPushforwardSubcomplex π X).ι =
        (forgetPushforwardHom (markedPushforwardToFun π A X (markedPushforwardInvFun π A X h))).left :=
      rfl
    change ((markedPushforwardToFun π A X (markedPushforwardInvFun π A X h)).left.hom :
          A.left.obj ⟶ (markedPushforwardSubcomplex π X : SSet.{u})) ≫
        (markedPushforwardSubcomplex π X).ι = (forgetPushforwardHom h).left
    rw [hlhs, forgetPushforwardHom_toFun, forgetPullbackHom_invFun, Equiv.apply_symm_apply]

/-- The adjunction `Over.pullback π ⊣ markedPushforward π` in `MarkedSSet`. -/
def markedPullbackPushforwardAdj (π : K ⟶ C) : Over.pullback π ⊣ markedPushforward π :=
  Adjunction.mkOfHomEquiv
    { homEquiv := markedPushforwardHomEquiv π
      homEquiv_naturality_left_symm := by
        intro A B X f h
        apply Over.OverMorphism.ext
        apply MarkedSSet.hom_ext
        let f₀ : Over.mk A.hom.hom ⟶ Over.mk B.hom.hom :=
          Over.homMk f.left.hom (congrArg MarkedSSet.Hom.hom (Over.w f))
        let h₀ := forgetPushforwardHom h
        have hnat := (ssetPullbackPushforwardAdj π.hom).homEquiv_naturality_left_symm f₀ h₀
        have hiso : ((Over.pullback π).map f).left.hom ≫
            (markedPullbackUnderlyingIso B.hom π).hom =
            (markedPullbackUnderlyingIso A.hom π).hom ≫
            ((Over.pullback π.hom).map f₀).left := by
          apply pullback.hom_ext
          · rw [Category.assoc, markedPullbackUnderlyingIso_hom_fst, Category.assoc]
            have hL : ((Over.pullback π).map f).left ≫ pullback.fst B.hom π =
                pullback.fst A.hom π ≫ f.left := by
              simp [Over.pullback_map_left]
            have hR : ((Over.pullback π.hom).map f₀).left ≫ pullback.fst B.hom.hom π.hom =
                pullback.fst A.hom.hom π.hom ≫ f₀.left := by
              simp [Over.pullback_map_left]
            rw [hR, ← Category.assoc, markedPullbackUnderlyingIso_hom_fst]
            exact congrArg MarkedSSet.Hom.hom hL
          · rw [Category.assoc, markedPullbackUnderlyingIso_hom_snd, Category.assoc]
            have hL : ((Over.pullback π).map f).left ≫ pullback.snd B.hom π =
                pullback.snd A.hom π := by
              simp [Over.pullback_map_left]
            have hR : ((Over.pullback π.hom).map f₀).left ≫ pullback.snd B.hom.hom π.hom =
                pullback.snd A.hom.hom π.hom := by
              simp [Over.pullback_map_left]
            rw [hR, markedPullbackUnderlyingIso_hom_snd]
            exact congrArg MarkedSSet.Hom.hom hL
        have hfh : forgetPushforwardHom (f ≫ h) = f₀ ≫ h₀ := by
          apply Over.OverMorphism.ext
          change (f.left.hom ≫ (h.left.hom : B.left.obj ⟶ (markedPushforwardSubcomplex π X : SSet.{u}))) ≫
              (markedPushforwardSubcomplex π X).ι =
            f.left.hom ≫ ((h.left.hom : B.left.obj ⟶ (markedPushforwardSubcomplex π X : SSet.{u})) ≫
              (markedPushforwardSubcomplex π X).ι)
          exact Category.assoc _ _ _
        change (markedPullbackUnderlyingIso A.hom π).hom ≫
            ((ssetPushforwardHomEquiv π.hom (Over.mk A.hom.hom) (Over.mk X.hom.hom)).symm
              (forgetPushforwardHom (f ≫ h))).left =
          ((Over.pullback π).map f).left.hom ≫
            (markedPullbackUnderlyingIso B.hom π).hom ≫
            ((ssetPushforwardHomEquiv π.hom (Over.mk B.hom.hom) (Over.mk X.hom.hom)).symm h₀).left
        rw [hfh, ← Category.assoc, hiso, Category.assoc]
        congr 1
        dsimp only [ssetPullbackPushforwardAdj] at hnat
        rw [Adjunction.mkOfHomEquiv_homEquiv] at hnat
        dsimp only at hnat
        simpa only [Over.comp_left] using congrArg Over.Hom.left hnat
      homEquiv_naturality_right := by
        intro A X Y g k
        apply Over.OverMorphism.ext
        apply MarkedSSet.hom_ext
        apply (cancel_mono (markedPushforwardSubcomplex π Y).ι).mp
        have hL : ((markedPushforwardToFun π A Y (g ≫ k)).left.hom :
              A.left.obj ⟶ (markedPushforwardSubcomplex π Y : SSet.{u})) ≫
            (markedPushforwardSubcomplex π Y).ι =
            markedPushforwardToSSet (g ≫ k) :=
          Subcomplex.lift_ι (markedPushforwardToSSet (g ≫ k)) (markedPushforwardToSSet_range (g ≫ k))
        have hR : (((markedPushforwardToFun π A X g ≫ (markedPushforward π).map k).left.hom :
              A.left.obj ⟶ (markedPushforwardSubcomplex π Y : SSet.{u}))) ≫
            (markedPushforwardSubcomplex π Y).ι =
            markedPushforwardToSSet g ≫ ssetPushforwardMap π.hom
              (Over.homMk (U := Over.mk X.hom.hom) (V := Over.mk Y.hom.hom)
                k.left.hom (congrArg MarkedSSet.Hom.hom (Over.w k))) := by
          change ((markedPushforwardSubcomplex π X).lift (markedPushforwardToSSet g)
              (markedPushforwardToSSet_range g) ≫
              markedPushforwardMapHom π k) ≫ (markedPushforwardSubcomplex π Y).ι = _
          rw [Category.assoc, markedPushforwardMapHom_ι, Subcomplex.lift_ι_assoc]
        change ((markedPushforwardToFun π A Y (g ≫ k)).left.hom :
              A.left.obj ⟶ (markedPushforwardSubcomplex π Y : SSet.{u})) ≫
            (markedPushforwardSubcomplex π Y).ι =
          (((markedPushforwardToFun π A X g ≫ (markedPushforward π).map k).left.hom :
              A.left.obj ⟶ (markedPushforwardSubcomplex π Y : SSet.{u}))) ≫
            (markedPushforwardSubcomplex π Y).ι
        rw [hL, hR]
        let g₀ := forgetPullbackHom g
        let k₀ : Over.mk X.hom.hom ⟶ Over.mk Y.hom.hom :=
          Over.homMk k.left.hom (congrArg MarkedSSet.Hom.hom (Over.w k))
        have hgk : forgetPullbackHom (g ≫ k) = g₀ ≫ k₀ := by
          apply Over.OverMorphism.ext
          change (markedPullbackUnderlyingIso A.hom π).inv ≫ (g.left.hom ≫ k.left.hom) =
            ((markedPullbackUnderlyingIso A.hom π).inv ≫ g.left.hom) ≫ k.left.hom
          exact (Category.assoc _ _ _).symm
        change (ssetPushforwardHomEquiv π.hom (Over.mk A.hom.hom) (Over.mk Y.hom.hom)
            (forgetPullbackHom (g ≫ k))).left =
          (ssetPushforwardHomEquiv π.hom (Over.mk A.hom.hom) (Over.mk X.hom.hom) g₀).left ≫
            ssetPushforwardMap π.hom k₀
        rw [hgk]
        have hnat := (ssetPullbackPushforwardAdj π.hom).homEquiv_naturality_right g₀ k₀
        dsimp only [ssetPullbackPushforwardAdj] at hnat
        rw [Adjunction.mkOfHomEquiv_homEquiv] at hnat
        dsimp only at hnat
        exact congrArg Over.Hom.left hnat }

end MarkedPushforward

end

end HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
