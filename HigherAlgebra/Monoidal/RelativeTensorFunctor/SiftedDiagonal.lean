module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.Defs
public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter5.SiftedSimplicialSets
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter5.SiftedSimplexCategory

/-!
# Sifted diagonals and Galois duality for `Δ^op`

Finite nonempty diagonals of `N(Δ)^op` are cofinal, and monotone maps `⦋m⦌ ⟶ ⦋n⦌`
are characterized by their Galois-dual cut counts `Fin n → Fin (m + 2)`.
-/

@[expose] public section

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

private theorem pi_eqToHom_apply {I : Type u} {C : Type u} [Category C]
    {f g : I → C} (h : f = g) (i : I) :
    (eqToHom h : f ⟶ g) i = eqToHom (congrFun h i) := by
  subst h; rfl

private theorem piFunctor_ext {J : Type*} {I C : Type u} [Category J] [Category C]
    {F G : J ⥤ (I → C)}
    (h : ∀ i, F ⋙ Pi.eval (fun _ : I ↦ C) i = G ⋙ Pi.eval (fun _ : I ↦ C) i) :
    F = G := by
  refine CategoryTheory.Functor.ext
    (fun k ↦ funext fun i ↦ congrArg (fun H ↦ H.obj k) (h i)) fun k l f ↦ ?_
  funext i
  change (F ⋙ Pi.eval (fun _ : I ↦ C) i).map f =
    ((eqToHom _ : F.obj k ⟶ G.obj k) i) ≫ (G ⋙ Pi.eval (fun _ : I ↦ C) i).map f ≫
      ((eqToHom _ : G.obj l ⟶ F.obj l) i)
  rw [pi_eqToHom_apply, pi_eqToHom_apply]
  exact CategoryTheory.Functor.congr_hom (h i) f

/-- The diagonal functor `C ⥤ (I → C)`. -/
def piDiag (C : Type u) [SmallCategory C] (I : Type u) : C ⥤ (I → C) where
  obj c _ := c
  map f _ := f

/-- Canonical isomorphism `nerve (I → C) ≅ ∏ᶜ fun _ : I ↦ nerve C`. -/
def nervePiIso (C : Type u) [SmallCategory C] (I : Type u) :
    nerve (I → C) ≅ ∏ᶜ (fun _ : I ↦ nerve C) where
  hom := Pi.lift fun i ↦ nerveMap (Pi.eval (fun _ : I ↦ C) i)
  inv :=
    { app n := TypeCat.ofHom fun s ↦
        { obj k i := ((Pi.π (fun _ : I ↦ nerve C) i).app n s).obj k
          map g i := ((Pi.π (fun _ : I ↦ nerve C) i).app n s).map g
          map_id k := funext fun i ↦ ((Pi.π (fun _ : I ↦ nerve C) i).app n s).map_id k
          map_comp g h := funext fun i ↦ ((Pi.π (fun _ : I ↦ nerve C) i).app n s).map_comp g h }
      naturality {n m} g := by
        ext s
        apply piFunctor_ext
        intro i
        exact ConcreteCategory.congr_hom ((Pi.π (fun _ : I ↦ nerve C) i).naturality g) s }
  hom_inv_id := by
    ext n x
    apply piFunctor_ext
    intro i
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (Pi.lift_comp_π (fun i ↦ nerveMap (Pi.eval (fun _ : I ↦ C) i)) i) n) x
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    ext n s
    rfl

theorem nervePiIso_hom_π (C : Type u) [SmallCategory C] (I : Type u) (i : I) :
    (nervePiIso C I).hom ≫ Pi.π (fun _ : I ↦ nerve C) i =
      nerveMap (Pi.eval (fun _ : I ↦ C) i) :=
  Pi.lift_comp_π _ i

/-- For a sifted nerve `nerve C`, the `(n + 1)`-fold diagonal is cofinal. -/
theorem isCofinal_piDiag_fin {C : Type u} [SmallCategory C]
    (hC : HigherToposTheory.IsSifted (nerve C)) (n : ℕ) :
    IsCofinal (nerveMap (piDiag C (ULift.{u} (Fin (n + 1))))) := by
  induction n with
  | zero =>
    have : IsIso (nerveMap (piDiag C (ULift.{u} (Fin 1)))) := by
      refine ⟨nerveMap (Pi.eval (fun _ : ULift.{u} (Fin 1) ↦ C) ⟨0⟩), ?_, ?_⟩
      · ext n x; rfl
      · ext n x
        apply piFunctor_ext
        rintro ⟨i⟩
        fin_cases i
        rfl
    exact isCofinal_of_isIso _
  | succ n ih =>
    let D := nerve C
    let e₁ : nerve (ULift.{u} (Fin (n + 2)) → C) ≅
        nerve (ULift.{u} (Fin (n + 1)) → C) ⊗ D :=
      nervePiIso C _ ≪≫
        { hom := lift
            (Pi.lift fun i : ULift.{u} (Fin (n + 1)) ↦
              Pi.π (fun _ : ULift.{u} (Fin (n + 2)) ↦ D) ⟨i.down.castSucc⟩)
            (Pi.π (fun _ : ULift.{u} (Fin (n + 2)) ↦ D) ⟨Fin.last (n + 1)⟩)
          inv := Pi.lift fun i : ULift.{u} (Fin (n + 2)) ↦
            Fin.lastCases (snd _ _)
              (fun j ↦ fst _ _ ≫ Pi.π (fun _ : ULift.{u} (Fin (n + 1)) ↦ D) ⟨j⟩) i.down
          hom_inv_id := by
            apply Pi.hom_ext
            rintro ⟨i⟩
            refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [D]
          inv_hom_id := by
            apply CartesianMonoidalCategory.hom_ext
            · apply Pi.hom_ext; rintro ⟨j⟩; simp [D]
            · simp [D] } ≪≫
        tensorIso (nervePiIso C _).symm (Iso.refl D)
    have hcomp : nerveMap (piDiag C (ULift.{u} (Fin (n + 2)))) ≫ e₁.hom =
        lift (𝟙 D) (𝟙 D) ≫ (nerveMap (piDiag C (ULift.{u} (Fin (n + 1)))) ▷ D) := by
      apply (cancel_mono (tensorIso (nervePiIso C _) (Iso.refl D)).hom).1
      apply CartesianMonoidalCategory.hom_ext
      · apply Pi.hom_ext
        rintro ⟨j⟩
        have hL : nerveMap (piDiag C (ULift.{u} (Fin (n + 2)))) ≫ e₁.hom ≫
            (tensorIso (nervePiIso C (ULift.{u} (Fin (n + 1)))) (Iso.refl D)).hom ≫
            fst _ _ ≫ Pi.π (fun _ : ULift.{u} (Fin (n + 1)) ↦ D) ⟨j⟩ = 𝟙 D := by
          simp only [e₁, D, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
            Category.assoc, CartesianMonoidalCategory.tensorHom_fst_assoc,
            Iso.inv_hom_id_assoc, CartesianMonoidalCategory.lift_fst_assoc, Pi.lift_comp_π]
          rw [nervePiIso_hom_π]
          rfl
        have hR : lift (𝟙 D) (𝟙 D) ≫ (nerveMap (piDiag C (ULift.{u} (Fin (n + 1)))) ▷ D) ≫
            (tensorIso (nervePiIso C (ULift.{u} (Fin (n + 1)))) (Iso.refl D)).hom ≫
            fst _ _ ≫ Pi.π (fun _ : ULift.{u} (Fin (n + 1)) ↦ D) ⟨j⟩ = 𝟙 D := by
          simp only [D, tensorIso_hom, CartesianMonoidalCategory.tensorHom_fst_assoc,
            CartesianMonoidalCategory.whiskerRight_fst_assoc,
            CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, nervePiIso_hom_π]
          rfl
        simpa only [Category.assoc] using hL.trans hR.symm
      · have hL : nerveMap (piDiag C (ULift.{u} (Fin (n + 2)))) ≫ e₁.hom ≫
            (tensorIso (nervePiIso C (ULift.{u} (Fin (n + 1)))) (Iso.refl D)).hom ≫
            snd _ _ = 𝟙 D := by
          simp only [e₁, D, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
            Category.assoc, CartesianMonoidalCategory.tensorHom_snd, Category.comp_id,
            CartesianMonoidalCategory.lift_snd, nervePiIso_hom_π]
          rfl
        have hR : lift (𝟙 D) (𝟙 D) ≫ (nerveMap (piDiag C (ULift.{u} (Fin (n + 1)))) ▷ D) ≫
            (tensorIso (nervePiIso C (ULift.{u} (Fin (n + 1)))) (Iso.refl D)).hom ≫
            snd _ _ = 𝟙 D := by
          simp only [D, tensorIso_hom, Iso.refl_hom,
            CartesianMonoidalCategory.tensorHom_snd, Category.comp_id,
            CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.lift_snd]
        simpa only [Category.assoc] using hL.trans hR.symm
    have hwhisker : IsCofinal (nerveMap (piDiag C (ULift.{u} (Fin (n + 1)))) ▷ D) := by
      have hbr : nerveMap (piDiag C (ULift.{u} (Fin (n + 1)))) ▷ D =
          (β_ D D).hom ≫ (D ◁ nerveMap (piDiag C (ULift.{u} (Fin (n + 1))))) ≫
            (β_ D (nerve (ULift.{u} (Fin (n + 1)) → C))).hom := by
        rw [BraidedCategory.braiding_naturality_right, SymmetricCategory.symmetry_assoc]
      rw [hbr]
      exact (isCofinal_of_isIso _).comp ((ih.whiskerLeft D).comp (isCofinal_of_isIso _))
    have htot : IsCofinal (nerveMap (piDiag C (ULift.{u} (Fin (n + 2)))) ≫ e₁.hom) := by
      rw [hcomp]
      exact hC.2.comp hwhisker
    have hback : nerveMap (piDiag C (ULift.{u} (Fin (n + 2)))) =
        (nerveMap (piDiag C (ULift.{u} (Fin (n + 2)))) ≫ e₁.hom) ≫ e₁.inv := by simp
    rw [hback]
    exact htot.comp (isCofinal_of_isIso _)

/-- Reindexing functor `(I → C) ⥤ (J → C)` induced by an equivalence `e : I ≃ J`. -/
private def piReindex {C : Type u} [SmallCategory C] {I J : Type u} (e : I ≃ J) :
    (I → C) ⥤ (J → C) where
  obj f j := f (e.symm j)
  map g j := g (e.symm j)

private theorem isIso_nerveMap_piReindex {C : Type u} [SmallCategory C] {I J : Type u} (e : I ≃ J) :
    IsIso (nerveMap (piReindex (C := C) e)) := by
  refine ⟨nerveMap (piReindex (C := C) e.symm), ?_, ?_⟩
  · ext m x
    apply piFunctor_ext
    intro i
    refine CategoryTheory.Functor.ext
      (fun k ↦ by change x.obj k (e.symm (e i)) = x.obj k i; rw [e.symm_apply_apply])
      (fun k l g ↦ ?_)
    have hi : e.symm (e i) = i := e.symm_apply_apply i
    change (x.map g) (e.symm (e i)) = eqToHom _ ≫ (x.map g) i ≫ eqToHom _
    generalize_proofs h1 h2
    revert h1 h2
    rw [hi]
    intro _ _
    simp
  · ext m x
    apply piFunctor_ext
    intro j
    refine CategoryTheory.Functor.ext
      (fun k ↦ by change x.obj k (e (e.symm j)) = x.obj k j; rw [e.apply_symm_apply])
      (fun k l g ↦ ?_)
    have hj : e (e.symm j) = j := e.apply_symm_apply j
    change (x.map g) (e (e.symm j)) = eqToHom _ ≫ (x.map g) j ≫ eqToHom _
    generalize_proofs h1 h2
    revert h1 h2
    rw [hj]
    intro _ _
    simp

private theorem isCofinal_piDiag_of_equiv {C : Type u} [SmallCategory C] {I J : Type u}
    (e : I ≃ J) (h : IsCofinal (nerveMap (piDiag C I))) :
    IsCofinal (nerveMap (piDiag C J)) := by
  have : IsIso (nerveMap (piReindex (C := C) e)) := isIso_nerveMap_piReindex e
  have hcomp : nerveMap (piDiag C J) = nerveMap (piDiag C I) ≫ nerveMap (piReindex (C := C) e) :=
    rfl
  rw [hcomp]
  exact h.comp (isCofinal_of_isIso _)

/-- For any finite nonempty index type `I`, the diagonal into `I → AsSmall SimplexCategoryᵒᵖ`
is cofinal on nerves. -/
theorem isCofinal_piDiag_deltaOp {I : Type u} [Finite I] [Nonempty I] :
    IsCofinal (nerveMap (piDiag (AsSmall.{u} SimplexCategoryᵒᵖ) I)) := by
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card I = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let e : ULift.{u} (Fin (n + 1)) ≃ I :=
    Equiv.ulift.trans ((Fintype.equivFinOfCardEq hn).symm)
  exact isCofinal_piDiag_of_equiv e
    (isCofinal_piDiag_fin (isSifted_nerve_of_equivalence_simplexCategory_op AsSmall.equiv) n)

/-- Galois dual of a monotone map `φ : ⦋m⦌ ⟶ ⦋n⦌`: sends `r < n` to the number of `k ≤ m` with
`φ k ≤ r`. -/
def cutCount {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (r : Fin n) : Fin (m + 2) :=
  ⟨(Finset.univ.filter fun k : Fin (m + 1) ↦ (φ.toOrderHom k).val ≤ r.val).card, by
    have h := Finset.card_le_univ (Finset.univ.filter fun k : Fin (m + 1) ↦ (φ.toOrderHom k).val ≤ r.val)
    rw [Fintype.card_fin] at h
    omega⟩

theorem cutCount_lt_iff {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (r : Fin n) (k : Fin (m + 1)) :
    k.val < (cutCount φ r).val ↔ (φ.toOrderHom k).val ≤ r.val := by
  let S := Finset.univ.filter fun a : Fin (m + 1) ↦ (φ.toOrderHom a).val ≤ r.val
  change k.val < S.card ↔ (φ.toOrderHom k).val ≤ r.val
  constructor
  · intro hk
    by_contra h
    have hsub : S ⊆ Finset.univ.filter fun a : Fin (m + 1) ↦ a.val < k.val := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hka
      have hle : k ≤ a := Fin.le_def.2 (Nat.le_of_not_lt hka)
      exact h (le_trans (Fin.le_def.1 (φ.toOrderHom.monotone hle)) ha.2)
    have hcard : S.card ≤ k.val := by
      calc S.card ≤ (Finset.univ.filter fun a : Fin (m + 1) ↦ a.val < k.val).card :=
            Finset.card_le_card hsub
        _ = k.val := by
          have : (Finset.univ.filter fun a : Fin (m + 1) ↦ a.val < k.val) = Finset.Iio k := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
          rw [this, Fin.card_Iio]
    omega
  · intro hk
    have hsub : Finset.Iic k ⊆ S := by
      intro a ha
      rw [Finset.mem_Iic] at ha
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, le_trans (Fin.le_def.1 (φ.toOrderHom.monotone ha)) hk⟩
    have hcard : k.val + 1 ≤ S.card := by
      rw [← Fin.card_Iic k]
      exact Finset.card_le_card hsub
    omega

theorem cutCount_mono {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    {r₁ r₂ : Fin n} (h : r₁ ≤ r₂) : cutCount φ r₁ ≤ cutCount φ r₂ := by
  unfold cutCount
  rw [Fin.le_def]
  dsimp only
  exact Finset.card_le_card fun k hk ↦ by
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, le_trans hk.2 (Fin.le_def.1 h)⟩

/-- Extended cut map `Fin (n + 2) → Fin (m + 2)` fixing `0 ↦ 0` and `n + 1 ↦ m + 1`. -/
def cutMap {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (t : Fin (n + 2)) : Fin (m + 2) :=
  if h0 : t.val = 0 then 0
  else if h1 : t.val = n + 1 then Fin.last (m + 1)
  else cutCount φ ⟨t.val - 1, by omega⟩

theorem cutMap_zero {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    cutMap φ 0 = 0 := by simp [cutMap]

theorem cutMap_last {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    cutMap φ (Fin.last (n + 1)) = Fin.last (m + 1) := by simp [cutMap]

theorem cutMap_mid {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (r : Fin n) :
    cutMap φ ⟨r.val + 1, by omega⟩ = cutCount φ r := by
  have h1 : (⟨r.val + 1, by omega⟩ : Fin (n + 2)).val ≠ 0 := by dsimp; omega
  have h2 : (⟨r.val + 1, by omega⟩ : Fin (n + 2)).val ≠ n + 1 := by dsimp; omega
  dsimp only [cutMap]
  rw [dite_eq_right h1, dite_eq_right h2]
  rfl

theorem cutMap_mono {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    {t₁ t₂ : Fin (n + 2)} (h : t₁ ≤ t₂) : cutMap φ t₁ ≤ cutMap φ t₂ := by
  by_cases h10 : t₁.val = 0
  · rw [show t₁ = 0 from Fin.ext h10, cutMap_zero]; exact Fin.zero_le _
  · by_cases h21 : t₂.val = n + 1
    · rw [show t₂ = Fin.last (n + 1) from Fin.ext h21, cutMap_last]; exact Fin.le_last _
    · have h11 : t₁.val ≠ n + 1 := by have := Fin.le_def.1 h; omega
      have h20 : t₂.val ≠ 0 := by have := Fin.le_def.1 h; omega
      simp only [cutMap, h10, h11, h20, h21, ↓reduceDIte]
      exact cutCount_mono φ (Fin.le_def.2 (by dsimp; have := Fin.le_def.1 h; omega))

theorem cutMap_id {n : ℕ} (t : Fin (n + 2)) : cutMap (𝟙 ⦋n⦌) t = t := by
  ext
  by_cases h0 : t.val = 0
  · simp [cutMap, h0]
  · by_cases h1 : t.val = n + 1
    · simp [cutMap, h1]
    · simp only [cutMap, h0, h1, ↓reduceDIte, cutCount]
      have : (Finset.univ.filter fun k : Fin (n + 1) ↦ k.val ≤ t.val - 1) =
          Finset.Iic ⟨t.val - 1, by omega⟩ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
      change (Finset.univ.filter fun k : Fin (n + 1) ↦ k.val ≤ t.val - 1).card = t.val
      rw [this, Fin.card_Iic]
      dsimp
      omega

theorem cutMap_comp {l m n : ℕ} (ψ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m⦌)
    (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (t : Fin (n + 2)) :
    cutMap (ψ ≫ φ) t = cutMap ψ (cutMap φ t) := by
  by_cases h0 : t.val = 0
  · rw [show t = 0 from Fin.ext h0, cutMap_zero, cutMap_zero, cutMap_zero]
  · by_cases h1 : t.val = n + 1
    · rw [show t = Fin.last (n + 1) from Fin.ext h1, cutMap_last, cutMap_last, cutMap_last]
    · let r : Fin n := ⟨t.val - 1, by omega⟩
      have ht : t = ⟨r.val + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      rw [ht, cutMap_mid, cutMap_mid]
      ext
      have hcard : ∀ s : Fin (l + 2),
          (∀ k : Fin (l + 1), k.val < s.val ↔ (φ.toOrderHom (ψ.toOrderHom k)).val ≤ r.val) →
          (cutCount (ψ ≫ φ) r).val = s.val := by
        intro s hs
        have hlt : ∀ k : Fin (l + 1), k.val < (cutCount (ψ ≫ φ) r).val ↔ k.val < s.val :=
          fun k ↦ (cutCount_lt_iff (ψ ≫ φ) r k).trans (hs k).symm
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have hk : (cutCount (ψ ≫ φ) r).val < l + 1 := by omega
          exact (lt_irrefl _) ((hlt ⟨_, hk⟩).2 hlt')
        · have hk : s.val < l + 1 := by omega
          exact (lt_irrefl _) ((hlt ⟨_, hk⟩).1 hgt')
      apply hcard
      intro k
      rw [← cutCount_lt_iff φ r (ψ.toOrderHom k)]
      by_cases hc0 : (cutCount φ r).val = 0
      · simp only [cutMap, hc0, ↓reduceDIte, Fin.val_zero, Nat.not_lt_zero]
      · by_cases hc1 : (cutCount φ r).val = m + 1
        · simp only [cutMap, hc1, ↓reduceDIte]
          exact ⟨fun _ ↦ (ψ.toOrderHom k).isLt, fun _ ↦ k.isLt⟩
        · simp only [cutMap, hc0, hc1, ↓reduceDIte]
          rw [cutCount_lt_iff ψ ⟨(cutCount φ r).val - 1, by omega⟩ k]
          dsimp
          omega

/-- Inverse Galois construction: given a monotone map `f : Fin n → Fin (m + 2)`, build the unique
`φ : ⦋m⦌ ⟶ ⦋n⦌` with `cutCount φ = f`. -/
def invCutCount {m n : ℕ} (f : Fin n → Fin (m + 2))
    (_hf : ∀ a b, a ≤ b → f a ≤ f b) : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun k ↦ ⟨(Finset.univ.filter fun r : Fin n ↦ (f r).val ≤ k.val).card, by
        have h := Finset.card_le_univ (Finset.univ.filter fun r : Fin n ↦ (f r).val ≤ k.val)
        rw [Fintype.card_fin] at h
        dsimp
        omega⟩,
      fun k₁ k₂ hk ↦ Fin.le_def.2 (Finset.card_le_card fun r hr ↦ by
        rw [Finset.mem_filter] at hr ⊢
        exact ⟨Finset.mem_univ _, le_trans hr.2 (Fin.le_def.1 hk)⟩)⟩

theorem cutCount_invCutCount {m n : ℕ} (f : Fin n → Fin (m + 2))
    (hf : ∀ a b, a ≤ b → f a ≤ f b) (r : Fin n) :
    cutCount (invCutCount f hf) r = f r := by
  have hlt : ∀ k : Fin (m + 1),
      ((invCutCount f hf).toOrderHom k).val ≤ r.val ↔ k.val < (f r).val := by
    intro k
    let S := Finset.univ.filter fun a : Fin n ↦ (f a).val ≤ k.val
    dsimp only [invCutCount]
    change S.card ≤ r.val ↔ k.val < (f r).val
    constructor
    · intro hS
      by_contra h
      have hsub : Finset.Iic r ⊆ S := by
        intro a ha
        rw [Finset.mem_Iic] at ha
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, le_trans (Fin.le_def.1 (hf a r ha)) (Nat.le_of_not_lt h)⟩
      have hcard : r.val + 1 ≤ S.card := by
        rw [← Fin.card_Iic r]
        exact Finset.card_le_card hsub
      omega
    · intro hk
      have hsub : S ⊆ Finset.Iio r := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rw [Finset.mem_Iio]
        by_contra hle
        have hra : r ≤ a := Fin.le_def.2 (Nat.le_of_not_lt hle)
        have hfr := Fin.le_def.1 (hf r a hra)
        omega
      calc S.card ≤ (Finset.Iio r).card := Finset.card_le_card hsub
        _ = r.val := Fin.card_Iio r
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hk : (cutCount (invCutCount f hf) r).val < m + 1 := by omega
    exact (lt_irrefl _) ((cutCount_lt_iff (invCutCount f hf) r ⟨_, hk⟩).2 ((hlt _).2 h))
  · have hk : (f r).val < m + 1 := by omega
    exact (lt_irrefl _) ((hlt ⟨_, hk⟩).1 ((cutCount_lt_iff (invCutCount f hf) r ⟨_, hk⟩).1 h))

theorem invCutCount_unique {m n : ℕ} (f : Fin n → Fin (m + 2))
    (hf : ∀ a b, a ≤ b → f a ≤ f b) (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (hφ : ∀ r, cutCount φ r = f r) : φ = invCutCount f hf := by
  ext k
  have hlt : ∀ r : Fin n, r.val < (φ.toOrderHom k).val ↔ (f r).val ≤ k.val := by
    intro r
    rw [← hφ r]
    have := cutCount_lt_iff φ r k
    omega
  have hS : (Finset.univ.filter fun r : Fin n ↦ (f r).val ≤ k.val) =
      Finset.univ.filter fun r : Fin n ↦ r.val < (φ.toOrderHom k).val := by
    ext r; simp [hlt r]
  dsimp only [invCutCount]
  change (φ.toOrderHom k).val = (Finset.univ.filter fun r : Fin n ↦ (f r).val ≤ k.val).card
  rw [hS]
  by_cases hlast : (φ.toOrderHom k).val = n
  · have hall : (Finset.univ.filter fun r : Fin n ↦ r.val < (φ.toOrderHom k).val) = Finset.univ := by
      ext r; simp [hlast]
    rw [hall, Finset.card_univ, Fintype.card_fin, hlast]
  · have hlt' : (φ.toOrderHom k).val < n :=
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (φ.toOrderHom k).isLt) hlast
    have hIio : (Finset.univ.filter fun r : Fin n ↦ r.val < (φ.toOrderHom k).val) =
        Finset.Iio ⟨(φ.toOrderHom k).val, hlt'⟩ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
    rw [hIio, Fin.card_Iio]

end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
