module

public import HigherAlgebra.Stable.Towers
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter5.CocartesianParametrizedOvercategories
-- We use the definition of `localizationCorrespondenceProj`, which the library does not expose.
import all HigherToposTheory.Chapter5.Localizations

/-!
# The fibration given by a tower of localizations

Let `B n` be a decreasing family of classes of objects of a quasicategory `C`, indexed by the
integers, such that each object has a localization with respect to each `B n`. The pairs `(n, x)`
with `x` in `B n` span a full subcategory of `ℤ × C`. We show that its projection to `ℤ` is a
coCartesian fibration. An arrow over `m ≤ n` is coCartesian exactly when its component in `C` is a
localization with respect to `B n`. This is the fibration of the tower of the subcategories `B n`,
whose transition maps are the localization functors.

For a t-structure we take `C≤-n` for `B n`. Then the coCartesian sections of the projection are the
towers, which are the objects of the left completion.

The proof compares lifting problems. A map from a simplex to `ℤ × C` lies in the full subcategory if
its restriction to the first outer horn does, because the horn contains all vertices. So an arrow is
coCartesian if certain outer horns in `C` have fillers. The same description holds for
localizations, which are the coCartesian arrows of a similar projection to `Δ[1]`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories renaming firstOuterHornInitialEdge → initialEdge,
  firstOuterHornInitialEdge_ι → initialEdge_ι
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}}

section Horns

/-- Let `X` be a product of `S` and `C`. An arrow of a full subcategory of `X` is coCartesian over
`S` if the outer horns that start with it can be filled after projection to `C`. -/
private theorem isCocartesianEdge_iff_exists_filler {X S : SSet.{u}} {p : X ⟶ S} {q : X ⟶ C}
    (hX : IsLimit (BinaryFan.mk p q)) (T : ObjectProperty X.HomotopyCategory)
    (e : (Δ[1] : SSet.{u}) ⟶ fullSubcategory X T) :
    IsCocartesianEdge ((fullSubcategory X T).ι ≫ p) e ↔
      ∀ (k : ℕ) (d : (Λ[0 + k + 2, 0] : SSet.{u}) ⟶ fullSubcategory X T)
        (c : (Δ[0 + k + 2] : SSet.{u}) ⟶ S),
        d ≫ (fullSubcategory X T).ι ≫ p = (SSet.horn (0 + k + 2) 0).ι ≫ c →
        initialEdge k ≫ d = e →
        ∃ g : (Δ[0 + k + 2] : SSet.{u}) ⟶ C,
          (SSet.horn (0 + k + 2) 0).ι ≫ g = d ≫ (fullSubcategory X T).ι ≫ q := by
  rw [isCocartesianEdge_iff_hasLift_firstOuterHorn]
  refine ⟨fun h k d c hc hd ↦ ?_, fun h k d c sq hd ↦ ?_⟩
  · obtain ⟨l⟩ := (h k ⟨hc⟩ hd).exists_lift
    exact ⟨l.l ≫ (fullSubcategory X T).ι ≫ q, by rw [← Category.assoc, l.fac_left]⟩
  · obtain ⟨g, hg⟩ := h k d c sq.w hd
    obtain ⟨l, hl₁, hl₂⟩ := BinaryFan.IsLimit.lift' hX c g
    replace hl₁ : l ≫ p = c := hl₁
    replace hl₂ : l ≫ q = g := hl₂
    have hl : (SSet.horn (0 + k + 2) 0).ι ≫ l = d ≫ (fullSubcategory X T).ι := by
      refine BinaryFan.IsLimit.hom_ext hX ?_ ?_
      · exact (Category.assoc _ _ _).trans ((congrArg _ hl₁).trans
          (sq.w.symm.trans (Category.assoc _ _ _).symm))
      · exact (Category.assoc _ _ _).trans ((congrArg _ hl₂).trans
          (hg.trans (Category.assoc _ _ _).symm))
    have hT : SSet.Subcomplex.range l ≤ fullSubcategory X T :=
      range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
        obtain ⟨v', rfl⟩ := MarkedSSet.exists_horn_ι_app_eq (k := 0 + k) 0 v
        have := ConcreteCategory.congr_hom (congr_app hl (op ⦋0⦌)) v'
        exact (congrArg (fun y ↦ T (mk y)) this).mpr
          ((mem_fullSubcategory_obj_zero _ _).1 (d.app (op ⦋0⦌) v').2)
    refine CommSq.HasLift.mk' ⟨SSet.Subcomplex.lift l hT, ?_, ?_⟩
    · apply (cancel_mono (fullSubcategory X T).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι, hl]
    · rw [← Category.assoc, SSet.Subcomplex.lift_ι, hl₁]

/-- The outer horns in `C` that start with `f` and whose vertices, except for the first one, lie in
the class `B` can be filled. -/
private def HasFillers (B : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∀ (k : ℕ) (d : (Λ[0 + k + 2, 0] : SSet.{u}) ⟶ C), initialEdge k ≫ d = f →
    (∀ v, SSet.stdSimplex.obj₀Equiv ((SSet.horn (0 + k + 2) 0).ι.app (op ⦋0⦌) v) ≠ 0 →
      B (mk (d.app (op ⦋0⦌) v))) →
    ∃ g : (Δ[0 + k + 2] : SSet.{u}) ⟶ C, (SSet.horn (0 + k + 2) 0).ι ≫ g = d

/-- The two ends of the initial edge of the horn. -/
private theorem initialEdge_app (k : ℕ) (i : Fin 2) :
    (SSet.horn (0 + k + 2) 0).ι.app (op ⦋0⦌) ((initialEdge.{u} k).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm i)) =
        SSet.stdSimplex.obj₀Equiv.symm (if i = 0 then 0 else 1) := by
  refine (ConcreteCategory.congr_hom (congr_app (initialEdge_ι.{u} k) (op ⦋0⦌))
    (SSet.stdSimplex.obj₀Equiv.symm i)).trans (SSet.stdSimplex.obj₀Equiv.injective ?_)
  fin_cases i <;> rfl

/-- The first vertex of the horn is the source of the initial edge. -/
private theorem eq_initialEdge_app (k : ℕ) (v : (Λ[0 + k + 2, 0] : SSet.{u}) _⦋0⦌)
    (hv : SSet.stdSimplex.obj₀Equiv ((SSet.horn (0 + k + 2) 0).ι.app (op ⦋0⦌) v) = 0) :
    v = (initialEdge.{u} k).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  refine Subtype.ext (SSet.stdSimplex.obj₀Equiv.injective (hv.trans ?_))
  exact ((congrArg SSet.stdSimplex.obj₀Equiv (initialEdge_app.{u} k 0)).trans
    (Equiv.apply_symm_apply _ _)).symm

/-- There is an edge from the target of the initial edge to each vertex except for the first. -/
private theorem nonempty_edge (k : ℕ) (v : (Δ[0 + k + 2] : SSet.{u}) _⦋0⦌)
    (hv : SSet.stdSimplex.obj₀Equiv v ≠ 0) :
    Nonempty (Edge ((SSet.horn (0 + k + 2) 0).ι.app (op ⦋0⦌) ((initialEdge.{u} k).app
      (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1))) v) := by
  rw [initialEdge_app k 1]
  refine ⟨Edge.mk (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.mkOfLe
    (1 : Fin (0 + k + 3)) (SSet.stdSimplex.obj₀Equiv v) (Fin.one_le_of_ne_zero hv)))) ?_ ?_⟩
  · exact SSet.stdSimplex.obj₀Equiv.injective (Equiv.apply_symm_apply _ (1 : Fin (0 + k + 3))).symm
  · exact SSet.stdSimplex.obj₀Equiv.injective rfl

/-- The map from the simplex to the interval that sends only the first vertex to `0`. -/
private def collapse (k : ℕ) : (Δ[0 + k + 2] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.mkHom ⟨fun i ↦ if i = 0 then 0 else 1, fun i j hij ↦ by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (Fin.le_zero_iff.1 (h₂ ▸ hij)) h₁
    · exact le_rfl⟩)

private theorem collapse_app (k : ℕ) (v : (Δ[0 + k + 2] : SSet.{u}) _⦋0⦌) :
    (collapse k).app (op ⦋0⦌) v =
      SSet.stdSimplex.obj₀Equiv.symm (if SSet.stdSimplex.obj₀Equiv v = 0 then 0 else 1) := by
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  rw [Equiv.apply_symm_apply]
  exact SSet.stdSimplex.obj₀Equiv.injective rfl

private theorem collapse_app_ne (k : ℕ) (v : (Δ[0 + k + 2] : SSet.{u}) _⦋0⦌)
    (hv : SSet.stdSimplex.obj₀Equiv v ≠ 0) :
    ¬ SSet.stdSimplex.obj₀Equiv ((collapse k).app (op ⦋0⦌) v) = 0 := by
  rw [collapse_app, ite_eq_right hv, Equiv.apply_symm_apply]
  decide

private theorem initialEdge_collapse (k : ℕ) :
    initialEdge.{u} k ≫ (SSet.horn (0 + k + 2) 0).ι ≫ collapse k = 𝟙 _ := by
  rw [← Category.assoc, initialEdge_ι, collapse, ← Functor.map_comp]
  refine Eq.trans (congrArg _ ?_) (CategoryTheory.Functor.map_id _ _)
  ext i
  fin_cases i <;> rfl

/-- Localizations in terms of fillers of outer horns. -/
private theorem isLocalizationMorphism_iff_hasFillers [C.Quasicategory]
    (B : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hf : B (mk (f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)))) :
    IsLocalizationMorphism B f ↔ HasFillers B f := by
  have hl : liftLocalizationEdge B f hf ≫ (localizationCorrespondenceSubcomplex C B).ι =
      lift f (𝟙 _) :=
    liftLocalizationEdge_ι B f hf
  have hX : IsLimit (BinaryFan.mk (snd C (Δ[1] : SSet.{u})) (fst C Δ[1])) :=
    BinaryFan.isLimitFlip (CartesianMonoidalCategory.tensorProductIsBinaryProduct C Δ[1])
  rw [isLocalizationMorphism_iff_isCocartesianEdge B f hf, localizationCorrespondenceProj]
  refine (isCocartesianEdge_iff_exists_filler hX (localizationSubcomplexProp C B) _).trans
    (Iff.intro ?_ ?_)
  · intro h k d hd hv
    have hT : SSet.Subcomplex.range (lift d ((SSet.horn (0 + k + 2) 0).ι ≫ collapse k)) ≤
        localizationCorrespondenceSubcomplex C B :=
      range_le_fullSubcategory_of_vertices _ _ fun v hv' ↦ hv v fun h₀ ↦ by
        have h₁ : SSet.stdSimplex.obj₀Equiv ((collapse k).app (op ⦋0⦌)
          ((SSet.horn (0 + k + 2) 0).ι.app (op ⦋0⦌) v)) = 1 := hv'
        rw [collapse_app, ite_eq_left h₀, Equiv.apply_symm_apply] at h₁
        exact absurd h₁ (by decide)
    obtain ⟨g, hg⟩ := h k (SSet.Subcomplex.lift _ hT) (collapse k)
      (by rw [← Category.assoc, SSet.Subcomplex.lift_ι, CartesianMonoidalCategory.lift_snd]) (by
        apply (cancel_mono (localizationCorrespondenceSubcomplex C B).ι).1
        rw [hl, Category.assoc, SSet.Subcomplex.lift_ι, CartesianMonoidalCategory.comp_lift, hd,
          initialEdge_collapse])
    exact ⟨g, by rw [hg, ← Category.assoc, SSet.Subcomplex.lift_ι,
      CartesianMonoidalCategory.lift_fst]⟩
  · intro h k d c hc hd
    refine h k (d ≫ (localizationCorrespondenceSubcomplex C B).ι ≫ fst _ _) ?_ fun v hv ↦ ?_
    · rw [← Category.assoc, hd, ← Category.assoc, hl, CartesianMonoidalCategory.lift_fst]
    · refine (mem_fullSubcategory_obj_zero _ _).1 (d.app (op ⦋0⦌) v).2 ?_
      have h₁ : c.app (op ⦋0⦌) ((SSet.horn (0 + k + 2) 0).ι.app (op ⦋0⦌)
          ((initialEdge.{u} k).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1))) =
          SSet.stdSimplex.obj₀Equiv.symm 1 := by
        have : initialEdge.{u} k ≫ (SSet.horn (0 + k + 2) 0).ι ≫ c = 𝟙 _ := by
          rw [← hc, ← Category.assoc, hd, ← Category.assoc, hl, CartesianMonoidalCategory.lift_snd]
        exact ConcreteCategory.congr_hom (congr_app this (op ⦋0⦌)) _
      have h₂ := level_le (((nonempty_edge k _ hv).some.map c).map (intArrow 0 1 zero_le_one))
      rw [level_intArrow, level_intArrow, h₁, Equiv.apply_symm_apply] at h₂
      refine (congrArg SSet.stdSimplex.obj₀Equiv
        (ConcreteCategory.congr_hom (congr_app hc (op ⦋0⦌)) v)).trans ?_
      refine Fin.eq_one_of_ne_zero _ fun h₃ ↦ ?_
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h₃
      rw [ite_eq_right (by decide), ite_eq_left h₃] at h₂
      omega

end Horns

/-- The full subcategory of `ℤ × C` on the pairs `(n, x)` with `x` in `B n`. -/
@[expose] def towerTotal (B : ℤ → ObjectProperty C.HomotopyCategory) :
    (intNerve.{u} ⊗ C).Subcomplex :=
  fullSubcategory (intNerve ⊗ C) fun X ↦
    ∃ (n : ℤ) (x : C _⦋0⦌), B n (mk x) ∧ X = mk (X := intNerve ⊗ C) (intVertex n, x)

/-- The projection from the pairs `(n, x)` with `x` in `B n` to `n`. -/
abbrev towerProjection (B : ℤ → ObjectProperty C.HomotopyCategory) :
    (towerTotal B : SSet.{u}) ⟶ intNerve :=
  (towerTotal B).ι ≫ fst intNerve C

section Fibration

variable {B : ℤ → ObjectProperty C.HomotopyCategory}

/-- A pair `(k, x)` belongs to the total space if `x` lies in the class with the index `k`. -/
theorem mem_towerTotal_iff (k : intNerve.{u} _⦋0⦌) (x : C _⦋0⦌) :
    ((k, x) : (intNerve ⊗ C) _⦋0⦌) ∈ (towerTotal B).obj (op ⦋0⦌) ↔ B (level k) (mk x) := by
  refine (mem_fullSubcategory_obj_zero _ _).trans ⟨?_, fun hx ↦ ⟨level k, x, hx, ?_⟩⟩
  · rintro ⟨n, y, hy, h⟩
    have h₀ : ((k, x) : (intNerve ⊗ C) _⦋0⦌) = (intVertex n, y) :=
      congrArg SSet.HomotopyCategory.objEquiv h
    have h₁ : k = intVertex n := congrArg Prod.fst h₀
    have h₂ : x = y := congrArg Prod.snd h₀
    rw [h₁, h₂]
    exact hy
  · rw [intVertex_level]

private theorem prop_of_towerTotal (x : (towerTotal B : SSet.{u}) _⦋0⦌) :
    B (level ((towerProjection B).app (op ⦋0⦌) x))
      (mk (((towerTotal B).ι ≫ snd intNerve C).app (op ⦋0⦌) x)) :=
  (mem_towerTotal_iff _ _).1 x.2

/-- A map to `ℤ × C` lies in the total space if its vertices do. -/
private theorem exists_lift {K : SSet.{u}} (a : K ⟶ intNerve) (b : K ⟶ C)
    (h : ∀ x : K _⦋0⦌, B (level (a.app (op ⦋0⦌) x)) (mk (b.app (op ⦋0⦌) x))) :
    ∃ s : K ⟶ towerTotal B, s ≫ (towerTotal B).ι = lift a b :=
  ⟨SSet.Subcomplex.lift (lift a b) (range_le_fullSubcategory_of_vertices _ _ fun x ↦
    (mem_fullSubcategory_obj_zero _ _).1 ((mem_towerTotal_iff _ _).2 (h x))),
      SSet.Subcomplex.lift_ι _ _⟩

private theorem comp_projection_of_lift {K : SSet.{u}} {a : K ⟶ intNerve} {b : K ⟶ C}
    {s : K ⟶ towerTotal B} (h : s ≫ (towerTotal B).ι = lift a b) :
    s ≫ towerProjection B = a := by
  rw [← Category.assoc, h, CartesianMonoidalCategory.lift_fst]

private theorem comp_snd_of_lift {K : SSet.{u}} {a : K ⟶ intNerve} {b : K ⟶ C}
    {s : K ⟶ towerTotal B} (h : s ≫ (towerTotal B).ι = lift a b) :
    s ≫ (towerTotal B).ι ≫ snd intNerve C = b := by
  rw [← Category.assoc, h, CartesianMonoidalCategory.lift_snd]

/-- A map to the total space is determined by its two components. -/
private theorem towerTotal_hom_ext {K : SSet.{u}} {s t : K ⟶ towerTotal B}
    (h₁ : s ≫ towerProjection B = t ≫ towerProjection B)
    (h₂ : s ≫ (towerTotal B).ι ≫ snd intNerve C = t ≫ (towerTotal B).ι ≫ snd intNerve C) :
    s = t := by
  apply (cancel_mono (towerTotal B).ι).1
  apply CartesianMonoidalCategory.hom_ext
  · rwa [Category.assoc, Category.assoc]
  · rwa [Category.assoc, Category.assoc]

private theorem isCocartesianEdge_iff_exists_filler' (e : (Δ[1] : SSet.{u}) ⟶ towerTotal B) :
    IsCocartesianEdge (towerProjection B) e ↔
      ∀ (k : ℕ) (d : (Λ[0 + k + 2, 0] : SSet.{u}) ⟶ towerTotal B)
        (c : (Δ[0 + k + 2] : SSet.{u}) ⟶ intNerve),
        d ≫ towerProjection B = (SSet.horn (0 + k + 2) 0).ι ≫ c → initialEdge k ≫ d = e →
        ∃ g : (Δ[0 + k + 2] : SSet.{u}) ⟶ C,
          (SSet.horn (0 + k + 2) 0).ι ≫ g = d ≫ (towerTotal B).ι ≫ snd intNerve C :=
  isCocartesianEdge_iff_exists_filler
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct intNerve.{u} C) _ e

/-- An arrow of the total space over `m ≤ n` is coCartesian exactly when its component in `C` is a
localization with respect to `B n`. -/
theorem isCocartesianEdge_towerProjection_iff [C.Quasicategory] (hB : Antitone B)
    (e : (Δ[1] : SSet.{u}) ⟶ towerTotal B) {m n : ℤ} (h : m ≤ n)
    (he : e ≫ towerProjection B = intArrow m n h) :
    IsCocartesianEdge (towerProjection B) e ↔
      IsLocalizationMorphism (B n) (e ≫ (towerTotal B).ι ≫ snd intNerve C) := by
  have he' (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
      level ((towerProjection B).app (op ⦋0⦌) (e.app (op ⦋0⦌) x)) =
        if SSet.stdSimplex.obj₀Equiv x = 0 then m else n :=
    (congrArg (fun f ↦ level (f.app (op ⦋0⦌) x)) he).trans (level_intArrow h x)
  have h₁ : B n (mk ((e ≫ (towerTotal B).ι ≫ snd intNerve C).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 1))) := by
    have := prop_of_towerTotal (e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1))
    rw [he', Equiv.apply_symm_apply] at this
    exact this
  rw [isLocalizationMorphism_iff_hasFillers _ _ h₁]
  refine (isCocartesianEdge_iff_exists_filler' e).trans (Iff.intro ?_ ?_)
  · intro H k d hd hv
    obtain ⟨s, hs⟩ := exists_lift (B := B)
      ((SSet.horn (0 + k + 2) 0).ι ≫ collapse k ≫ intArrow m n h) d fun v ↦ by
        by_cases h₀ : SSet.stdSimplex.obj₀Equiv
            ((SSet.horn (0 + k + 2) 0).ι.app (op ⦋0⦌) v) = 0
        · obtain rfl := eq_initialEdge_app k v h₀
          have h₂ : initialEdge k ≫ (SSet.horn (0 + k + 2) 0).ι ≫ collapse k ≫ intArrow m n h =
              e ≫ towerProjection B := by
            rw [he, ← Category.assoc _ (collapse k), ← Category.assoc, initialEdge_collapse,
              Category.id_comp]
          have h₃ := ConcreteCategory.congr_hom (congr_app h₂ (op ⦋0⦌))
            (SSet.stdSimplex.obj₀Equiv.symm 0)
          have h₄ := ConcreteCategory.congr_hom (congr_app hd (op ⦋0⦌))
            (SSet.stdSimplex.obj₀Equiv.symm 0)
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h₃ h₄
          rw [h₃, h₄]
          exact prop_of_towerTotal (e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
        · refine (congrArg (fun i ↦ B i _) ?_).mpr (hv v h₀)
          refine (level_intArrow h _).trans ?_
          exact ite_eq_right (collapse_app_ne k _ h₀)
    obtain ⟨g, hg⟩ := H k s (collapse k ≫ intArrow m n h) (comp_projection_of_lift hs) (by
      apply towerTotal_hom_ext
      · rw [Category.assoc, comp_projection_of_lift hs, he, ← Category.assoc _ (collapse k),
          ← Category.assoc, initialEdge_collapse, Category.id_comp]
      · rw [Category.assoc, comp_snd_of_lift hs, hd])
    exact ⟨g, hg.trans (comp_snd_of_lift hs)⟩
  · intro H k d c hc hd
    refine H k (d ≫ (towerTotal B).ι ≫ snd _ _) (by rw [← Category.assoc, hd]) fun v hv ↦ ?_
    refine hB ?_ _ (prop_of_towerTotal (d.app (op ⦋0⦌) v))
    have h₂ := level_le ((nonempty_edge k _ hv).some.map c)
    have h₃ (w : (Λ[0 + k + 2, 0] : SSet.{u}) _⦋0⦌) :
        level ((towerProjection B).app (op ⦋0⦌) (d.app (op ⦋0⦌) w)) =
          level (c.app (op ⦋0⦌) ((SSet.horn (0 + k + 2) 0).ι.app (op ⦋0⦌) w)) :=
      congrArg (fun f ↦ level (f.app (op ⦋0⦌) w)) hc
    have h₄ := he' (SSet.stdSimplex.obj₀Equiv.symm 1)
    rw [Equiv.apply_symm_apply, ← hd] at h₄
    rw [h₃]
    exact ((h₃ _).symm.trans h₄).symm.le.trans h₂

/-- Each edge of the nerve of the integers is given by two integers `m ≤ n`. -/
private theorem exists_eq_intArrow (g : (Δ[1] : SSet.{u}) ⟶ intNerve) :
    ∃ (m n : ℤ) (h : m ≤ n), g = intArrow m n h := by
  obtain ⟨e, he⟩ := exists_edge_yonedaEquiv_symm g rfl rfl
  refine ⟨_, _, level_le e, intNerve_hom_ext fun x ↦ ?_⟩
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  rw [level_intArrow, Equiv.apply_symm_apply]
  fin_cases i <;> rfl

/-- The projection from the total space to the integers is a coCartesian fibration if the classes
`B n` decrease and the full subcategories on the `B n` are reflective. -/
theorem isCocartesianFibration_towerProjection [C.Quasicategory] (hB : Antitone B)
    (hL : ∀ n, IsReflectiveSubcategory (B n)) :
    IsCocartesianFibration (towerProjection B) := by
  rw [isCocartesianFibration_iff_exists_isCocartesianEdge]
  refine ⟨?_, fun g x hx ↦ ?_⟩
  · have h₀ := (SSet.innerFibration_iff _).1 ((isCocartesianFibration_iff_exists_isCocartesianEdge
      _).1 (CocartesianParametrizedOvercategories.isCocartesianFibration_productProjection C
        intNerve.{u})).1
    have h₁ : SSet.innerFibrations (fst intNerve.{u} C) :=
      (SSet.innerFibrations.cancel_left_of_respectsIso (β_ C intNerve.{u}).hom _).1
        ((congrArg (fun f ↦ SSet.innerFibrations.{u} f)
          (CartesianMonoidalCategory.braiding_hom_fst C intNerve.{u})).mpr h₀)
    exact (SSet.innerFibration_iff _).2 (SSet.innerFibrations.comp_mem _ _
      ((SSet.innerFibration_iff _).1 (innerFibration_fullSubcategory_ι _)) h₁)
  · obtain ⟨m, n, h, rfl⟩ := exists_eq_intArrow g
    obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
    rw [SSet.yonedaEquiv_symm_zero] at hx ⊢
    have hm : level ((towerProjection B).app (op ⦋0⦌) x) = m := by
      rw [SSet.const_comp, SSet.stdSimplex.δ_one_eq_const, SSet.const_comp] at hx
      have := congrArg (fun f ↦ level (SSet.yonedaEquiv f)) hx
      simp only [SSet.yonedaEquiv_const] at this
      exact this
    obtain ⟨f, hf₀, hf⟩ :=
      (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism _).1 (hL n)
        (((towerTotal B).ι ≫ snd intNerve C).app (op ⦋0⦌) x)
    obtain ⟨s, hs⟩ := exists_lift (B := B) (intArrow m n h) f fun v ↦ by
      obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
      rw [level_intArrow, Equiv.apply_symm_apply]
      fin_cases i
      · refine (congrArg₂ (fun i y ↦ B i (mk y)) hm ?_).mp (prop_of_towerTotal x)
        exact hf₀.symm
      · exact ((isLocalizationMorphism_iff_mem_arrowsInvertedBy (B n) f).1 hf).1
    refine ⟨s, ?_, comp_projection_of_lift hs,
      (isCocartesianEdge_towerProjection_iff hB _ h (comp_projection_of_lift hs)).2 ?_⟩
    · apply towerTotal_hom_ext
      · rw [Category.assoc, comp_projection_of_lift hs, hx]
      · rw [Category.assoc, comp_snd_of_lift hs, SSet.stdSimplex.δ_one_eq_const, SSet.const_comp,
          SSet.const_comp]
        exact congrArg SSet.const hf₀
    · rwa [comp_snd_of_lift hs]

/-- A diagram `F` lies in `B n` at each `n` and is a localization with respect to `B n` over each
`m ≤ n` exactly when it is a coCartesian section of the projection from the total space. -/
theorem forall_isLocalizationMorphism_iff_exists_section [C.Quasicategory] (hB : Antitone B)
    (F : intNerve.{u} ⟶ C) :
    ((∀ n, B n (mk (F.app (op ⦋0⦌) (intVertex n)))) ∧
      ∀ (m n : ℤ) (h : m ≤ n), IsLocalizationMorphism (B n) (intArrow m n h ≫ F)) ↔
      ∃ s : intNerve ⟶ towerTotal B, s ≫ (towerTotal B).ι = lift (𝟙 intNerve) F ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ intNerve, IsCocartesianEdge (towerProjection B) (e ≫ s) := by
  have key {s : intNerve ⟶ towerTotal B} (hs : s ≫ (towerTotal B).ι = lift (𝟙 intNerve) F)
      {m n : ℤ} (h : m ≤ n) : IsCocartesianEdge (towerProjection B) (intArrow m n h ≫ s) ↔
        IsLocalizationMorphism (B n) (intArrow m n h ≫ F) := by
    rw [isCocartesianEdge_towerProjection_iff hB _ h
      (by rw [Category.assoc, comp_projection_of_lift hs, Category.comp_id]),
      Category.assoc, comp_snd_of_lift hs]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨s, hs, h⟩ ↦ ⟨fun n ↦ ?_, fun m n hmn ↦ (key hs hmn).1 (h _)⟩⟩
  · obtain ⟨s, hs⟩ := exists_lift (B := B) (𝟙 intNerve) F fun k ↦ by
      rw [← intVertex_level k]
      exact h₁ (level k)
    refine ⟨s, hs, fun e ↦ ?_⟩
    obtain ⟨m, n, hmn, rfl⟩ := exists_eq_intArrow e
    exact (key hs hmn).2 (h₂ m n hmn)
  · have h₁ := ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) (intVertex n)
    refine (mem_towerTotal_iff (B := B) (intVertex n) _).1 ?_
    exact (congrArg (· ∈ (towerTotal B).obj (op ⦋0⦌)) h₁).mp (s.app (op ⦋0⦌) (intVertex n)).2

end Fibration

namespace IsTStructure

variable [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

private theorem antitone_shift_neg (hC : IsStable C) (h : IsTStructure P Q) :
    Antitone fun n : ℤ ↦ shift Q (-n) :=
  fun _ _ hmn ↦ h.shift_right_mono hC (neg_le_neg hmn)

/-- The pairs `(n, x)` with `x` in `C≤-n` form a coCartesian fibration over the integers. -/
theorem isCocartesianFibration_towerProjection (hC : IsStable C) (h : IsTStructure P Q) :
    IsCocartesianFibration (towerProjection fun n ↦ shift Q (-n)) :=
  Stable.isCocartesianFibration_towerProjection (h.antitone_shift_neg hC) fun n ↦
    (h.isTruncationPair_add_one hC (-n)).isReflectiveSubcategory hC

/-- An arrow over `m ≤ n` in the fibration of the pairs `(n, x)` with `x` in `C≤-n` is coCartesian
exactly when its component in `C` is a truncation `τ≤-n`. -/
theorem isCocartesianEdge_towerProjection_iff (hC : IsStable C) (h : IsTStructure P Q)
    (e : (Δ[1] : SSet.{u}) ⟶ towerTotal fun n ↦ shift Q (-n)) {m n : ℤ} (hmn : m ≤ n)
    (he : e ≫ towerProjection _ = intArrow m n hmn) :
    IsCocartesianEdge (towerProjection fun n ↦ shift Q (-n)) e ↔
      IsLocalizationMorphism (shift Q (-n)) (e ≫ (towerTotal _).ι ≫ snd intNerve C) :=
  Stable.isCocartesianEdge_towerProjection_iff (h.antitone_shift_neg hC) e hmn he

/-- The towers are the coCartesian sections of the fibration of the pairs `(n, x)` with `x` in
`C≤-n`. -/
theorem isTower_iff_exists_section (hC : IsStable C) (h : IsTStructure P Q)
    (F : intNerve.{u} ⟶ C) :
    IsTower Q F ↔ ∃ s : intNerve ⟶ towerTotal fun n ↦ shift Q (-n),
      s ≫ (towerTotal _).ι = lift (𝟙 intNerve) F ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ intNerve,
        IsCocartesianEdge (towerProjection fun n ↦ shift Q (-n)) (e ≫ s) :=
  forall_isLocalizationMorphism_iff_exists_section (h.antitone_shift_neg hC) F

end IsTStructure

end HigherAlgebra.Stable
